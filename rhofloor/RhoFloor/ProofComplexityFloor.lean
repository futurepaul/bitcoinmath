module

public import RhoFloor.InnerProdAlgFloor

/-!
# Algebraic Proof Complexity Floor (Nullstellensatz & Polynomial Calculus) on Bitcoin's `secp256k1`

This module formalizes **Nullstellensatz (`NSProof`)** and **Polynomial Calculus (`PCProof`)**
proof complexity over arbitrary fields `K` and instantiates unconditional exponential degree and
size lower bounds directly on Bitcoin's prime field `𝔽_p = ZMod Secp256k1.p` and elliptic curve
`y² = x³ + 7 (mod p)`, with **zero `sorry`s**, **zero `native_decide`**, and standard axioms only:

1. **Part 1 — Exact Nullstellensatz & Polynomial Calculus Proof Systems over Any Field `K`:**
   * `NSProof K m axioms`: finite cofactor certificate `∑ i, cofactors i * axioms i = 1`, with
     `NSProof.degree := max_i (cofactors i * axioms i).totalDegree`.
   * `PCProof K m axioms`: straight-line derivation sequence of polynomials using axioms, linear
     combinations `C a * L_j + C b * L_k`, and variable multiplications `X_v * L_j`, ending in `1`,
     equipped with `PCProof.degree`, `PCProof.varDegree`, `PCProof.allMonomials`, and the standard
     Impagliazzo–Pudlák–Sgall monomial size measure `PCProof.monomialSize := ∑_ℓ |supp(L_ℓ)|`.
   * **Soundness (`ns_sound`, `pc_sound`)**: any common root `x : Fin m → K` precludes any
     `NSProof` or `PCProof`.
   * **Degree-Preserving Simulation (`ns_to_pc`)**: every degree-`d` `NSProof` explicitly compiles
     into a `PCProof` of degree `≤ d`.

2. **Part 2 — Impagliazzo–Pudlák–Sgall (1999) Size–Degree Tradeoff (`pc_size_degree_tradeoff`):**
   * Zero-variable restriction `pcRestrictZero` / `pcRestrictSetZero` preserves `PCProof` validity
     without increasing degree while deleting every monomial touching a killed variable.
   * **Greedy Variable-Killing Hitting-Set Lemma (`exists_killing_var`)**: double-counting
     `∑_v |{μ ∈ H | v ∈ supp(μ)}| = ∑_{μ ∈ H} |supp(μ)| ≥ (d_low + 1) |H|` finds a single variable
     `v` satisfying `m * |H'| ≤ (m - (d_low + 1)) * |H|`.
   * **Exact Size–Degree Tradeoff (`pc_size_lower_of_restricted_varDegree`,
     `pc_size_degree_tradeoff`)**: if setting any `k` variables to `0` still forces `varDegree > d_low`,
     then `m ^ k ≤ (m - (d_low + 1)) ^ k * pf.monomialSize` (hence `m ^ k ≤ (m - d_low) ^ k * S`),
     and in pure-`ℕ` exponential form (`0 < m`, `d_low < m`, `m * t ≤ k * d_low`):
     **`2 ^ t ≤ pf.monomialSize`**!

3. **Part 3 — Falling-Factorial Pseudo-Expectation, Boolean-Lattice Hard Lefschetz, Linear Degree
   Floors & Unconditional `2^{Ω(m)}` Exponential PC Size over `ZMod Secp256k1.p`:**
   * Exact falling-factorial pseudo-expectation `pseudoExp` annihilating the multilinearized
     knapsack ideal `∑ X_i - c` up to degree `< m` (`pseudoExp_annihilates_knapsack`), proving the
     tight Nullstellensatz degree floor **`m ≤ pf.degree`** (and `m < pf.degree` for `m ≥ 1`)
     (`knapsack_ns_degree_ge_m`).
   * Elementary `SL₂` commutation identity `D ∘ U - U ∘ D = (N - 2 r) • I` on the Boolean lattice
     `B_N`, proving **Gottlieb's Theorem / Hard Lefschetz (`up_pow_injective`)** over any field
     with `1, ..., N ≠ 0`.
   * **Impagliazzo–Pudlák–Sgall (1999) Theorem 4.1 (`knapsack_pc_varDegree_gt_half_on`,
     `knapsack_pc_degree_ge_half`)**: for ANY zero-restricted subset `Z` of size `< m`, every
     (unrestricted, non-multilinearized!) `PCProof` of the restricted knapsack system satisfies
     **`(m - Z.card) / 2 < pf.varDegree`**.
   * **Unconditional `2^{Ω(m)}` Exponential PC Size Floor (`knapsack_pc_size_exp_bound`)**:
     plugging `knapsack_pc_varDegree_gt_half_on` into Part 2 yields **`2 ^ (m / 6) ≤ pf.monomialSize`**
     over `ZMod Secp256k1.p` for ALL `m < Secp256k1.p`, and specifically **`2 ^ 256 ≤ pf.monomialSize`**
     for the genuinely unsatisfiable `1536`-variable system `∑ X_i = 2⁻¹ (mod p)`
     (`secp256k1_knapsack_1536_pc_size_ge_2pow256`).

4. **Part 4 — Unconditional Exponential Nullstellensatz (`NS`) Bit/GL Certification & Rabinowitsch
   Curve-Equation `PC`/`NS` Degree Floors on Bitcoin's `secp256k1`:**
   * `Secp256k1NSCertifier` (general Craig-interpolating `NSProof` refuting split curve ideals
     `I₀ ∪ I₁ ∪ {Y² - X³ - 7}`, subsuming direct polynomial separators via `ofSeparator`),
     specialized to `Secp256k1BitCertifier` (`keyBit j`) and `Secp256k1GLCertifier` (`glBit r`).
     *(Scope: applies specifically to Nullstellensatz `NSProof` certifiers via degree-preserving
     Craig interpolation, not sequential `PCProof` derivations.)*
   * **ALL 256 Private-Key Bits (`j : Fin 256`, including negation-invariant bit `1` & MSB `255`):**
     exact `NS` certification requires **`2 ^ 252 < cert.degree`**
     (`secp256k1_all_bits_ns_cert_degree_gt_2pow252`); `1/2 + 2^-64` requires
     **`2 ^ 188 < cert.degree`** (`secp256k1_all_bits_tiny_adv_ns_cert_degree_gt_2pow188`).
   * **ALL `2^256 - 1` Goldreich–Levin Inner Products (`r ≠ 0`):**
     exact `NS` certification requires **`2 ^ 251 < cert.degree`**
     (`secp256k1_gl_inner_prod_ns_cert_degree_gt_2pow251`); `1/2 + 2^-64` requires
     **`2 ^ 187 < cert.degree`** (`secp256k1_gl_inner_prod_tiny_adv_ns_cert_degree_gt_2pow187`).
   * **Rabinowitsch Curve-Equation `PC` & `NS` ECDLP Refutation Floors
     (`secp256k1_dlog_pc_refutation_degree_gt_2pow251`,
     `secp256k1_dlog_ns_refutation_degree_gt_2pow251`):**
     certifying via `PCProof` or `NSProof` over `secp256k1DlogErrorAxioms P k` (which embeds
     `Z * (P(X, Y) - k) - 1` alongside `Y² - X³ - 7`) that a fixed bivariate `P(X, Y)` computes
     `secp256k1` `k` across `{1, ..., n - 1}` requires **`2 ^ 251 < degree`** (soundness forces
     `deg(P) > 2^251` and the Rabinowitsch axiom itself must appear in the derivation).
   * *Scope note:* Part 3's `2 ^ 256` `monomialSize` floor applies to the standalone 1,536-variable
     subset-sum knapsack `∑ X_i = 2⁻¹` over `𝔽_p`, while Part 4 proves 2/3-variable **degree** bounds
     on `secp256k1`; low-degree bit-blasted / auxiliary-variable `NS` and `PC` encodings of scalar
     multiplication over `𝔽_p` remain open. -/

@[expose] public section

namespace RhoFloor.ProofComplexityFloor

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.InnerProdAlgFloor

/-! ## Part 1. Exact Nullstellensatz (`NSProof`) & Polynomial Calculus (`PCProof`) over Any Field -/

/-! ### 1a. Elementary `MvPolynomial` Degree Helpers -/

private theorem totalDegree_C_mul_le {K : Type*} [Field K] {σ : Type*}
    (a : K) (p : MvPolynomial σ K) :
    (MvPolynomial.C a * p).totalDegree ≤ p.totalDegree := by
  calc (MvPolynomial.C a * p).totalDegree
      ≤ (MvPolynomial.C a : MvPolynomial σ K).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = p.totalDegree := by simp

private theorem totalDegree_X_mul_le {K : Type*} [Field K] {σ : Type*}
    (v : σ) (p : MvPolynomial σ K) :
    (MvPolynomial.X v * p).totalDegree ≤ p.totalDegree + 1 := by
  calc (MvPolynomial.X v * p).totalDegree
      ≤ (MvPolynomial.X v : MvPolynomial σ K).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + p.totalDegree := by
        have hX : (MvPolynomial.X v : MvPolynomial σ K).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_X]
        omega
    _ = p.totalDegree + 1 := Nat.add_comm _ _

private theorem totalDegree_finset_sum_le {K : Type*} [Field K] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (B : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem finsupp_sum_add_deg {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).sum (fun _ e => e) = a.sum (fun _ e => e) + b.sum (fun _ e => e) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem finsupp_card_le_sum_deg {σ : Type*} (a : σ →₀ ℕ) :
    a.support.card ≤ a.sum (fun _ e => e) := by
  rw [Finsupp.sum]
  calc a.support.card
      = ∑ _v ∈ a.support, 1 := by simp
    _ ≤ ∑ v ∈ a.support, a v := Finset.sum_le_sum fun v hv =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)

private noncomputable def topHomog {K : Type*} [Field K] {σ : Type*}
    (p : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ a ∈ p.support.filter (fun a => a.sum (fun _ e => e) = p.totalDegree),
    MvPolynomial.monomial a (p.coeff a)

private theorem coeff_topHomog {K : Type*} [Field K] {σ : Type*}
    (p : MvPolynomial σ K) (a : σ →₀ ℕ) :
    (topHomog p).coeff a = if a.sum (fun _ e => e) = p.totalDegree then p.coeff a else 0 := by
  classical
  unfold topHomog
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases ha : a.sum (fun _ e => e) = p.totalDegree
  · simp only [ha, ↓reduceIte]
    by_cases hmem : a ∈ p.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hmem, ha⟩)
    · have hc0 : p.coeff a = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≠ a := fun h => hmem (h ▸ (Finset.mem_filter.mp hb).1)
      simp [hba]
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp hb).2)
    simp [hba]

private theorem topHomog_ne_zero {K : Type*} [Field K] {σ : Type*}
    {p : MvPolynomial σ K} (hp : p ≠ 0) : topHomog p ≠ 0 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image p.support (fun s => s.sum fun _ e => e) hne
  have hdeg : a.sum (fun _ e => e) = p.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree ha_mem
    · unfold MvPolynomial.totalDegree
      exact Finset.sup_le ha_max
  intro h0
  have hc := congrArg (fun q => q.coeff a) h0
  simp [coeff_topHomog, hdeg] at hc
  exact MvPolynomial.mem_support_iff.mp ha_mem hc

/-- Over any field `K`, the total degree of a product of two nonzero multivariate polynomials
equals the sum of their total degrees. -/
theorem totalDegree_mul_of_ne_zero {K : Type*} [Field K] {σ : Type*}
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul p q)
  have hP : topHomog p ≠ 0 := topHomog_ne_zero hp
  have hQ : topHomog q ≠ 0 := topHomog_ne_zero hq
  have hPQ : topHomog p * topHomog q ≠ 0 := mul_ne_zero hP hQ
  obtain ⟨c, hc⟩ := MvPolynomial.support_nonempty.mpr hPQ
  have hc_ne : (topHomog p * topHomog q).coeff c ≠ 0 := MvPolynomial.mem_support_iff.mp hc
  have hc_deg : c.sum (fun _ e => e) = p.totalDegree + q.totalDegree := by
    rw [MvPolynomial.coeff_mul] at hc_ne
    obtain ⟨ab, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_ne
    have hsum_eq : ab.1 + ab.2 = c := Finset.mem_antidiagonal.mp hab_mem
    have ha_ne : (topHomog p).coeff ab.1 ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb_ne : (topHomog q).coeff ab.2 ≠ 0 := right_ne_zero_of_mul hab_ne
    rw [coeff_topHomog] at ha_ne hb_ne
    have ha_d : ab.1.sum (fun _ e => e) = p.totalDegree := by
      by_contra h; simp [h] at ha_ne
    have hb_d : ab.2.sum (fun _ e => e) = q.totalDegree := by
      by_contra h; simp [h] at hb_ne
    rw [← hsum_eq, finsupp_sum_add_deg, ha_d, hb_d]
  have hcoeff_eq : (p * q).coeff c = (topHomog p * topHomog q).coeff c := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum_eq : ab.1 + ab.2 = c := Finset.mem_antidiagonal.mp hab
    rw [coeff_topHomog, coeff_topHomog]
    by_cases ha : ab.1 ∈ p.support
    · by_cases hb : ab.2 ∈ q.support
      · have hda : ab.1.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree ha
        have hdb : ab.2.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hb
        have htot : ab.1.sum (fun _ e => e) + ab.2.sum (fun _ e => e) =
            p.totalDegree + q.totalDegree := by
          rw [← finsupp_sum_add_deg, hsum_eq, hc_deg]
        have heqa : ab.1.sum (fun _ e => e) = p.totalDegree := by omega
        have heqb : ab.2.sum (fun _ e => e) = q.totalDegree := by omega
        simp [heqa, heqb]
      · have hqb : q.coeff ab.2 = 0 := MvPolynomial.notMem_support_iff.mp hb
        simp [hqb]
    · have hpa : p.coeff ab.1 = 0 := MvPolynomial.notMem_support_iff.mp ha
      simp [hpa]
  have hc_pq : c ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact hc_ne
  rw [← hc_deg]
  exact MvPolynomial.le_totalDegree hc_pq

/-! ### 1b. Nullstellensatz Proof System (`NSProof`) -/

/-- A **Nullstellensatz refutation (`NSProof`)** of a finite system of polynomial equations
`axioms : Fin r → MvPolynomial (Fin m) K` over a field `K`: a tuple of cofactor polynomials
certifying the Bézout identity `∑ i, cofactors i * axioms i = 1`. -/
structure NSProof (K : Type*) [Field K] (m : ℕ) {r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K) where
  cofactors : Fin r → MvPolynomial (Fin m) K
  cert : ∑ i : Fin r, cofactors i * axioms i = 1

/-- **Nullstellensatz Degree**: the maximum total degree `max_i (cofactors i * axioms i).totalDegree`
across all cofactor–axiom products (the standard BIKPP'94 / IPS'99 measure). -/
noncomputable def NSProof.degree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : NSProof K m axioms) : ℕ :=
  Finset.univ.sup fun i => (pf.cofactors i * axioms i).totalDegree

theorem NSProof.term_totalDegree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : NSProof K m axioms) (i : Fin r) :
    (pf.cofactors i * axioms i).totalDegree ≤ pf.degree :=
  Finset.le_sup (f := fun j => (pf.cofactors j * axioms j).totalDegree) (Finset.mem_univ i)

/-- **Soundness of Nullstellensatz (`ns_sound`):**
If `axioms` admits a common root `x : Fin m → K`, then NO `NSProof` refutation exists. -/
theorem ns_sound {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (pf : NSProof K m axioms) (x : Fin m → K)
    (hroot : ∀ i : Fin r, MvPolynomial.eval x (axioms i) = 0) : False := by
  have h1 := congrArg (MvPolynomial.eval x) pf.cert
  simp only [map_sum, map_mul, map_one] at h1
  have h0 : ∑ i : Fin r, MvPolynomial.eval x (pf.cofactors i) * MvPolynomial.eval x (axioms i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hroot i, mul_zero]
  rw [h0] at h1
  exact zero_ne_one h1

/-! ### 1c. Polynomial Calculus Proof System (`PCProof`) -/

/-- A single inference rule justifying line `idx` in a Polynomial Calculus derivation relative to
strictly earlier lines (`< idx`): axiom introduction, `K`-linear combination, or multiplication by
a variable `X_v`. -/
inductive PCStep (K : Type*) [Field K] (m r : ℕ)
    (axioms : Fin r → MvPolynomial (Fin m) K)
    (lines : List (MvPolynomial (Fin m) K)) (idx : ℕ) (p : MvPolynomial (Fin m) K) : Prop where
  | axiom_ (i : Fin r) (hp : p = axioms i) : PCStep K m r axioms lines idx p
  | linComb (a b : K) (j k : ℕ) (hj : j < idx) (hk : k < idx)
      (hj_lt : j < lines.length) (hk_lt : k < lines.length)
      (hp : p = MvPolynomial.C a * lines[j] + MvPolynomial.C b * lines[k]) :
      PCStep K m r axioms lines idx p
  | varMul (v : Fin m) (j : ℕ) (hj : j < idx) (hj_lt : j < lines.length)
      (hp : p = MvPolynomial.X v * lines[j]) :
      PCStep K m r axioms lines idx p

/-- A sequence of polynomial lines is a valid Polynomial Calculus derivation prefix from `axioms`. -/
def IsPCValid {K : Type*} [Field K] {m r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K)
    (lines : List (MvPolynomial (Fin m) K)) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < lines.length), PCStep K m r axioms lines idx lines[idx]

/-- A **Polynomial Calculus refutation (`PCProof`)** of `axioms : Fin r → MvPolynomial (Fin m) K`:
a valid straight-line derivation ending in `1`. -/
structure PCProof (K : Type*) [Field K] (m : ℕ) {r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K) where
  lines : List (MvPolynomial (Fin m) K)
  valid : IsPCValid axioms lines
  refutes : lines.getLast? = some 1

/-- Maximum `totalDegree` across all lines of a list of polynomials. -/
noncomputable def listMaxTotalDegree {K : Type*} [Field K] {m : ℕ} :
    List (MvPolynomial (Fin m) K) → ℕ
  | [] => 0
  | p :: ps => max p.totalDegree (listMaxTotalDegree ps)

private theorem le_listMaxTotalDegree {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {p : MvPolynomial (Fin m) K},
      p ∈ l → p.totalDegree ≤ listMaxTotalDegree l
  | [], _, hp => nomatch hp
  | q :: qs, p, hp => by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_listMaxTotalDegree hmem) (le_max_right _ _)

private theorem listMaxTotalDegree_le {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {d : ℕ},
      (∀ p ∈ l, p.totalDegree ≤ d) → listMaxTotalDegree l ≤ d
  | [], _, _ => Nat.zero_le _
  | q :: _qs, _d, h =>
    max_le (h q (List.mem_cons_self ..))
      (listMaxTotalDegree_le fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- **Polynomial Calculus Degree**: maximum `totalDegree` across all lines in `pf`. -/
noncomputable def PCProof.degree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) : ℕ :=
  listMaxTotalDegree pf.lines

theorem PCProof.line_totalDegree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms)
    {p : MvPolynomial (Fin m) K} (hp : p ∈ pf.lines) :
    p.totalDegree ≤ pf.degree :=
  le_listMaxTotalDegree hp

/-- Maximum number of distinct variables appearing in any monomial of a polynomial `p`. -/
noncomputable def polyVarDegree {K : Type*} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) : ℕ :=
  p.support.sup fun μ => μ.support.card

theorem polyVarDegree_le_totalDegree {K : Type*} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) :
    polyVarDegree p ≤ p.totalDegree := by
  unfold polyVarDegree MvPolynomial.totalDegree
  exact Finset.sup_mono_fun fun μ _ => finsupp_card_le_sum_deg μ

/-- **Variable-Support Degree (`PCProof.varDegree`)**: maximum number of distinct variables
`μ.support.card` appearing in any monomial `μ` of any line of `pf`. Always satisfies
`pf.varDegree ≤ pf.degree`, and coincides with `pf.degree` on multilinear proofs. -/
noncomputable def PCProof.varDegree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) : ℕ :=
  pf.lines.foldr (fun p acc => max (polyVarDegree p) acc) 0

private theorem le_foldr_varDegree {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {p : MvPolynomial (Fin m) K},
      p ∈ l → polyVarDegree p ≤ l.foldr (fun q acc => max (polyVarDegree q) acc) 0
  | [], _, hp => nomatch hp
  | q :: qs, p, hp => by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_foldr_varDegree hmem) (le_max_right _ _)

private theorem foldr_varDegree_le {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {d : ℕ},
      (∀ p ∈ l, polyVarDegree p ≤ d) →
      l.foldr (fun q acc => max (polyVarDegree q) acc) 0 ≤ d
  | [], _, _ => Nat.zero_le _
  | q :: _qs, _d, h =>
    max_le (h q (List.mem_cons_self ..))
      (foldr_varDegree_le fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem PCProof.line_varDegree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms)
    {p : MvPolynomial (Fin m) K} (hp : p ∈ pf.lines) :
    polyVarDegree p ≤ pf.varDegree :=
  le_foldr_varDegree hp

theorem PCProof.varDegree_le_degree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    pf.varDegree ≤ pf.degree :=
  foldr_varDegree_le fun p hp =>
    le_trans (polyVarDegree_le_totalDegree p) (pf.line_totalDegree_le hp)

/-- **Polynomial Calculus Monomial Size (`PCProof.monomialSize`)**: the sum of support cardinalities
`∑_ℓ |supp(L_ℓ)|` across all lines of `pf` (the standard Impagliazzo–Pudlák–Sgall size measure). -/
noncomputable def PCProof.monomialSize {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) : ℕ :=
  (pf.lines.map fun p => p.support.card).sum

/-- The `Finset` of all distinct monomials appearing anywhere in `pf.lines`. -/
noncomputable def PCProof.allMonomials {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    Finset (Fin m →₀ ℕ) :=
  pf.lines.foldr (fun p acc => p.support ∪ acc) ∅

private theorem mem_foldr_support {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {μ : Fin m →₀ ℕ},
      μ ∈ l.foldr (fun p acc => p.support ∪ acc) ∅ ↔ ∃ p ∈ l, μ ∈ p.support
  | [], _ => by simp
  | q :: qs, μ => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, mem_foldr_support]
    constructor
    · rintro (hq | ⟨p, hp, hμ⟩)
      · exact ⟨q, Or.inl rfl, hq⟩
      · exact ⟨p, Or.inr hp, hμ⟩
    · rintro ⟨p, rfl | hp, hμ⟩
      · exact Or.inl hμ
      · exact Or.inr ⟨p, hp, hμ⟩

theorem PCProof.mem_allMonomials_iff {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) (μ : Fin m →₀ ℕ) :
    μ ∈ pf.allMonomials ↔ ∃ p ∈ pf.lines, μ ∈ p.support :=
  mem_foldr_support

private theorem card_foldr_support_le_sum {K : Type*} [Field K] {m : ℕ} :
    ∀ (l : List (MvPolynomial (Fin m) K)),
      (l.foldr (fun (p : MvPolynomial (Fin m) K) acc => p.support ∪ acc) ∅).card ≤
        (l.map fun p => p.support.card).sum
  | [] => by simp
  | q :: qs => by
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left (card_foldr_support_le_sum qs) _)

theorem PCProof.allMonomials_card_le_monomialSize {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    pf.allMonomials.card ≤ pf.monomialSize :=
  card_foldr_support_le_sum pf.lines

theorem PCProof.one_mem_lines {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    (1 : MvPolynomial (Fin m) K) ∈ pf.lines :=
  List.mem_of_getLast? pf.refutes

theorem PCProof.one_le_monomialSize {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    1 ≤ pf.monomialSize := by
  have h1 : (0 : Fin m →₀ ℕ) ∈ (1 : MvPolynomial (Fin m) K).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one]
    simp
  have hmem : (0 : Fin m →₀ ℕ) ∈ pf.allMonomials :=
    (pf.mem_allMonomials_iff 0).mpr ⟨1, pf.one_mem_lines, h1⟩
  exact le_trans (Finset.card_pos.mpr ⟨0, hmem⟩) pf.allMonomials_card_le_monomialSize

/-- Every line in a valid PC derivation vanishes at any common root `x : Fin m → K`. -/
theorem pc_valid_eval_zero {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {lines : List (MvPolynomial (Fin m) K)}
    (hvalid : IsPCValid axioms lines) (x : Fin m → K)
    (hroot : ∀ i : Fin r, MvPolynomial.eval x (axioms i) = 0) :
    ∀ (idx : ℕ) (hidx : idx < lines.length), MvPolynomial.eval x lines[idx] = 0 := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx
    rcases hvalid idx hidx with
      ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
    · rw [hp]; exact hroot i
    · rw [hp, map_add, map_mul, map_mul, ih j hj hj_lt, ih k hk hk_lt]; ring
    · rw [hp, map_mul, ih j hj hj_lt, mul_zero]

/-- **Soundness of Polynomial Calculus (`pc_sound`):**
If `axioms` admits a common root `x : Fin m → K`, then NO `PCProof` refutation exists. -/
theorem pc_sound {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (pf : PCProof K m axioms) (x : Fin m → K)
    (hroot : ∀ i : Fin r, MvPolynomial.eval x (axioms i) = 0) : False := by
  have hmem : (1 : MvPolynomial (Fin m) K) ∈ pf.lines := pf.one_mem_lines
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have h0 := pc_valid_eval_zero pf.valid x hroot idx hidx
  rw [hget, map_one] at h0
  exact one_ne_zero h0

/-! ### 1d. Degree-Preserving Simulation of Nullstellensatz by Polynomial Calculus (`ns_to_pc`) -/

/-- `PCDerivable axioms d p` holds when `p` is the final line of a valid degree-`≤ d` Polynomial
Calculus derivation from `axioms`. -/
def PCDerivable {K : Type*} [Field K] {m r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K) (d : ℕ) (p : MvPolynomial (Fin m) K) : Prop :=
  ∃ lines : List (MvPolynomial (Fin m) K),
    IsPCValid axioms lines ∧ (∀ q ∈ lines, q.totalDegree ≤ d) ∧ lines.getLast? = some p

private theorem pcStep_append_right {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (hstep : PCStep K m r axioms l₁ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) idx p := by
  rcases hstep with
    ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
  · exact .axiom_ i hp
  · refine .linComb a b j k hj hk
      (Nat.lt_of_lt_of_le hj_lt (by simp))
      (Nat.lt_of_lt_of_le hk_lt (by simp)) ?_
    rw [List.getElem_append_left hj_lt, List.getElem_append_left hk_lt]
    exact hp
  · refine .varMul v j hj (Nat.lt_of_lt_of_le hj_lt (by simp)) ?_
    rw [List.getElem_append_left hj_lt]
    exact hp

private theorem pcStep_append_left {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (hstep : PCStep K m r axioms l₂ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) (l₁.length + idx) p := by
  rcases hstep with
    ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
  · exact .axiom_ i hp
  · refine .linComb a b (l₁.length + j) (l₁.length + k) (by omega) (by omega)
      (by simp; omega) (by simp; omega) ?_
    rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact hp
  · refine .varMul v (l₁.length + j) (by omega) (by simp; omega) ?_
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact hp

private theorem isPCValid_append {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)}
    (h₁ : IsPCValid axioms l₁) (h₂ : IsPCValid axioms l₂) :
    IsPCValid axioms (l₁ ++ l₂) := by
  intro idx hidx
  by_cases hlt : idx < l₁.length
  · rw [List.getElem_append_left hlt]
    exact pcStep_append_right (h₁ idx hlt)
  · have hge : l₁.length ≤ idx := Nat.le_of_not_lt hlt
    have hidx₂ : idx - l₁.length < l₂.length := by
      simp only [List.length_append] at hidx; omega
    have hstep := pcStep_append_left (l₁ := l₁) (h₂ (idx - l₁.length) hidx₂)
    have hadd : l₁.length + (idx - l₁.length) = idx := Nat.add_sub_cancel' hge
    rw [List.getElem_append_right hge]
    rwa [hadd] at hstep

private theorem list_getLast?_eq_some_getElem {α : Type*} {l : List α} {x : α}
    (h : l.getLast? = some x) :
    ∃ (hlt : l.length - 1 < l.length), l[l.length - 1] = x := by
  cases l with
  | nil => simp at h
  | cons a t =>
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
    refine ⟨by simp, ?_⟩
    rw [← h, List.getLast_eq_getElem]

private theorem pcDerivable_axiom {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (i : Fin r) (hdeg : (axioms i).totalDegree ≤ d) :
    PCDerivable axioms d (axioms i) := by
  refine ⟨[axioms i], ?_, ?_, by simp⟩
  · intro idx hidx
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0
    exact .axiom_ i rfl
  · intro q hq
    simp only [List.mem_singleton] at hq
    rw [hq]; exact hdeg

private theorem pcDerivable_varMul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p : MvPolynomial (Fin m) K} (v : Fin m)
    (hp : PCDerivable axioms d p)
    (hdeg : (MvPolynomial.X v * p).totalDegree ≤ d) :
    PCDerivable axioms d (MvPolynomial.X v * p) := by
  rcases hp with ⟨l, hval, hdeg_l, hlast⟩
  obtain ⟨hpos, hget⟩ := list_getLast?_eq_some_getElem hlast
  refine ⟨l ++ [MvPolynomial.X v * p], ?_, ?_, by simp⟩
  · intro idx hidx
    by_cases hlt : idx < l.length
    · rw [List.getElem_append_left hlt]
      exact pcStep_append_right (hval idx hlt)
    · have heq : idx = l.length := by simp at hidx; omega
      subst heq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine .varMul v (l.length - 1) hpos (Nat.lt_of_lt_of_le hpos (by simp)) ?_
      rw [List.getElem_append_left hpos, hget]
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hdeg_l q hq
    · exact hdeg

private theorem pcDerivable_linComb {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p₁ p₂ : MvPolynomial (Fin m) K} (a b : K)
    (h₁ : PCDerivable axioms d p₁) (h₂ : PCDerivable axioms d p₂) :
    PCDerivable axioms d (MvPolynomial.C a * p₁ + MvPolynomial.C b * p₂) := by
  rcases h₁ with ⟨l₁, hval₁, hdeg₁, hlast₁⟩
  rcases h₂ with ⟨l₂, hval₂, hdeg₂, hlast₂⟩
  obtain ⟨hpos₁, hget₁⟩ := list_getLast?_eq_some_getElem hlast₁
  obtain ⟨hpos₂, hget₂⟩ := list_getLast?_eq_some_getElem hlast₂
  let l := l₁ ++ l₂
  have hl_val : IsPCValid axioms l := isPCValid_append hval₁ hval₂
  have hj₁ : l₁.length - 1 < l.length := Nat.lt_of_lt_of_le hpos₁ (by simp [l])
  have hj₂ : l₁.length + (l₂.length - 1) < l.length := by simp [l]; omega
  have hdeg_new : (MvPolynomial.C a * p₁ + MvPolynomial.C b * p₂).totalDegree ≤ d := by
    have hp₁_deg : p₁.totalDegree ≤ d := hdeg₁ p₁ (List.mem_of_getLast? hlast₁)
    have hp₂_deg : p₂.totalDegree ≤ d := hdeg₂ p₂ (List.mem_of_getLast? hlast₂)
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (totalDegree_C_mul_le a p₁) hp₁_deg)
              (le_trans (totalDegree_C_mul_le b p₂) hp₂_deg))
  refine ⟨l ++ [MvPolynomial.C a * p₁ + MvPolynomial.C b * p₂], ?_, ?_, by simp⟩
  · intro idx hidx
    by_cases hlt : idx < l.length
    · rw [List.getElem_append_left hlt]
      exact pcStep_append_right (hl_val idx hlt)
    · have heq : idx = l.length := by simp at hidx; omega
      subst heq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine .linComb a b (l₁.length - 1) (l₁.length + (l₂.length - 1))
        hj₁ hj₂
        (Nat.lt_of_lt_of_le hj₁ (by simp))
        (Nat.lt_of_lt_of_le hj₂ (by simp)) ?_
      rw [List.getElem_append_left hj₁, List.getElem_append_left hj₂]
      simp only [l]
      rw [List.getElem_append_left hpos₁, hget₁,
        List.getElem_append_right (Nat.le_add_right _ _)]
      have hget₂' : l₂[l₁.length + (l₂.length - 1) - l₁.length] = p₂ := by
        simpa only [Nat.add_sub_cancel_left] using hget₂
      rw [hget₂']
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · simp only [l, List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · exact hdeg₁ q hq₁
      · exact hdeg₂ q hq₂
    · exact hdeg_new

private theorem pcDerivable_add {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p₁ p₂ : MvPolynomial (Fin m) K}
    (h₁ : PCDerivable axioms d p₁) (h₂ : PCDerivable axioms d p₂) :
    PCDerivable axioms d (p₁ + p₂) := by
  simpa using pcDerivable_linComb (1 : K) (1 : K) h₁ h₂

private theorem pcDerivable_C_mul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p : MvPolynomial (Fin m) K} (a : K)
    (hp : PCDerivable axioms d p) :
    PCDerivable axioms d (MvPolynomial.C a * p) := by
  simpa using pcDerivable_linComb a (0 : K) hp hp

private theorem pcDerivable_X_pow_mul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (v : Fin m) (e : ℕ) {p : MvPolynomial (Fin m) K}
    (hp : PCDerivable axioms d p) (hdeg : p.totalDegree + e ≤ d) :
    PCDerivable axioms d (MvPolynomial.X v ^ e * p) := by
  induction e generalizing p with
  | zero => simpa using hp
  | succ e ih =>
    have hstep : PCDerivable axioms d (MvPolynomial.X v * p) :=
      pcDerivable_varMul v hp (le_trans (totalDegree_X_mul_le v p) (by omega))
    have hdeg' : (MvPolynomial.X v * p).totalDegree + e ≤ d := by
      have := totalDegree_X_mul_le v p; omega
    have hres := ih hstep hdeg'
    rwa [← mul_assoc, ← pow_succ] at hres

private theorem pcDerivable_monomial_mul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (μ : Fin m →₀ ℕ) {p : MvPolynomial (Fin m) K}
    (hp : PCDerivable axioms d p) (hdeg : p.totalDegree + μ.sum (fun _ e => e) ≤ d) :
    PCDerivable axioms d (MvPolynomial.monomial μ (1 : K) * p) := by
  induction μ using Finsupp.induction generalizing p with
  | zero =>
    simpa [MvPolynomial.monomial_zero'] using hp
  | single_add v e μ' _ _ ih =>
    have hsum_deg : (Finsupp.single v e + μ').sum (fun _ a => a) =
        e + μ'.sum (fun _ a => a) := by
      rw [finsupp_sum_add_deg, Finsupp.sum_single_index rfl]
    rw [hsum_deg] at hdeg
    have h1 := pcDerivable_X_pow_mul v e hp (by omega)
    have hdeg1 : (MvPolynomial.X v ^ e * p).totalDegree + μ'.sum (fun _ a => a) ≤ d := by
      have hXp : (MvPolynomial.X v ^ e * p).totalDegree ≤ e + p.totalDegree := by
        calc (MvPolynomial.X v ^ e * p).totalDegree
            ≤ (MvPolynomial.X v ^ e : MvPolynomial (Fin m) K).totalDegree + p.totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ e + p.totalDegree := by
              have : (MvPolynomial.X v ^ e : MvPolynomial (Fin m) K).totalDegree ≤ e := by
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
                  Finsupp.sum_single_index rfl]
              omega
      omega
    have h2 := ih h1 hdeg1
    rwa [MvPolynomial.X_pow_eq_monomial, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
      add_comm μ' (Finsupp.single v e)] at h2

private theorem pcDerivable_finset_sum {K : Type*} [Field K] {m r d : ℕ} {ι : Type*}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → MvPolynomial (Fin m) K)
    (hf : ∀ i ∈ s, PCDerivable axioms d (f i)) :
    PCDerivable axioms d (∑ i ∈ s, f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact pcDerivable_add (hf a (Finset.mem_cons_self a t))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem pcDerivable_mul_axiom {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (i : Fin r) (g : MvPolynomial (Fin m) K) (hg : g ≠ 0) (hf : axioms i ≠ 0)
    (hdeg : (g * axioms i).totalDegree ≤ d) :
    PCDerivable axioms d (g * axioms i) := by
  have hsum_deg : g.totalDegree + (axioms i).totalDegree ≤ d := by
    rw [← totalDegree_mul_of_ne_zero hg hf]; exact hdeg
  have hg_sum : g * axioms i =
      ∑ μ ∈ g.support, MvPolynomial.C (g.coeff μ) * (MvPolynomial.monomial μ (1 : K) * axioms i) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
  rw [hg_sum]
  refine pcDerivable_finset_sum g.support (MvPolynomial.support_nonempty.mpr hg) _ fun μ hμ => ?_
  apply pcDerivable_C_mul
  have hμ_deg : (axioms i).totalDegree + μ.sum (fun _ e => e) ≤ d := by
    have := MvPolynomial.le_totalDegree hμ; omega
  exact pcDerivable_monomial_mul μ (pcDerivable_axiom i (by omega)) hμ_deg

/-- **Degree-Preserving Simulation of Nullstellensatz by Polynomial Calculus (`ns_to_pc`):**
Every Nullstellensatz refutation `pf : NSProof K m axioms` yields a Polynomial Calculus refutation
`pc : PCProof K m axioms` with `pc.degree ≤ pf.degree`. -/
theorem ns_to_pc {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (pf : NSProof K m axioms) :
    ∃ pc : PCProof K m axioms, pc.degree ≤ pf.degree := by
  classical
  let active : Finset (Fin r) :=
    Finset.univ.filter fun i => pf.cofactors i ≠ 0 ∧ axioms i ≠ 0
  have hsum_active : ∑ i ∈ active, pf.cofactors i * axioms i = 1 := by
    rw [← pf.cert]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hi
    rcases hi with h0 | h0 <;> simp [h0]
  have hne : active.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_active
    exact zero_ne_one hsum_active
  have hderiv : PCDerivable axioms pf.degree 1 := by
    rw [← hsum_active]
    refine pcDerivable_finset_sum active hne _ fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    exact pcDerivable_mul_axiom i (pf.cofactors i) hi'.1 hi'.2 (pf.term_totalDegree_le i)
  rcases hderiv with ⟨lines, hval, hdeg, hlast⟩
  exact ⟨⟨lines, hval, hlast⟩, listMaxTotalDegree_le hdeg⟩

/-! ## Part 2. Impagliazzo–Pudlák–Sgall (1999) Size–Degree Tradeoff for Polynomial Calculus -/

/-! ### 2a. Zero-Variable Restriction Homomorphisms & `PCProof` Preservation -/

/-- Algebra endomorphism setting a single variable `X_v := 0` and leaving all other variables fixed. -/
noncomputable def restrictVarZeroHom (K : Type*) [Field K] {m : ℕ} (v : Fin m) :
    MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval fun w => if w = v then 0 else MvPolynomial.X w

/-- Algebra endomorphism setting every variable `v ∈ Z` to `0` and leaving `w ∉ Z` fixed. -/
noncomputable def restrictSetZeroHom (K : Type*) [Field K] {m : ℕ} (Z : Finset (Fin m)) :
    MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
  MvPolynomial.aeval fun w => if w ∈ Z then 0 else MvPolynomial.X w

theorem restrictVarZeroHom_eq_singleton {K : Type*} [Field K] {m : ℕ} (v : Fin m) :
    restrictVarZeroHom K v = restrictSetZeroHom K ({v} : Finset (Fin m)) := by
  ext w
  simp [restrictVarZeroHom, restrictSetZeroHom]

theorem restrictSetZeroHom_monomial {K : Type*} [Field K] {m : ℕ}
    (Z : Finset (Fin m)) (μ : Fin m →₀ ℕ) (a : K) :
    restrictSetZeroHom K Z (MvPolynomial.monomial μ a) =
      if Disjoint μ.support Z then MvPolynomial.monomial μ a else 0 := by
  classical
  unfold restrictSetZeroHom
  rw [MvPolynomial.aeval_monomial]
  split_ifs with hdisj
  · rw [MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwZ : w ∉ Z := Finset.disjoint_left.mp hdisj hw
    simp [hwZ]
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨w, hw_supp, hw_Z⟩
    have hpow0 : (if w ∈ Z then (0 : MvPolynomial (Fin m) K) else MvPolynomial.X w) ^ (μ w) = 0 := by
      simp only [hw_Z, ↓reduceIte]
      exact zero_pow (Finsupp.mem_support_iff.mp hw_supp)
    rw [Finsupp.prod, Finset.prod_eq_zero hw_supp hpow0, mul_zero]

/-- Exact coefficient characterization of `restrictSetZeroHom Z`: keeps monomials disjoint from `Z`
verbatim and annihilates every monomial touching `Z`. -/
theorem coeff_restrictSetZeroHom {K : Type*} [Field K] {m : ℕ}
    (Z : Finset (Fin m)) (p : MvPolynomial (Fin m) K) (μ : Fin m →₀ ℕ) :
    (restrictSetZeroHom K Z p).coeff μ =
      if Disjoint μ.support Z then p.coeff μ else 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ τ ∈ p.support,
      (restrictSetZeroHom K Z (MvPolynomial.monomial τ (p.coeff τ))).coeff μ =
        if Disjoint τ.support Z then (if τ = μ then p.coeff τ else 0) else 0 := by
    intro τ _
    rw [restrictSetZeroHom_monomial]
    by_cases h : Disjoint τ.support Z
    · simp [h, MvPolynomial.coeff_monomial]
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdisj : Disjoint μ.support Z
  · simp only [hdisj, ↓reduceIte]
    by_cases hmem : μ ∈ p.support
    · rw [Finset.sum_eq_single μ]
      · simp [hdisj]
      · intro τ _ hτ; split_ifs <;> simp
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hne : τ ≠ μ := fun h => hmem (h ▸ hτ)
      split_ifs <;> simp
  · simp only [hdisj, ↓reduceIte]
    refine Finset.sum_eq_zero fun τ _ => ?_
    split_ifs with hd hEq
    · exact absurd (hEq ▸ hd) hdisj
    · rfl
    · rfl

/-- Support of `restrictSetZeroHom Z p` is exactly the filter of monomials disjoint from `Z`. -/
theorem support_restrictSetZeroHom {K : Type*} [Field K] {m : ℕ}
    (Z : Finset (Fin m)) (p : MvPolynomial (Fin m) K) :
    (restrictSetZeroHom K Z p).support = p.support.filter (fun μ => Disjoint μ.support Z) := by
  ext μ
  simp only [MvPolynomial.mem_support_iff, Finset.mem_filter, coeff_restrictSetZeroHom]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem support_restrictVarZeroHom {K : Type*} [Field K] {m : ℕ}
    (v : Fin m) (p : MvPolynomial (Fin m) K) :
    (restrictVarZeroHom K v p).support = p.support.filter (fun μ => v ∉ μ.support) := by
  rw [restrictVarZeroHom_eq_singleton, support_restrictSetZeroHom]
  ext μ
  simp

theorem totalDegree_restrictSetZeroHom_le {K : Type*} [Field K] {m : ℕ}
    (Z : Finset (Fin m)) (p : MvPolynomial (Fin m) K) :
    (restrictSetZeroHom K Z p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [support_restrictSetZeroHom]
  exact Finset.sup_mono (Finset.filter_subset _ _)

theorem totalDegree_restrictVarZeroHom_le {K : Type*} [Field K] {m : ℕ}
    (v : Fin m) (p : MvPolynomial (Fin m) K) :
    (restrictVarZeroHom K v p).totalDegree ≤ p.totalDegree := by
  rw [restrictVarZeroHom_eq_singleton]
  exact totalDegree_restrictSetZeroHom_le {v} p

/-- Restricting a set `Z` of variables to `0` preserves valid `PCProof` derivations without
increasing degree, while strictly deleting every monomial touching `Z`. -/
noncomputable def pcRestrictSetZero {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (Z : Finset (Fin m)) (pf : PCProof K m axioms) :
    PCProof K m (fun i => restrictSetZeroHom K Z (axioms i)) where
  lines := pf.lines.map (restrictSetZeroHom K Z)
  valid := fun idx hidx => by
    have hidx' : idx < pf.lines.length := by simpa using hidx
    rw [List.getElem_map]
    rcases pf.valid idx hidx' with
      ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
    · exact .axiom_ i (by rw [hp])
    · refine .linComb a b j k hj hk (by simpa using hj_lt) (by simpa using hk_lt) ?_
      rw [hp, map_add, map_mul, map_mul, List.getElem_map, List.getElem_map]
      simp [restrictSetZeroHom]
    · by_cases hv : v ∈ Z
      · refine .linComb 0 0 j j hj hj (by simpa using hj_lt) (by simpa using hj_lt) ?_
        rw [hp, map_mul]
        have hX0 : restrictSetZeroHom K Z (MvPolynomial.X v) = 0 := by
          simp [restrictSetZeroHom, hv]
        rw [hX0, zero_mul]
        simp
      · refine .varMul v j hj (by simpa using hj_lt) ?_
        rw [hp, map_mul, List.getElem_map]
        have hXv : restrictSetZeroHom K Z (MvPolynomial.X v) = MvPolynomial.X v := by
          simp [restrictSetZeroHom, hv]
        rw [hXv]
  refutes := by
    rw [List.getLast?_map, pf.refutes]
    simp

/-- Setting a single variable `X_v := 0` maps any valid `PCProof` of `axioms` to a valid `PCProof`
of `axioms|_{X_v = 0}` without increasing degree. -/
noncomputable def pcRestrictZero {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (v : Fin m) (pf : PCProof K m axioms) :
    PCProof K m (fun i => restrictVarZeroHom K v (axioms i)) where
  lines := pf.lines.map (restrictVarZeroHom K v)
  valid := fun idx hidx => by
    have hidx' : idx < pf.lines.length := by simpa using hidx
    rw [List.getElem_map]
    rcases pf.valid idx hidx' with
      ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨w, j, hj, hj_lt, hp⟩
    · exact .axiom_ i (by rw [hp])
    · refine .linComb a b j k hj hk (by simpa using hj_lt) (by simpa using hk_lt) ?_
      rw [hp, map_add, map_mul, map_mul, List.getElem_map, List.getElem_map]
      simp [restrictVarZeroHom]
    · by_cases hw : w = v
      · refine .linComb 0 0 j j hj hj (by simpa using hj_lt) (by simpa using hj_lt) ?_
        rw [hp, map_mul]
        have hX0 : restrictVarZeroHom K v (MvPolynomial.X w) = 0 := by
          simp [restrictVarZeroHom, hw]
        rw [hX0, zero_mul]
        simp
      · refine .varMul w j hj (by simpa using hj_lt) ?_
        rw [hp, map_mul, List.getElem_map]
        have hXw : restrictVarZeroHom K v (MvPolynomial.X w) = MvPolynomial.X w := by
          simp [restrictVarZeroHom, hw]
        rw [hXw]
  refutes := by
    rw [List.getLast?_map, pf.refutes]
    simp

theorem pcRestrictZero_valid {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (v : Fin m) (pf : PCProof K m axioms) :
    IsPCValid (fun i => restrictVarZeroHom K v (axioms i)) (pcRestrictZero v pf).lines :=
  (pcRestrictZero v pf).valid

theorem pcRestrictSetZero_degree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (Z : Finset (Fin m)) (pf : PCProof K m axioms) :
    (pcRestrictSetZero Z pf).degree ≤ pf.degree := by
  apply listMaxTotalDegree_le
  intro q hq
  simp only [pcRestrictSetZero, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  exact le_trans (totalDegree_restrictSetZeroHom_le Z p) (pf.line_totalDegree_le hp)

theorem pcRestrictZero_degree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (v : Fin m) (pf : PCProof K m axioms) :
    (pcRestrictZero v pf).degree ≤ pf.degree := by
  apply listMaxTotalDegree_le
  intro q hq
  simp only [pcRestrictZero, List.mem_map] at hq
  rcases hq with ⟨p, hp, rfl⟩
  exact le_trans (totalDegree_restrictVarZeroHom_le v p) (pf.line_totalDegree_le hp)

theorem pcRestrictSetZero_allMonomials {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (Z : Finset (Fin m)) (pf : PCProof K m axioms) :
    (pcRestrictSetZero Z pf).allMonomials =
      pf.allMonomials.filter (fun μ => Disjoint μ.support Z) := by
  ext μ
  simp only [PCProof.mem_allMonomials_iff, Finset.mem_filter, pcRestrictSetZero, List.mem_map]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hμ⟩
    rw [support_restrictSetZeroHom, Finset.mem_filter] at hμ
    exact ⟨⟨p, hp, hμ.1⟩, hμ.2⟩
  · rintro ⟨⟨p, hp, hμ⟩, hdisj⟩
    refine ⟨restrictSetZeroHom K Z p, ⟨p, hp, rfl⟩, ?_⟩
    rw [support_restrictSetZeroHom, Finset.mem_filter]
    exact ⟨hμ, hdisj⟩

theorem pcRestrictZero_allMonomials {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (v : Fin m) (pf : PCProof K m axioms) :
    (pcRestrictZero v pf).allMonomials =
      pf.allMonomials.filter (fun μ => v ∉ μ.support) := by
  ext μ
  simp only [PCProof.mem_allMonomials_iff, Finset.mem_filter, pcRestrictZero, List.mem_map]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hμ⟩
    rw [support_restrictVarZeroHom, Finset.mem_filter] at hμ
    exact ⟨⟨p, hp, hμ.1⟩, hμ.2⟩
  · rintro ⟨⟨p, hp, hμ⟩, hv⟩
    refine ⟨restrictVarZeroHom K v p, ⟨p, hp, rfl⟩, ?_⟩
    rw [support_restrictVarZeroHom, Finset.mem_filter]
    exact ⟨hμ, hv⟩

/-! ### 2b. Greedy Variable-Killing Hitting-Set Lemma & Pure-`ℕ` Exponential Tradeoff -/

/-- All distinct monomials in `pf` touching strictly more than `d_low` distinct variables. -/
noncomputable def wideMonomials {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (d_low : ℕ) (pf : PCProof K m axioms) : Finset (Fin m →₀ ℕ) :=
  pf.allMonomials.filter fun μ => d_low < μ.support.card

/-- **Greedy Variable-Killing Hitting-Set Lemma (`exists_killing_var`):**
For any finite collection `H` of monomials in `m` variables (`m ≥ 1`), each touching at least
`d_low + 1` distinct variables, there exists a variable `v : Fin m` whose zero-restriction leaves
`H' = H.filter (v ∉ ·.support)` satisfying `m * H'.card ≤ (m - (d_low + 1)) * H.card`. -/
theorem exists_killing_var {m : ℕ} (hm : 0 < m) (d_low : ℕ)
    (H : Finset (Fin m →₀ ℕ))
    (hH : ∀ μ ∈ H, d_low < μ.support.card) :
    ∃ v : Fin m,
      m * (H.filter fun μ => v ∉ μ.support).card ≤ (m - (d_low + 1)) * H.card := by
  classical
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let kill (v : Fin m) : ℕ := (H.filter fun μ => v ∈ μ.support).card
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) kill huniv_ne
  -- Double-counting: `∑ v, kill v = ∑ μ ∈ H, μ.support.card`.
  have hdc : ∑ w : Fin m, kill w = ∑ μ ∈ H, μ.support.card := by
    have h1 : ∀ w : Fin m, kill w = ∑ μ ∈ H, if w ∈ μ.support then 1 else 0 := by
      intro w; simp [kill, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext w
    simp
  have hsum_ge : (d_low + 1) * H.card ≤ ∑ w : Fin m, kill w := by
    rw [hdc]
    calc (d_low + 1) * H.card
        = ∑ _μ ∈ H, (d_low + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ μ ∈ H, μ.support.card := Finset.sum_le_sum fun μ hμ => hH μ hμ
  have hsum_le : ∑ w : Fin m, kill w ≤ m * kill v := by
    calc ∑ w : Fin m, kill w
        ≤ ∑ _w : Fin m, kill v := Finset.sum_le_sum fun w hw => hv_max w hw
      _ = m * kill v := by simp [Finset.sum_const, smul_eq_mul]
  have hsplit : (H.filter fun μ => v ∉ μ.support).card + kill v = H.card := by
    dsimp only [kill]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext μ
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hv : v ∈ μ.support <;> simp [hv]
    · rw [Finset.disjoint_left]
      intro μ h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  refine ⟨v, ?_⟩
  by_cases hH0 : H = ∅
  · subst hH0; simp
  · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH0
    obtain ⟨μ₀, hμ₀⟩ := hHne
    have hd_le_m : d_low + 1 ≤ m := by
      have h1 := hH μ₀ hμ₀
      have h2 : μ₀.support.card ≤ m := by
        simpa using Finset.card_le_univ μ₀.support
      omega
    have hmul_split : m * (H.filter fun μ => v ∉ μ.support).card + m * kill v = m * H.card := by
      rw [← mul_add, hsplit]
    have hsub_mul : (m - (d_low + 1)) * H.card + (d_low + 1) * H.card = m * H.card := by
      rw [← add_mul, Nat.sub_add_cancel hd_le_m]
    omega

/-- Iterating `exists_killing_var` `k` times produces a zero-restriction set `Z` of size `≤ k`
such that `m ^ k * |wideMonomials d_low (pcRestrictSetZero Z pf)| ≤ (m - (d_low + 1)) ^ k * |wideMonomials d_low pf|`. -/
theorem exists_restrictSetZero_wide_bound {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (pf : PCProof K m axioms) (d_low k : ℕ) :
    ∃ Z : Finset (Fin m), Z.card ≤ k ∧
      m ^ k * (wideMonomials d_low (pcRestrictSetZero Z pf)).card ≤
        (m - (d_low + 1)) ^ k * (wideMonomials d_low pf).card := by
  classical
  induction k with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    have heq : wideMonomials d_low (pcRestrictSetZero (∅ : Finset (Fin m)) pf) =
        wideMonomials d_low pf := by
      unfold wideMonomials
      rw [pcRestrictSetZero_allMonomials]
      ext μ; simp
    rw [heq]; simp
  | succ k ih =>
    rcases ih with ⟨Z, hZcard, hbound⟩
    set H := wideMonomials d_low (pcRestrictSetZero Z pf)
    by_cases hH0 : H = ∅
    · refine ⟨Z, Nat.le_succ_of_le hZcard, ?_⟩
      change m ^ (k + 1) * H.card ≤ _
      rw [hH0, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · have hHne : H.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH0
      obtain ⟨μ₀, hμ₀⟩ := hHne
      have hm : 0 < m := by
        have h1 : d_low < μ₀.support.card := (Finset.mem_filter.mp hμ₀).2
        have h2 : μ₀.support.card ≤ m := by simpa using Finset.card_le_univ μ₀.support
        omega
      obtain ⟨v, hv⟩ := exists_killing_var hm d_low H fun μ hμ => (Finset.mem_filter.mp hμ).2
      refine ⟨insert v Z, le_trans (Finset.card_insert_le v Z) (Nat.succ_le_succ hZcard), ?_⟩
      have hH'_eq : wideMonomials d_low (pcRestrictSetZero (insert v Z) pf) =
          H.filter (fun μ => v ∉ μ.support) := by
        unfold wideMonomials
        rw [pcRestrictSetZero_allMonomials]
        dsimp only [H, wideMonomials]
        rw [pcRestrictSetZero_allMonomials]
        ext μ
        simp only [Finset.mem_filter, Finset.disjoint_insert_right]
        tauto
      rw [hH'_eq]
      calc m ^ (k + 1) * (H.filter fun μ => v ∉ μ.support).card
          = m ^ k * (m * (H.filter fun μ => v ∉ μ.support).card) := by rw [pow_succ]; ring
        _ ≤ m ^ k * ((m - (d_low + 1)) * H.card) := Nat.mul_le_mul_left _ hv
        _ = (m - (d_low + 1)) * (m ^ k * H.card) := by ring
        _ ≤ (m - (d_low + 1)) * ((m - (d_low + 1)) ^ k * (wideMonomials d_low pf).card) :=
            Nat.mul_le_mul_left _ hbound
        _ = (m - (d_low + 1)) ^ (k + 1) * (wideMonomials d_low pf).card := by rw [pow_succ]; ring

/-- **Exact IPS'99 Size–Degree Tradeoff (`pc_size_lower_of_restricted_varDegree`):**
If after setting ANY `Z` of at most `k` variables to `0`, every `PCProof` of the restricted axiom
system still requires a monomial touching `> d_low` distinct variables, then ANY `PCProof` of the
original system satisfies **`m ^ k ≤ (m - (d_low + 1)) ^ k * pf.monomialSize`** (and hence
`m ^ k ≤ (m - d_low) ^ k * pf.monomialSize`). -/
theorem pc_size_lower_of_restricted_varDegree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (k d_low : ℕ)
    (hdeg : ∀ (Z : Finset (Fin m)), Z.card ≤ k →
      ∀ (pf' : PCProof K m (fun i => restrictSetZeroHom K Z (axioms i))), d_low < pf'.varDegree)
    (pf : PCProof K m axioms) :
    m ^ k ≤ (m - (d_low + 1)) ^ k * pf.monomialSize := by
  obtain ⟨Z, hZcard, hbound⟩ := exists_restrictSetZero_wide_bound pf d_low k
  have hgt : d_low < (pcRestrictSetZero Z pf).varDegree :=
    hdeg Z hZcard (pcRestrictSetZero Z pf)
  have hwide_pos : 1 ≤ (wideMonomials d_low (pcRestrictSetZero Z pf)).card := by
    by_contra h0
    have hempty : wideMonomials d_low (pcRestrictSetZero Z pf) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hle : (pcRestrictSetZero Z pf).varDegree ≤ d_low := by
      apply foldr_varDegree_le
      intro p hp
      unfold polyVarDegree
      apply Finset.sup_le
      intro μ hμ
      by_contra hlt
      push Not at hlt
      have hmem : μ ∈ wideMonomials d_low (pcRestrictSetZero Z pf) :=
        Finset.mem_filter.mpr ⟨((pcRestrictSetZero Z pf).mem_allMonomials_iff μ).mpr ⟨p, hp, hμ⟩, hlt⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty μ hmem
    omega
  have hwide_le : (wideMonomials d_low pf).card ≤ pf.monomialSize :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) pf.allMonomials_card_le_monomialSize
  calc m ^ k
      = m ^ k * 1 := (mul_one _).symm
    _ ≤ m ^ k * (wideMonomials d_low (pcRestrictSetZero Z pf)).card :=
        Nat.mul_le_mul_left _ hwide_pos
    _ ≤ (m - (d_low + 1)) ^ k * (wideMonomials d_low pf).card := hbound
    _ ≤ (m - (d_low + 1)) ^ k * pf.monomialSize := Nat.mul_le_mul_left _ hwide_le

/-- Weakened textbook form `m ^ k ≤ pf.monomialSize * (m - d_low) ^ k`. -/
theorem pc_size_lower_of_restricted_varDegree_sub {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (k d_low : ℕ)
    (hdeg : ∀ (Z : Finset (Fin m)), Z.card ≤ k →
      ∀ (pf' : PCProof K m (fun i => restrictSetZeroHom K Z (axioms i))), d_low < pf'.varDegree)
    (pf : PCProof K m axioms) :
    m ^ k ≤ pf.monomialSize * (m - d_low) ^ k := by
  have h := pc_size_lower_of_restricted_varDegree k d_low hdeg pf
  have hpow : (m - (d_low + 1)) ^ k ≤ (m - d_low) ^ k :=
    Nat.pow_le_pow_left (by omega) k
  calc m ^ k
      ≤ (m - (d_low + 1)) ^ k * pf.monomialSize := h
    _ ≤ (m - d_low) ^ k * pf.monomialSize := Nat.mul_le_mul_right _ hpow
    _ = pf.monomialSize * (m - d_low) ^ k := mul_comm _ _

/-! ### 2c. Pure-`ℕ` Exponential Arithmetic Helpers & Exponential Tradeoff -/

private theorem bernoulli_add_one_pow (N : ℕ) :
    ∀ r : ℕ, 1 ≤ r → N ^ r + r * N ^ (r - 1) ≤ (N + 1) ^ r
  | 0, h => by omega
  | 1, _ => by simp
  | r + 2, _ => by
    have ih := bernoulli_add_one_pow N (r + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc N ^ (r + 2) + (r + 2) * N ^ (r + 1)
        ≤ (N ^ (r + 1) + (r + 1) * N ^ r) * (N + 1) := by
            have hstep : (N ^ (r + 1) + (r + 1) * N ^ r) * (N + 1) =
                N ^ (r + 2) + (r + 2) * N ^ (r + 1) + (r + 1) * N ^ r := by
              rw [pow_succ N (r + 1), pow_succ N r]; ring
            omega
      _ ≤ (N + 1) ^ (r + 1) * (N + 1) := Nat.mul_le_mul_right _ ih
      _ = (N + 1) ^ (r + 2) := (pow_succ (N + 1) (r + 1)).symm

private theorem two_mul_pow_le_add_one_pow (N : ℕ) :
    2 * N ^ (N + 1) ≤ (N + 1) ^ (N + 1) := by
  cases N with
  | zero => simp
  | succ n =>
    have hb := bernoulli_add_one_pow (n + 1) (n + 1) (by omega)
    have h2 : 2 * (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 1) := by
      have hpow : (n + 1) * (n + 1) ^ n = (n + 1) ^ (n + 1) := (pow_succ' (n + 1) n).symm
      rw [Nat.add_sub_cancel, hpow] at hb
      have hb' : (n + 1) ^ (n + 1) + (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 1) := hb
      omega
    calc 2 * (n + 1) ^ (n + 2)
        = (n + 1) * (2 * (n + 1) ^ (n + 1)) := by rw [pow_succ']; ring
      _ ≤ (n + 2) * (n + 2) ^ (n + 1) := Nat.mul_le_mul (by omega) h2
      _ = (n + 2) ^ (n + 2) := (pow_succ' (n + 2) (n + 1)).symm

private theorem two_pow_mul_pow_le_add_pow (a d : ℕ) :
    2 ^ d * a ^ (a + d) ≤ (a + d) ^ (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc 2 ^ (d + 1) * a ^ (a + (d + 1))
        = (2 * a) * (2 ^ d * a ^ (a + d)) := by rw [pow_succ, ← Nat.add_assoc, pow_succ]; ring
      _ ≤ (2 * a) * (a + d) ^ (a + d) := Nat.mul_le_mul_left _ ih
      _ ≤ (2 * (a + d)) * (a + d) ^ (a + d) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right a d))
      _ = 2 * (a + d) ^ (a + d + 1) := by rw [pow_succ]; ring
      _ ≤ (a + d + 1) ^ (a + d + 1) := two_mul_pow_le_add_one_pow (a + d)

/-- Pure-`ℕ` exponential Bernoulli bound: for all `0 < m`, `d ≤ m`, and `m * t ≤ k * d`,
`2 ^ t * (m - d) ^ k ≤ m ^ k`. -/
theorem two_pow_mul_sub_pow_le_pow {m d k t : ℕ} (hm : 0 < m) (hd : d ≤ m) (hmt : m * t ≤ k * d) :
    2 ^ t * (m - d) ^ k ≤ m ^ k := by
  set a := m - d
  have had : a + d = m := Nat.sub_add_cancel hd
  have hbase : 2 ^ d * a ^ m ≤ m ^ m := by
    simpa only [had] using two_pow_mul_pow_le_add_pow a d
  have hpowk : (2 ^ d * a ^ m) ^ k ≤ (m ^ m) ^ k := Nat.pow_le_pow_left hbase k
  have hlhs : (2 ^ t * a ^ k) ^ m ≤ (m ^ k) ^ m := by
    calc (2 ^ t * a ^ k) ^ m
        = 2 ^ (t * m) * a ^ (k * m) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (d * k) * a ^ (m * k) := by
          rw [mul_comm t m, mul_comm d k, mul_comm m k]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hmt)
      _ = (2 ^ d * a ^ m) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (m ^ m) ^ k := hpowk
      _ = (m ^ k) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hm)).mp hlhs

/-- **Impagliazzo–Pudlák–Sgall (1999) Exponential Size–Degree Tradeoff (`pc_size_degree_tradeoff`):**
If `0 < m`, `d_low + 1 ≤ m`, `m * t ≤ k * (d_low + 1)` (in particular whenever `d_low < m` and
`m * t ≤ k * d_low`), and setting ANY `≤ k` variables to `0` still forces `d_low < varDegree`,
then EVERY `PCProof` of the original system has exponential monomial size **`2 ^ t ≤ pf.monomialSize`**! -/
theorem pc_size_degree_tradeoff {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (hm : 0 < m) (k d_low t : ℕ) (hd : d_low + 1 ≤ m) (hmt : m * t ≤ k * (d_low + 1))
    (hdeg : ∀ (Z : Finset (Fin m)), Z.card ≤ k →
      ∀ (pf' : PCProof K m (fun i => restrictSetZeroHom K Z (axioms i))), d_low < pf'.varDegree)
    (pf : PCProof K m axioms) :
    2 ^ t ≤ pf.monomialSize := by
  have hlow := pc_size_lower_of_restricted_varDegree k d_low hdeg pf
  by_cases ha0 : m - (d_low + 1) = 0
  · cases k with
    | zero =>
      have ht0 : t = 0 := by nlinarith
      subst ht0
      simpa using pf.one_le_monomialSize
    | succ k' =>
      rw [ha0, zero_pow (Nat.succ_ne_zero k'), zero_mul] at hlow
      have hmpos : 0 < m ^ (k' + 1) := Nat.pow_pos hm
      omega
  · have hapos : 0 < (m - (d_low + 1)) ^ k := Nat.pow_pos (Nat.pos_of_ne_zero ha0)
    have hexp := two_pow_mul_sub_pow_le_pow hm hd hmt
    have hcomb : 2 ^ t * (m - (d_low + 1)) ^ k ≤ pf.monomialSize * (m - (d_low + 1)) ^ k := by
      simpa only [mul_comm] using le_trans hexp hlow
    exact Nat.le_of_mul_le_mul_right hcomb hapos

/-! ## Part 3. Falling-Factorial Pseudo-Expectation, Boolean-Lattice Hard Lefschetz & `2^{Ω(m)}` PC Size -/

/-! ### 3a. Boolean-Lattice `SL₂` Commutation & Gottlieb's Theorem / Hard Lefschetz -/

/-- Homogeneous support predicate: `f : Finset α → K` is supported purely on `r`-element subsets. -/
def Homog {α : Type*} {K : Type*} [Field K] (r : ℕ) (f : Finset α → K) : Prop :=
  ∀ S : Finset α, S.card ≠ r → f S = 0

/-- Up-operator `U` on the Boolean lattice `Finset α → K`: `(U f) T = ∑ i ∈ T, f (T.erase i)`. -/
def upOp {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (f : Finset α → K) (T : Finset α) : K :=
  ∑ i ∈ T, f (T.erase i)

/-- Down-operator `D` on the Boolean lattice `Finset α → K`: `(D f) S = ∑ j ∈ Sᶜ, f (insert j S)`. -/
def downOp {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (f : Finset α → K) (S : Finset α) : K :=
  ∑ j ∈ Sᶜ, f (insert j S)

private theorem upOp_zero {α : Type*} [DecidableEq α] {K : Type*} [Field K] :
    upOp (0 : Finset α → K) = 0 := by
  funext T; simp [upOp]

private theorem upOp_add {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (f g : Finset α → K) : upOp (f + g) = upOp f + upOp g := by
  funext T; simp [upOp, Finset.sum_add_distrib]

private theorem upOp_smul {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (c : K) (f : Finset α → K) : upOp (c • f) = c • upOp f := by
  funext T; simp [upOp, Finset.mul_sum]

private theorem downOp_zero {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K] :
    downOp (0 : Finset α → K) = 0 := by
  funext S; simp [downOp]

private theorem downOp_add {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (f g : Finset α → K) : downOp (f + g) = downOp f + downOp g := by
  funext S; simp [downOp, Finset.sum_add_distrib]

private theorem downOp_smul {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (c : K) (f : Finset α → K) : downOp (c • f) = c • downOp f := by
  funext S; simp [downOp, Finset.mul_sum]

private theorem homog_upOp {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    {r : ℕ} {f : Finset α → K} (hf : Homog r f) : Homog (r + 1) (upOp f) := by
  intro T hT
  unfold upOp
  refine Finset.sum_eq_zero fun i hi => ?_
  apply hf
  have hcard : (T.erase i).card + 1 = T.card := Finset.card_erase_add_one hi
  omega

private theorem homog_upOp_iterate {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    {r : ℕ} {f : Finset α → K} (hf : Homog r f) :
    ∀ t : ℕ, Homog (r + t) (upOp^[t] f)
  | 0 => by simpa using hf
  | t + 1 => by
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact homog_upOp (homog_upOp_iterate hf t)

private theorem downOp_eq_zero_of_homog_zero {α : Type*} [Fintype α] [DecidableEq α]
    {K : Type*} [Field K] {f : Finset α → K} (hf : Homog 0 f) : downOp f = 0 := by
  funext S
  unfold downOp
  refine Finset.sum_eq_zero fun j hj => ?_
  apply hf
  have hjS : j ∉ S := Finset.mem_compl.mp hj
  rw [Finset.card_insert_of_notMem hjS]
  exact Nat.succ_ne_zero _

private theorem homog_downOp {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    {r : ℕ} {f : Finset α → K} (hf : Homog (r + 1) f) : Homog r (downOp f) := by
  intro S hS
  unfold downOp
  refine Finset.sum_eq_zero fun j hj => ?_
  apply hf
  have hjS : j ∉ S := Finset.mem_compl.mp hj
  rw [Finset.card_insert_of_notMem hjS]
  omega

/-- **Pointwise `SL₂` Commutation Relation on the Boolean Lattice:**
For every `f : Finset α → K` and every `S : Finset α`,
`(D (U f)) S = (U (D f)) S + ((|α| : K) - 2 * (|S| : K)) * f S`. -/
theorem down_up_comm_apply {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (f : Finset α → K) (S : Finset α) :
    downOp (upOp f) S =
      upOp (downOp f) S + ((Fintype.card α : K) - 2 * (S.card : K)) * f S := by
  have hDU : downOp (upOp f) S =
      (Sᶜ.card : K) * f S + ∑ j ∈ Sᶜ, ∑ i ∈ S, f ((insert j S).erase i) := by
    unfold downOp upOp
    have hsplit : ∀ j ∈ Sᶜ,
        ∑ i ∈ insert j S, f ((insert j S).erase i) =
          f S + ∑ i ∈ S, f ((insert j S).erase i) := by
      intro j hj
      have hjS : j ∉ S := Finset.mem_compl.mp hj
      rw [Finset.sum_insert hjS, Finset.erase_insert hjS]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hUD : upOp (downOp f) S =
      (S.card : K) * f S + ∑ i ∈ S, ∑ j ∈ Sᶜ, f ((insert j S).erase i) := by
    unfold upOp downOp
    have hsplit : ∀ i ∈ S,
        ∑ j ∈ (S.erase i)ᶜ, f (insert j (S.erase i)) =
          f S + ∑ j ∈ Sᶜ, f ((insert j S).erase i) := by
      intro i hi
      have hcompl : (S.erase i)ᶜ = insert i Sᶜ := by
        ext j
        simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hi_not : i ∉ Sᶜ := by simp [hi]
      rw [hcompl, Finset.sum_insert hi_not, Finset.insert_erase hi]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      have heq : insert j (S.erase i) = (insert j S).erase i := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hxi : x = i
        · subst hxi; simp [hji.symm]
        · by_cases hxj : x = j <;> simp [hxi, hxj, hji]
      rw [heq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcomm : ∑ j ∈ Sᶜ, ∑ i ∈ S, f ((insert j S).erase i) =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, f ((insert j S).erase i) := Finset.sum_comm
  have hcard : (Sᶜ.card : K) + (S.card : K) = (Fintype.card α : K) := by
    rw [← Nat.cast_add, Finset.card_compl_add_card]
  rw [hDU, hUD, hcomm]
  linear_combination f S * hcard

private theorem down_up_comm_homog {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    {r : ℕ} {f : Finset α → K} (hf : Homog r f) :
    downOp (upOp f) = upOp (downOp f) + ((Fintype.card α : K) - 2 * (r : K)) • f := by
  funext S
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [down_up_comm_apply f S]
  by_cases hS : S.card = r
  · rw [hS]
  · rw [hf S hS, mul_zero, mul_zero]

private theorem down_up_iterate_homog {α : Type*} [Fintype α] [DecidableEq α]
    {K : Type*} [Field K] {r : ℕ} {f : Finset α → K} (hf : Homog r f) :
    ∀ t : ℕ,
      downOp (upOp^[t + 1] f) =
        upOp^[t + 1] (downOp f) +
          (((t + 1 : ℕ) : K) * ((Fintype.card α : K) - 2 * (r : K) - (t : K))) • upOp^[t] f
  | 0 => by
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero,
      Nat.cast_one, one_mul]
    exact down_up_comm_homog hf
  | t + 1 => by
    have ih := down_up_iterate_homog hf t
    have hstep := down_up_comm_homog (homog_upOp_iterate hf (t + 1))
    rw [Function.iterate_succ_apply' upOp (t + 1) f, hstep, ih, upOp_add, upOp_smul,
      ← Function.iterate_succ_apply' upOp (t + 1) (downOp f),
      ← Function.iterate_succ_apply' upOp t f]
    funext S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- **Gottlieb's Theorem / Hard Lefschetz on the Boolean Lattice (`up_pow_injective`):**
Over any field `K` where `1, ..., |α|` are nonzero in `K`, for every `r, t` with
`2 * r + t ≤ |α|`, the iterated up-operator `U^[t]` is injective on `r`-homogeneous functions. -/
theorem up_pow_injective {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card α → (a : K) ≠ 0) :
    ∀ (r t : ℕ) (f : Finset α → K),
      Homog r f → 2 * r + t ≤ Fintype.card α → upOp^[t] f = 0 → f = 0 := by
  intro r
  induction r with
  | zero =>
    intro t
    induction t with
    | zero => intro f _ _ h0; simpa using h0
    | succ t iht =>
      intro f hf hle h0
      have hcomm := down_up_iterate_homog hf t
      have hDf : downOp f = 0 := downOp_eq_zero_of_homog_zero hf
      have hLHS : downOp (upOp^[t + 1] f) = 0 := by rw [h0, downOp_zero]
      have hU0 : upOp^[t + 1] (0 : Finset α → K) = 0 := by
        clear * -
        induction (t + 1) with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, upOp_zero]
      rw [hLHS, hDf, hU0, zero_add] at hcomm
      have hcoeff_eq :
          (Fintype.card α : K) - 2 * ((0 : ℕ) : K) - (t : K) =
            ((Fintype.card α - t : ℕ) : K) := by
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        rw [Nat.cast_sub (by omega)]
      have hc1 : ((t + 1 : ℕ) : K) ≠ 0 := hchar (t + 1) (by omega) (by omega)
      have hc2 : ((Fintype.card α - t : ℕ) : K) ≠ 0 := hchar (Fintype.card α - t) (by omega) (by omega)
      have hc_ne : ((t + 1 : ℕ) : K) * ((Fintype.card α : K) - 2 * ((0 : ℕ) : K) - (t : K)) ≠ 0 := by
        rw [hcoeff_eq]; exact mul_ne_zero hc1 hc2
      have hUt : upOp^[t] f = 0 := (smul_eq_zero.mp hcomm.symm).resolve_left hc_ne
      exact iht f hf (by omega) hUt
  | succ r ihr =>
    intro t
    induction t with
    | zero => intro f _ _ h0; simpa using h0
    | succ t iht =>
      intro f hf hle h0
      have hcomm := down_up_iterate_homog hf t
      have hLHS : downOp (upOp^[t + 1] f) = 0 := by rw [h0, downOp_zero]
      rw [hLHS] at hcomm
      have hUapp := congrArg upOp hcomm
      rw [upOp_zero, upOp_add, upOp_smul, ← Function.iterate_succ_apply' upOp (t + 1) (downOp f),
        ← Function.iterate_succ_apply' upOp t f, h0, smul_zero, add_zero] at hUapp
      have hDf : downOp f = 0 :=
        ihr (t + 2) (downOp f) (homog_downOp hf) (by omega) hUapp.symm
      have hU0 : upOp^[t + 1] (0 : Finset α → K) = 0 := by
        clear * -
        induction (t + 1) with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, upOp_zero]
      rw [hDf, hU0, zero_add] at hcomm
      have hcoeff_eq :
          (Fintype.card α : K) - 2 * ((r + 1 : ℕ) : K) - (t : K) =
            ((Fintype.card α - (2 * (r + 1) + t) : ℕ) : K) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hc1 : ((t + 1 : ℕ) : K) ≠ 0 := hchar (t + 1) (by omega) (by omega)
      have hc2 : ((Fintype.card α - (2 * (r + 1) + t) : ℕ) : K) ≠ 0 :=
        hchar (Fintype.card α - (2 * (r + 1) + t)) (by omega) (by omega)
      have hc_ne : ((t + 1 : ℕ) : K) * ((Fintype.card α : K) - 2 * ((r + 1 : ℕ) : K) - (t : K)) ≠ 0 := by
        rw [hcoeff_eq]; exact mul_ne_zero hc1 hc2
      have hUt : upOp^[t] f = 0 := (smul_eq_zero.mp hcomm.symm).resolve_left hc_ne
      exact iht f hf (by omega) hUt

/-! ### 3b. Multilinear Boolean-Algebra Representation & Exact Falling-Factorial Pseudo-Expectation -/

/-- Multiplication by `X_v` in the multilinear Boolean algebra `Finset α → K` (mod `X_v² - X_v`). -/
def mulX {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (v : α) (f : Finset α → K) (S : Finset α) : K :=
  if v ∈ S then f S + f (S.erase v) else 0

/-- Multiplication by the knapsack polynomial `∑_{i : α} X_i - c` in `Finset α → K`. -/
def mulKnapsack {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (c : K) (f : Finset α → K) (S : Finset α) : K :=
  ((S.card : K) - c) * f S + upOp f S

private theorem mulX_zero {α : Type*} [DecidableEq α] {K : Type*} [Field K] (v : α) :
    mulX v (0 : Finset α → K) = 0 := by
  funext S; simp [mulX]

private theorem mulX_add {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (v : α) (f g : Finset α → K) : mulX v (f + g) = mulX v f + mulX v g := by
  funext S
  simp only [mulX, Pi.add_apply]
  split_ifs <;> ring

private theorem mulX_smul {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (v : α) (a : K) (f : Finset α → K) : mulX v (a • f) = a • mulX v f := by
  funext S
  simp only [mulX, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem mulX_single {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (v : α) (T : Finset α) (a : K) :
    mulX v (Pi.single T a) = Pi.single (insert v T) a := by
  funext S
  unfold mulX
  by_cases hST : S = insert v T
  · subst hST
    simp only [Finset.mem_insert_self, ↓reduceIte, Pi.single_eq_same]
    by_cases hvT : v ∈ T
    · have h1 : insert v T = T := Finset.insert_eq_of_mem hvT
      have h2 : T.erase v ≠ T := fun h => Finset.notMem_erase v T (h.symm ▸ hvT)
      rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne h2, add_zero]
    · have h1 : insert v T ≠ T := fun h => hvT (h ▸ Finset.mem_insert_self v T)
      have h2 : (insert v T).erase v = T := Finset.erase_insert hvT
      rw [Pi.single_eq_of_ne h1, h2, Pi.single_eq_same, zero_add]
  · rw [Pi.single_eq_of_ne hST]
    split_ifs with hvS
    · have h1 : S ≠ T := fun h => hST (by rw [h, Finset.insert_eq_of_mem (h ▸ hvS)])
      have h2 : S.erase v ≠ T := fun h => hST (by rw [← h, Finset.insert_erase hvS])
      rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
    · rfl

private theorem mulX_mulX {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (v : α) (f : Finset α → K) : mulX v (mulX v f) = mulX v f := by
  funext S
  unfold mulX
  by_cases hvS : v ∈ S <;> simp [hvS]

private theorem mulKnapsack_zero {α : Type*} [DecidableEq α] {K : Type*} [Field K] (c : K) :
    mulKnapsack c (0 : Finset α → K) = 0 := by
  funext S; simp [mulKnapsack, upOp]

private theorem mulKnapsack_add {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (c : K) (f g : Finset α → K) :
    mulKnapsack c (f + g) = mulKnapsack c f + mulKnapsack c g := by
  funext S
  simp only [mulKnapsack, upOp, Pi.add_apply, Finset.sum_add_distrib]
  ring

private theorem mulKnapsack_smul {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (c a : K) (f : Finset α → K) :
    mulKnapsack c (a • f) = a • mulKnapsack c f := by
  funext S
  simp only [mulKnapsack, upOp, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

private theorem mulKnapsack_eq_sum_mulX_sub {α : Type*} [Fintype α] [DecidableEq α]
    {K : Type*} [Field K] (c : K) (f : Finset α → K) :
    mulKnapsack c f = (∑ v : α, mulX v f) - c • f := by
  funext S
  simp only [mulKnapsack, upOp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulX]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

private theorem mulX_mulKnapsack_comm {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (v : α) (c : K) (f : Finset α → K) :
    mulX v (mulKnapsack c f) = mulKnapsack c (mulX v f) := by
  funext S
  unfold mulX mulKnapsack upOp
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    have hsum1 : ∑ i ∈ S, f (S.erase i) = f (S.erase v) + ∑ i ∈ S.erase v, f (S.erase i) :=
      (Finset.add_sum_erase S (fun i => f (S.erase i)) hv).symm
    have hsum2 : ∑ i ∈ S, (if v ∈ S.erase i then f (S.erase i) + f ((S.erase i).erase v) else 0) =
        ∑ i ∈ S.erase v, (f (S.erase i) + f ((S.erase v).erase i)) := by
      rw [← Finset.add_sum_erase S _ hv]
      simp only [Finset.notMem_erase, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiv : v ∈ S.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hv⟩
      simp only [hiv, ↓reduceIte, Finset.erase_right_comm]
    have hcard : ((S.erase v).card : K) + 1 = (S.card : K) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Finset.card_erase_add_one hv]
    rw [hsum1, hsum2, Finset.sum_add_distrib]
    linear_combination f (S.erase v) * hcard
  · simp only [hv, ↓reduceIte, mul_zero, zero_add]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : v ∉ S.erase i := fun h => hv (Finset.mem_of_mem_erase h)
    simp [hnot]

/-- **Exact Falling-Factorial Pseudo-Expectation (`pseudoExp`):**
`pseudoExp m c k := (∏ j < k, (c - j)) * (∏ j < k, (m - j))⁻¹` in any field `K`. -/
noncomputable def pseudoExp {K : Type*} [Field K] (m : ℕ) (c : K) (k : ℕ) : K :=
  (∏ j ∈ Finset.range k, (c - (j : K))) *
    (∏ j ∈ Finset.range k, ((m - j : ℕ) : K))⁻¹

theorem pseudoExp_zero {K : Type*} [Field K] (m : ℕ) (c : K) :
    pseudoExp m c 0 = 1 := by
  simp [pseudoExp]

private theorem pseudoExp_recurrence {K : Type*} [Field K] {m : ℕ}
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : K) ≠ 0) (c : K) {k : ℕ} (hk : k < m) :
    ((m - k : ℕ) : K) * pseudoExp m c (k + 1) = (c - (k : K)) * pseudoExp m c k := by
  unfold pseudoExp
  rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_inv]
  have hmk : ((m - k : ℕ) : K) ≠ 0 := hchar (m - k) (by omega) (by omega)
  calc ((m - k : ℕ) : K) *
        ((∏ j ∈ Finset.range k, (c - (j : K))) * (c - (k : K)) *
          (((∏ j ∈ Finset.range k, ((m - j : ℕ) : K))⁻¹) * ((m - k : ℕ) : K)⁻¹))
      = (c - (k : K)) * ((∏ j ∈ Finset.range k, (c - (j : K))) *
          (∏ j ∈ Finset.range k, ((m - j : ℕ) : K))⁻¹) *
          (((m - k : ℕ) : K) * ((m - k : ℕ) : K)⁻¹) := by ring
    _ = (c - (k : K)) * ((∏ j ∈ Finset.range k, (c - (j : K))) *
          (∏ j ∈ Finset.range k, ((m - j : ℕ) : K))⁻¹) := by
          rw [mul_inv_cancel₀ hmk, mul_one]

/-- The linear pseudo-expectation functional `L_c(f) = ∑_S f(S) * pseudoExp |α| c |S|` on
multilinear polynomials `Finset α → K`. -/
noncomputable def pseudoExpLin {α : Type*} [Fintype α] {K : Type*} [Field K]
    (c : K) (f : Finset α → K) : K :=
  ∑ S : Finset α, f S * pseudoExp (Fintype.card α) c S.card

theorem pseudoExpLin_one {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K] (c : K) :
    pseudoExpLin c (Pi.single (∅ : Finset α) (1 : K)) = 1 := by
  unfold pseudoExpLin
  rw [Finset.sum_eq_single (∅ : Finset α)]
  · simp [pseudoExp_zero]
  · intro S _ hS; simp [Pi.single_eq_of_ne hS]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Ideal-Annihilation Miracle (`pseudoExp_annihilates_knapsack`):**
Whenever `1, ..., |α|` are nonzero in `K` and `q Finset.univ = 0` (in particular for EVERY
multilinear polynomial `q` of degree `< |α|`), `L_c(ml(q * (∑ X_i - c))) = 0`! -/
theorem pseudoExp_annihilates_knapsack {α : Type*} [Fintype α] [DecidableEq α]
    {K : Type*} [Field K]
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card α → (a : K) ≠ 0)
    (c : K) (q : Finset α → K) (hq : q Finset.univ = 0) :
    pseudoExpLin c (mulKnapsack c q) = 0 := by
  unfold pseudoExpLin mulKnapsack upOp
  have hsplit : ∑ S : Finset α,
      (((S.card : K) - c) * q S + ∑ i ∈ S, q (S.erase i)) *
        pseudoExp (Fintype.card α) c S.card =
      (∑ S : Finset α, q S * (((S.card : K) - c) * pseudoExp (Fintype.card α) c S.card)) +
      (∑ S : Finset α, ∑ i ∈ S, q (S.erase i) * pseudoExp (Fintype.card α) c S.card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hsplit]
  -- Re-index `∑ S, ∑ i ∈ S, q (S.erase i) * pseudoExp (S.card)` by `T = S.erase i, i ∈ Tᶜ`.
  have hreindex :
      ∑ S : Finset α, ∑ i ∈ S, q (S.erase i) * pseudoExp (Fintype.card α) c S.card =
      ∑ T : Finset α, q T * (((Fintype.card α - T.card : ℕ) : K) *
        pseudoExp (Fintype.card α) c (T.card + 1)) := by
    have h1 : ∀ S : Finset α,
        ∑ i ∈ S, q (S.erase i) * pseudoExp (Fintype.card α) c S.card =
        ∑ i : α, if i ∈ S then q (S.erase i) * pseudoExp (Fintype.card α) c S.card else 0 := by
      intro S; rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i : α,
        ∑ S : Finset α, (if i ∈ S then q (S.erase i) * pseudoExp (Fintype.card α) c S.card else 0) =
        ∑ T : Finset α, (if i ∉ T then q T * pseudoExp (Fintype.card α) c (T.card + 1) else 0) := by
      intro i
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact Finset.notMem_erase i S
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁, ← Finset.insert_erase hS₂, heq]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
          Finset.erase_insert hT⟩
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hcard : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hS
        rw [hcard]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hfilt : (Finset.univ.filter fun i : α => i ∉ T) = Tᶜ := by ext i; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Finset.card_compl]
    ring
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T = Finset.univ
  · rw [hT, hq, zero_mul, zero_mul, add_zero]
  · have hlt : T.card < Fintype.card α := by
      have hle : T.card ≤ Fintype.card α := Finset.card_le_univ T
      have hne : T.card ≠ Fintype.card α := fun h => hT (Finset.eq_univ_of_card T h)
      omega
    have hrec := pseudoExp_recurrence hchar c hlt
    linear_combination q T * hrec

/-! ### 3c. Multilinear Projection `mlVecOn` from `MvPolynomial (Fin m) K` to `Finset (Live Z) → K` -/

/-- Multilinearization of a polynomial `p ∈ K[X_0, ..., X_{m-1}]` after setting `Z` to `0` and
reducing modulo `X_v² - X_v`, represented directly in `Finset {w : Fin m // w ∉ Z} → K`. -/
noncomputable def mlVecOn {K : Type*} [Field K] {m : ℕ}
    (Z : Finset (Fin m)) (p : MvPolynomial (Fin m) K) :
    Finset {w : Fin m // w ∉ Z} → K :=
  ∑ μ ∈ p.support,
    if Disjoint μ.support Z then Pi.single (μ.support.subtype (· ∉ Z)) (p.coeff μ) else 0

private theorem mlVecOn_zero {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m)) :
    mlVecOn Z (0 : MvPolynomial (Fin m) K) = 0 := by
  simp [mlVecOn]

private theorem mlVecOn_add {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (p q : MvPolynomial (Fin m) K) :
    mlVecOn Z (p + q) = mlVecOn Z p + mlVecOn Z q := by
  classical
  unfold mlVecOn
  let U := p.support ∪ q.support
  have hExt : ∀ (r : MvPolynomial (Fin m) K), r.support ⊆ U →
      (∑ μ ∈ r.support,
        if Disjoint μ.support Z then
          Pi.single (M := fun _ => K) (μ.support.subtype (· ∉ Z)) (r.coeff μ)
        else 0) =
      ∑ μ ∈ U,
        if Disjoint μ.support Z then
          Pi.single (M := fun _ => K) (μ.support.subtype (· ∉ Z)) (r.coeff μ)
        else 0 := by
    intro r hr
    refine Finset.sum_subset hr fun μ _ hnot => ?_
    have hc0 : r.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hnot
    simp [hc0]
  rw [hExt (p + q) MvPolynomial.support_add, hExt p Finset.subset_union_left,
    hExt q Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hadd : (p + q).coeff μ = p.coeff μ + q.coeff μ := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [hadd]
  by_cases hd : Disjoint μ.support Z <;> simp [hd, Pi.single_add]

private theorem mlVecOn_sub {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (p q : MvPolynomial (Fin m) K) :
    mlVecOn Z (p - q) = mlVecOn Z p - mlVecOn Z q := by
  have h := mlVecOn_add Z (p - q) q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem mlVecOn_monomial {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (μ : Fin m →₀ ℕ) (a : K) :
    mlVecOn Z (MvPolynomial.monomial μ a) =
      if Disjoint μ.support Z then Pi.single (μ.support.subtype (· ∉ Z)) a else 0 := by
  classical
  unfold mlVecOn
  by_cases ha : a = 0
  · subst ha; simp
  · simp [ha, MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

private theorem mlVecOn_C_mul {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (a : K) (p : MvPolynomial (Fin m) K) :
    mlVecOn Z (MvPolynomial.C a * p) = a • mlVecOn Z p := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ b =>
    rw [MvPolynomial.C_mul_monomial, mlVecOn_monomial, mlVecOn_monomial]
    by_cases hd : Disjoint μ.support Z
    · simp only [hd, ↓reduceIte]
      ext S; by_cases hS : S = μ.support.subtype (· ∉ Z) <;> simp [hS]
    · simp [hd]
  | add p q ihp ihq =>
    rw [mul_add, mlVecOn_add, mlVecOn_add, ihp, ihq, smul_add]

private theorem mlVecOn_one {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m)) :
    mlVecOn Z (1 : MvPolynomial (Fin m) K) = Pi.single ∅ 1 := by
  have h1 : (1 : MvPolynomial (Fin m) K) = MvPolynomial.monomial 0 (1 : K) := by
    rw [MvPolynomial.monomial_zero', map_one]
  rw [h1, mlVecOn_monomial]
  have hemp : (∅ : Finset (Fin m)).subtype (· ∉ Z) = ∅ := by ext ⟨w, _⟩; simp
  simp [hemp]

private theorem mlVecOn_X_mul {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (v : Fin m) (p : MvPolynomial (Fin m) K) :
    mlVecOn Z (MvPolynomial.X v * p) =
      if hv : v ∉ Z then mulX ⟨v, hv⟩ (mlVecOn Z p) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, mlVecOn_monomial, mlVecOn_monomial]
    have hsupp : (Finsupp.single v 1 + μ).support = insert v μ.support := by
      ext w
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv]
    by_cases hv : v ∉ Z
    · simp only [hv]
      by_cases hd : Disjoint μ.support Z
      · have hd' : Disjoint (Finsupp.single v 1 + μ).support Z := by
          rw [hsupp, Finset.disjoint_insert_left]; exact ⟨hv, hd⟩
        simp only [hd', hd, ↓reduceIte, mulX_single]
        congr 1
        ext ⟨w, hw⟩
        simp [hsupp]
      · have hd' : ¬ Disjoint (Finsupp.single v 1 + μ).support Z := by
          rw [hsupp, Finset.disjoint_insert_left]; intro h; exact hd h.2
        simp [hd', hd, mulX_zero]
    · have hd' : ¬ Disjoint (Finsupp.single v 1 + μ).support Z := by
        rw [hsupp, Finset.disjoint_insert_left]; intro h; exact hv h.1
      simp [hv, hd']
  | add p q ihp ihq =>
    rw [mul_add, mlVecOn_add, mlVecOn_add, ihp, ihq]
    by_cases hv : v ∉ Z <;> simp [hv, mulX_add]

private theorem mlVecOn_restrictSetZeroHom {K : Type*} [Field K] {m : ℕ}
    (Z : Finset (Fin m)) (p : MvPolynomial (Fin m) K) :
    mlVecOn Z (restrictSetZeroHom K Z p) = mlVecOn Z p := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ a =>
    rw [restrictSetZeroHom_monomial, mlVecOn_monomial]
    by_cases h : Disjoint μ.support Z
    · simp [h, mlVecOn_monomial]
    · simp [h, mlVecOn_zero]
  | add p q ihp ihq =>
    rw [map_add, mlVecOn_add, mlVecOn_add, ihp, ihq]

private theorem mlVecOn_mul_bool {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (g : MvPolynomial (Fin m) K) (v : Fin m) :
    mlVecOn Z (g * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
  have hrewrite : g * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
      MvPolynomial.X v * (MvPolynomial.X v * g) - MvPolynomial.X v * g := by ring
  rw [hrewrite, mlVecOn_sub, mlVecOn_X_mul, mlVecOn_X_mul]
  by_cases hv : v ∉ Z <;> simp [hv, mulX_mulX]

private theorem mlVecOn_finset_sum {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (Z : Finset (Fin m)) (s : Finset ι) (f : ι → MvPolynomial (Fin m) K) :
    mlVecOn Z (∑ i ∈ s, f i) = ∑ i ∈ s, mlVecOn Z (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [mlVecOn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mlVecOn_add, ih]

private theorem mlVecOn_sum_X_mul {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (g : MvPolynomial (Fin m) K) :
    (∑ i : Fin m, mlVecOn Z (MvPolynomial.X i * g)) =
      ∑ v : {w : Fin m // w ∉ Z}, mulX v (mlVecOn Z g) := by
  simp_rw [mlVecOn_X_mul]
  calc ∑ i : Fin m, (if hi : i ∉ Z then mulX ⟨i, hi⟩ (mlVecOn Z g) else 0)
      = ∑ i ∈ Finset.univ.filter (fun w : Fin m => w ∉ Z),
          if hi : i ∉ Z then mulX ⟨i, hi⟩ (mlVecOn Z g) else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
    _ = ∑ v : {w : Fin m // w ∉ Z}, mulX v (mlVecOn Z g) := by
          refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact congrArg Subtype.val h
          · intro v _
            exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
          · intro i hi
            have h := (Finset.mem_filter.mp hi).2
            simp [h]

private theorem mlVecOn_mul_knapsack_clean {K : Type*} [Field K] {m : ℕ} (Z : Finset (Fin m))
    (c : K) (g : MvPolynomial (Fin m) K) :
    mlVecOn Z (g * (∑ i : Fin m, MvPolynomial.X i - MvPolynomial.C c)) =
      mulKnapsack c (mlVecOn Z g) := by
  have hrewrite : g * (∑ i : Fin m, MvPolynomial.X i - MvPolynomial.C c) =
      (∑ i : Fin m, MvPolynomial.X i * g) - MvPolynomial.C c * g := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · exact mul_comm _ _
  rw [hrewrite, mlVecOn_sub, mlVecOn_finset_sum, mlVecOn_C_mul, mulKnapsack_eq_sum_mulX_sub,
    mlVecOn_sum_X_mul]

private theorem mlVecOn_eq_zero_of_varDegree_lt {K : Type*} [Field K] {m : ℕ}
    (Z : Finset (Fin m)) (p : MvPolynomial (Fin m) K) {d : ℕ}
    (hdeg : polyVarDegree p ≤ d) (S : Finset {w : Fin m // w ∉ Z}) (hS : d < S.card) :
    mlVecOn Z p S = 0 := by
  unfold mlVecOn
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  by_cases hd : Disjoint μ.support Z
  · simp only [hd, ↓reduceIte]
    have hμ_card : μ.support.card ≤ d :=
      le_trans (Finset.le_sup (f := fun τ : Fin m →₀ ℕ => τ.support.card) hμ) hdeg
    have hsub_card : (μ.support.subtype (· ∉ Z)).card ≤ μ.support.card := by
      have : (μ.support.subtype (· ∉ Z)).card = (μ.support.filter (· ∉ Z)).card :=
        Finset.card_subtype _ _
      rw [this]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hne : S ≠ μ.support.subtype (· ∉ Z) := fun h => by
      rw [h] at hS; omega
    exact Pi.single_eq_of_ne hne _
  · simp [hd]

/-! ### 3d. Subset-Sum / Knapsack Boolean Axiom System & Linear `NS` / `PC` Degree Floors -/

/-- The **Boolean Subset-Sum / Knapsack Axiom System** in `m` variables over a field `K`:
`X_i² - X_i = 0` for `i : Fin m`, together with `∑_{i : Fin m} X_i - C c = 0`. -/
noncomputable def knapsackAxioms (K : Type*) [Field K] (m : ℕ) (c : K) :
    Fin (m + 1) → MvPolynomial (Fin m) K :=
  Fin.snoc (fun i : Fin m => MvPolynomial.X i ^ 2 - MvPolynomial.X i)
    ((∑ i : Fin m, MvPolynomial.X i) - MvPolynomial.C c)

/-- Unsatisfiability of `knapsackAxioms K m c` whenever `c ∉ {0, 1, ..., m}` in `K`. -/
theorem knapsackAxioms_unsat {K : Type*} [Field K] {m : ℕ} {c : K}
    (hc : ∀ j : ℕ, j ≤ m → c ≠ (j : K))
    (x : Fin m → K) (hroot : ∀ i : Fin (m + 1), MvPolynomial.eval x (knapsackAxioms K m c i) = 0) :
    False := by
  classical
  have hbool : ∀ i : Fin m, x i = 0 ∨ x i = 1 := by
    intro i
    have hi := hroot i.castSucc
    simp only [knapsackAxioms, Fin.snoc_castSucc, map_sub, map_pow, MvPolynomial.eval_X] at hi
    have hfac : x i * (x i - 1) = 0 := by linear_combination hi
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum := hroot (Fin.last m)
  simp only [knapsackAxioms, Fin.snoc_last, map_sub, map_sum, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero] at hsum
  let ones := Finset.univ.filter fun i : Fin m => x i = 1
  have hval : ∑ i : Fin m, x i = (ones.card : K) := by
    calc ∑ i : Fin m, x i
        = ∑ i : Fin m, if x i = 1 then (1 : K) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hbool i with h0 | h1
          · simp [h0]
          · simp [h1]
      _ = (ones.card : K) := by simp [ones]
  have hle : ones.card ≤ m := by simpa using Finset.card_le_univ ones
  exact hc ones.card hle (hsum.symm.trans hval)

/-- **Exact Linear Nullstellensatz Degree Floor (`knapsack_ns_degree_gt_m`):**
Over ANY field `K` where `1, ..., m` are nonzero in `K` (e.g., `ZMod p` for `m < p`), for `1 ≤ m`,
every `NSProof` refutation of `knapsackAxioms K m c` has **`m < pf.degree`** (hence `m ≤ pf.degree`). -/
theorem knapsack_ns_degree_gt_m {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : K) ≠ 0) (c : K)
    (pf : NSProof K m (knapsackAxioms K m c)) :
    m < pf.degree := by
  by_contra hle
  push Not at hle
  -- Apply `mlVecOn ∅` to `pf.cert`.
  have hcert := congrArg (mlVecOn (∅ : Finset (Fin m))) pf.cert
  rw [mlVecOn_finset_sum, Fin.sum_univ_castSucc, mlVecOn_one] at hcert
  have hbool0 : ∑ i : Fin m,
      mlVecOn (∅ : Finset (Fin m)) (pf.cofactors i.castSucc * knapsackAxioms K m c i.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [knapsackAxioms, Fin.snoc_castSucc]
    exact mlVecOn_mul_bool ∅ (pf.cofactors i.castSucc) i
  rw [hbool0, zero_add] at hcert
  simp only [knapsackAxioms, Fin.snoc_last] at hcert
  rw [mlVecOn_mul_knapsack_clean] at hcert
  set g := pf.cofactors (Fin.last m)
  set f := (∑ i : Fin m, MvPolynomial.X i) - MvPolynomial.C c
  have hf_deg1 : f ≠ 0 ∧ f.totalDegree = 1 := by
    have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
    have hcoeff : f.coeff (Finsupp.single ⟨0, hm⟩ 1) = 1 := by
      dsimp only [f]
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
      have hC0 : (MvPolynomial.C c : MvPolynomial (Fin m) K).coeff (Finsupp.single ⟨0, hm⟩ 1) = 0 := by
        have hne0 : (0 : Fin m →₀ ℕ) ≠ Finsupp.single ⟨0, hm⟩ 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        simp [MvPolynomial.coeff_C, hne0]
      rw [hC0, sub_zero, Finset.sum_eq_single ⟨0, hm⟩]
      · rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; simp
      · intro i _ hi
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single i 1 ≠ Finsupp.single ⟨0, hm⟩ 1 := by
          intro heq
          have hval := congrArg (fun τ : Fin m →₀ ℕ => τ i) heq
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi] at hval
          exact one_ne_zero hval
        simp [hne]
      · intro hnot; exact absurd h0 hnot
    have hf_ne : f ≠ 0 := fun h => by simp [h] at hcoeff
    have hge1 : 1 ≤ f.totalDegree := by
      have hmem : Finsupp.single ⟨0, hm⟩ 1 ∈ f.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]; exact one_ne_zero
      have h := MvPolynomial.le_totalDegree hmem
      rwa [Finsupp.sum_single_index rfl] at h
    have hle1 : f.totalDegree ≤ 1 := by
      dsimp only [f]
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
      refine totalDegree_finset_sum_le _ _ 1 fun i _ => ?_
      rw [MvPolynomial.totalDegree_X]
    exact ⟨hf_ne, le_antisymm hle1 hge1⟩
  have hguniv : mlVecOn (∅ : Finset (Fin m)) g Finset.univ = 0 := by
    by_cases hg0 : g = 0
    · rw [hg0, mlVecOn_zero]; rfl
    · have hprod_le : (g * f).totalDegree ≤ m := by
        have hterm := pf.term_totalDegree_le (Fin.last m)
        simp only [knapsackAxioms, Fin.snoc_last] at hterm
        exact le_trans hterm hle
      rw [totalDegree_mul_of_ne_zero hg0 hf_deg1.1, hf_deg1.2] at hprod_le
      have hvg : polyVarDegree g ≤ m - 1 := le_trans (polyVarDegree_le_totalDegree g) (by omega)
      have hcard_univ : (Finset.univ : Finset {w : Fin m // w ∉ (∅ : Finset (Fin m))}).card = m := by
        simp [Fintype.card_subtype]
      exact mlVecOn_eq_zero_of_varDegree_lt ∅ g hvg Finset.univ (by omega)
  have hcard_live : Fintype.card {w : Fin m // w ∉ (∅ : Finset (Fin m))} = m := by
    simp [Fintype.card_subtype]
  have hchar' : ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card {w : Fin m // w ∉ (∅ : Finset (Fin m))} →
      (a : K) ≠ 0 := by
    rw [hcard_live]; exact hchar
  have hL := congrArg (pseudoExpLin c) hcert
  rw [pseudoExp_annihilates_knapsack hchar' c _ hguniv, pseudoExpLin_one] at hL
  exact zero_ne_one hL

/-- Nullstellensatz degree lower bound `m ≤ pf.degree` for all `m : ℕ` (including `m = 0`). -/
theorem knapsack_ns_degree_ge_m {K : Type*} [Field K] {m : ℕ}
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : K) ≠ 0) (c : K)
    (pf : NSProof K m (knapsackAxioms K m c)) :
    m ≤ pf.degree := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m' => exact le_of_lt (knapsack_ns_degree_gt_m (Nat.succ_pos m') hchar c pf)

/-! ### 3e. Impagliazzo–Pudlák–Sgall (1999) Theorem 4.1: `PC` Degree `> (m - |Z|) / 2` -/

/-- Degree-`< d` ideal span `{ mulKnapsack c q | ∀ S, d ≤ S.card → q S = 0 }` in `Finset α → K`. -/
private def InKnapsackSpan {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (c : K) (d : ℕ) (p : Finset α → K) : Prop :=
  ∃ q : Finset α → K, (∀ S : Finset α, d ≤ S.card → q S = 0) ∧ p = mulKnapsack c q

private theorem inKnapsackSpan_zero {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (c : K) (d : ℕ) : InKnapsackSpan c d (0 : Finset α → K) :=
  ⟨0, fun _ _ => rfl, (mulKnapsack_zero c).symm⟩

private theorem inKnapsackSpan_linComb {α : Type*} [DecidableEq α] {K : Type*} [Field K]
    (c a b : K) (d : ℕ) {p₁ p₂ : Finset α → K}
    (h₁ : InKnapsackSpan c d p₁) (h₂ : InKnapsackSpan c d p₂) :
    InKnapsackSpan c d (a • p₁ + b • p₂) := by
  rcases h₁ with ⟨q₁, hq₁, rfl⟩
  rcases h₂ with ⟨q₂, hq₂, rfl⟩
  refine ⟨a • q₁ + b • q₂, fun S hS => by simp [hq₁ S hS, hq₂ S hS], ?_⟩
  rw [mulKnapsack_add, mulKnapsack_smul, mulKnapsack_smul]

/-- **IPS'99 Lemma 4.2 (Closure of `InKnapsackSpan c d` under Degree-Preserving `mulX`):**
Whenever `2 * d ≤ |α|` and `1, ..., |α|` are nonzero in `K`, if `p ∈ InKnapsackSpan c d` and
`mulX v p` still has degree `≤ d`, then `mulX v p ∈ InKnapsackSpan c d`! -/
private theorem inKnapsackSpan_mulX {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card α → (a : K) ≠ 0)
    (c : K) {d : ℕ} (hd : 2 * d ≤ Fintype.card α) (v : α)
    {p : Finset α → K} (hp : InKnapsackSpan c d p)
    (hdeg : ∀ S : Finset α, d < S.card → mulX v p S = 0) :
    InKnapsackSpan c d (mulX v p) := by
  rcases hp with ⟨q, hq, rfl⟩
  cases d with
  | zero =>
    have hq0 : q = 0 := funext fun S => hq S (Nat.zero_le _)
    rw [hq0, mulKnapsack_zero, mulX_zero]
    exact inKnapsackSpan_zero c 0
  | succ d' =>
    -- Step 1: Every `S` of size `d' + 1` with `v ∉ S` has `upOp q S = 0`.
    have hU0 : ∀ S : Finset α, S.card = d' + 1 → v ∉ S → upOp q S = 0 := by
      intro S hScard hvS
      have hcard_ins : (insert v S).card = d' + 2 := by
        rw [Finset.card_insert_of_notMem hvS, hScard]
      have hmul0 := hdeg (insert v S) (by omega)
      unfold mulX at hmul0
      simp only [Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hvS] at hmul0
      have hins0 : mulKnapsack c q (insert v S) = 0 := by
        unfold mulKnapsack upOp
        rw [hq (insert v S) (by omega), mul_zero, zero_add]
        refine Finset.sum_eq_zero fun i hi => hq _ ?_
        have := Finset.card_erase_add_one hi; omega
      rw [hins0, zero_add] at hmul0
      unfold mulKnapsack at hmul0
      rw [hq S (by omega), mul_zero, zero_add] at hmul0
      exact hmul0
    -- Step 2: Restrict `q`'s degree-`d'` part to `β := {w : α // w ≠ v}` (`|β| = |α| - 1`).
    let β := {w : α // w ≠ v}
    let emb : β ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    let q_rest : Finset β → K := fun T => if T.card = d' then q (T.map emb) else 0
    have hhom : Homog d' q_rest := by
      intro T hT; simp [q_rest, hT]
    have hUrest : upOp q_rest = 0 := by
      funext S'
      by_cases hS' : S'.card = d' + 1
      · unfold upOp
        have hterm : ∀ i ∈ S', q_rest (S'.erase i) = q ((S'.map emb).erase i.1) := by
          intro i hi
          have hcard_e : (S'.erase i).card = d' := by
            have := Finset.card_erase_add_one hi; omega
          simp only [q_rest, hcard_e, ↓reduceIte]
          congr 1
          ext w
          simp only [Finset.mem_map, Finset.mem_erase, emb, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨x, hx⟩, ⟨hxi, hxS⟩, rfl⟩
            exact ⟨fun h => hxi (Subtype.ext h), ⟨x, hx⟩, hxS, rfl⟩
          · rintro ⟨hwi, ⟨x, hx⟩, hxS, rfl⟩
            exact ⟨⟨x, hx⟩, ⟨fun h => hwi (congrArg Subtype.val h), hxS⟩, rfl⟩
        rw [Finset.sum_congr rfl hterm]
        have hsum_map : ∑ i ∈ S', q ((S'.map emb).erase i.1) =
            ∑ w ∈ S'.map emb, q ((S'.map emb).erase w) := by
          rw [Finset.sum_map]; rfl
        rw [hsum_map]
        have hv_not : v ∉ S'.map emb := by
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro x _ hx; exact x.2 hx
        exact hU0 (S'.map emb) (by rw [Finset.card_map, hS']) hv_not
      · exact homog_upOp hhom S' hS'
    have hcardβ : Fintype.card β = Fintype.card α - 1 := by
      dsimp only [β]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hcharβ : ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card β → (a : K) ≠ 0 :=
      fun a h1 h2 => hchar a h1 (by omega)
    have hqrest0 : q_rest = 0 :=
      up_pow_injective hcharβ d' 1 q_rest hhom (by omega) (by simpa using hUrest)
    -- Step 3: Every `T` of size `d'` with `v ∉ T` has `q T = 0`, so `mulX v q` has degree `≤ d'`!
    have hq_d' : ∀ T : Finset α, T.card = d' → v ∉ T → q T = 0 := by
      intro T hT hvT
      let T' : Finset β := T.subtype (· ≠ v)
      have hT'_map : T'.map emb = T := by
        ext w
        simp only [T', emb, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨x, hx⟩, hxT, rfl⟩
          exact Finset.mem_subtype.mp hxT
        · intro hwT
          exact ⟨⟨w, fun h => hvT (h ▸ hwT)⟩, Finset.mem_subtype.mpr hwT, rfl⟩
      have hT'_card : T'.card = d' := by
        rw [← Finset.card_map emb, hT'_map, hT]
      have h0 := congrFun hqrest0 T'
      simp only [q_rest, hT'_card, ↓reduceIte, hT'_map, Pi.zero_apply] at h0
      exact h0
    refine ⟨mulX v q, ?_, mulX_mulKnapsack_comm v c q⟩
    intro T hT
    unfold mulX
    split_ifs with hvT
    · rw [hq T hT, zero_add]
      have he_card : (T.erase v).card + 1 = T.card := Finset.card_erase_add_one hvT
      by_cases hEq : T.card = d' + 1
      · exact hq_d' (T.erase v) (by omega) (Finset.notMem_erase v T)
      · exact hq (T.erase v) (by omega)
    · rfl

/-- **Impagliazzo–Pudlák–Sgall (1999) Theorem 4.1 on Any Zero-Restricted Knapsack System
(`knapsack_pc_varDegree_gt_half_on`):**
For ANY zero-restriction set `Z : Finset (Fin m)` with `Z.card < m` and ANY field `K` with
`1, ..., m ≠ 0`, EVERY (unrestricted, non-multilinearized!) `PCProof` of the `Z`-restricted
knapsack system has **`(m - Z.card) / 2 < pf.varDegree`**! -/
theorem knapsack_pc_varDegree_gt_half_on {K : Type*} [Field K] {m : ℕ}
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : K) ≠ 0) (c : K)
    (Z : Finset (Fin m)) (hZ : Z.card < m)
    (pf : PCProof K m (fun i => restrictSetZeroHom K Z (knapsackAxioms K m c i))) :
    (m - Z.card) / 2 < pf.varDegree := by
  by_contra hle
  push Not at hle
  set d := pf.varDegree
  have hcard_live : Fintype.card {w : Fin m // w ∉ Z} = m - Z.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have h2d : 2 * d ≤ Fintype.card {w : Fin m // w ∉ Z} := by omega
  have hchar_live : ∀ a : ℕ, 1 ≤ a → a ≤ Fintype.card {w : Fin m // w ∉ Z} → (a : K) ≠ 0 :=
    fun a h1 h2 => hchar a h1 (by omega)
  -- Prove by strong induction that EVERY line of `pf` projects under `mlVecOn Z` into `InKnapsackSpan c d`.
  have hall : ∀ (idx : ℕ) (hidx : idx < pf.lines.length),
      InKnapsackSpan c d (mlVecOn Z pf.lines[idx]) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      have hline_deg : polyVarDegree pf.lines[idx] ≤ d :=
        pf.line_varDegree_le (List.getElem_mem hidx)
      rcases pf.valid idx hidx with
        ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
      · revert hp
        refine Fin.lastCases ?_ ?_ i
        · -- Knapsack axiom `∑ X_i - C c`: if `d = 0`, impossible because `Z.card < m`!
          intro hp
          rw [hp, mlVecOn_restrictSetZeroHom]
          simp only [knapsackAxioms, Fin.snoc_last]
          cases hd0 : d with
          | zero =>
            exfalso
            have hne_compl : Zᶜ.Nonempty := by
              rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
            obtain ⟨w₀, hw₀⟩ := hne_compl
            have hw₀Z : w₀ ∉ Z := Finset.mem_compl.mp hw₀
            have hcoeff1 : (restrictSetZeroHom K Z
                ((∑ i : Fin m, MvPolynomial.X i) - MvPolynomial.C c)).coeff
                (Finsupp.single w₀ 1) = 1 := by
              have hdisj : Disjoint (Finsupp.single w₀ 1).support Z := by simp [hw₀Z]
              simp only [coeff_restrictSetZeroHom, hdisj, ↓reduceIte,
                MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
              have hC0 : (MvPolynomial.C c : MvPolynomial (Fin m) K).coeff
                  (Finsupp.single w₀ 1) = 0 := by
                have hne0 : (0 : Fin m →₀ ℕ) ≠ Finsupp.single w₀ 1 :=
                  (Finsupp.single_ne_zero.mpr one_ne_zero).symm
                simp [MvPolynomial.coeff_C, hne0]
              rw [hC0, sub_zero, Finset.sum_eq_single w₀]
              · rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; simp
              · intro j _ hj
                rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
                have hne : Finsupp.single j 1 ≠ Finsupp.single w₀ 1 := by
                  intro heq
                  have hval := congrArg (fun τ : Fin m →₀ ℕ => τ j) heq
                  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj] at hval
                  exact one_ne_zero hval
                simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ w₀) hnot
            have hmem_supp : Finsupp.single w₀ 1 ∈ pf.lines[idx].support := by
              rw [hp]
              simp only [knapsackAxioms, Fin.snoc_last, MvPolynomial.mem_support_iff, hcoeff1]
              exact one_ne_zero
            have hsc : (Finsupp.single w₀ 1).support.card = 1 := by simp
            have hsup : (Finsupp.single w₀ 1).support.card ≤ polyVarDegree pf.lines[idx] :=
              Finset.le_sup (f := fun τ : Fin m →₀ ℕ => τ.support.card) hmem_supp
            omega
          | succ d' =>
            have h1 : mlVecOn Z ((∑ i : Fin m, MvPolynomial.X i) - MvPolynomial.C c) =
                mulKnapsack c (Pi.single ∅ 1) := by
              simpa [one_mul, mlVecOn_one] using
                mlVecOn_mul_knapsack_clean Z c (1 : MvPolynomial (Fin m) K)
            rw [h1]
            exact ⟨Pi.single ∅ 1, fun S hS => Pi.single_eq_of_ne (by intro h; rw [h] at hS; simp at hS) _, rfl⟩
        · intro i₀ hp
          rw [hp, mlVecOn_restrictSetZeroHom]
          simp only [knapsackAxioms, Fin.snoc_castSucc]
          have h0 : mlVecOn Z (MvPolynomial.X i₀ ^ 2 - MvPolynomial.X i₀ : MvPolynomial (Fin m) K) = 0 := by
            simpa [one_mul] using mlVecOn_mul_bool Z (1 : MvPolynomial (Fin m) K) i₀
          rw [h0]
          exact inKnapsackSpan_zero c d
      · rw [hp, mlVecOn_add, mlVecOn_C_mul, mlVecOn_C_mul]
        exact inKnapsackSpan_linComb c a b d (ih j hj hj_lt) (ih k hk hk_lt)
      · rw [hp, mlVecOn_X_mul]
        by_cases hv : v ∉ Z
        · simp only [hv]
          refine inKnapsackSpan_mulX hchar_live c h2d ⟨v, hv⟩ (ih j hj hj_lt) ?_
          intro S hS
          have heq := mlVecOn_eq_zero_of_varDegree_lt Z pf.lines[idx] hline_deg S hS
          simp only [hp, mlVecOn_X_mul, hv] at heq
          exact heq
        · simp only [hv, ↓reduceDIte]
          exact inKnapsackSpan_zero c d
  -- Apply `pseudoExpLin c` to the final line `1 ∈ pf.lines`: contradiction!
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp pf.one_mem_lines
  rcases hall idx hidx with ⟨q, hq, heq⟩
  rw [hget, mlVecOn_one] at heq
  have hquniv : q Finset.univ = 0 := by
    apply hq
    rw [Finset.card_univ]
    omega
  have hL := congrArg (pseudoExpLin c) heq
  rw [pseudoExpLin_one, pseudoExp_annihilates_knapsack hchar_live c q hquniv] at hL
  exact one_ne_zero hL

/-- **Unrestricted Polynomial Calculus Variable-Degree Floor (`knapsack_pc_varDegree_gt_half`):**
For `1 ≤ m` and `1, ..., m ≠ 0` in `K`, every `PCProof` of `knapsackAxioms K m c` satisfies
`m / 2 < pf.varDegree`. -/
theorem knapsack_pc_varDegree_gt_half {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : K) ≠ 0) (c : K)
    (pf : PCProof K m (knapsackAxioms K m c)) :
    m / 2 < pf.varDegree := by
  let hpf0 := pcRestrictSetZero (∅ : Finset (Fin m)) pf
  have hgt := knapsack_pc_varDegree_gt_half_on hchar c ∅ (by simpa using (by omega : 0 < m)) hpf0
  have hveq : hpf0.varDegree = pf.varDegree := by
    have hlines : hpf0.lines = pf.lines := by
      simp only [hpf0, pcRestrictSetZero]
      have hid : restrictSetZeroHom K (∅ : Finset (Fin m)) = AlgHom.id K _ := by
        ext w; simp [restrictSetZeroHom]
      simp [hid]
    simp [PCProof.varDegree, hlines]
  simpa [hveq] using hgt

/-- **Impagliazzo–Pudlák–Sgall (1999) Theorem 4.1 (`knapsack_pc_degree_ge_half`):**
Every Polynomial Calculus refutation of `knapsackAxioms K m c` (`1 ≤ m`, `1, ..., m ≠ 0` in `K`)
has **`m / 2 < pf.degree`** (equivalently `m / 2 + 1 ≤ pf.degree`). -/
theorem knapsack_pc_degree_ge_half {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : K) ≠ 0) (c : K)
    (pf : PCProof K m (knapsackAxioms K m c)) :
    m / 2 < pf.degree :=
  lt_of_lt_of_le (knapsack_pc_varDegree_gt_half hm hchar c pf) pf.varDegree_le_degree

/-! ### 3f. Unconditional `2^{Ω(m)}` Exponential Polynomial Calculus Size Floor -/

private theorem bernoulli_cube_step {m d : ℕ} (hd : d ≤ m) (h4 : m ≤ 4 * d) :
    2 * (m - d) ^ 3 ≤ m ^ 3 := by
  set a := m - d
  have ham : a + d = m := Nat.sub_add_cancel hd
  have ha3d : a ≤ 3 * d := by omega
  rw [← ham]
  have hexp : (a + d) ^ 3 = a ^ 3 + 3 * a ^ 2 * d + 3 * a * d ^ 2 + d ^ 3 := by ring
  have hmid : a ^ 3 ≤ 3 * a ^ 2 * d := by
    calc a ^ 3 = a ^ 2 * a := by ring
      _ ≤ a ^ 2 * (3 * d) := Nat.mul_le_mul_left _ ha3d
      _ = 3 * a ^ 2 * d := by ring
  omega

/-- **Unconditional Exponential `2^{m/6}` Polynomial Calculus Size Floor (`knapsack_pc_size_exp_bound`):**
Over ANY field `K` with `1, ..., m ≠ 0` (in particular ANY prime field `ZMod p` with `m < p`),
EVERY unrestricted Polynomial Calculus refutation `pf` of `knapsackAxioms K m c` satisfies
**`2 ^ (m / 6) ≤ pf.monomialSize`**! -/
theorem knapsack_pc_size_exp_bound {K : Type*} [Field K] {m : ℕ}
    (hchar : ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : K) ≠ 0) (c : K)
    (pf : PCProof K m (knapsackAxioms K m c)) :
    2 ^ (m / 6) ≤ pf.monomialSize := by
  by_cases hm6 : m < 6
  · have h0 : m / 6 = 0 := Nat.div_eq_of_lt hm6
    rw [h0, pow_zero]
    exact pf.one_le_monomialSize
  · set t := m / 6
    set k := 3 * t
    set d_low := m / 4
    have hlow : m ^ k ≤ (m - (d_low + 1)) ^ k * pf.monomialSize := by
      refine pc_size_lower_of_restricted_varDegree k d_low ?_ pf
      intro Z hZ pf'
      have hZlt : Z.card < m := by omega
      have hgt := knapsack_pc_varDegree_gt_half_on hchar c Z hZlt pf'
      omega
    have hstep : 2 * (m - (d_low + 1)) ^ 3 ≤ m ^ 3 :=
      bernoulli_cube_step (by omega) (by omega)
    have hpowt : 2 ^ t * (m - (d_low + 1)) ^ k ≤ m ^ k := by
      have hp := Nat.pow_le_pow_left hstep t
      simpa only [k, mul_pow, ← pow_mul, mul_comm 3 t] using hp
    have hapos : 0 < (m - (d_low + 1)) ^ k := Nat.pow_pos (by omega)
    have hcomb : 2 ^ t * (m - (d_low + 1)) ^ k ≤ pf.monomialSize * (m - (d_low + 1)) ^ k := by
      simpa only [mul_comm] using le_trans hpowt hlow
    exact Nat.le_of_mul_le_mul_right hcomb hapos

/-! ### 3g. Concrete Instantiations over Any Prime Field `ZMod p` & Bitcoin's `ZMod Secp256k1.p` -/

private theorem zmod_natCast_ne_zero_of_lt {q : ℕ} [Fact (Nat.Prime q)] {m : ℕ} (hm : m < q) :
    ∀ a : ℕ, 1 ≤ a → a ≤ m → (a : ZMod q) ≠ 0 := by
  intro a ha1 ham h0
  have hdvd : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
  have hle : q ≤ a := Nat.le_of_dvd (by omega) hdvd
  omega

/-- In Bitcoin's prime field `ZMod Secp256k1.p`, `(2 : ZMod p)⁻¹` is distinct from `0, 1, ..., m`
whenever `2 * m < p`, making `knapsackAxioms (ZMod p) m (2⁻¹)` genuinely unsatisfiable. -/
theorem secp256k1_half_inv_ne_natCast {m : ℕ} (hm : 2 * m < p) :
    ∀ j : ℕ, j ≤ m → (2 : ZMod p)⁻¹ ≠ (j : ZMod p) := by
  intro j hj heq
  have h2ne : (2 : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_lt (q := p) (m := 2) (by decide) 2 (by decide) (le_refl 2)
  have hmul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = (2 : ZMod p) * (j : ZMod p) := congrArg (2 * ·) heq
  rw [mul_inv_cancel₀ h2ne] at hmul
  cases j with
  | zero => simp at hmul
  | succ j' =>
    have hcast : ((2 * (j' + 1) - 1 : ℕ) : ZMod p) = 0 := by
      have hsub : (2 * (j' + 1) - 1 : ℕ) + 1 = 2 * (j' + 1) := by omega
      have h1 : (((2 * (j' + 1) - 1 : ℕ) + 1 : ℕ) : ZMod p) = ((2 * (j' + 1) : ℕ) : ZMod p) := by
        rw [hsub]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h1 hmul
      linear_combination h1 - hmul
    have hdvd : p ∣ 2 * (j' + 1) - 1 := (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have hle : p ≤ 2 * (j' + 1) - 1 := Nat.le_of_dvd (by omega) hdvd
    omega

/-- General prime-field Nullstellensatz degree floor over `ZMod q` (`m < q`): `m ≤ pf.degree`. -/
theorem zmod_knapsack_ns_degree_ge_m {q : ℕ} [Fact (Nat.Prime q)] {m : ℕ} (hm : m < q)
    (c : ZMod q) (pf : NSProof (ZMod q) m (knapsackAxioms (ZMod q) m c)) :
    m ≤ pf.degree :=
  knapsack_ns_degree_ge_m (zmod_natCast_ne_zero_of_lt hm) c pf

/-- General prime-field Polynomial Calculus degree floor over `ZMod q` (`1 ≤ m < q`):
`m / 2 < pf.degree`. -/
theorem zmod_knapsack_pc_degree_gt_half {q : ℕ} [Fact (Nat.Prime q)] {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m < q) (c : ZMod q)
    (pf : PCProof (ZMod q) m (knapsackAxioms (ZMod q) m c)) :
    m / 2 < pf.degree :=
  knapsack_pc_degree_ge_half hm1 (zmod_natCast_ne_zero_of_lt hm) c pf

/-- General prime-field exponential Polynomial Calculus size floor over `ZMod q` (`m < q`):
`2 ^ (m / 6) ≤ pf.monomialSize`. -/
theorem zmod_knapsack_pc_size_exp_bound {q : ℕ} [Fact (Nat.Prime q)] {m : ℕ} (hm : m < q)
    (c : ZMod q) (pf : PCProof (ZMod q) m (knapsackAxioms (ZMod q) m c)) :
    2 ^ (m / 6) ≤ pf.monomialSize :=
  knapsack_pc_size_exp_bound (zmod_natCast_ne_zero_of_lt hm) c pf

/-- **Bitcoin Field Nullstellensatz Degree Floor (`secp256k1_knapsack_ns_degree_ge_m`):**
For every `m < Secp256k1.p`, every Nullstellensatz refutation of `knapsackAxioms (ZMod p) m c`
over Bitcoin's field `𝔽_p = ZMod Secp256k1.p` has **`m ≤ pf.degree`**! -/
theorem secp256k1_knapsack_ns_degree_ge_m {m : ℕ} (hm : m < p) (c : ZMod p)
    (pf : NSProof (ZMod p) m (knapsackAxioms (ZMod p) m c)) :
    m ≤ pf.degree :=
  zmod_knapsack_ns_degree_ge_m hm c pf

/-- **Bitcoin Field Polynomial Calculus Degree Floor (`secp256k1_knapsack_pc_degree_gt_half`):**
For every `1 ≤ m < Secp256k1.p`, every Polynomial Calculus refutation of `knapsackAxioms (ZMod p) m c`
over Bitcoin's field `𝔽_p` has **`m / 2 < pf.degree`**! -/
theorem secp256k1_knapsack_pc_degree_gt_half {m : ℕ} (hm1 : 1 ≤ m) (hm : m < p) (c : ZMod p)
    (pf : PCProof (ZMod p) m (knapsackAxioms (ZMod p) m c)) :
    m / 2 < pf.degree :=
  zmod_knapsack_pc_degree_gt_half hm1 hm c pf

/-- **Bitcoin Field Exponential Polynomial Calculus Size Floor:**
For every `m < Secp256k1.p`, EVERY Polynomial Calculus refutation of `knapsackAxioms (ZMod p) m c`
over `ZMod Secp256k1.p` has monomial size **`2 ^ (m / 6) ≤ pf.monomialSize`**! -/
theorem secp256k1_knapsack_pc_size_ge_two_pow_div_six {m : ℕ} (hm : m < p) (c : ZMod p)
    (pf : PCProof (ZMod p) m (knapsackAxioms (ZMod p) m c)) :
    2 ^ (m / 6) ≤ pf.monomialSize :=
  zmod_knapsack_pc_size_exp_bound hm c pf

/-- The `1536`-variable knapsack system `∑ X_i = 2⁻¹ (mod p)` over Bitcoin's field `ZMod Secp256k1.p`
is genuinely unsatisfiable (has no common root). -/
theorem secp256k1_knapsack_1536_unsat
    (x : Fin 1536 → ZMod p)
    (hroot : ∀ i : Fin 1537, MvPolynomial.eval x (knapsackAxioms (ZMod p) 1536 (2 : ZMod p)⁻¹ i) = 0) :
    False :=
  knapsackAxioms_unsat (secp256k1_half_inv_ne_natCast (by decide)) x hroot

/-- **Concrete `2^256` Polynomial Calculus Monomial-Size Floor over Bitcoin's `ZMod Secp256k1.p`:**
The `1536`-variable Boolean knapsack system `∑ X_i = 2⁻¹ (mod p)` is unsatisfiable over `𝔽_p`, and
EVERY Polynomial Calculus refutation requires at least **`2 ^ 256` monomials**! -/
theorem secp256k1_knapsack_1536_pc_size_ge_2pow256
    (pf : PCProof (ZMod p) 1536 (knapsackAxioms (ZMod p) 1536 (2 : ZMod p)⁻¹)) :
    2 ^ 256 ≤ pf.monomialSize := by
  have hm : (1536 : ℕ) < p := by decide
  simpa using secp256k1_knapsack_pc_size_ge_two_pow_div_six hm (2 : ZMod p)⁻¹ pf

/-! ## Part 4. Unconditional Exponential Nullstellensatz & PC Certification Floors on `secp256k1` -/

/-! ### 4a. Nullstellensatz Curve-Ideal Separation Certifiers (Craig Interpolation on `y² = x³ + 7`) -/

/-- Bitcoin's `secp256k1` Weierstrass curve polynomial `Y² - X³ - 7 ∈ 𝔽_p[X, Y]`. -/
noncomputable def secp256k1CurvePoly2 : MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C 7

private theorem eval_secp256k1CurvePoly2_zero {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    MvPolynomial.eval ![ptX k, ptY k] secp256k1CurvePoly2 = 0 := by
  obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
  simp only [secp256k1CurvePoly2, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination hcurve

/-- Combine two axiom families `axioms₀` (vanishing on the `0`-locus) and `axioms₁` (vanishing on
the `1`-locus) together with Bitcoin's `secp256k1` curve equation `Y² - X³ - 7`. -/
noncomputable def splitCurveAxioms {r₀ r₁ : ℕ}
    (axioms₀ : Fin r₀ → MvPolynomial (Fin 2) (ZMod p))
    (axioms₁ : Fin r₁ → MvPolynomial (Fin 2) (ZMod p)) :
    Fin (r₀ + r₁ + 1) → MvPolynomial (Fin 2) (ZMod p) :=
  Fin.snoc (Fin.append axioms₀ axioms₁) secp256k1CurvePoly2

/-- A **Nullstellensatz Curve-Ideal Certifier (`Secp256k1NSCertifier f S`)**:
any Nullstellensatz refutation (`NSProof`) of `axioms₀ ∪ axioms₁ ∪ {Y² - X³ - 7}` where `axioms₀`
vanishes on `{k ∈ S | f k = false}` and `axioms₁` vanishes on `{k ∈ S | f k = true}`.
This generalizes direct polynomial separators (`ofSeparator`) to arbitrary Hilbert Nullstellensatz
ideal-disjointness certificates modulo the `secp256k1` curve equation. -/
structure Secp256k1NSCertifier (f : ℕ → Bool) (S : Finset ℕ) where
  r₀ : ℕ
  r₁ : ℕ
  axioms₀ : Fin r₀ → MvPolynomial (Fin 2) (ZMod p)
  axioms₁ : Fin r₁ → MvPolynomial (Fin 2) (ZMod p)
  vanish₀ : ∀ (i : Fin r₀) (k : ℕ), k ∈ S → f k = false →
    MvPolynomial.eval ![ptX k, ptY k] (axioms₀ i) = 0
  vanish₁ : ∀ (j : Fin r₁) (k : ℕ), k ∈ S → f k = true →
    MvPolynomial.eval ![ptX k, ptY k] (axioms₁ j) = 0
  proof : NSProof (ZMod p) 2 (splitCurveAxioms axioms₀ axioms₁)

/-- Degree of a `Secp256k1NSCertifier` (the degree of its underlying `NSProof`). -/
noncomputable def Secp256k1NSCertifier.degree {f : ℕ → Bool} {S : Finset ℕ}
    (cert : Secp256k1NSCertifier f S) : ℕ :=
  cert.proof.degree

/-- **Craig Interpolant** extracted from a Nullstellensatz curve-ideal certifier:
`P := ∑ i : Fin r₀, cofactors_i * axioms₀_i`. -/
noncomputable def Secp256k1NSCertifier.interpolant {f : ℕ → Bool} {S : Finset ℕ}
    (cert : Secp256k1NSCertifier f S) : MvPolynomial (Fin 2) (ZMod p) :=
  ∑ i : Fin cert.r₀,
    cert.proof.cofactors (Fin.castSucc (Fin.castAdd cert.r₁ i)) * cert.axioms₀ i

/-- Any direct polynomial separator `P ∈ 𝔽_p[X, Y]` with `P(kG) = 0` on `f k = false` and
`P(kG) = 1` on `f k = true` immediately constructs a `Secp256k1NSCertifier` via `1·P + 1·(1 - P) + 0·(Y² - X³ - 7) = 1`. -/
noncomputable def Secp256k1NSCertifier.ofSeparator {f : ℕ → Bool} {S : Finset ℕ}
    (P : MvPolynomial (Fin 2) (ZMod p))
    (h0 : ∀ k ∈ S, f k = false → MvPolynomial.eval ![ptX k, ptY k] P = 0)
    (h1 : ∀ k ∈ S, f k = true → MvPolynomial.eval ![ptX k, ptY k] P = 1) :
    Secp256k1NSCertifier f S where
  r₀ := 1
  r₁ := 1
  axioms₀ := fun _ => P
  axioms₁ := fun _ => 1 - P
  vanish₀ := fun _ k hk hf => h0 k hk hf
  vanish₁ := fun _ k hk hf => by simp [h1 k hk hf]
  proof :=
    { cofactors := Fin.snoc (Fin.append (fun _ => 1) (fun _ => 1)) 0
      cert := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
        simp only [splitCurveAxioms, Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left,
          Fin.append_right, Fin.sum_univ_one]
        ring }

theorem Secp256k1NSCertifier.ofSeparator_degree_le {f : ℕ → Bool} {S : Finset ℕ}
    (P : MvPolynomial (Fin 2) (ZMod p))
    (h0 : ∀ k ∈ S, f k = false → MvPolynomial.eval ![ptX k, ptY k] P = 0)
    (h1 : ∀ k ∈ S, f k = true → MvPolynomial.eval ![ptX k, ptY k] P = 1) :
    (Secp256k1NSCertifier.ofSeparator P h0 h1).degree ≤ P.totalDegree := by
  unfold Secp256k1NSCertifier.degree NSProof.degree Secp256k1NSCertifier.ofSeparator
  apply Finset.sup_le
  intro i _
  fin_cases i
  · simp [splitCurveAxioms, Fin.snoc, Fin.append, Fin.addCases]
  · simp only [splitCurveAxioms, Fin.snoc, Fin.append, Fin.addCases]
    have h1P : (1 - P).totalDegree ≤ P.totalDegree :=
      le_trans (MvPolynomial.totalDegree_sub 1 P) (by simp)
    simpa using h1P
  · simp [splitCurveAxioms, Fin.snoc, Fin.append]

/-- **Degree-Preserving Nullstellensatz Craig Interpolation on `secp256k1`:**
The extracted interpolant `cert.interpolant` satisfies `totalDegree ≤ cert.degree` AND computes
`boolEnc 0 1 (f k)` at every scalar `k ∈ S ⊆ Icc 1 (n - 1)`. -/
theorem Secp256k1NSCertifier.interpolant_spec {f : ℕ → Bool} {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 (n - 1)) (cert : Secp256k1NSCertifier f S) :
    cert.interpolant.totalDegree ≤ cert.degree ∧
    ∀ k ∈ S, PolyMatchesPredAt cert.interpolant 0 1 f k := by
  constructor
  · unfold Secp256k1NSCertifier.interpolant Secp256k1NSCertifier.degree
    refine totalDegree_finset_sum_le _ _ _ fun i _ => ?_
    have hax : splitCurveAxioms cert.axioms₀ cert.axioms₁ (Fin.castSucc (Fin.castAdd cert.r₁ i)) =
        cert.axioms₀ i := by
      simp [splitCurveAxioms, Fin.append_left]
    rw [← hax]
    exact cert.proof.term_totalDegree_le _
  · intro k hk
    have hk_icc := Finset.mem_Icc.mp (hS_sub hk)
    unfold PolyMatchesPredAt boolEnc Secp256k1NSCertifier.interpolant
    cases hfk : f k
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sum, map_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [cert.vanish₀ i k hk hfk, mul_zero]
    · simp only [↓reduceIte]
      have h1 := congrArg (MvPolynomial.eval ![ptX k, ptY k]) cert.proof.cert
      rw [map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_add, map_one] at h1
      have hpart1 : ∑ j : Fin cert.r₁,
          MvPolynomial.eval ![ptX k, ptY k]
            (cert.proof.cofactors (Fin.castSucc (Fin.natAdd cert.r₀ j)) *
              splitCurveAxioms cert.axioms₀ cert.axioms₁ (Fin.castSucc (Fin.natAdd cert.r₀ j))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [splitCurveAxioms, Fin.snoc_castSucc, Fin.append_right, map_mul]
        rw [cert.vanish₁ j k hk hfk, mul_zero]
      have hcurve0 : MvPolynomial.eval ![ptX k, ptY k]
          (cert.proof.cofactors (Fin.last (cert.r₀ + cert.r₁)) *
            splitCurveAxioms cert.axioms₀ cert.axioms₁ (Fin.last (cert.r₀ + cert.r₁))) = 0 := by
        simp only [splitCurveAxioms, Fin.snoc_last, map_mul]
        rw [eval_secp256k1CurvePoly2_zero hk_icc.1 (by omega), mul_zero]
      rw [hpart1, add_zero, hcurve0, add_zero] at h1
      rw [map_sum]
      refine Eq.trans ?_ h1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [splitCurveAxioms, Fin.append_left]

/-- Nullstellensatz curve-ideal certifier for private-key bit `j : Fin 256` on `S`. -/
abbrev Secp256k1BitCertifier (j : Fin 256) (S : Finset ℕ) : Type :=
  Secp256k1NSCertifier (keyBit j) S

/-- Nullstellensatz curve-ideal certifier for Goldreich–Levin inner product `glBit r` on `S`. -/
abbrev Secp256k1GLCertifier (r : Fin 256 → Bool) (S : Finset ℕ) : Type :=
  Secp256k1NSCertifier (glBit r) S

/-! ### 4b. Unconditional Exponential Nullstellensatz Floors for All 256 Bits & All `2^256 - 1` GL Masks -/

/-- **All-256-Bits Exact Nullstellensatz Certification Floor on Bitcoin's `secp256k1`:**
For EVERY private-key bit `j : Fin 256` (including negation-invariant bit `1` and MSB `255`),
EVERY Nullstellensatz curve-ideal separator / certifier over `𝔽_p[X, Y]` requires
**`2 ^ 252 < cert.degree`**! -/
theorem secp256k1_all_bits_ns_cert_degree_gt_2pow252 (j : Fin 256)
    (cert : Secp256k1BitCertifier j (Finset.Icc 1 (n - 1))) :
    2 ^ 252 < cert.degree := by
  obtain ⟨hdeg, hmatch⟩ := cert.interpolant_spec (Finset.Subset.refl _)
  have hgt := secp256k1_all_bits_exact_poly_degree j cert.interpolant 0 1 zero_ne_one
    fun k hk1 hkn => hmatch k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
  exact lt_of_lt_of_le hgt hdeg

/-- Explicit specialization of `secp256k1_all_bits_ns_cert_degree_gt_2pow252` to negation-invariant
private-key bit `1`: **`2 ^ 252 < cert.degree`**. -/
theorem secp256k1_bit1_ns_cert_degree_gt_2pow252
    (cert : Secp256k1BitCertifier ⟨1, by decide⟩ (Finset.Icc 1 (n - 1))) :
    2 ^ 252 < cert.degree :=
  secp256k1_all_bits_ns_cert_degree_gt_2pow252 ⟨1, by decide⟩ cert

/-- Explicit specialization of `secp256k1_all_bits_ns_cert_degree_gt_2pow252` to MSB `255`:
**`2 ^ 252 < cert.degree`**. -/
theorem secp256k1_bit255_ns_cert_degree_gt_2pow252
    (cert : Secp256k1BitCertifier ⟨255, by decide⟩ (Finset.Icc 1 (n - 1))) :
    2 ^ 252 < cert.degree :=
  secp256k1_all_bits_ns_cert_degree_gt_2pow252 ⟨255, by decide⟩ cert

/-- **All-256-Bits Tiny-Advantage (`1/2 + 2^-64`) Nullstellensatz Certification Floor:**
Even certifying private-key bit `j : Fin 256` on a `1/2 + 2^-64` subset `S ⊆ Icc 1 (n - 1)`
(`(n - 1) / 2 + 2 ^ 191 ≤ S.card`) requires **`2 ^ 188 < cert.degree`**! -/
theorem secp256k1_all_bits_tiny_adv_ns_cert_degree_gt_2pow188 (j : Fin 256)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card)
    (cert : Secp256k1BitCertifier j S) :
    2 ^ 188 < cert.degree := by
  obtain ⟨hdeg, hmatch⟩ := cert.interpolant_spec hS_sub
  have hgt := secp256k1_all_bits_tiny_adv_poly_degree j cert.interpolant 0 1 zero_ne_one
    S hS_sub hmatch hadv
  exact lt_of_lt_of_le hgt hdeg

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Exact Nullstellensatz Certification Floor:**
For EVERY nonzero 256-bit mask `r : Fin 256 → Bool` (`∃ i, r i = true`), exact algebraic
Nullstellensatz certification over `𝔽_p[X, Y]` requires **`2 ^ 251 < cert.degree`**! -/
theorem secp256k1_gl_inner_prod_ns_cert_degree_gt_2pow251 (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (cert : Secp256k1GLCertifier r (Finset.Icc 1 (n - 1))) :
    2 ^ 251 < cert.degree := by
  obtain ⟨hdeg, hmatch⟩ := cert.interpolant_spec (Finset.Subset.refl _)
  have hgt := secp256k1_gl_inner_prod_exact_poly_degree r hr cert.interpolant 0 1 zero_ne_one
    fun k hk1 hkn => hmatch k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
  exact lt_of_lt_of_le hgt hdeg

/-- **All `2^256 - 1` Goldreich–Levin Inner Products Tiny-Advantage (`1/2 + 2^-64`) Nullstellensatz
Certification Floor:**
For EVERY nonzero mask `r`, certifying `glBit r` on a `1/2 + 2^-64` subset `S ⊆ Icc 1 (n - 1)`
requires **`2 ^ 187 < cert.degree`**! -/
theorem secp256k1_gl_inner_prod_tiny_adv_ns_cert_degree_gt_2pow187 (r : Fin 256 → Bool)
    (hr : ∃ i : Fin 256, r i = true)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card)
    (cert : Secp256k1GLCertifier r S) :
    2 ^ 187 < cert.degree := by
  obtain ⟨hdeg, hmatch⟩ := cert.interpolant_spec hS_sub
  have hgt := secp256k1_gl_inner_prod_tiny_adv_poly_degree r hr cert.interpolant 0 1 zero_ne_one
    S hS_sub hmatch hadv
  exact lt_of_lt_of_le hgt hdeg

/-! ### 4c. Rabinowitsch Curve-Equation `PC` & `NS` ECDLP Refutation Floors on `secp256k1` -/

/-- Embed `𝔽_p[X, Y]` into `𝔽_p[X, Y, Z]` (leaving the Rabinowitsch variable `Z = X 2` fresh). -/
noncomputable def lift23 :
    MvPolynomial (Fin 2) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin 3) (ZMod p) :=
  MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3))

private theorem eval_lift23 (P : MvPolynomial (Fin 2) (ZMod p)) (x y z : ZMod p) :
    MvPolynomial.eval ![x, y, z] (lift23 P) = MvPolynomial.eval ![x, y] P := by
  unfold lift23
  rw [MvPolynomial.eval_rename]
  have hfun : (![x, y, z] ∘ Fin.castLE (by decide : 2 ≤ 3)) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hfun]

/-- The Rabinowitsch `secp256k1` ECDLP error-refutation axiom system in `(X, Y, Z)` for candidate
polynomial `P ∈ 𝔽_p[X, Y]` and scalar `k`:
* `0`: `X - ptX k`
* `1`: `Y - ptY k`
* `2`: `Y² - X³ - 7` (the `secp256k1` curve equation)
* `3`: `Z * (P(X, Y) - k) - 1` (Rabinowitsch witness asserting `P(X, Y) ≠ k`).
Refuting this system in `PC` (or `NS`) certifies `P(ptX k, ptY k) = k`. -/
noncomputable def secp256k1DlogErrorAxioms (P : MvPolynomial (Fin 2) (ZMod p)) (k : ℕ) :
    Fin 4 → MvPolynomial (Fin 3) (ZMod p) :=
  ![MvPolynomial.X 0 - MvPolynomial.C (ptX k),
    MvPolynomial.X 1 - MvPolynomial.C (ptY k),
    MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C 7,
    MvPolynomial.X 2 * (lift23 P - MvPolynomial.C (k : ZMod p)) - 1]

private theorem pc_dlogError_implies_eval {P : MvPolynomial (Fin 2) (ZMod p)} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n)
    (pf : PCProof (ZMod p) 3 (secp256k1DlogErrorAxioms P k)) :
    PolyMatchesAt P k := by
  by_contra hne
  unfold PolyMatchesAt at hne
  have hsub_ne : MvPolynomial.eval ![ptX k, ptY k] P - (k : ZMod p) ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
  let x : Fin 3 → ZMod p :=
    ![ptX k, ptY k, (MvPolynomial.eval ![ptX k, ptY k] P - (k : ZMod p))⁻¹]
  refine pc_sound pf x fun i => ?_
  fin_cases i
  · change MvPolynomial.eval x (MvPolynomial.X 0 - MvPolynomial.C (ptX k)) = 0
    simp [x]
  · change MvPolynomial.eval x (MvPolynomial.X 1 - MvPolynomial.C (ptY k)) = 0
    simp [x]
  · change MvPolynomial.eval x (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C 7) = 0
    simp only [x, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hcurve
  · change MvPolynomial.eval x
      (MvPolynomial.X 2 * (lift23 P - MvPolynomial.C (k : ZMod p)) - 1) = 0
    simp only [x, map_sub, map_mul, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C,
      eval_lift23, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [inv_mul_cancel₀ hsub_ne, sub_self]

private theorem totalDegree_rabinowitsch_ge {P : MvPolynomial (Fin 2) (ZMod p)} (k : ℕ)
    (hP_pos : 1 ≤ P.totalDegree) :
    P.totalDegree + 1 ≤
      (MvPolynomial.X 2 * (lift23 P - MvPolynomial.C (k : ZMod p)) - 1).totalDegree := by
  have hP_ne : P ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hP_pos; omega
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image P.support (fun s => s.sum fun _ e => e) hne
  have ha_deg : a.sum (fun _ e => e) = P.totalDegree := by
    apply le_antisymm (MvPolynomial.le_totalDegree ha_mem)
    unfold MvPolynomial.totalDegree
    exact Finset.sup_le ha_max
  let emb : Fin 2 ↪ Fin 3 := ⟨Fin.castLE (by decide), Fin.castLE_injective _⟩
  let a' : Fin 3 →₀ ℕ := a.mapDomain emb
  let c : Fin 3 →₀ ℕ := Finsupp.single 2 1 + a'
  have ha'_2 : a' 2 = 0 := by
    change (a.mapDomain emb) 2 = 0
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, hi⟩
    fin_cases i <;> simp [emb] at hi
  have hc_2 : c 2 = 1 := by simp [c, ha'_2]
  have hc_ne0 : c ≠ 0 := fun h => by have := congrArg (fun τ : Fin 3 →₀ ℕ => τ 2) h; simp [hc_2] at this
  have ha'_ne0 : a' ≠ 0 := by
    intro h0
    have hdeg0 : a'.sum (fun _ e => e) = 0 := by rw [h0]; simp
    have hdeg_eq : a'.sum (fun _ e => e) = a.sum (fun _ e => e) :=
      Finsupp.sum_mapDomain_index_inj emb.injective
    omega
  have hcoeff : (MvPolynomial.X 2 * (lift23 P - MvPolynomial.C (k : ZMod p)) - 1).coeff c =
      P.coeff a := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
    simp only [hc_ne0.symm, ↓reduceIte, sub_zero]
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    have hle_c : Finsupp.single 2 1 ≤ c := by simp [c]
    simp only [hle_c, ↓reduceIte]
    have hsub : c - Finsupp.single 2 1 = a' := by
      ext j; simp [c]
    rw [hsub, MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
    simp only [ha'_ne0.symm, ↓reduceIte, sub_zero, one_mul]
    unfold lift23
    exact MvPolynomial.coeff_rename_mapDomain emb emb.injective P a
  have hc_mem : c ∈ (MvPolynomial.X 2 * (lift23 P - MvPolynomial.C (k : ZMod p)) - 1).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact MvPolynomial.mem_support_iff.mp ha_mem
  have hc_deg : c.sum (fun _ e => e) = P.totalDegree + 1 := by
    dsimp only [c]
    rw [finsupp_sum_add_deg, Finsupp.sum_single_index rfl,
      Finsupp.sum_mapDomain_index_inj emb.injective, ha_deg, Nat.add_comm]
  rw [← hc_deg]
  exact MvPolynomial.le_totalDegree hc_mem

private theorem pc_dlogError_uses_rabinowitsch {P : MvPolynomial (Fin 2) (ZMod p)} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n)
    (pf : PCProof (ZMod p) 3 (secp256k1DlogErrorAxioms P k)) :
    secp256k1DlogErrorAxioms P k 3 ∈ pf.lines := by
  by_contra hnot
  obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
  let x₀ : Fin 3 → ZMod p := ![ptX k, ptY k, 0]
  have hall0 : ∀ (idx : ℕ) (hidx : idx < pf.lines.length),
      MvPolynomial.eval x₀ pf.lines[idx] = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      rcases pf.valid idx hidx with
        ⟨i, hp⟩ | ⟨a, b, j, l, hj, hl, hj_lt, hl_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
      · rw [hp]
        fin_cases i
        · change MvPolynomial.eval x₀ (MvPolynomial.X 0 - MvPolynomial.C (ptX k)) = 0
          simp [x₀]
        · change MvPolynomial.eval x₀ (MvPolynomial.X 1 - MvPolynomial.C (ptY k)) = 0
          simp [x₀]
        · change MvPolynomial.eval x₀
            (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C 7) = 0
          simp only [x₀, map_sub, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination hcurve
        · exfalso
          exact hnot (hp ▸ List.getElem_mem hidx)
      · rw [hp, map_add, map_mul, map_mul, ih j hj hj_lt, ih l hl hl_lt]; ring
      · rw [hp, map_mul, ih j hj hj_lt, mul_zero]
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp pf.one_mem_lines
  have h0 := hall0 idx hidx
  rw [hget, map_one] at h0
  exact one_ne_zero h0

/-- **Unconditional Exponential `secp256k1` ECDLP Polynomial Calculus Refutation Floor
(`secp256k1_dlog_pc_refutation_degree_gt_2pow251`):**
If a candidate polynomial `P ∈ 𝔽_p[X, Y]` is certified across `{1, ..., n - 1}` by `PCProof`
refutations of the Rabinowitsch curve-equation error system `secp256k1DlogErrorAxioms P k`
(containing `Y² - X³ - 7`), then EVERY refutation `pf k` has degree **`2 ^ 251 < (pf k).degree`**! -/
theorem secp256k1_dlog_pc_refutation_degree_gt_2pow251
    (P : MvPolynomial (Fin 2) (ZMod p))
    (pf : ∀ k : ℕ, 1 ≤ k → k < n → PCProof (ZMod p) 3 (secp256k1DlogErrorAxioms P k)) :
    ∀ k : ℕ, ∀ (hk1 : 1 ≤ k) (hkn : k < n), 2 ^ 251 < (pf k hk1 hkn).degree := by
  have hmatch : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesAt P k :=
    fun k hk1 hkn => pc_dlogError_implies_eval hk1 hkn (pf k hk1 hkn)
  have hP_gt : 2 ^ 251 < P.totalDegree := secp256k1_exact_poly_degree_gt_2pow251 P hmatch
  intro k hk1 hkn
  have hmem := pc_dlogError_uses_rabinowitsch hk1 hkn (pf k hk1 hkn)
  have hle_deg : (MvPolynomial.X 2 * (lift23 P - MvPolynomial.C (k : ZMod p)) - 1).totalDegree ≤
      (pf k hk1 hkn).degree := (pf k hk1 hkn).line_totalDegree_le hmem
  have hrab := totalDegree_rabinowitsch_ge k (P := P) (by omega)
  omega

/-- **Unconditional Exponential `secp256k1` ECDLP Nullstellensatz Refutation Floor
(`secp256k1_dlog_ns_refutation_degree_gt_2pow251`):**
Immediate corollary via `ns_to_pc`: any `NSProof` family certifying `P` across `{1, ..., n - 1}`
via `secp256k1DlogErrorAxioms P k` (with curve equation `Y² - X³ - 7`) requires
**`2 ^ 251 < (pf k).degree`**! -/
theorem secp256k1_dlog_ns_refutation_degree_gt_2pow251
    (P : MvPolynomial (Fin 2) (ZMod p))
    (pf : ∀ k : ℕ, 1 ≤ k → k < n → NSProof (ZMod p) 3 (secp256k1DlogErrorAxioms P k)) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n), 2 ^ 251 < (pf k hk1 hkn).degree := by
  have hpc : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
      ∃ pc : PCProof (ZMod p) 3 (secp256k1DlogErrorAxioms P k),
        pc.degree ≤ (pf k hk1 hkn).degree :=
    fun k hk1 hkn => ns_to_pc (pf k hk1 hkn)
  intro k hk1 hkn
  have hgt := secp256k1_dlog_pc_refutation_degree_gt_2pow251 P
    (fun j hj1 hjn => (hpc j hj1 hjn).choose) k hk1 hkn
  exact lt_of_lt_of_le hgt (hpc k hk1 hkn).choose_spec

end RhoFloor.ProofComplexityFloor
