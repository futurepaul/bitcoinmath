module

public import RhoFloor.Secp256k1
public import RhoFloor.AlgebraicFloor
public import RhoFloor.RationalFloor
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Fintype.Pi

/-!
# Bitcoin ECDH (`CDH` & `DDH`) Security Floors on `secp256k1`

This module seals Bitcoin's elliptic-curve Diffie–Hellman key-exchange surface — used across
**BIP-324** (v2 encrypted P2P transport), **BIP-352** (Silent Payments), and **Lightning** onion
routing — from **both** sides, completely machine-checked in Lean 4 with **zero `sorry`s**:

## Part 1 — Shoup / Maurer Generic Group Model `CDH` & `DDH` Lower Bounds on `Secp256k1.Subgroup`

1. **Tight Algebraic Equivalence `CDH ↔ Square-CDH` (`polarization_identity`, `cdh_iff_square_cdh`,
   `secp256k1_cdh_iff_square_cdh`):**
   On any prime-order group `G` (`N ≠ 2`) and specifically on Bitcoin's `Secp256k1.Subgroup`,
   `Square-CDH` (`k • G ↦ k² • G`) and `CDH` (`(a • G, b • G) ↦ (a * b) • G`) are tightly
   equivalent via the polarization identity
   `(a * b) • G = 2⁻¹ • ((a + b)² • G - a² • G - b² • G)` (1 call / 3 calls).

2. **Multivariate Schwartz–Zippel over `ZMod N` (`schwartz_zippel`, `schwartz_zippel_fin2`,
   `schwartz_zippel_fin3`):**
   Proved cleanly by induction on the number of variables via `MvPolynomial.finSuccEquiv`:
   every nonzero `P : MvPolynomial (Fin (m + 1)) (ZMod N)` has at most `P.totalDegree * N ^ m`
   roots in `(ZMod N)^(m + 1)`. In particular, nonzero degree-`≤ 2` polynomials vanish on at most
   `2 * N` pairs in `(ZMod N)²` and at most `2 * N²` triples in `(ZMod N)³`.

3. **Unlabeled Symbolic Handle GGM `CDH` Lower Bound (`GenericCDHAdv`, `ggm_cdh_bound`,
   `secp256k1_ggm_cdh_bound`, `secp256k1_ggm_cdh_half_gt_2pow127`,
   `secp256k1_ggm_cdh_half_gt_2pow126`):**
   Any adaptive `q`-query generic adversary starting from handles `[1, a, b]` (encoding
   `G, a • G, b • G`) with full handle-equality oracle access wins `CDH` on at most
   `((q + 3).choose 2 + 2) * N` pairs `(a, b) ∈ (ZMod N)²`. On Bitcoin's `secp256k1`, achieving
   `Pr[win] ≥ 1/2` requires **`2 ^ 127 < q`** (hence **`2 ^ 126 < q`**).

4. **Unlabeled Symbolic Handle GGM `DDH` Lower Bound (`GenericDDHAdv`, `ggm_ddh_bound`,
   `secp256k1_ggm_ddh_bound`, `secp256k1_ggm_ddh_half_gt_2pow127`,
   `secp256k1_ggm_ddh_half_gt_2pow126`):**
   Any adaptive `q`-query generic distinguisher starting from handles `[1, a, b, z]` (with `z = a*b`
   in the real world and uniform `z = c` in the random world) has distinguishing gap
   `|N * realCount - randCount| ≤ 2 * (q + 4).choose 2 * N²`. On Bitcoin's `secp256k1`, achieving
   `DDH` advantage `≥ 1/2` requires **`2 ^ 127 < q`** (hence **`2 ^ 126 < q`**).

## Part 2 — Non-Generic Smooth-Algebra Exponential Degree & Depth Floor for Square-CDH (`x(k•G) ↦ x(k²•G)`)

Removing the Generic Group Model blindfold completely and working directly on the raw affine
coordinates `(x, y) ∈ 𝔽_p × 𝔽_p` of `y² = x³ + 7`:

1. **Exact Homogeneous Doubling & Quadrupling (`dblNum`, `dblDen`, `quadNum`, `quadDen`,
   `ptX_two_mul`, `isCoprime_dblNum_dblDen`, `max_natDegree_dbl_eq`, `max_natDegree_quad_eq`):**
   Using three explicit `ring` Bézout identities (`-252 A B⁴`, `28 B⁷`, `A⁷`), the doubling map
   `(A, B) ↦ (A⁴ - 56 A B³, 4 B (A³ + 7 B³))` preserves coprimality and **exactly quadruples**
   `max deg A deg B`; iterating it twice (`x(P) ↦ x(4P)`) preserves coprimality and **exactly
   multiplies `max deg A deg B` by 16**.

2. **Degree-Mismatch Non-Vanishing (`squareCDH_obstruction_ne_zero`):**
   Any rational candidate `R(X) = A(X) / B(X)` of degree `d ≥ 1` has `R(φ₂(X))` of degree `≤ 4d`
   whereas `φ₄(R(X))` is coprime of exact degree `16d`, forcing the functional-equation obstruction
   `R(φ₂(X)) - φ₄(R(X))` to be **identically nonzero** of degree `≤ 20d`.

3. **Unconditional Exponential Rational Degree & Depth Floors (`secp256k1_square_cdh_rat_bound`,
   `secp256k1_square_cdh_exact_rat_degree`, `secp256k1_square_cdh_three_quarters_rat_degree`,
   `secp256k1_square_cdh_exact_bivar_rat_degree`, `secp256k1_square_cdh_exact_rat_depth_ge_249`):**
   - Any univariate rational function `A(X) / B(X)` matching `x(k² • G)` on a set `S ⊆ {1, ..., n-1}`
     with `M` doubling pairs satisfies **`M ≤ 40 * max deg A deg B + 4`**.
   - Exact univariate Square-CDH forces **`2 ^ 249 < max A.natDegree B.natDegree`**; even
     `3/4`-accuracy forces **`2 ^ 248 < max A.natDegree B.natDegree`**.
   - Via curve-conjugate symmetrization `(R(x, y) + R(x, -y)) / 2` (exact degree `≤ 3 * max deg P deg Q`),
     any bivariate rational function `P(X, Y) / Q(X, Y)` computing exact Square-CDH satisfies
     **`2 ^ 248 < max P.totalDegree Q.totalDegree`** (hence `> 2 ^ 247`), and every fan-in-2
     arithmetic circuit **with field division (`/`) gates** (`RatArithCircuit`) computing exact
     Bitcoin Square-CDH must have **`249 ≤ C.depth`** (and **`249 ≤ C.depth`** even at `7/8`
     accuracy).
-/

@[expose] public section

namespace RhoFloor.CDHFloor

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.RationalFloor
open scoped Polynomial

/-! # Part 1: Shoup / Maurer Generic Group Model `CDH` & `DDH` Lower Bounds -/

/-! ## 1.1 Algebraic Equivalence `CDH ↔ Square-CDH` (Polarization Identity) -/

/-- A Computational Diffie–Hellman (`CDH`) solver in an additive prime-order group `G`
(`Module (ZMod N) G`) with base generator `g`: maps `(a • g, b • g)` to `(a * b) • g`. -/
def IsCDHSolver {N : ℕ} [Fact N.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod N) G]
    (g : G) (f : G → G → G) : Prop :=
  ∀ a b : ZMod N, f (a • g) (b • g) = (a * b) • g

/-- A Square Computational Diffie–Hellman (`Square-CDH`) solver in `G`: maps `k • g` to `k² • g`. -/
def IsSquareCDHSolver {N : ℕ} [Fact N.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod N) G]
    (g : G) (s : G → G) : Prop :=
  ∀ k : ZMod N, s (k • g) = (k ^ 2) • g

/-- Reduction `Square-CDH ≤₁ CDH`: square a group element by calling `CDH` on `(P, P)`. -/
def squareCDHOfCDH {G : Type*} (f : G → G → G) : G → G :=
  fun P => f P P

/-- Reduction `CDH ≤₃ Square-CDH` via polarization:
`(a * b) • g = 2⁻¹ • ((a + b)² • g - a² • g - b² • g)`. -/
def cdhOfSquareCDH {N : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod N) G]
    (s : G → G) : G → G → G :=
  fun P Q => (2 : ZMod N)⁻¹ • (s (P + Q) - s P - s Q)

/-- Prime-order helper: `(2 : ZMod N) ≠ 0` whenever `N` is an odd prime (`N ≠ 2`). -/
theorem two_ne_zero_of_prime_ne_two {N : ℕ} [hp : Fact N.Prime] (hN2 : N ≠ 2) :
    (2 : ZMod N) ≠ 0 := by
  intro h
  have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact hp.out.ne_one h1
  · exact hN2 h2

/-- **Polarization identity** in any `ZMod N`-module:
`2 • ((a * b) • g) = (a + b)² • g - a² • g - b² • g`. -/
theorem polarization_identity {N : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod N) G]
    (g : G) (a b : ZMod N) :
    (2 : ZMod N) • ((a * b) • g) = (a + b) ^ 2 • g - a ^ 2 • g - b ^ 2 • g := by
  rw [smul_smul, ← sub_smul, ← sub_smul]
  congr 1
  ring

/-- **Inverted polarization identity** in any prime-order group with `N ≠ 2`:
`(a * b) • g = 2⁻¹ • ((a + b)² • g - a² • g - b² • g)`. -/
theorem polarization_identity_inv {N : ℕ} [Fact N.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod N) G] (hN2 : N ≠ 2) (g : G) (a b : ZMod N) :
    (a * b) • g = (2 : ZMod N)⁻¹ • ((a + b) ^ 2 • g - a ^ 2 • g - b ^ 2 • g) := by
  rw [← polarization_identity g a b, smul_smul, inv_mul_cancel₀ (two_ne_zero_of_prime_ne_two hN2),
    one_smul]

/-- Pointwise `CDH → Square-CDH` reduction (1 oracle call). -/
theorem isSquareCDHSolver_of_isCDHSolver {N : ℕ} [Fact N.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod N) G] {g : G} {f : G → G → G} (hf : IsCDHSolver (N := N) g f) :
    IsSquareCDHSolver (N := N) g (squareCDHOfCDH f) := by
  intro k
  simp only [squareCDHOfCDH, hf k k, sq]

/-- Pointwise `Square-CDH → CDH` reduction (3 oracle calls) whenever `N ≠ 2`. -/
theorem isCDHSolver_of_isSquareCDHSolver {N : ℕ} [Fact N.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod N) G] (hN2 : N ≠ 2) {g : G} {s : G → G}
    (hs : IsSquareCDHSolver (N := N) g s) :
    IsCDHSolver (N := N) g (cdhOfSquareCDH (N := N) s) := by
  intro a b
  simp only [cdhOfSquareCDH, ← add_smul, hs (a + b), hs a, hs b]
  exact (polarization_identity_inv hN2 g a b).symm

/-- **Tight algebraic equivalence `CDH ↔ Square-CDH`** on any prime-order group with `N ≠ 2`. -/
theorem cdh_iff_square_cdh {N : ℕ} [Fact N.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod N) G] (hN2 : N ≠ 2) (g : G) :
    (∃ f : G → G → G, IsCDHSolver (N := N) g f) ↔
    (∃ s : G → G, IsSquareCDHSolver (N := N) g s) :=
  ⟨fun ⟨f, hf⟩ => ⟨squareCDHOfCDH f, isSquareCDHSolver_of_isCDHSolver hf⟩,
   fun ⟨s, hs⟩ => ⟨cdhOfSquareCDH (N := N) s, isCDHSolver_of_isSquareCDHSolver hN2 hs⟩⟩

private theorem secp_n_ne_two : n ≠ 2 := by decide

/-- Polarization identity specialized to Bitcoin's `Secp256k1.Subgroup`. -/
theorem secp256k1_polarization_identity (a b : ZMod n) :
    (a * b) • gen = (2 : ZMod n)⁻¹ • ((a + b) ^ 2 • gen - a ^ 2 • gen - b ^ 2 • gen) :=
  polarization_identity_inv secp_n_ne_two gen a b

/-- **`CDH ↔ Square-CDH` equivalence on Bitcoin's `Secp256k1.Subgroup`.** -/
theorem secp256k1_cdh_iff_square_cdh :
    (∃ f : Subgroup → Subgroup → Subgroup, IsCDHSolver (N := n) gen f) ↔
    (∃ s : Subgroup → Subgroup, IsSquareCDHSolver (N := n) gen s) :=
  cdh_iff_square_cdh secp_n_ne_two gen

/-! ## 1.2 Multivariate Schwartz–Zippel over `ZMod N` (`N` prime) -/

/-- Univariate root-count bound over `ZMod N` (`N` prime): a nonzero polynomial `R` has at most
`R.natDegree` roots in `ZMod N`. -/
private theorem card_roots_univ_le {N : ℕ} [Fact N.Prime] (R : (ZMod N)[X]) (hR : R ≠ 0) :
    (Finset.univ.filter fun a : ZMod N => R.eval a = 0).card ≤ R.natDegree := by
  have hsub : (Finset.univ.filter fun a : ZMod N => R.eval a = 0) ⊆ R.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR]
    exact ha.2
  calc (Finset.univ.filter fun a : ZMod N => R.eval a = 0).card
      ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    _ ≤ R.natDegree := Polynomial.card_roots' R

/-- Degree decomposition for `MvPolynomial.finSuccEquiv`: for any `P` and `i` with
`(finSuccEquiv P).coeff i ≠ 0`, `i + ((finSuccEquiv P).coeff i).totalDegree ≤ P.totalDegree`. -/
private theorem add_totalDegree_finSuccEquiv_coeff_le {N m : ℕ} [Fact N.Prime]
    (P : MvPolynomial (Fin (m + 1)) (ZMod N)) (i : ℕ)
    (hcoeff : ((MvPolynomial.finSuccEquiv (ZMod N) m P).coeff i) ≠ 0) :
    i + ((MvPolynomial.finSuccEquiv (ZMod N) m P).coeff i).totalDegree ≤ P.totalDegree := by
  set L := (MvPolynomial.finSuccEquiv (ZMod N) m P).coeff i
  have hmem : ∀ s ∈ L.support, i + s.sum (fun _ e => e) ≤ P.totalDegree := by
    intro s hs
    have hLne : L.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hPne : P.coeff (Finsupp.cons i s) ≠ 0 := by
      rwa [← MvPolynomial.finSuccEquiv_coeff_coeff s P i]
    have hPsupp : Finsupp.cons i s ∈ P.support := MvPolynomial.mem_support_iff.mpr hPne
    have hle := MvPolynomial.le_totalDegree hPsupp
    have hsum : (Finsupp.cons i s).sum (fun _ e => e) = i + s.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_succ]
      simp [Finsupp.cons_zero, Finsupp.cons_succ]
    omega
  have hne : L.support.Nonempty := MvPolynomial.support_nonempty.mpr hcoeff
  obtain ⟨s₀, hs₀⟩ := hne
  have hi_le : i ≤ P.totalDegree := le_trans (Nat.le_add_right i _) (hmem s₀ hs₀)
  have hdeg_le : L.totalDegree ≤ P.totalDegree - i := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun s hs => ?_
    have := hmem s hs
    omega
  omega

/-- Inductive Schwartz–Zippel lemma over `ZMod N` (`N` prime), scaled by `N` so that `m = 0`
serves directly as the base case. -/
theorem schwartz_zippel_mul {N : ℕ} [hp : Fact N.Prime] :
    ∀ {m : ℕ} (P : MvPolynomial (Fin m) (ZMod N)), P ≠ 0 →
      N * (Finset.univ.filter fun x : Fin m → ZMod N => MvPolynomial.eval x P = 0).card ≤
        P.totalDegree * N ^ m
  | 0, P, hP => by
    have hcard : (Finset.univ.filter fun x : Fin 0 → ZMod N => MvPolynomial.eval x P = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      have hdeg0 : P.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp)
      have hC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0)
      have hc0 : P.coeff 0 ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hC
        exact hP hC
      rw [hC, MvPolynomial.eval_C]
      exact hc0
    rw [hcard, mul_zero]
    exact Nat.zero_le _
  | m + 1, P, hP => by
    set Q := MvPolynomial.finSuccEquiv (ZMod N) m P with hQ_def
    have hQne : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv (ZMod N) m).injective (by simpa [hQ_def] using h0))
    set d := Q.natDegree
    set L := Q.coeff d
    have hLne : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
    have hdeg_split : d + L.totalDegree ≤ P.totalDegree :=
      add_totalDegree_finSuccEquiv_coeff_le P d hLne
    -- Re-index `Fin (m + 1) → ZMod N` via `Fin.consEquiv` as `ZMod N × (Fin m → ZMod N)`.
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => ZMod N)
    have hbij :
        (Finset.univ.filter fun x : Fin (m + 1) → ZMod N => MvPolynomial.eval x P = 0).card =
        (Finset.univ.filter fun p : ZMod N × (Fin m → ZMod N) =>
          MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).card := by
      refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : Fin.cons (e.symm x).1 (e.symm x).2 = x := e.apply_symm_apply x
        rw [heq]
        exact hx.2
      · intro x₁ _ x₂ _ h
        exact e.symm.injective h
      · intro p hp
        rw [Finset.mem_filter] at hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hp.2⟩
    -- Partition roots `(y, s)` by whether the leading coefficient `L(s)` vanishes.
    set S₀ : Finset (Fin m → ZMod N) :=
      Finset.univ.filter fun s => MvPolynomial.eval s L = 0
    set S₁ : Finset (Fin m → ZMod N) :=
      Finset.univ.filter fun s => MvPolynomial.eval s L ≠ 0
    have hcount_le :
        (Finset.univ.filter fun p : ZMod N × (Fin m → ZMod N) =>
          MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).card ≤
        N * S₀.card + d * S₁.card := by
      -- Sum fibers over `s : Fin m → ZMod N`.
      have hfib :
          (Finset.univ.filter fun p : ZMod N × (Fin m → ZMod N) =>
            MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).card =
          ∑ s : Fin m → ZMod N,
            (Finset.univ.filter fun y : ZMod N => MvPolynomial.eval (Fin.cons y s) P = 0).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_filter]
      rw [hfib]
      have hsplit :
          (∑ s : Fin m → ZMod N,
            (Finset.univ.filter fun y : ZMod N => MvPolynomial.eval (Fin.cons y s) P = 0).card) =
          (∑ s ∈ S₀,
            (Finset.univ.filter fun y : ZMod N => MvPolynomial.eval (Fin.cons y s) P = 0).card) +
          (∑ s ∈ S₁,
            (Finset.univ.filter fun y : ZMod N => MvPolynomial.eval (Fin.cons y s) P = 0).card) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s : Fin m → ZMod N => MvPolynomial.eval s L = 0)]
      rw [hsplit]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ s ∈ S₀,
              (Finset.univ.filter fun y : ZMod N => MvPolynomial.eval (Fin.cons y s) P = 0).card
            ≤ ∑ _s ∈ S₀, N := by
              refine Finset.sum_le_sum fun s _ => ?_
              calc (Finset.univ.filter fun y : ZMod N => MvPolynomial.eval (Fin.cons y s) P = 0).card
                  ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_filter_le _ _
                _ = N := ZMod.card N
          _ = N * S₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · calc ∑ s ∈ S₁,
              (Finset.univ.filter fun y : ZMod N => MvPolynomial.eval (Fin.cons y s) P = 0).card
            ≤ ∑ _s ∈ S₁, d := by
              refine Finset.sum_le_sum fun s hs => ?_
              rw [Finset.mem_filter] at hs
              set R : (ZMod N)[X] := Q.map (MvPolynomial.eval s)
              have hRne : R ≠ 0 := by
                intro hR0
                have hc : R.coeff d = 0 := by rw [hR0, Polynomial.coeff_zero]
                rw [Polynomial.coeff_map] at hc
                exact hs.2 hc
              have hRdeg : R.natDegree ≤ d := Polynomial.natDegree_map_le
              have heval : ∀ y : ZMod N,
                  MvPolynomial.eval (Fin.cons y s) P = R.eval y := fun y =>
                MvPolynomial.eval_eq_eval_mv_eval' s y P
              simp_rw [heval]
              exact le_trans (card_roots_univ_le R hRne) hRdeg
          _ = d * S₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    -- Apply induction hypothesis to `L ≠ 0` and bound `S₁.card ≤ N ^ m`.
    have hIH : N * S₀.card ≤ L.totalDegree * N ^ m := schwartz_zippel_mul L hLne
    have hS₁ : S₁.card ≤ N ^ m := by
      calc S₁.card ≤ (Finset.univ : Finset (Fin m → ZMod N)).card := Finset.card_filter_le _ _
        _ = Fintype.card (Fin m → ZMod N) := Finset.card_univ
        _ = N ^ m := by simp [ZMod.card]
    have hcard_le :
        (Finset.univ.filter fun x : Fin (m + 1) → ZMod N => MvPolynomial.eval x P = 0).card ≤
        P.totalDegree * N ^ m := by
      rw [hbij]
      calc (Finset.univ.filter fun p : ZMod N × (Fin m → ZMod N) =>
              MvPolynomial.eval (Fin.cons p.1 p.2) P = 0).card
          ≤ N * S₀.card + d * S₁.card := hcount_le
        _ ≤ L.totalDegree * N ^ m + d * N ^ m :=
            Nat.add_le_add hIH (Nat.mul_le_mul_left d hS₁)
        _ = (d + L.totalDegree) * N ^ m := by ring
        _ ≤ P.totalDegree * N ^ m := Nat.mul_le_mul_right _ hdeg_split
    calc N * (Finset.univ.filter fun x : Fin (m + 1) → ZMod N => MvPolynomial.eval x P = 0).card
        ≤ N * (P.totalDegree * N ^ m) := Nat.mul_le_mul_left N hcard_le
      _ = P.totalDegree * N ^ (m + 1) := by rw [pow_succ]; ring

/-- **Multivariate Schwartz–Zippel Theorem over `ZMod N` (`N` prime):**
Any nonzero polynomial `P : MvPolynomial (Fin (m + 1)) (ZMod N)` has at most
`P.totalDegree * N ^ m` roots in `(ZMod N)^(m + 1)`. -/
theorem schwartz_zippel {N m : ℕ} [hp : Fact N.Prime]
    (P : MvPolynomial (Fin (m + 1)) (ZMod N)) (hP : P ≠ 0) :
    (Finset.univ.filter fun x : Fin (m + 1) → ZMod N => MvPolynomial.eval x P = 0).card ≤
      P.totalDegree * N ^ m := by
  have hmul := schwartz_zippel_mul P hP
  have hNpos : 0 < N := hp.out.pos
  have hpow : P.totalDegree * N ^ (m + 1) = N * (P.totalDegree * N ^ m) := by
    rw [pow_succ]; ring
  rw [hpow] at hmul
  exact Nat.le_of_mul_le_mul_left hmul hNpos

private theorem card_roots_fin2_eq {N : ℕ} [NeZero N] (P : MvPolynomial (Fin 2) (ZMod N)) :
    (Finset.univ.filter fun ab : ZMod N × ZMod N => MvPolynomial.eval ![ab.1, ab.2] P = 0).card =
    (Finset.univ.filter fun x : Fin 2 → ZMod N => MvPolynomial.eval x P = 0).card := by
  refine Finset.card_bij (fun ab _ => ![ab.1, ab.2]) ?_ ?_ ?_
  · intro ab hab
    rw [Finset.mem_filter] at hab ⊢
    exact ⟨Finset.mem_univ _, hab.2⟩
  · intro ab₁ _ ab₂ _ h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨(x 0, x 1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : ![x 0, x 1] = x := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hx.2
    · ext i; fin_cases i <;> rfl

private theorem card_roots_fin3_eq {N : ℕ} [NeZero N] (P : MvPolynomial (Fin 3) (ZMod N)) :
    (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
      MvPolynomial.eval ![abc.1, abc.2.1, abc.2.2] P = 0).card =
    (Finset.univ.filter fun x : Fin 3 → ZMod N => MvPolynomial.eval x P = 0).card := by
  refine Finset.card_bij (fun abc _ => ![abc.1, abc.2.1, abc.2.2]) ?_ ?_ ?_
  · intro abc habc
    rw [Finset.mem_filter] at habc ⊢
    exact ⟨Finset.mem_univ _, habc.2⟩
  · intro abc₁ _ abc₂ _ h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨(x 0, x 1, x 2), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : ![x 0, x 1, x 2] = x := by
        ext i; fin_cases i <;> rfl
      rw [heq]; exact hx.2
    · ext i; fin_cases i <;> rfl

/-- **Bivariate Degree-2 Schwartz–Zippel over `ZMod N` (`N` prime):**
Any nonzero polynomial `P : MvPolynomial (Fin 2) (ZMod N)` of `totalDegree ≤ 2` has at most
`2 * N` roots `(a, b) ∈ (ZMod N)²`. -/
theorem schwartz_zippel_fin2 {N : ℕ} [Fact N.Prime]
    (P : MvPolynomial (Fin 2) (ZMod N)) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ 2) :
    (Finset.univ.filter fun ab : ZMod N × ZMod N => MvPolynomial.eval ![ab.1, ab.2] P = 0).card ≤
      2 * N := by
  rw [card_roots_fin2_eq]
  calc (Finset.univ.filter fun x : Fin 2 → ZMod N => MvPolynomial.eval x P = 0).card
      ≤ P.totalDegree * N ^ 1 := schwartz_zippel P hP
    _ ≤ 2 * N := by simpa using Nat.mul_le_mul_right N hdeg

/-- **Bivariate Degree-1 Schwartz–Zippel over `ZMod N` (`N` prime):**
Any nonzero affine polynomial `P : MvPolynomial (Fin 2) (ZMod N)` of `totalDegree ≤ 1` has at most
`N` roots `(a, b) ∈ (ZMod N)²`. -/
theorem schwartz_zippel_fin2_deg1 {N : ℕ} [Fact N.Prime]
    (P : MvPolynomial (Fin 2) (ZMod N)) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ 1) :
    (Finset.univ.filter fun ab : ZMod N × ZMod N => MvPolynomial.eval ![ab.1, ab.2] P = 0).card ≤
      N := by
  rw [card_roots_fin2_eq]
  calc (Finset.univ.filter fun x : Fin 2 → ZMod N => MvPolynomial.eval x P = 0).card
      ≤ P.totalDegree * N ^ 1 := schwartz_zippel P hP
    _ ≤ 1 * N := by simpa using Nat.mul_le_mul_right N hdeg
    _ = N := one_mul N

/-- **Trivariate Degree-2 Schwartz–Zippel over `ZMod N` (`N` prime):**
Any nonzero polynomial `P : MvPolynomial (Fin 3) (ZMod N)` of `totalDegree ≤ 2` has at most
`2 * N ^ 2` roots `(a, b, c) ∈ (ZMod N)³`. -/
theorem schwartz_zippel_fin3 {N : ℕ} [Fact N.Prime]
    (P : MvPolynomial (Fin 3) (ZMod N)) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ 2) :
    (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
      MvPolynomial.eval ![abc.1, abc.2.1, abc.2.2] P = 0).card ≤ 2 * N ^ 2 := by
  rw [card_roots_fin3_eq]
  calc (Finset.univ.filter fun x : Fin 3 → ZMod N => MvPolynomial.eval x P = 0).card
      ≤ P.totalDegree * N ^ 2 := schwartz_zippel P hP
    _ ≤ 2 * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hdeg

/-- **Trivariate Degree-1 Schwartz–Zippel over `ZMod N` (`N` prime):**
Any nonzero affine polynomial `P : MvPolynomial (Fin 3) (ZMod N)` of `totalDegree ≤ 1` has at most
`N ^ 2` roots `(a, b, c) ∈ (ZMod N)³`. -/
theorem schwartz_zippel_fin3_deg1 {N : ℕ} [Fact N.Prime]
    (P : MvPolynomial (Fin 3) (ZMod N)) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ 1) :
    (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
      MvPolynomial.eval ![abc.1, abc.2.1, abc.2.2] P = 0).card ≤ N ^ 2 := by
  rw [card_roots_fin3_eq]
  calc (Finset.univ.filter fun x : Fin 3 → ZMod N => MvPolynomial.eval x P = 0).card
      ≤ P.totalDegree * N ^ 2 := schwartz_zippel P hP
    _ ≤ 1 * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hdeg
    _ = N ^ 2 := one_mul (N ^ 2)

/-! ## 1.3 Symbolic Affine Handle Model & Collision-Free Coupling Lemma -/

/-- A formal affine linear form `const + ∑ i, lin i * X_i` in `u` unknowns over `ZMod N`. -/
@[ext]
structure AffineForm (N u : ℕ) where
  const : ZMod N
  lin : Fin u → ZMod N

instance {N u : ℕ} : DecidableEq (AffineForm N u) := fun f g =>
  if hc : f.const = g.const then
    if hl : f.lin = g.lin then
      isTrue (by cases f; cases g; subst hc; subst hl; rfl)
    else
      isFalse (fun h => hl (congrArg AffineForm.lin h))
  else
    isFalse (fun h => hc (congrArg AffineForm.const h))

namespace AffineForm

/-- Evaluate an affine form at a vector `x : Fin u → ZMod N`. -/
def eval {N u : ℕ} (f : AffineForm N u) (x : Fin u → ZMod N) : ZMod N :=
  f.const + ∑ i : Fin u, f.lin i * x i

/-- Constant affine form `c`. -/
def constForm {N u : ℕ} (c : ZMod N) : AffineForm N u :=
  ⟨c, 0⟩

/-- Coordinate variable affine form `X_i`. -/
def varForm {N u : ℕ} (i : Fin u) : AffineForm N u :=
  ⟨0, Pi.single i 1⟩

/-- Affine combination `c₀ + ∑ j, coeffs j * forms j`. -/
def comb {N u k : ℕ} (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
    (forms : Fin k → AffineForm N u) : AffineForm N u where
  const := c₀ + ∑ j : Fin k, coeffs j * (forms j).const
  lin := fun i => ∑ j : Fin k, coeffs j * (forms j).lin i

/-- Difference of two affine forms. -/
def sub {N u : ℕ} (f g : AffineForm N u) : AffineForm N u where
  const := f.const - g.const
  lin := fun i => f.lin i - g.lin i

@[simp]
theorem eval_constForm {N u : ℕ} (c : ZMod N) (x : Fin u → ZMod N) :
    (constForm c).eval x = c := by
  simp [eval, constForm]

@[simp]
theorem eval_varForm {N u : ℕ} (i : Fin u) (x : Fin u → ZMod N) :
    (varForm i).eval x = x i := by
  simp [eval, varForm, Pi.single_apply]

theorem eval_comb {N u k : ℕ} (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
    (forms : Fin k → AffineForm N u) (x : Fin u → ZMod N) :
    (comb c₀ coeffs forms).eval x = c₀ + ∑ j : Fin k, coeffs j * (forms j).eval x := by
  unfold eval comb
  simp only [Finset.sum_mul, Finset.mul_sum, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hterm : ∀ j : Fin k, ∑ i : Fin u, coeffs j * (forms j).lin i * x i =
      ∑ i : Fin u, coeffs j * ((forms j).lin i * x i) := fun j =>
    Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp_rw [hterm]
  ring

theorem eval_sub {N u : ℕ} (f g : AffineForm N u) (x : Fin u → ZMod N) :
    (f.sub g).eval x = f.eval x - g.eval x := by
  unfold eval sub
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

/-- Convert an `AffineForm N u` to an `MvPolynomial (Fin u) (ZMod N)` of degree `≤ 1`. -/
noncomputable def toMvPoly {N u : ℕ} (f : AffineForm N u) : MvPolynomial (Fin u) (ZMod N) :=
  MvPolynomial.C f.const +
    ∑ i : Fin u, MvPolynomial.monomial (Finsupp.single i 1) (f.lin i)

theorem eval_toMvPoly {N u : ℕ} (f : AffineForm N u) (x : Fin u → ZMod N) :
    MvPolynomial.eval x f.toMvPoly = f.eval x := by
  unfold toMvPoly eval
  rw [map_add, MvPolynomial.eval_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp), pow_one]

theorem coeff_zero_toMvPoly {N u : ℕ} (f : AffineForm N u) :
    f.toMvPoly.coeff 0 = f.const := by
  unfold toMvPoly
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, ↓reduceIte,
    MvPolynomial.coeff_sum]
  have hzero : ∀ i : Fin u,
      (MvPolynomial.monomial (Finsupp.single i 1) (f.lin i)).coeff 0 = 0 := by
    intro i
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    have h1 := congrArg (fun d : Fin u →₀ ℕ => d i) h
    simp at h1
  simp [hzero]

theorem coeff_single_toMvPoly {N u : ℕ} (f : AffineForm N u) (j : Fin u) :
    f.toMvPoly.coeff (Finsupp.single j 1) = f.lin j := by
  unfold toMvPoly
  have h0ne : (0 : Fin u →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h
    have h1 := congrArg (fun d : Fin u →₀ ℕ => d j) h
    simp at h1
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, h0ne, ↓reduceIte,
    zero_add, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [ite_eq_right_iff]
    intro h
    have h1 := congrArg (fun d : Fin u →₀ ℕ => d i) h
    simp [hij] at h1
  · intro hj; exact absurd (Finset.mem_univ j) hj

theorem toMvPoly_injective {N u : ℕ} : Function.Injective (@toMvPoly N u) := by
  intro f g hfg
  ext
  · rw [← coeff_zero_toMvPoly f, ← coeff_zero_toMvPoly g, hfg]
  · rename_i j
    rw [← coeff_single_toMvPoly f j, ← coeff_single_toMvPoly g j, hfg]

private theorem totalDegree_sum_le {N u : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (Fin u) (ZMod N)) (B : ℕ)
    (h : ∀ i ∈ s, (F i).totalDegree ≤ B) :
    (∑ i ∈ s, F i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem totalDegree_toMvPoly_le_one {N u : ℕ} (f : AffineForm N u) :
    f.toMvPoly.totalDegree ≤ 1 := by
  unfold toMvPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
  refine totalDegree_sum_le Finset.univ _ 1 fun i _ => ?_
  refine le_trans (MvPolynomial.totalDegree_monomial_le _ (f.lin i)) ?_
  simp

/-- Substituting `Z = X * Y` into a 3-variable affine form `c₀ + c₁ X + c₂ Y + c₃ Z` produces a
bivariate degree-`≤ 2` polynomial `c₀ + c₁ X + c₂ Y + c₃ X Y`. -/
noncomputable def toRealDDHPoly {N : ℕ} (f : AffineForm N 3) : MvPolynomial (Fin 2) (ZMod N) :=
  MvPolynomial.C f.const +
  MvPolynomial.monomial (Finsupp.single 0 1) (f.lin 0) +
  MvPolynomial.monomial (Finsupp.single 1 1) (f.lin 1) +
  MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (f.lin 2)

theorem eval_toRealDDHPoly {N : ℕ} (f : AffineForm N 3) (a b : ZMod N) :
    MvPolynomial.eval ![a, b] f.toRealDDHPoly = f.eval ![a, b, a * b] := by
  unfold toRealDDHPoly eval
  rw [Fin.sum_univ_three]
  have h0 : (Finsupp.single (0 : Fin 2) 1).prod (fun n e => ![a, b] n ^ e) = a := by
    rw [Finsupp.prod_single_index (by simp), pow_one]; rfl
  have h1 : (Finsupp.single (1 : Fin 2) 1).prod (fun n e => ![a, b] n ^ e) = b := by
    rw [Finsupp.prod_single_index (by simp), pow_one]; rfl
  simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
  rw [h0, h1]
  change ((f.const + f.lin 0 * a) + f.lin 1 * b) + f.lin 2 * (a * b) =
    f.const + (f.lin 0 * a + f.lin 1 * b + f.lin 2 * (a * b))
  ring

theorem toRealDDHPoly_injective {N : ℕ} : Function.Injective (@toRealDDHPoly N) := by
  intro f g hfg
  have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
  have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
  have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
  have h10 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
    intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
  have h12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h; simp at this
  have h21 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro h; have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h; simp at this
  have hc : f.const = g.const := by
    have h := congrArg (fun P => P.coeff 0) hfg
    simpa [toRealDDHPoly, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, h00.symm, h01.symm, h02.symm] using h
  have hl0 : f.lin 0 = g.lin 0 := by
    have h := congrArg (fun P => P.coeff (Finsupp.single 0 1)) hfg
    simpa [toRealDDHPoly, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, h00, h10.symm, h12.symm] using h
  have hl1 : f.lin 1 = g.lin 1 := by
    have h := congrArg (fun P => P.coeff (Finsupp.single 1 1)) hfg
    simpa [toRealDDHPoly, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, h01, h10, h21.symm] using h
  have hl2 : f.lin 2 = g.lin 2 := by
    have h := congrArg (fun P => P.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hfg
    simpa [toRealDDHPoly, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C,
      MvPolynomial.coeff_monomial, h02, h12, h21] using h
  ext
  · exact hc
  · rename_i i
    fin_cases i
    · exact hl0
    · exact hl1
    · exact hl2

theorem totalDegree_toRealDDHPoly_le_two {N : ℕ} (f : AffineForm N 3) :
    f.toRealDDHPoly.totalDegree ≤ 2 := by
  unfold toRealDDHPoly
  have hd0 : (MvPolynomial.C f.const : MvPolynomial (Fin 2) (ZMod N)).totalDegree ≤ 2 := by simp
  have hd1 : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (f.lin 0)).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ (f.lin 0)) ?_; simp
  have hd2 : (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (f.lin 1)).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ (f.lin 1)) ?_; simp
  have hd3 : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (f.lin 2)).totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ (f.lin 2)) ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hd3)
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ hd2)
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hd0 hd1)

end AffineForm

/-- An adaptive unlabeled-handle Generic Group Model decision tree (Shoup 1997 / Maurer 2005)
with `k` handles currently in scope and `rem` remaining adaptive group-operation queries.

At each step, the algorithm issues an affine group operation `c₀ • G + ∑ j, coeffs j • handle_j`
(subsuming group addition, negation, subtraction, scalar multiplication, and constants), receives
the full equality-test vector `Fin k → Bool` comparing the newly created handle against all
existing handles, and branches arbitrarily on the oracle response. -/
inductive HandleTree (N : ℕ) (Out : ℕ → Type) : ℕ → ℕ → Type where
  | done {k : ℕ} (out : Out k) : HandleTree N Out k 0
  | step {k rem : ℕ}
      (c₀ : ZMod N) (coeffs : Fin k → ZMod N)
      (next : (Fin k → Bool) → HandleTree N Out (k + 1) rem) :
      HandleTree N Out k (rem + 1)

/-- Real execution of a `HandleTree` returning a handle index (`Out = Fin`): yields the value of
the chosen output handle in `ZMod N`. -/
def HandleTree.runHandle {N k rem : ℕ} (vals : Fin k → ZMod N) :
    HandleTree N Fin k rem → ZMod N
  | .done idx => vals idx
  | .step c₀ coeffs next =>
      let v : ZMod N := c₀ + ∑ j : Fin k, coeffs j * vals j
      let eqVec : Fin k → Bool := fun j => decide (v = vals j)
      (next eqVec).runHandle (Fin.snoc vals v)

/-- Real execution of a `HandleTree` returning a fixed output type `Out` (e.g. `Bool` for DDH). -/
def HandleTree.runOut {N : ℕ} {Out : Type} {k rem : ℕ} (vals : Fin k → ZMod N) :
    HandleTree N (fun _ => Out) k rem → Out
  | .done out => out
  | .step c₀ coeffs next =>
      let v : ZMod N := c₀ + ∑ j : Fin k, coeffs j * vals j
      let eqVec : Fin k → Bool := fun j => decide (v = vals j)
      (next eqVec).runOut (Fin.snoc vals v)

/-- Canonical symbolic (collision-free) trace of formal affine expressions generated along the
ideal execution path of a `HandleTree`. -/
def HandleTree.symForms {N u : ℕ} {Out : ℕ → Type} {k rem : ℕ}
    (forms : Fin k → AffineForm N u) : HandleTree N Out k rem → List (AffineForm N u)
  | .done _ => List.ofFn forms
  | .step c₀ coeffs next =>
      let f := AffineForm.comb c₀ coeffs forms
      let symEq : Fin k → Bool := fun j => decide (f = forms j)
      (next symEq).symForms (Fin.snoc forms f)

/-- Canonical symbolic output form selected by a handle-returning `HandleTree` along the
collision-free execution path. -/
def HandleTree.symOutForm {N u k rem : ℕ} (forms : Fin k → AffineForm N u) :
    HandleTree N Fin k rem → AffineForm N u
  | .done idx => forms idx
  | .step c₀ coeffs next =>
      let f := AffineForm.comb c₀ coeffs forms
      let symEq : Fin k → Bool := fun j => decide (f = forms j)
      (next symEq).symOutForm (Fin.snoc forms f)

/-- Canonical symbolic output value of a constant-output `HandleTree` along the collision-free
execution path. -/
def HandleTree.symOut {N u : ℕ} {Out : Type} {k rem : ℕ}
    (forms : Fin k → AffineForm N u) : HandleTree N (fun _ => Out) k rem → Out
  | .done out => out
  | .step c₀ coeffs next =>
      let f := AffineForm.comb c₀ coeffs forms
      let symEq : Fin k → Bool := fun j => decide (f = forms j)
      (next symEq).symOut (Fin.snoc forms f)

private theorem HandleTree.symForms_length {N u : ℕ} {Out : ℕ → Type} {k rem : ℕ}
    (forms : Fin k → AffineForm N u) (t : HandleTree N Out k rem) :
    (t.symForms forms).length = k + rem := by
  induction t with
  | done _ => simp [HandleTree.symForms]
  | step c₀ coeffs next ih =>
    simp only [HandleTree.symForms]
    rw [ih]
    omega

private theorem HandleTree.mem_symForms_of_init {N u : ℕ} {Out : ℕ → Type} {k rem : ℕ}
    (forms : Fin k → AffineForm N u) (t : HandleTree N Out k rem) (j : Fin k) :
    forms j ∈ t.symForms forms := by
  induction t with
  | done _ =>
    simp [HandleTree.symForms]
  | step c₀ coeffs next ih =>
    simp only [HandleTree.symForms]
    have h := ih (fun i => decide (AffineForm.comb c₀ coeffs forms = forms i))
      (Fin.snoc forms (AffineForm.comb c₀ coeffs forms)) j.castSucc
    simpa [Fin.snoc_castSucc] using h

/-- Predicate asserting that no two syntactically distinct formal affine expressions in `L`
collide under a concrete evaluation map `evalFn`. -/
def NoCollision {N u : ℕ} (evalFn : AffineForm N u → ZMod N) (L : List (AffineForm N u)) : Prop :=
  ∀ f ∈ L, ∀ g ∈ L, f ≠ g → evalFn f ≠ evalFn g

/-- **Coupling Lemma (Handle-Output):** Whenever `evalFn` preserves affine combinations and no
two distinct symbolic forms in `t.symForms forms` collide under `evalFn`, real execution produces
`evalFn (t.symOutForm forms)`. -/
theorem HandleTree.runHandle_eq_of_noCollision {N u k rem : ℕ}
    (evalFn : AffineForm N u → ZMod N)
    (heval : ∀ {m : ℕ} (c₀ : ZMod N) (coeffs : Fin m → ZMod N) (fs : Fin m → AffineForm N u),
      evalFn (AffineForm.comb c₀ coeffs fs) = c₀ + ∑ j : Fin m, coeffs j * evalFn (fs j))
    (forms : Fin k → AffineForm N u) (t : HandleTree N Fin k rem)
    (hnc : NoCollision evalFn (t.symForms forms)) :
    t.runHandle (fun j => evalFn (forms j)) = evalFn (t.symOutForm forms) := by
  induction t with
  | done idx =>
    rfl
  | step c₀ coeffs next ih =>
    simp only [HandleTree.runHandle, HandleTree.symOutForm]
    set f := AffineForm.comb c₀ coeffs forms
    have hv : c₀ + ∑ j : Fin _, coeffs j * evalFn (forms j) = evalFn f :=
      (heval c₀ coeffs forms).symm
    have hmem_f : f ∈ (next (fun j => decide (f = forms j))).symForms (Fin.snoc forms f) := by
      have h := HandleTree.mem_symForms_of_init (Fin.snoc forms f)
        (next (fun j => decide (f = forms j))) (Fin.last _)
      simpa [Fin.snoc_last] using h
    have heqVec :
        (fun j => decide (c₀ + ∑ i, coeffs i * evalFn (forms i) = evalFn (forms j))) =
        (fun j => decide (f = forms j)) := by
      funext j
      rw [hv]
      by_cases hfg : f = forms j
      · simp [hfg]
      · have hmem_j : forms j ∈ (next (fun i => decide (f = forms i))).symForms
            (Fin.snoc forms f) := by
          have h := HandleTree.mem_symForms_of_init (Fin.snoc forms f)
            (next (fun i => decide (f = forms i))) j.castSucc
          simpa [Fin.snoc_castSucc] using h
        have hne : evalFn f ≠ evalFn (forms j) := hnc f hmem_f (forms j) hmem_j hfg
        simp [hfg, hne]
    rw [heqVec]
    have hsnoc : Fin.snoc (fun j => evalFn (forms j))
        (c₀ + ∑ i, coeffs i * evalFn (forms i)) =
        fun j => evalFn ((Fin.snoc forms f : Fin (_ + 1) → AffineForm N u) j) := by
      rw [hv]
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last]
      · intro i; simp [Fin.snoc_castSucc]
    rw [hsnoc]
    exact ih (fun j => decide (f = forms j)) (Fin.snoc forms f) hnc

/-- **Coupling Lemma (Fixed-Output, e.g. `Bool` for DDH):** Whenever `evalFn` preserves affine
combinations and no two distinct symbolic forms collide under `evalFn`, real execution returns the
exact canonical symbolic output `t.symOut forms`. -/
theorem HandleTree.runOut_eq_of_noCollision {N u : ℕ} {Out : Type} {k rem : ℕ}
    (evalFn : AffineForm N u → ZMod N)
    (heval : ∀ {m : ℕ} (c₀ : ZMod N) (coeffs : Fin m → ZMod N) (fs : Fin m → AffineForm N u),
      evalFn (AffineForm.comb c₀ coeffs fs) = c₀ + ∑ j : Fin m, coeffs j * evalFn (fs j))
    (forms : Fin k → AffineForm N u) (t : HandleTree N (fun _ => Out) k rem)
    (hnc : NoCollision evalFn (t.symForms forms)) :
    t.runOut (fun j => evalFn (forms j)) = t.symOut forms := by
  induction t with
  | done out =>
    rfl
  | step c₀ coeffs next ih =>
    simp only [HandleTree.runOut, HandleTree.symOut]
    set f := AffineForm.comb c₀ coeffs forms
    have hv : c₀ + ∑ j : Fin _, coeffs j * evalFn (forms j) = evalFn f :=
      (heval c₀ coeffs forms).symm
    have hmem_f : f ∈ (next (fun j => decide (f = forms j))).symForms (Fin.snoc forms f) := by
      have h := HandleTree.mem_symForms_of_init (Fin.snoc forms f)
        (next (fun j => decide (f = forms j))) (Fin.last _)
      simpa [Fin.snoc_last] using h
    have heqVec :
        (fun j => decide (c₀ + ∑ i, coeffs i * evalFn (forms i) = evalFn (forms j))) =
        (fun j => decide (f = forms j)) := by
      funext j
      rw [hv]
      by_cases hfg : f = forms j
      · simp [hfg]
      · have hmem_j : forms j ∈ (next (fun i => decide (f = forms i))).symForms
            (Fin.snoc forms f) := by
          have h := HandleTree.mem_symForms_of_init (Fin.snoc forms f)
            (next (fun i => decide (f = forms i))) j.castSucc
          simpa [Fin.snoc_castSucc] using h
        have hne : evalFn f ≠ evalFn (forms j) := hnc f hmem_f (forms j) hmem_j hfg
        simp [hfg, hne]
    rw [heqVec]
    have hsnoc : Fin.snoc (fun j => evalFn (forms j))
        (c₀ + ∑ i, coeffs i * evalFn (forms i)) =
        fun j => evalFn ((Fin.snoc forms f : Fin (_ + 1) → AffineForm N u) j) := by
      rw [hv]
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last]
      · intro i; simp [Fin.snoc_castSucc]
    rw [hsnoc]
    exact ih (fun j => decide (f = forms j)) (Fin.snoc forms f) hnc

/-- Combinatorial helper: the number of strictly ordered pairs `(i, j) : Fin m × Fin m` (`i < j`)
is `m.choose 2`. -/
private theorem card_pairs_lt (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card = m.choose 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hinner : ∀ j : Fin m, (∑ i : Fin m, if i < j then 1 else 0) = j.val := by
    intro j
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.filter fun i : Fin m => i < j).card = (Finset.range j.val).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_range.mpr hi.2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, lt_trans hk j.isLt⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hk⟩
    rw [hbij, Finset.card_range]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun k => k) m, Finset.sum_range_id, Nat.choose_two_right]

/-- A collision in a list `L` of length `m` witnesses a strictly ordered pair `i < j` in
`Fin L.length` with `L.get i ≠ L.get j` and `evalFn (L.get i) = evalFn (L.get j)`. -/
private theorem exists_lt_pair_of_not_noCollision {N u : ℕ}
    {evalFn : AffineForm N u → ZMod N} {L : List (AffineForm N u)}
    (h : ¬ NoCollision evalFn L) :
    ∃ p : Fin L.length × Fin L.length,
      p.1 < p.2 ∧ L.get p.1 ≠ L.get p.2 ∧ evalFn (L.get p.1) = evalFn (L.get p.2) := by
  unfold NoCollision at h
  push Not at h
  obtain ⟨f, hf, g, hg, hne, heq⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact ⟨(i, j), hlt, hne, heq⟩
  · exact absurd rfl hne
  · exact ⟨(j, i), hgt, hne.symm, heq.symm⟩

/-! ## 1.4 Shoup / Maurer Generic Group Model `CDH` Lower Bound -/

/-- Initial symbolic handles `[1, X, Y]` for the `CDH` game, encoding `(G, a • G, b • G)`. -/
def cdhInitForms (N : ℕ) : Fin 3 → AffineForm N 2 :=
  ![AffineForm.constForm 1, AffineForm.varForm 0, AffineForm.varForm 1]

/-- **Generic Group Model `CDH` Adversary** over a prime-order group of order `N` making up to `q`
adaptive group operations. Starts with 3 handles `[1, a, b]`, observes all initial handle
equalities, makes `q` adaptive affine group queries with handle-equality answers, and outputs a
handle index `idx` hoping its value equals `a * b`. -/
structure GenericCDHAdv (N q : ℕ) where
  tree : (Fin 3 → Fin 3 → Bool) → HandleTree N Fin 3 q

/-- Run a `GenericCDHAdv` on secrets `(a, b) : ZMod N × ZMod N`, returning the scalar value of the
chosen output handle. -/
def GenericCDHAdv.run {N q : ℕ} (A : GenericCDHAdv N q) (a b : ZMod N) : ZMod N :=
  let vals : Fin 3 → ZMod N := ![1, a, b]
  let initEq : Fin 3 → Fin 3 → Bool := fun i j => decide (vals i = vals j)
  (A.tree initEq).runHandle vals

/-- Canonical symbolic tree chosen by `A` on the collision-free initial equality matrix. -/
def GenericCDHAdv.symTree {N q : ℕ} (A : GenericCDHAdv N q) : HandleTree N Fin 3 q :=
  A.tree (fun i j => decide (cdhInitForms N i = cdhInitForms N j))

/-- Number of secret pairs `(a, b) ∈ (ZMod N)²` on which `A` solves `CDH`. -/
noncomputable def cdhWinCount {N q : ℕ} [NeZero N] (A : GenericCDHAdv N q) : ℕ :=
  open Classical in
  (Finset.univ.filter fun ab : ZMod N × ZMod N => A.run ab.1 ab.2 = ab.1 * ab.2).card

/-- Faithful group-element interpretation on `Secp256k1.Subgroup`: the scalar handle model
corresponds bijectively to `Secp256k1.Subgroup` via `v ↦ v • gen`. -/
theorem subgroup_handle_iso {k : ℕ} (c₀ : ZMod n) (coeffs : Fin k → ZMod n)
    (vals : Fin k → ZMod n) :
    (c₀ + ∑ j : Fin k, coeffs j * vals j) • gen =
      c₀ • gen + ∑ j : Fin k, coeffs j • (vals j • gen) := by
  rw [add_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

/-- **Shoup / Maurer Generic Group Model `CDH` Lower Bound:**
Any adaptive `q`-query generic adversary over a prime-order group of order `N` wins `CDH` on at
most `((q + 3).choose 2 + 2) * N` secret pairs `(a, b) ∈ (ZMod N)²` (i.e.,
`Pr[win] ≤ ((q + 3).choose 2 + 2) / N`). -/
theorem ggm_cdh_bound {N q : ℕ} [hp : Fact N.Prime] (A : GenericCDHAdv N q) :
    cdhWinCount A ≤ ((q + 3).choose 2 + 2) * N := by
  classical
  set t := A.symTree
  set L := t.symForms (cdhInitForms N)
  set outForm := t.symOutForm (cdhInitForms N)
  have hLlen : L.length = q + 3 := by
    rw [HandleTree.symForms_length]; omega
  -- Define the bad collision set and the direct degree-2 hit set.
  set pairs : Finset (Fin L.length × Fin L.length) :=
    Finset.univ.filter fun p => p.1 < p.2
  set badColl : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter fun ab =>
      ¬ NoCollision (fun f => f.eval ![ab.1, ab.2]) L
  set badHit : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter fun ab => outForm.eval ![ab.1, ab.2] = ab.1 * ab.2
  -- Every winning `(a, b)` falls into either `badColl` or `badHit`.
  have hwin_sub :
      (Finset.univ.filter fun ab : ZMod N × ZMod N => A.run ab.1 ab.2 = ab.1 * ab.2) ⊆
      badColl ∪ badHit := by
    intro ab hab
    rw [Finset.mem_filter] at hab
    rw [Finset.mem_union]
    by_cases hnc : NoCollision (fun f => f.eval ![ab.1, ab.2]) L
    · right
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      -- Show `initEq` matches the symbolic initial equality matrix.
      have hvals : (fun i : Fin 3 => (cdhInitForms N i).eval ![ab.1, ab.2]) = ![1, ab.1, ab.2] := by
        ext i; fin_cases i <;> simp [cdhInitForms]
      have hinitEq :
          (fun i j : Fin 3 => decide ((![1, ab.1, ab.2] : Fin 3 → ZMod N) i = ![1, ab.1, ab.2] j)) =
          (fun i j : Fin 3 => decide (cdhInitForms N i = cdhInitForms N j)) := by
        funext i j
        have hi : cdhInitForms N i ∈ L := HandleTree.mem_symForms_of_init (cdhInitForms N) t i
        have hj : cdhInitForms N j ∈ L := HandleTree.mem_symForms_of_init (cdhInitForms N) t j
        rw [← hvals]
        by_cases hij : cdhInitForms N i = cdhInitForms N j
        · simp [hij]
        · have hne := hnc _ hi _ hj hij
          simp [hij, hne]
      have hrun : A.run ab.1 ab.2 = outForm.eval ![ab.1, ab.2] := by
        dsimp only [GenericCDHAdv.run]
        rw [hinitEq, ← hvals]
        exact HandleTree.runHandle_eq_of_noCollision
          (fun f => f.eval ![ab.1, ab.2])
          (fun c₀ coeffs fs => AffineForm.eval_comb c₀ coeffs fs ![ab.1, ab.2])
          (cdhInitForms N) t hnc
      rw [← hrun]
      exact hab.2
    · left
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hnc⟩
  -- Bound `badColl.card ≤ (q + 3).choose 2 * N` via union bound + degree-1 Schwartz–Zippel.
  have hbadColl_le : badColl.card ≤ (q + 3).choose 2 * N := by
    have hcov : badColl ⊆ pairs.biUnion fun p =>
        Finset.univ.filter fun ab : ZMod N × ZMod N =>
          L.get p.1 ≠ L.get p.2 ∧
          (L.get p.1).eval ![ab.1, ab.2] = (L.get p.2).eval ![ab.1, ab.2] := by
      intro ab hab
      rw [Finset.mem_filter] at hab
      obtain ⟨p, hlt, hne, heq⟩ := exists_lt_pair_of_not_noCollision hab.2
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hne, heq⟩
    calc badColl.card
        ≤ (pairs.biUnion fun p =>
            Finset.univ.filter fun ab : ZMod N × ZMod N =>
              L.get p.1 ≠ L.get p.2 ∧
              (L.get p.1).eval ![ab.1, ab.2] = (L.get p.2).eval ![ab.1, ab.2]).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ p ∈ pairs,
            (Finset.univ.filter fun ab : ZMod N × ZMod N =>
              L.get p.1 ≠ L.get p.2 ∧
              (L.get p.1).eval ![ab.1, ab.2] = (L.get p.2).eval ![ab.1, ab.2]).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, N := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hne : L.get p.1 = L.get p.2
          · rw [hne]; simp
          · set P : MvPolynomial (Fin 2) (ZMod N) := (L.get p.1).toMvPoly - (L.get p.2).toMvPoly
            have hPne : P ≠ 0 := by
              intro h0
              exact hne (AffineForm.toMvPoly_injective (sub_eq_zero.mp h0))
            have hPdeg : P.totalDegree ≤ 1 :=
              le_trans (MvPolynomial.totalDegree_sub _ _)
                (max_le (L.get p.1).totalDegree_toMvPoly_le_one
                  (L.get p.2).totalDegree_toMvPoly_le_one)
            have hsub :
                (Finset.univ.filter fun ab : ZMod N × ZMod N =>
                  L.get p.1 ≠ L.get p.2 ∧
                  (L.get p.1).eval ![ab.1, ab.2] = (L.get p.2).eval ![ab.1, ab.2]) ⊆
                (Finset.univ.filter fun ab : ZMod N × ZMod N =>
                  MvPolynomial.eval ![ab.1, ab.2] P = 0) := by
              intro ab hab
              rw [Finset.mem_filter] at hab ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [P, map_sub, AffineForm.eval_toMvPoly]
              exact sub_eq_zero.mpr hab.2.2
            exact le_trans (Finset.card_le_card hsub) (schwartz_zippel_fin2_deg1 P hPne hPdeg)
      _ = pairs.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ = (q + 3).choose 2 * N := by rw [card_pairs_lt, hLlen]
  -- Bound `badHit.card ≤ 2 * N` via degree-2 Schwartz–Zippel on `X * Y - outForm(X, Y)`.
  have hbadHit_le : badHit.card ≤ 2 * N := by
    set Q : MvPolynomial (Fin 2) (ZMod N) :=
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 - outForm.toMvPoly
    have hQne : Q ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun R => R.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h0
      have hout0 : outForm.toMvPoly.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
        by_contra hne
        have hmem : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ∈ outForm.toMvPoly.support :=
          MvPolynomial.mem_support_iff.mpr hne
        have hle := le_trans (MvPolynomial.le_totalDegree hmem) outForm.totalDegree_toMvPoly_le_one
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
        simp at hle
      simp only [Q, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply,
        Finsupp.zero_apply, MvPolynomial.coeff_monomial, ↓reduceIte, hout0, sub_zero] at hcoeff
      exact one_ne_zero hcoeff
    have hQdeg : Q.totalDegree ≤ 2 := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_monomial_le _ (1 : ZMod N)) ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        simp
      · exact le_trans outForm.totalDegree_toMvPoly_le_one (by decide)
    have hsub : badHit ⊆
        Finset.univ.filter fun ab : ZMod N × ZMod N => MvPolynomial.eval ![ab.1, ab.2] Q = 0 := by
      intro ab hab
      rw [Finset.mem_filter] at hab ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h0 : (Finsupp.single (0 : Fin 2) 1).prod (fun n e => ![ab.1, ab.2] n ^ e) = ab.1 := by
        rw [Finsupp.prod_single_index (by simp), pow_one]; rfl
      have h1 : (Finsupp.single (1 : Fin 2) 1).prod (fun n e => ![ab.1, ab.2] n ^ e) = ab.2 := by
        rw [Finsupp.prod_single_index (by simp), pow_one]; rfl
      simp only [Q, map_sub, MvPolynomial.eval_monomial,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
        one_mul, AffineForm.eval_toMvPoly]
      rw [h0, h1]
      exact sub_eq_zero.mpr hab.2.symm
    exact le_trans (Finset.card_le_card hsub) (schwartz_zippel_fin2 Q hQne hQdeg)
  -- Combine union bound.
  unfold cdhWinCount
  calc (Finset.univ.filter fun ab : ZMod N × ZMod N => A.run ab.1 ab.2 = ab.1 * ab.2).card
      ≤ (badColl ∪ badHit).card := Finset.card_le_card hwin_sub
    _ ≤ badColl.card + badHit.card := Finset.card_union_le _ _
    _ ≤ (q + 3).choose 2 * N + 2 * N := Nat.add_le_add hbadColl_le hbadHit_le
    _ = ((q + 3).choose 2 + 2) * N := by ring

/-- **Shoup / Maurer Generic Group Model `CDH` Bound on Bitcoin's `secp256k1`.** -/
theorem secp256k1_ggm_cdh_bound {q : ℕ} (A : GenericCDHAdv n q) :
    cdhWinCount A ≤ ((q + 3).choose 2 + 2) * n :=
  ggm_cdh_bound A

/-- Group-element form of the `secp256k1` Generic Group Model `CDH` bound directly on
`Secp256k1.Subgroup`. -/
theorem secp256k1_subgroup_ggm_cdh_bound {q : ℕ} (A : GenericCDHAdv n q) :
    (open Classical in
      (Finset.univ.filter fun ab : ZMod n × ZMod n =>
        (A.run ab.1 ab.2) • gen = (ab.1 * ab.2) • gen).card) ≤
      ((q + 3).choose 2 + 2) * n := by
  classical
  have heq :
      (Finset.univ.filter fun ab : ZMod n × ZMod n =>
        (A.run ab.1 ab.2) • gen = (ab.1 * ab.2) • gen) =
      (Finset.univ.filter fun ab : ZMod n × ZMod n =>
        A.run ab.1 ab.2 = ab.1 * ab.2) := by
    ext ab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => smul_gen_bijective.1 h, fun h => congrArg (· • gen) h⟩
  rw [heq]
  exact secp256k1_ggm_cdh_bound A

/-- **Concrete `secp256k1` GGM `CDH` Threshold (`> 2^127`):**
Achieving `Pr[CDH win] ≥ 1/2` (`n² ≤ 2 * cdhWinCount A`) generically on Bitcoin's `secp256k1`
requires strictly more than `2 ^ 127` group operations. -/
theorem secp256k1_ggm_cdh_half_gt_2pow127 {q : ℕ} (A : GenericCDHAdv n q)
    (hhalf : n ^ 2 ≤ 2 * cdhWinCount A) :
    2 ^ 127 < q := by
  have hbound := secp256k1_ggm_cdh_bound A
  have hmul : n * n ≤ (2 * ((q + 3).choose 2 + 2)) * n := by
    calc n * n = n ^ 2 := (sq n).symm
      _ ≤ 2 * cdhWinCount A := hhalf
      _ ≤ 2 * (((q + 3).choose 2 + 2) * n) := Nat.mul_le_mul_left 2 hbound
      _ = (2 * ((q + 3).choose 2 + 2)) * n := by ring
  have hle_n : n ≤ 2 * ((q + 3).choose 2 + 2) := Nat.le_of_mul_le_mul_right hmul n_prime.pos
  have hchoose : 2 * (q + 3).choose 2 = (q + 3) * (q + 2) := by
    rw [Nat.choose_two_right, mul_comm]
    simpa using Nat.div_mul_cancel (Nat.even_mul_pred_self (q + 3)).two_dvd
  have hquad : n ≤ (q + 3) * (q + 2) + 4 := by omega
  by_contra hlt
  push Not at hlt
  have hmono : (q + 3) * (q + 2) + 4 ≤ (2 ^ 127 + 3) * (2 ^ 127 + 2) + 4 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 4
  have hsmall : (2 ^ 127 + 3) * (2 ^ 127 + 2) + 4 < n := by decide
  omega

/-- **Concrete `secp256k1` GGM `CDH` Threshold (`> 2^126`):**
Corollary: achieving `Pr[CDH win] ≥ 1/2` generically on Bitcoin's `secp256k1` requires
`2 ^ 126 < q`. -/
theorem secp256k1_ggm_cdh_half_gt_2pow126 {q : ℕ} (A : GenericCDHAdv n q)
    (hhalf : n ^ 2 ≤ 2 * cdhWinCount A) :
    2 ^ 126 < q :=
  lt_trans (by decide : 2 ^ 126 < 2 ^ 127) (secp256k1_ggm_cdh_half_gt_2pow127 A hhalf)

/-! ## 1.5 Shoup / Maurer Generic Group Model `DDH` Lower Bound -/

/-- Initial symbolic handles `[1, X, Y, Z]` for the `DDH` game, encoding `(G, a • G, b • G, z • G)`
where `z = a * b` in the Real world and uniform independent `z = c` in the Random world. -/
def ddhInitForms (N : ℕ) : Fin 4 → AffineForm N 3 :=
  ![AffineForm.constForm 1, AffineForm.varForm 0, AffineForm.varForm 1, AffineForm.varForm 2]

/-- **Generic Group Model `DDH` Adversary** over a prime-order group of order `N` making up to `q`
adaptive group operations. Starts with 4 handles `[1, a, b, z]`, observes initial handle
equalities, makes `q` adaptive affine group queries with handle-equality answers, and outputs a
distinguishing bit `Bool`. -/
structure GenericDDHAdv (N q : ℕ) where
  tree : (Fin 4 → Fin 4 → Bool) → HandleTree N (fun _ => Bool) 4 q

/-- Run a `GenericDDHAdv` on an arbitrary tuple `(a, b, z) ∈ (ZMod N)³`. -/
def GenericDDHAdv.runTuple {N q : ℕ} (A : GenericDDHAdv N q) (a b z : ZMod N) : Bool :=
  let vals : Fin 4 → ZMod N := ![1, a, b, z]
  let initEq : Fin 4 → Fin 4 → Bool := fun i j => decide (vals i = vals j)
  (A.tree initEq).runOut vals

/-- Run `A` in the **Real DDH world** (`z = a * b`). -/
def GenericDDHAdv.runReal {N q : ℕ} (A : GenericDDHAdv N q) (a b : ZMod N) : Bool :=
  A.runTuple a b (a * b)

/-- Run `A` in the **Random DDH world** (`z = c` independent). -/
def GenericDDHAdv.runRand {N q : ℕ} (A : GenericDDHAdv N q) (a b c : ZMod N) : Bool :=
  A.runTuple a b c

/-- Canonical symbolic tree chosen by `A` on the collision-free initial equality matrix. -/
def GenericDDHAdv.symTree {N q : ℕ} (A : GenericDDHAdv N q) : HandleTree N (fun _ => Bool) 4 q :=
  A.tree (fun i j => decide (ddhInitForms N i = ddhInitForms N j))

/-- Number of pairs `(a, b) ∈ (ZMod N)²` where `A` outputs `true` in the Real DDH world. -/
noncomputable def ddhRealCount {N q : ℕ} [NeZero N] (A : GenericDDHAdv N q) : ℕ :=
  open Classical in
  (Finset.univ.filter fun ab : ZMod N × ZMod N => A.runReal ab.1 ab.2 = true).card

/-- Number of triples `(a, b, c) ∈ (ZMod N)³` where `A` outputs `true` in the Random DDH world. -/
noncomputable def ddhRandCount {N q : ℕ} [NeZero N] (A : GenericDDHAdv N q) : ℕ :=
  open Classical in
  (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
    A.runRand abc.1 abc.2.1 abc.2.2 = true).card

/-- **Shoup / Maurer Generic Group Model `DDH` Lower Bound:**
For any adaptive `q`-query generic distinguisher `A` over a prime-order group of order `N`,
`|N * realCount - randCount| ≤ 2 * (q + 4).choose 2 * N²`
(i.e., `|Pr_real[1] - Pr_rand[1]| ≤ 2 * (q + 4).choose 2 / N`). -/
theorem ggm_ddh_bound {N q : ℕ} [hp : Fact N.Prime] (A : GenericDDHAdv N q) :
    Int.natAbs ((N * ddhRealCount A : ℤ) - (ddhRandCount A : ℤ)) ≤
      2 * (q + 4).choose 2 * N ^ 2 := by
  classical
  set t := A.symTree
  set L := t.symForms (ddhInitForms N)
  set symBit := t.symOut (ddhInitForms N)
  have hLlen : L.length = q + 4 := by
    rw [HandleTree.symForms_length]; omega
  set pairs : Finset (Fin L.length × Fin L.length) :=
    Finset.univ.filter fun p => p.1 < p.2
  -- Real-world and random-world collision sets.
  set badReal : Finset (ZMod N × ZMod N) :=
    Finset.univ.filter fun ab =>
      ¬ NoCollision (fun f => f.eval ![ab.1, ab.2, ab.1 * ab.2]) L
  set badRand : Finset (ZMod N × ZMod N × ZMod N) :=
    Finset.univ.filter fun abc =>
      ¬ NoCollision (fun f => f.eval ![abc.1, abc.2.1, abc.2.2]) L
  -- Coupling on any `(a, b, z)` without collisions: `A.runTuple a b z = symBit`.
  have hcouple : ∀ a b z : ZMod N,
      NoCollision (fun f => f.eval ![a, b, z]) L → A.runTuple a b z = symBit := by
    intro a b z hnc
    have hvals : (fun i : Fin 4 => (ddhInitForms N i).eval ![a, b, z]) = ![1, a, b, z] := by
      ext i; fin_cases i <;> simp [ddhInitForms]
    have hinitEq :
        (fun i j : Fin 4 => decide ((![1, a, b, z] : Fin 4 → ZMod N) i = ![1, a, b, z] j)) =
        (fun i j : Fin 4 => decide (ddhInitForms N i = ddhInitForms N j)) := by
      funext i j
      have hi : ddhInitForms N i ∈ L := HandleTree.mem_symForms_of_init (ddhInitForms N) t i
      have hj : ddhInitForms N j ∈ L := HandleTree.mem_symForms_of_init (ddhInitForms N) t j
      rw [← hvals]
      by_cases hij : ddhInitForms N i = ddhInitForms N j
      · simp [hij]
      · have hne := hnc _ hi _ hj hij
        simp [hij, hne]
    dsimp only [GenericDDHAdv.runTuple]
    rw [hinitEq, ← hvals]
    exact HandleTree.runOut_eq_of_noCollision
      (fun f => f.eval ![a, b, z])
      (fun c₀ coeffs fs => AffineForm.eval_comb c₀ coeffs fs ![a, b, z])
      (ddhInitForms N) t hnc
  -- Bound `badReal.card ≤ 2 * (q + 4).choose 2 * N` via degree-2 Schwartz–Zippel on `toRealDDHPoly`.
  have hbadReal_le : badReal.card ≤ 2 * (q + 4).choose 2 * N := by
    have hcov : badReal ⊆ pairs.biUnion fun p =>
        Finset.univ.filter fun ab : ZMod N × ZMod N =>
          L.get p.1 ≠ L.get p.2 ∧
          (L.get p.1).eval ![ab.1, ab.2, ab.1 * ab.2] =
          (L.get p.2).eval ![ab.1, ab.2, ab.1 * ab.2] := by
      intro ab hab
      rw [Finset.mem_filter] at hab
      obtain ⟨p, hlt, hne, heq⟩ := exists_lt_pair_of_not_noCollision hab.2
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hne, heq⟩
    calc badReal.card
        ≤ (pairs.biUnion fun p =>
            Finset.univ.filter fun ab : ZMod N × ZMod N =>
              L.get p.1 ≠ L.get p.2 ∧
              (L.get p.1).eval ![ab.1, ab.2, ab.1 * ab.2] =
              (L.get p.2).eval ![ab.1, ab.2, ab.1 * ab.2]).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ p ∈ pairs,
            (Finset.univ.filter fun ab : ZMod N × ZMod N =>
              L.get p.1 ≠ L.get p.2 ∧
              (L.get p.1).eval ![ab.1, ab.2, ab.1 * ab.2] =
              (L.get p.2).eval ![ab.1, ab.2, ab.1 * ab.2]).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (2 * N) := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hne : L.get p.1 = L.get p.2
          · rw [hne]; simp
          · set P : MvPolynomial (Fin 2) (ZMod N) :=
              (L.get p.1).toRealDDHPoly - (L.get p.2).toRealDDHPoly
            have hPne : P ≠ 0 := by
              intro h0
              exact hne (AffineForm.toRealDDHPoly_injective (sub_eq_zero.mp h0))
            have hPdeg : P.totalDegree ≤ 2 :=
              le_trans (MvPolynomial.totalDegree_sub _ _)
                (max_le (L.get p.1).totalDegree_toRealDDHPoly_le_two
                  (L.get p.2).totalDegree_toRealDDHPoly_le_two)
            have hsub :
                (Finset.univ.filter fun ab : ZMod N × ZMod N =>
                  L.get p.1 ≠ L.get p.2 ∧
                  (L.get p.1).eval ![ab.1, ab.2, ab.1 * ab.2] =
                  (L.get p.2).eval ![ab.1, ab.2, ab.1 * ab.2]) ⊆
                (Finset.univ.filter fun ab : ZMod N × ZMod N =>
                  MvPolynomial.eval ![ab.1, ab.2] P = 0) := by
              intro ab hab
              rw [Finset.mem_filter] at hab ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [P, map_sub, AffineForm.eval_toRealDDHPoly]
              exact sub_eq_zero.mpr hab.2.2
            exact le_trans (Finset.card_le_card hsub) (schwartz_zippel_fin2 P hPne hPdeg)
      _ = pairs.card * (2 * N) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (q + 4).choose 2 * N := by rw [card_pairs_lt, hLlen]; ring
  -- Bound `badRand.card ≤ (q + 4).choose 2 * N ^ 2` via trivariate degree-1 Schwartz–Zippel.
  have hbadRand_le : badRand.card ≤ (q + 4).choose 2 * N ^ 2 := by
    have hcov : badRand ⊆ pairs.biUnion fun p =>
        Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
          L.get p.1 ≠ L.get p.2 ∧
          (L.get p.1).eval ![abc.1, abc.2.1, abc.2.2] =
          (L.get p.2).eval ![abc.1, abc.2.1, abc.2.2] := by
      intro abc habc
      rw [Finset.mem_filter] at habc
      obtain ⟨p, hlt, hne, heq⟩ := exists_lt_pair_of_not_noCollision habc.2
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hne, heq⟩
    calc badRand.card
        ≤ (pairs.biUnion fun p =>
            Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
              L.get p.1 ≠ L.get p.2 ∧
              (L.get p.1).eval ![abc.1, abc.2.1, abc.2.2] =
              (L.get p.2).eval ![abc.1, abc.2.1, abc.2.2]).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ p ∈ pairs,
            (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
              L.get p.1 ≠ L.get p.2 ∧
              (L.get p.1).eval ![abc.1, abc.2.1, abc.2.2] =
              (L.get p.2).eval ![abc.1, abc.2.1, abc.2.2]).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, N ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          by_cases hne : L.get p.1 = L.get p.2
          · rw [hne]; simp
          · set P : MvPolynomial (Fin 3) (ZMod N) := (L.get p.1).toMvPoly - (L.get p.2).toMvPoly
            have hPne : P ≠ 0 := by
              intro h0
              exact hne (AffineForm.toMvPoly_injective (sub_eq_zero.mp h0))
            have hPdeg : P.totalDegree ≤ 1 :=
              le_trans (MvPolynomial.totalDegree_sub _ _)
                (max_le (L.get p.1).totalDegree_toMvPoly_le_one
                  (L.get p.2).totalDegree_toMvPoly_le_one)
            have hsub :
                (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
                  L.get p.1 ≠ L.get p.2 ∧
                  (L.get p.1).eval ![abc.1, abc.2.1, abc.2.2] =
                  (L.get p.2).eval ![abc.1, abc.2.1, abc.2.2]) ⊆
                (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
                  MvPolynomial.eval ![abc.1, abc.2.1, abc.2.2] P = 0) := by
              intro abc habc
              rw [Finset.mem_filter] at habc ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [P, map_sub, AffineForm.eval_toMvPoly]
              exact sub_eq_zero.mpr habc.2.2
            exact le_trans (Finset.card_le_card hsub) (schwartz_zippel_fin3_deg1 P hPne hPdeg)
      _ = pairs.card * N ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = (q + 4).choose 2 * N ^ 2 := by rw [card_pairs_lt, hLlen]
  -- Compare `N * ddhRealCount A` and `ddhRandCount A` by splitting on `symBit`.
  set B : ℕ := 2 * (q + 4).choose 2 * N ^ 2
  have hreal_B : N * badReal.card ≤ B := by
    calc N * badReal.card ≤ N * (2 * (q + 4).choose 2 * N) := Nat.mul_le_mul_left N hbadReal_le
      _ = B := by simp only [B]; ring
  have hrand_B : badRand.card ≤ B := by
    calc badRand.card ≤ (q + 4).choose 2 * N ^ 2 := hbadRand_le
      _ ≤ B := by simp only [B]; nlinarith
  cases hbit : symBit with
  | false =>
    have hreal_le : ddhRealCount A ≤ badReal.card := by
      unfold ddhRealCount
      refine Finset.card_le_card fun ab hab => ?_
      rw [Finset.mem_filter] at hab ⊢
      refine ⟨Finset.mem_univ _, fun hnc => ?_⟩
      have hrun := hcouple ab.1 ab.2 (ab.1 * ab.2) hnc
      rw [GenericDDHAdv.runReal, hrun, hbit] at hab
      exact Bool.false_ne_true hab.2
    have hrand_le : ddhRandCount A ≤ badRand.card := by
      unfold ddhRandCount
      refine Finset.card_le_card fun abc habc => ?_
      rw [Finset.mem_filter] at habc ⊢
      refine ⟨Finset.mem_univ _, fun hnc => ?_⟩
      have hrun := hcouple abc.1 abc.2.1 abc.2.2 hnc
      rw [GenericDDHAdv.runRand, hrun, hbit] at habc
      exact Bool.false_ne_true habc.2
    have h1 : N * ddhRealCount A ≤ B := le_trans (Nat.mul_le_mul_left N hreal_le) hreal_B
    have h2 : ddhRandCount A ≤ B := le_trans hrand_le hrand_B
    omega
  | true =>
    have hcard2 : (Finset.univ : Finset (ZMod N × ZMod N)).card = N ^ 2 := by
      simp [ZMod.card, sq]
    have hcard3 : (Finset.univ : Finset (ZMod N × ZMod N × ZMod N)).card = N ^ 3 := by
      simp [ZMod.card, pow_succ, mul_assoc]
    have hreal_compl :
        (Finset.univ.filter fun ab : ZMod N × ZMod N => A.runReal ab.1 ab.2 ≠ true).card ≤
        badReal.card := by
      refine Finset.card_le_card fun ab hab => ?_
      rw [Finset.mem_filter] at hab ⊢
      refine ⟨Finset.mem_univ _, fun hnc => ?_⟩
      have hrun := hcouple ab.1 ab.2 (ab.1 * ab.2) hnc
      exact hab.2 (by rw [GenericDDHAdv.runReal, hrun, hbit])
    have hrand_compl :
        (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
          A.runRand abc.1 abc.2.1 abc.2.2 ≠ true).card ≤ badRand.card := by
      refine Finset.card_le_card fun abc habc => ?_
      rw [Finset.mem_filter] at habc ⊢
      refine ⟨Finset.mem_univ _, fun hnc => ?_⟩
      have hrun := hcouple abc.1 abc.2.1 abc.2.2 hnc
      exact habc.2 (by rw [GenericDDHAdv.runRand, hrun, hbit])
    have hreal_sum : ddhRealCount A +
        (Finset.univ.filter fun ab : ZMod N × ZMod N => A.runReal ab.1 ab.2 ≠ true).card = N ^ 2 := by
      unfold ddhRealCount
      rw [Finset.card_filter_add_card_filter_not, hcard2]
    have hrand_sum : ddhRandCount A +
        (Finset.univ.filter fun abc : ZMod N × ZMod N × ZMod N =>
          A.runRand abc.1 abc.2.1 abc.2.2 ≠ true).card = N ^ 3 := by
      unfold ddhRandCount
      rw [Finset.card_filter_add_card_filter_not, hcard3]
    have hreal_hi : N * ddhRealCount A ≤ N ^ 3 := by
      have : ddhRealCount A ≤ N ^ 2 := by omega
      calc N * ddhRealCount A ≤ N * N ^ 2 := Nat.mul_le_mul_left N this
        _ = N ^ 3 := by ring
    have hreal_lo : N ^ 3 ≤ N * ddhRealCount A + B := by
      have h1 : N ^ 2 ≤ ddhRealCount A + badReal.card := by omega
      calc N ^ 3 = N * N ^ 2 := by ring
        _ ≤ N * (ddhRealCount A + badReal.card) := Nat.mul_le_mul_left N h1
        _ = N * ddhRealCount A + N * badReal.card := by ring
        _ ≤ N * ddhRealCount A + B := Nat.add_le_add_left hreal_B _
    have hrand_hi : ddhRandCount A ≤ N ^ 3 := by omega
    have hrand_lo : N ^ 3 ≤ ddhRandCount A + B := by omega
    omega

/-- **Shoup / Maurer Generic Group Model `DDH` Bound on Bitcoin's `secp256k1`.** -/
theorem secp256k1_ggm_ddh_bound {q : ℕ} (A : GenericDDHAdv n q) :
    Int.natAbs ((n * ddhRealCount A : ℤ) - (ddhRandCount A : ℤ)) ≤
      2 * (q + 4).choose 2 * n ^ 2 :=
  ggm_ddh_bound A

/-- **Concrete `secp256k1` GGM `DDH` Threshold (`> 2^127`):**
Achieving `DDH` distinguishing advantage `≥ 1/2` generically on Bitcoin's `secp256k1` requires
strictly more than `2 ^ 127` group operations. -/
theorem secp256k1_ggm_ddh_half_gt_2pow127 {q : ℕ} (A : GenericDDHAdv n q)
    (hhalf : n ^ 3 ≤ 2 * Int.natAbs ((n * ddhRealCount A : ℤ) - (ddhRandCount A : ℤ))) :
    2 ^ 127 < q := by
  have hbound := secp256k1_ggm_ddh_bound A
  have hmul : n * n ^ 2 ≤ (4 * (q + 4).choose 2) * n ^ 2 := by
    calc n * n ^ 2 = n ^ 3 := by ring
      _ ≤ 2 * Int.natAbs ((n * ddhRealCount A : ℤ) - (ddhRandCount A : ℤ)) := hhalf
      _ ≤ 2 * (2 * (q + 4).choose 2 * n ^ 2) := Nat.mul_le_mul_left 2 hbound
      _ = (4 * (q + 4).choose 2) * n ^ 2 := by ring
  have hle_n : n ≤ 4 * (q + 4).choose 2 :=
    Nat.le_of_mul_le_mul_right hmul (pow_pos n_prime.pos 2)
  have hchoose : 2 * (q + 4).choose 2 = (q + 4) * (q + 3) := by
    rw [Nat.choose_two_right, mul_comm]
    simpa using Nat.div_mul_cancel (Nat.even_mul_pred_self (q + 4)).two_dvd
  have hquad : n ≤ 2 * ((q + 4) * (q + 3)) := by omega
  by_contra hlt
  push Not at hlt
  have hmono : 2 * ((q + 4) * (q + 3)) ≤ 2 * ((2 ^ 127 + 4) * (2 ^ 127 + 3)) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  have hsmall : 2 * ((2 ^ 127 + 4) * (2 ^ 127 + 3)) < n := by decide
  omega

/-- **Concrete `secp256k1` GGM `DDH` Threshold (`> 2^126`):**
Corollary: achieving `DDH` distinguishing advantage `≥ 1/2` generically on Bitcoin's `secp256k1`
requires `2 ^ 126 < q`. -/
theorem secp256k1_ggm_ddh_half_gt_2pow126 {q : ℕ} (A : GenericDDHAdv n q)
    (hhalf : n ^ 3 ≤ 2 * Int.natAbs ((n * ddhRealCount A : ℤ) - (ddhRandCount A : ℤ))) :
    2 ^ 126 < q :=
  lt_trans (by decide : 2 ^ 126 < 2 ^ 127) (secp256k1_ggm_ddh_half_gt_2pow127 A hhalf)


/-! # Part 2: Non-Generic Smooth-Algebra Exponential Degree & Depth Floor for Square-CDH -/

/-! ## 2.1 Homogeneous Doubling & Quadrupling Rational Maps on `y² = x³ + 7` -/

private theorem zmod_p_ne_zero_of_lt {c : ℕ} (hc0 : 0 < c) (hcp : c < p) :
    (c : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp h
  have hle : p ≤ c := Nat.le_of_dvd hc0 hdvd
  omega

private theorem two_ne_zero_p : (2 : ZMod p) ≠ 0 := zmod_p_ne_zero_of_lt (by decide) (by decide)
private theorem four_ne_zero_p : (4 : ZMod p) ≠ 0 := zmod_p_ne_zero_of_lt (by decide) (by decide)
private theorem twentyEight_ne_zero_p : (28 : ZMod p) ≠ 0 :=
  zmod_p_ne_zero_of_lt (by decide) (by decide)
private theorem twoFiftyTwo_ne_zero_p : (252 : ZMod p) ≠ 0 :=
  zmod_p_ne_zero_of_lt (by decide) (by decide)

/-- Homogeneous doubling numerator on `y² = x³ + 7`: `dblNum A B = A⁴ - 56 A B³`. -/
noncomputable def dblNum (A B : (ZMod p)[X]) : (ZMod p)[X] :=
  A ^ 4 - Polynomial.C 56 * A * B ^ 3

/-- Homogeneous doubling denominator on `y² = x³ + 7`: `dblDen A B = 4 B (A³ + 7 B³)`. -/
noncomputable def dblDen (A B : (ZMod p)[X]) : (ZMod p)[X] :=
  Polynomial.C 4 * B * (A ^ 3 + Polynomial.C 7 * B ^ 3)

/-- Homogeneous quadrupling numerator `x(P) ↦ x(4P)`: iterating `dblNum` twice. -/
noncomputable def quadNum (A B : (ZMod p)[X]) : (ZMod p)[X] :=
  dblNum (dblNum A B) (dblDen A B)

/-- Homogeneous quadrupling denominator `x(P) ↦ x(4P)`: iterating `dblDen` twice. -/
noncomputable def quadDen (A B : (ZMod p)[X]) : (ZMod p)[X] :=
  dblDen (dblNum A B) (dblDen A B)

/-- Periodicity of `ptX` modulo `n`: `ptX (k % n) = ptX k`. -/
theorem ptX_mod (k : ℕ) : ptX (k % n) = ptX k := by
  have hmod : (k % n) • G = k • G := by
    conv_rhs => rw [← Nat.div_add_mod k n, mul_comm n (k / n)]
    rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
  simp [ptX, hmod]

/-- **Exact doubling identity on `secp256k1` `X`-coordinates** for *all* `1 ≤ k < n` (without
requiring `2 * k < n`): `4 * (ptX k ^ 3 + 7) ≠ 0` and
`ptX (2 * k) = (ptX k ^ 4 - 56 * ptX k) / (4 * (ptX k ^ 3 + 7))`. -/
theorem ptX_two_mul {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    4 * (ptX k ^ 3 + 7) ≠ 0 ∧
    ptX (2 * k) = (ptX k ^ 4 - 56 * ptX k) / (4 * (ptX k ^ 3 + 7)) := by
  obtain ⟨hns, hP, hy, hcurve⟩ := pt_spec hk1 hkn
  obtain ⟨hns₂, hd⟩ := secp256k1_double_coords hns hy
  have hcube : ptX k ^ 3 + 7 ≠ 0 := hcurve ▸ pow_ne_zero 2 hy
  have hden : 4 * (ptX k ^ 3 + 7) ≠ 0 := mul_ne_zero four_ne_zero_p hcube
  refine ⟨hden, ?_⟩
  have h2k : (2 * k) • G = (2 : ℕ) • (k • G) := mul_nsmul' G 2 k
  unfold ptX
  rw [h2k, hP, hd]

/-- Scalar doubling identity in projective coordinates `(a, b)` for `y² = x³ + 7`. -/
private theorem eval_dbl_div {a b x : ZMod p} (hb : b ≠ 0) (hx : a / b = x)
    (hden_x : 4 * (x ^ 3 + 7) ≠ 0) :
    4 * b * (a ^ 3 + 7 * b ^ 3) ≠ 0 ∧
    (a ^ 4 - 56 * a * b ^ 3) / (4 * b * (a ^ 3 + 7 * b ^ 3)) =
      (x ^ 4 - 56 * x) / (4 * (x ^ 3 + 7)) := by
  have ha : a = x * b := by
    rw [← hx, div_mul_cancel₀ _ hb]
  subst ha
  have hden : 4 * b * ((x * b) ^ 3 + 7 * b ^ 3) ≠ 0 := by
    have hfac : 4 * b * ((x * b) ^ 3 + 7 * b ^ 3) = 4 * (x ^ 3 + 7) * b ^ 4 := by ring
    rw [hfac]
    exact mul_ne_zero hden_x (pow_ne_zero 4 hb)
  refine ⟨hden, ?_⟩
  have hb4 : b ^ 4 ≠ 0 := pow_ne_zero 4 hb
  have hnum : (x * b) ^ 4 - 56 * (x * b) * b ^ 3 = (x ^ 4 - 56 * x) * b ^ 4 := by ring
  have hden_eq : 4 * b * ((x * b) ^ 3 + 7 * b ^ 3) = (4 * (x ^ 3 + 7)) * b ^ 4 := by ring
  rw [hnum, hden_eq, mul_div_mul_right _ _ hb4]

/-- **Bézout Coprimality Lemma for `secp256k1` Doubling (`dblNum`, `dblDen`):**
Whenever `IsCoprime A B` in `𝔽_p[X]`, `IsCoprime (dblNum A B) (dblDen A B)`. -/
theorem isCoprime_dblNum_dblDen {A B : (ZMod p)[X]} (h : IsCoprime A B) :
    IsCoprime (dblNum A B) (dblDen A B) := by
  set u := dblNum A B
  set v := dblDen A B
  -- Three explicit `ring` Bézout identities yielding `A * B^4`, `B^7`, and `A^7` in `⟨u, v⟩`.
  have h1 : Polynomial.C (4 : ZMod p) * B * u - A * v = -(Polynomial.C (252 : ZMod p) * (A * B ^ 4)) := by
    simp only [u, v, dblNum, dblDen]
    have h252 : (Polynomial.C (252 : ZMod p)) = Polynomial.C 4 * Polynomial.C 56 + Polynomial.C 4 * Polynomial.C 7 := by
      rw [← map_mul, ← map_mul, ← map_add]; norm_num
    rw [h252]; ring
  set invNeg252 : (ZMod p)[X] := Polynomial.C (-(252 : ZMod p))⁻¹
  have hAB4 : A * B ^ 4 =
      (invNeg252 * Polynomial.C 4 * B) * u + (-(invNeg252 * A)) * v := by
    have hc : (-(252 : ZMod p)) ≠ 0 := neg_ne_zero.mpr twoFiftyTwo_ne_zero_p
    have hmul : invNeg252 * (-(Polynomial.C (252 : ZMod p) * (A * B ^ 4))) = A * B ^ 4 := by
      have : invNeg252 * (-(Polynomial.C (252 : ZMod p))) = 1 := by
        simp only [invNeg252, ← map_neg, ← map_mul, inv_mul_cancel₀ hc, map_one]
      calc invNeg252 * (-(Polynomial.C (252 : ZMod p) * (A * B ^ 4)))
          = (invNeg252 * (-(Polynomial.C (252 : ZMod p)))) * (A * B ^ 4) := by ring
        _ = A * B ^ 4 := by rw [this, one_mul]
    rw [← hmul, ← h1]; ring
  have h2 : B ^ 3 * v - Polynomial.C 4 * A ^ 2 * (A * B ^ 4) = Polynomial.C 28 * B ^ 7 := by
    simp only [v, dblDen]
    have h28 : (Polynomial.C (28 : ZMod p)) = Polynomial.C 4 * Polynomial.C 7 := by
      rw [← map_mul]; norm_num
    rw [h28]; ring
  set inv28 : (ZMod p)[X] := Polynomial.C (28 : ZMod p)⁻¹
  have hB7 : ∃ p₂ q₂ : (ZMod p)[X], p₂ * u + q₂ * v = B ^ 7 := by
    refine ⟨-(inv28 * Polynomial.C 4 * A ^ 2 * (invNeg252 * Polynomial.C 4 * B)),
      inv28 * B ^ 3 - inv28 * Polynomial.C 4 * A ^ 2 * (-(invNeg252 * A)), ?_⟩
    have hmul : inv28 * (Polynomial.C (28 : ZMod p) * B ^ 7) = B ^ 7 := by
      have : inv28 * Polynomial.C (28 : ZMod p) = 1 := by
        simp only [inv28, ← map_mul, inv_mul_cancel₀ twentyEight_ne_zero_p, map_one]
      calc inv28 * (Polynomial.C (28 : ZMod p) * B ^ 7)
          = (inv28 * Polynomial.C (28 : ZMod p)) * B ^ 7 := by ring
        _ = B ^ 7 := by rw [this, one_mul]
    rw [← hmul, ← h2, hAB4]; ring
  have h3 : A ^ 3 * u + Polynomial.C 14 * A * B ^ 2 * v -
      Polynomial.C 392 * B ^ 2 * (A * B ^ 4) = A ^ 7 := by
    simp only [u, v, dblNum, dblDen]
    have h56 : (Polynomial.C (56 : ZMod p)) = Polynomial.C 14 * Polynomial.C 4 := by
      rw [← map_mul]; norm_num
    have h392 : (Polynomial.C (392 : ZMod p)) = Polynomial.C 14 * Polynomial.C 4 * Polynomial.C 7 := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [h56, h392]; ring
  have hA7 : ∃ p₁ q₁ : (ZMod p)[X], p₁ * u + q₁ * v = A ^ 7 := by
    refine ⟨A ^ 3 - Polynomial.C 392 * B ^ 2 * (invNeg252 * Polynomial.C 4 * B),
      Polynomial.C 14 * A * B ^ 2 - Polynomial.C 392 * B ^ 2 * (-(invNeg252 * A)), ?_⟩
    rw [← h3, hAB4]; ring
  obtain ⟨s, t, hst⟩ := h.pow (m := 7) (n := 7)
  obtain ⟨p₁, q₁, hA7'⟩ := hA7
  obtain ⟨p₂, q₂, hB7'⟩ := hB7
  refine ⟨s * p₁ + t * p₂, s * q₁ + t * q₂, ?_⟩
  calc (s * p₁ + t * p₂) * u + (s * q₁ + t * q₂) * v
      = s * (p₁ * u + q₁ * v) + t * (p₂ * u + q₂ * v) := by ring
    _ = s * A ^ 7 + t * B ^ 7 := by rw [hA7', hB7']
    _ = 1 := hst

/-- Iterated coprimality for quadrupling (`quadNum`, `quadDen`). -/
theorem isCoprime_quadNum_quadDen {A B : (ZMod p)[X]} (h : IsCoprime A B) :
    IsCoprime (quadNum A B) (quadDen A B) :=
  isCoprime_dblNum_dblDen (isCoprime_dblNum_dblDen h)

/-- Top-degree product coefficient: if `P.natDegree ≤ m` and `Q.natDegree ≤ k`, then
`(P * Q).coeff (m + k) = P.coeff m * Q.coeff k`. -/
private theorem coeff_mul_of_natDegree_le {P Q : (ZMod p)[X]} {m k : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ k) :
    (P * Q).coeff (m + k) = P.coeff m * Q.coeff k := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, k)]
  · intro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases him : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP him), zero_mul]
    · by_cases hjk : k < j
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hjk), mul_zero]
      · exfalso
        exact hne (Prod.ext (by omega) (by omega))
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + k = m + k)) hnot

private theorem coeff_pow_of_natDegree_le {P : (ZMod p)[X]} {m : ℕ} (r : ℕ)
    (hP : P.natDegree ≤ m) :
    (P ^ r).coeff (r * m) = (P.coeff m) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : (P ^ r).natDegree ≤ r * m :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left r hP)
    rw [pow_succ, Nat.succ_mul, coeff_mul_of_natDegree_le hpow hP, ih, pow_succ]

/-- Scalar Bézout non-degeneracy: if `a⁴ - 56 a b³ = 0` and `4 a³ b + 28 b⁴ = 0` in `ZMod p`,
then `a = 0` and `b = 0`. -/
private theorem dbl_top_coeff_ne_zero {a b : ZMod p} (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 4 - 56 * a * b ^ 3 ≠ 0 ∨ 4 * a ^ 3 * b + 28 * b ^ 4 ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hu, hv⟩ := hboth
  have h1 : (252 : ZMod p) * (a * b ^ 4) = 0 := by
    linear_combination -(4 * b) * hu + a * hv
  have hAB4 : a * b ^ 4 = 0 := (mul_eq_zero.mp h1).resolve_left twoFiftyTwo_ne_zero_p
  have h2 : (28 : ZMod p) * b ^ 7 = 0 := by
    linear_combination b ^ 3 * hv - 4 * a ^ 2 * hAB4
  have hb7 : b ^ 7 = 0 := (mul_eq_zero.mp h2).resolve_left twentyEight_ne_zero_p
  have hb0 : b = 0 := eq_zero_of_pow_eq_zero hb7
  have ha7 : a ^ 7 = 0 := by
    linear_combination a ^ 3 * hu + 14 * a * b ^ 2 * hv - 392 * b ^ 2 * hAB4
  have ha0 : a = 0 := eq_zero_of_pow_eq_zero ha7
  rcases h with ha | hb
  · exact ha ha0
  · exact hb hb0

/-- Non-vanishing preservation under homogeneous doubling: if `A ≠ 0 ∨ B ≠ 0`, then
`dblNum A B ≠ 0 ∨ dblDen A B ≠ 0`, and in fact at least one has nonzero coefficient at
degree `4 * max A.natDegree B.natDegree`. -/
private theorem dbl_top_coeff_or_ne_zero {A B : (ZMod p)[X]} (h : A ≠ 0 ∨ B ≠ 0) :
    (dblNum A B).coeff (4 * max A.natDegree B.natDegree) ≠ 0 ∨
    (dblDen A B).coeff (4 * max A.natDegree B.natDegree) ≠ 0 := by
  set d := max A.natDegree B.natDegree
  have hAd : A.natDegree ≤ d := le_max_left _ _
  have hBd : B.natDegree ≤ d := le_max_right _ _
  have htop : A.coeff d ≠ 0 ∨ B.coeff d ≠ 0 := by
    by_cases hAB : B.natDegree ≤ A.natDegree
    · have hdA : d = A.natDegree := max_eq_left hAB
      by_cases hA0 : A = 0
      · rcases h with hA | hB
        · exact absurd hA0 hA
        · right
          have hB0 : B.natDegree = 0 := by rw [hA0, Polynomial.natDegree_zero] at hAB; omega
          have hdB : d = B.natDegree := by rw [hdA, hA0, Polynomial.natDegree_zero, hB0]
          rw [hdB]; exact Polynomial.leadingCoeff_ne_zero.mpr hB
      · left; rw [hdA]; exact Polynomial.leadingCoeff_ne_zero.mpr hA0
    · have hdB : d = B.natDegree := max_eq_right (le_of_not_ge hAB)
      have hB0 : B ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hAB; omega
      right; rw [hdB]; exact Polynomial.leadingCoeff_ne_zero.mpr hB0
  have hB3 : (B ^ 3).natDegree ≤ 3 * d :=
    le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 3 hBd)
  have hA3 : (A ^ 3).natDegree ≤ 3 * d :=
    le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left 3 hAd)
  have hnum_coeff : (dblNum A B).coeff (4 * d) =
      A.coeff d ^ 4 - 56 * A.coeff d * B.coeff d ^ 3 := by
    unfold dblNum
    rw [Polynomial.coeff_sub, coeff_pow_of_natDegree_le 4 hAd,
      show Polynomial.C (56 : ZMod p) * A * B ^ 3 = Polynomial.C 56 * (A * B ^ 3) by ring,
      Polynomial.coeff_C_mul, show 4 * d = d + 3 * d by ring,
      coeff_mul_of_natDegree_le hAd hB3, coeff_pow_of_natDegree_le 3 hBd]
    ring
  have hden_coeff : (dblDen A B).coeff (4 * d) =
      4 * A.coeff d ^ 3 * B.coeff d + 28 * B.coeff d ^ 4 := by
    have hden_eq : dblDen A B =
        Polynomial.C 4 * (A ^ 3 * B) + Polynomial.C 28 * B ^ 4 := by
      unfold dblDen
      have h28 : (Polynomial.C (28 : ZMod p)) = Polynomial.C 4 * Polynomial.C 7 := by
        rw [← map_mul]; norm_num
      rw [h28]; ring
    rw [hden_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      show 4 * d = 3 * d + d by ring, coeff_mul_of_natDegree_le hA3 hBd,
      coeff_pow_of_natDegree_le 3 hAd, show 3 * d + d = 4 * d by ring,
      coeff_pow_of_natDegree_le 4 hBd]
    ring
  rw [hnum_coeff, hden_coeff]
  exact dbl_top_coeff_ne_zero htop

/-- **Exact Degree Quadrupling Lemma (`max_natDegree_dbl_eq`):**
Whenever `A ≠ 0 ∨ B ≠ 0`, homogeneous doubling on `secp256k1` **exactly quadruples** the degree:
`max (dblNum A B).natDegree (dblDen A B).natDegree = 4 * max A.natDegree B.natDegree`. -/
theorem max_natDegree_dbl_eq {A B : (ZMod p)[X]} (h : A ≠ 0 ∨ B ≠ 0) :
    max (dblNum A B).natDegree (dblDen A B).natDegree = 4 * max A.natDegree B.natDegree := by
  set d := max A.natDegree B.natDegree
  have hAd : A.natDegree ≤ d := le_max_left _ _
  have hBd : B.natDegree ≤ d := le_max_right _ _
  have hnum_le : (dblNum A B).natDegree ≤ 4 * d := by
    unfold dblNum
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_pow_le (by omega)
    · refine le_trans Polynomial.natDegree_mul_le ?_
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (56 : ZMod p)) (q := A)
      have h2 := Polynomial.natDegree_pow_le (p := B) (n := 3)
      simp only [Polynomial.natDegree_C, zero_add] at h1
      omega
  have hden_le : (dblDen A B).natDegree ≤ 4 * d := by
    unfold dblDen
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (Polynomial.C (4 : ZMod p) * B).natDegree ≤ d := by
      have := Polynomial.natDegree_mul_le (p := Polynomial.C (4 : ZMod p)) (q := B)
      simp only [Polynomial.natDegree_C, zero_add] at this
      omega
    have h2 : (A ^ 3 + Polynomial.C (7 : ZMod p) * B ^ 3).natDegree ≤ 3 * d := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_pow_le (by omega)
      · have h3 := Polynomial.natDegree_mul_le (p := Polynomial.C (7 : ZMod p)) (q := B ^ 3)
        have h4 := Polynomial.natDegree_pow_le (p := B) (n := 3)
        simp only [Polynomial.natDegree_C, zero_add] at h3
        omega
    omega
  have hge : 4 * d ≤ max (dblNum A B).natDegree (dblDen A B).natDegree := by
    rcases dbl_top_coeff_or_ne_zero h with hnum | hden
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero hnum) (le_max_left _ _)
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero hden) (le_max_right _ _)
  exact le_antisymm (max_le hnum_le hden_le) hge

/-- **Exact Degree 16× Amplification Lemma (`max_natDegree_quad_eq`):**
Whenever `A ≠ 0 ∨ B ≠ 0`, quadrupling `x(P) ↦ x(4P)` **exactly multiplies the degree by 16**:
`max (quadNum A B).natDegree (quadDen A B).natDegree = 16 * max A.natDegree B.natDegree`. -/
theorem max_natDegree_quad_eq {A B : (ZMod p)[X]} (h : A ≠ 0 ∨ B ≠ 0) :
    max (quadNum A B).natDegree (quadDen A B).natDegree = 16 * max A.natDegree B.natDegree := by
  have hdbl_ne : dblNum A B ≠ 0 ∨ dblDen A B ≠ 0 := by
    rcases dbl_top_coeff_or_ne_zero h with h1 | h2
    · left; intro h0; rw [h0, Polynomial.coeff_zero] at h1; exact h1 rfl
    · right; intro h0; rw [h0, Polynomial.coeff_zero] at h2; exact h2 rfl
  unfold quadNum quadDen
  rw [max_natDegree_dbl_eq hdbl_ne, max_natDegree_dbl_eq h]
  ring

/-! ## 2.2 Homogenized Composition `R(φ₂(X))` & Degree-Mismatch Obstruction -/

/-- Univariate doubling numerator `f₂(X) = X⁴ - 56 X`. -/
noncomputable def f₂ : (ZMod p)[X] := dblNum Polynomial.X 1

/-- Univariate doubling denominator `g₂(X) = 4 (X³ + 7)`. -/
noncomputable def g₂ : (ZMod p)[X] := dblDen Polynomial.X 1

private theorem f₂_eq : f₂ = Polynomial.X ^ 4 - Polynomial.C 56 * Polynomial.X := by
  simp [f₂, dblNum]

private theorem g₂_eq : g₂ = Polynomial.C 4 * (Polynomial.X ^ 3 + Polynomial.C 7) := by
  simp [g₂, dblDen]

private theorem f₂_natDegree : f₂.natDegree = 4 := by
  rw [f₂_eq]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · calc (Polynomial.C (56 : ZMod p) * Polynomial.X).natDegree
        ≤ (Polynomial.C (56 : ZMod p)).natDegree + Polynomial.X.natDegree :=
          Polynomial.natDegree_mul_le
      _ = 1 := by simp
      _ < (Polynomial.X ^ 4 : (ZMod p)[X]).natDegree := by simp

private theorem g₂_natDegree : g₂.natDegree = 3 := by
  rw [g₂_eq, Polynomial.natDegree_C_mul four_ne_zero_p]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

private theorem f₂_ne_zero : f₂ ≠ 0 := by
  intro h; have := congrArg Polynomial.natDegree h; rw [f₂_natDegree, Polynomial.natDegree_zero] at this; omega

private theorem g₂_ne_zero : g₂ ≠ 0 := by
  intro h; have := congrArg Polynomial.natDegree h; rw [g₂_natDegree, Polynomial.natDegree_zero] at this; omega

/-- Fixed-degree homogenization `homDbl d P = ∑_{i=0}^d P.coeff i * f₂^i * g₂^(d - i)` clearing
denominators from `P(φ₂(X))` whenever `P.natDegree ≤ d`. -/
noncomputable def homDbl (d : ℕ) (P : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * f₂ ^ i * g₂ ^ (d - i)

private theorem natDegree_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem natDegree_homDbl_le (d : ℕ) (P : (ZMod p)[X]) :
    (homDbl d P).natDegree ≤ 4 * d := by
  apply natDegree_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  calc (Polynomial.C (P.coeff i) * f₂ ^ i * g₂ ^ (d - i)).natDegree
      ≤ (Polynomial.C (P.coeff i) * f₂ ^ i).natDegree + (g₂ ^ (d - i)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ ((Polynomial.C (P.coeff i)).natDegree + (f₂ ^ i).natDegree) + (d - i) * g₂.natDegree :=
        Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
    _ ≤ (0 + i * f₂.natDegree) + (d - i) * g₂.natDegree := by
        simp only [Polynomial.natDegree_C]
        exact Nat.add_le_add_right (Nat.add_le_add_left Polynomial.natDegree_pow_le 0) _
    _ = 4 * i + 3 * (d - i) := by rw [f₂_natDegree, g₂_natDegree]; ring
    _ ≤ 4 * d := by omega

theorem eval_homDbl {d : ℕ} {P : (ZMod p)[X]} (hP : P.natDegree ≤ d)
    (x : ZMod p) (hg : g₂.eval x ≠ 0) :
    (homDbl d P).eval x = g₂.eval x ^ d * P.eval (f₂.eval x / g₂.eval x) := by
  rw [homDbl, Polynomial.eval_finsetSum]
  have hsum : P.eval (f₂.eval x / g₂.eval x) =
      ∑ i ∈ Finset.range (d + 1), P.coeff i * (f₂.eval x / g₂.eval x) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  have hpow : g₂.eval x ^ d = g₂.eval x ^ (d - i) * g₂.eval x ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  have hgi : g₂.eval x ^ i ≠ 0 := pow_ne_zero i hg
  field_simp [hgi]

/-- Because `deg f₂ = 4 > 3 = deg g₂`, the `i = P.natDegree` term of `homDbl d P` has strictly
highest degree `3 * d + P.natDegree`, so `homDbl d P ≠ 0` whenever `P ≠ 0` and `P.natDegree ≤ d`. -/
theorem homDbl_ne_zero {d : ℕ} {P : (ZMod p)[X]} (hP0 : P ≠ 0) (hPd : P.natDegree ≤ d) :
    homDbl d P ≠ 0 := by
  set r := P.natDegree
  have hrange : homDbl d P =
      ∑ i ∈ Finset.range (r + 1), Polynomial.C (P.coeff i) * f₂ ^ i * g₂ ^ (d - i) := by
    unfold homDbl
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hPd)) ?_
    intro i hi hnot
    rw [Finset.mem_range] at hi hnot
    have hgt : r < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul, zero_mul]
  rw [hrange, Finset.sum_range_succ]
  set low := ∑ i ∈ Finset.range r, Polynomial.C (P.coeff i) * f₂ ^ i * g₂ ^ (d - i)
  set top := Polynomial.C (P.coeff r) * f₂ ^ r * g₂ ^ (d - r)
  have hcr : P.coeff r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have htop_ne : top ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hcr) (pow_ne_zero r f₂_ne_zero))
      (pow_ne_zero (d - r) g₂_ne_zero)
  have htop_deg : top.natDegree = 3 * d + r := by
    unfold top
    rw [Polynomial.natDegree_mul
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hcr) (pow_ne_zero r f₂_ne_zero))
        (pow_ne_zero (d - r) g₂_ne_zero),
      Polynomial.natDegree_C_mul hcr, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      f₂_natDegree, g₂_natDegree]
    omega
  have hlow_lt : low.natDegree < top.natDegree ∨ low = 0 := by
    by_cases hr0 : r = 0
    · right; simp [low, hr0]
    · left
      rw [htop_deg]
      have hle : low.natDegree ≤ 3 * d + (r - 1) := by
        apply natDegree_sum_le
        intro i hi
        rw [Finset.mem_range] at hi
        calc (Polynomial.C (P.coeff i) * f₂ ^ i * g₂ ^ (d - i)).natDegree
            ≤ (Polynomial.C (P.coeff i) * f₂ ^ i).natDegree + (g₂ ^ (d - i)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff i)).natDegree + (f₂ ^ i).natDegree) +
                (d - i) * g₂.natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
          _ ≤ (0 + i * f₂.natDegree) + (d - i) * g₂.natDegree := by
              simp only [Polynomial.natDegree_C]
              exact Nat.add_le_add_right (Nat.add_le_add_left Polynomial.natDegree_pow_le 0) _
          _ = 4 * i + 3 * (d - i) := by rw [f₂_natDegree, g₂_natDegree]; ring
          _ ≤ 3 * d + (r - 1) := by omega
      omega
  intro hsum0
  rcases hlow_lt with hlt | hlow0
  · have hdeg := Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
    rw [hsum0, Polynomial.natDegree_zero, htop_deg] at hdeg
    have hlow_ne : low ≠ 0 := by
      intro hl0; rw [hl0, zero_add] at hsum0; exact htop_ne hsum0
    omega
  · rw [hlow0, zero_add] at hsum0
    exact htop_ne hsum0

/-- The Square-CDH functional-equation obstruction polynomial comparing `R(φ₂(X))` against
`φ₄(R(X))` for `R = A / B`. -/
noncomputable def squareCDHObstruction (A B : (ZMod p)[X]) : (ZMod p)[X] :=
  let d := max A.natDegree B.natDegree
  homDbl d A * quadDen A B - homDbl d B * quadNum A B

/-- **Degree-Mismatch Non-Vanishing Theorem (`squareCDH_obstruction_ne_zero`):**
For any coprime pair `A, B ∈ 𝔽_p[X]` with `d := max A.natDegree B.natDegree ≥ 1`, the obstruction
polynomial `homDbl d A * quadDen A B - homDbl d B * quadNum A B` is **identically nonzero**
(because `φ₄(A/B)` is coprime of exact degree `16d`, whereas `homDbl d A, homDbl d B` are nonzero
of degree `≤ 4d`). -/
theorem squareCDH_obstruction_ne_zero {A B : (ZMod p)[X]} (hcop : IsCoprime A B)
    (hd : 1 ≤ max A.natDegree B.natDegree) :
    squareCDHObstruction A B ≠ 0 := by
  set d := max A.natDegree B.natDegree
  have hA0 : A ≠ 0 := by
    intro h0
    rw [h0, isCoprime_zero_left] at hcop
    have hBdeg : B.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
    have : d = 0 := by simp [d, h0, hBdeg]
    omega
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, isCoprime_zero_right] at hcop
    have hAdeg : A.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
    have : d = 0 := by simp [d, h0, hAdeg]
    omega
  have hnum_ne : homDbl d A ≠ 0 := homDbl_ne_zero hA0 (le_max_left _ _)
  have hden_ne : homDbl d B ≠ 0 := homDbl_ne_zero hB0 (le_max_right _ _)
  have hcopQ : IsCoprime (quadNum A B) (quadDen A B) := isCoprime_quadNum_quadDen hcop
  intro hzero
  have heq : homDbl d A * quadDen A B = homDbl d B * quadNum A B := sub_eq_zero.mp hzero
  have hdvd_num : quadNum A B ∣ homDbl d A := by
    apply hcopQ.dvd_of_dvd_mul_right
    exact ⟨homDbl d B, by rw [heq, mul_comm]⟩
  have hdvd_den : quadDen A B ∣ homDbl d B := by
    apply hcopQ.symm.dvd_of_dvd_mul_right
    exact ⟨homDbl d A, by rw [← heq, mul_comm]⟩
  have hdeg_num : (quadNum A B).natDegree ≤ 4 * d :=
    le_trans (Polynomial.natDegree_le_of_dvd hdvd_num hnum_ne) (natDegree_homDbl_le d A)
  have hdeg_den : (quadDen A B).natDegree ≤ 4 * d :=
    le_trans (Polynomial.natDegree_le_of_dvd hdvd_den hden_ne) (natDegree_homDbl_le d B)
  have hdeg_quad : max (quadNum A B).natDegree (quadDen A B).natDegree = 16 * d :=
    max_natDegree_quad_eq (Or.inl hA0)
  have hmax_le : max (quadNum A B).natDegree (quadDen A B).natDegree ≤ 4 * d :=
    max_le hdeg_num hdeg_den
  omega

theorem natDegree_squareCDHObstruction_le (A B : (ZMod p)[X]) :
    (squareCDHObstruction A B).natDegree ≤ 20 * max A.natDegree B.natDegree := by
  dsimp only [squareCDHObstruction]
  set d := max A.natDegree B.natDegree
  have hq : max (quadNum A B).natDegree (quadDen A B).natDegree ≤ 16 * d := by
    by_cases h0 : A = 0 ∧ B = 0
    · simp [h0.1, h0.2, quadNum, quadDen, dblNum, dblDen]
    · have hor : A ≠ 0 ∨ B ≠ 0 := by tauto
      rw [max_natDegree_quad_eq hor]
  have hqNum : (quadNum A B).natDegree ≤ 16 * d := le_trans (le_max_left _ _) hq
  have hqDen : (quadDen A B).natDegree ≤ 16 * d := le_trans (le_max_right _ _) hq
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · have := Polynomial.natDegree_mul_le (p := homDbl d A) (q := quadDen A B)
    have h1 := natDegree_homDbl_le d A
    omega
  · have := Polynomial.natDegree_mul_le (p := homDbl d B) (q := quadNum A B)
    have h1 := natDegree_homDbl_le d B
    omega

/-! ## 2.3 Univariate Rational Square-CDH Lower Bounds on `secp256k1` -/

/-- A univariate rational function `A(X) / B(X)` over `𝔽_p` matches Bitcoin's `Square-CDH` map
`x(k • G) ↦ x(k² • G)` at scalar `k`. -/
def UniRatMatchesSquareCDH (A B : (ZMod p)[X]) (k : ℕ) : Prop :=
  B.eval (ptX k) ≠ 0 ∧ A.eval (ptX k) / B.eval (ptX k) = ptX ((k * k) % n)

/-- Reduce any pair `(A, B)` with `A ≠ 0 ∨ B ≠ 0` in `𝔽_p[X]` to a coprime pair `(A', B')` with
`max deg A' deg B' ≤ max deg A deg B` and identical rational values wherever `B(x) ≠ 0`. -/
private theorem exists_coprime_reduction {A B : (ZMod p)[X]} (h : A ≠ 0 ∨ B ≠ 0) :
    ∃ A' B' : (ZMod p)[X],
      IsCoprime A' B' ∧
      max A'.natDegree B'.natDegree ≤ max A.natDegree B.natDegree ∧
      ∀ x : ZMod p, B.eval x ≠ 0 →
        B'.eval x ≠ 0 ∧ A'.eval x / B'.eval x = A.eval x / B.eval x := by
  classical
  set g := EuclideanDomain.gcd A B
  have hg_ne : g ≠ 0 := by
    intro hg0
    rcases h with hA | hB
    · have hdvd : g ∣ A := EuclideanDomain.gcd_dvd_left A B
      rw [hg0, zero_dvd_iff] at hdvd
      exact hA hdvd
    · have hdvd : g ∣ B := EuclideanDomain.gcd_dvd_right A B
      rw [hg0, zero_dvd_iff] at hdvd
      exact hB hdvd
  obtain ⟨A', hA'⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨B', hB'⟩ := EuclideanDomain.gcd_dvd_right A B
  refine ⟨A', B', ?_, ?_, ?_⟩
  · refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
    have hmul : g * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B') = g * 1 := by
      calc g * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B')
          = (g * A') * EuclideanDomain.gcdA A B + (g * B') * EuclideanDomain.gcdB A B := by ring
        _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by rw [← hA', ← hB']
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne hmul
  · have hAdeg : A'.natDegree ≤ A.natDegree := by
      by_cases hA'0 : A' = 0
      · simp [hA'0]
      · rw [hA', Polynomial.natDegree_mul hg_ne hA'0]; omega
    have hBdeg : B'.natDegree ≤ B.natDegree := by
      by_cases hB'0 : B' = 0
      · simp [hB'0]
      · rw [hB', Polynomial.natDegree_mul hg_ne hB'0]; omega
    exact max_le (le_trans hAdeg (le_max_left _ _)) (le_trans hBdeg (le_max_right _ _))
  · intro x hBx
    have hBmul : B.eval x = g.eval x * B'.eval x := by rw [hB', Polynomial.eval_mul]
    have hAmul : A.eval x = g.eval x * A'.eval x := by rw [hA', Polynomial.eval_mul]
    rw [hBmul] at hBx
    have hgx : g.eval x ≠ 0 := left_ne_zero_of_mul hBx
    have hB'x : B'.eval x ≠ 0 := right_ne_zero_of_mul hBx
    refine ⟨hB'x, ?_⟩
    rw [hAmul, hBmul, mul_div_mul_left _ _ hgx]

/-- Helper: for any `1 ≤ k < n`, `1 ≤ (k * k) % n < n` and `1 ≤ (2 * k) % n < n`. -/
private theorem sq_mod_mem_Icc {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    1 ≤ (k * k) % n ∧ (k * k) % n < n := by
  refine ⟨?_, Nat.mod_lt _ n_prime.pos⟩
  by_contra h0
  have hmod0 : (k * k) % n = 0 := by omega
  have hdvd : n ∣ k * k := Nat.dvd_of_mod_eq_zero hmod0
  rcases n_prime.dvd_mul.mp hdvd with hk | hk <;>
    exact absurd (Nat.le_of_dvd (by omega) hk) (by omega)

private theorem two_mul_mod_mem_Icc {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    1 ≤ (2 * k) % n ∧ (2 * k) % n < n := by
  refine ⟨?_, Nat.mod_lt _ n_prime.pos⟩
  by_contra h0
  have hmod0 : (2 * k) % n = 0 := by omega
  have hdvd : n ∣ 2 * k := Nat.dvd_of_mod_eq_zero hmod0
  rcases n_prime.dvd_mul.mp hdvd with h2 | hk
  · have hle : n ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hgt : 2 < n := by decide
    omega
  · exact absurd (Nat.le_of_dvd (by omega) hk) (by omega)

/-- Constant-function root bound: any constant `c : ZMod p` matches `ptX ((k * k) % n)` on at
most 4 scalars `k ∈ Icc 1 (n - 1)` (since `k² ≡ ±m (mod n)` has at most 4 roots mod prime `n`). -/
private theorem card_const_square_cdh_le_four (c : ZMod p) (T : Finset ℕ)
    (hT : T ⊆ Finset.Icc 1 (n - 1)) (hconst : ∀ k ∈ T, ptX ((k * k) % n) = c) :
    T.card ≤ 4 := by
  classical
  by_cases hne : T.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hne
    have hk₀_mem := Finset.mem_Icc.mp (hT hk₀)
    have hn_pos : 0 < n := n_prime.pos
    have hk₀_lt : k₀ < n := by omega
    set m₀ := (k₀ * k₀) % n
    obtain ⟨hm₀1, hm₀n⟩ := sq_mod_mem_Icc hk₀_mem.1 hk₀_lt
    obtain ⟨hns₀, hP₀, _, _⟩ := pt_spec hm₀1 hm₀n
    set Q : (ZMod n)[X] := Polynomial.X ^ 4 - Polynomial.C ((k₀ : ZMod n) ^ 4)
    have hQne : Q ≠ 0 := by
      have hmon : Q.Monic := by
        unfold Q
        exact Polynomial.monic_X_pow_sub_C _ (by decide)
      exact hmon.ne_zero
    have hQdeg : Q.natDegree ≤ 4 := by
      unfold Q
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    have himg_sub : T.image (fun k : ℕ => (k : ZMod n)) ⊆
        Finset.univ.filter (fun x : ZMod n => Q.eval x = 0) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hk_mem := Finset.mem_Icc.mp (hT hk)
      have hk_lt : k < n := by omega
      set m := (k * k) % n
      obtain ⟨hm1, hmn⟩ := sq_mod_mem_Icc hk_mem.1 hk_lt
      obtain ⟨hns, hP, _, _⟩ := pt_spec hm1 hmn
      have hX : ptX m = ptX m₀ := (hconst k hk).trans (hconst k₀ hk₀).symm
      have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns) (h₂ := hns₀)).mp hX
      rw [← hP, ← hP₀] at hiff
      have hsq_eq : (k : ZMod n) ^ 2 = (k₀ : ZMod n) ^ 2 ∨
          (k : ZMod n) ^ 2 = -((k₀ : ZMod n) ^ 2) := by
        rcases hiff with heq | hneg
        · left
          have hsub : (m : ZMod n) • gen = (m₀ : ZMod n) • gen := by
            ext
            rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt hmn, Nat.mod_eq_of_lt hm₀n]
            exact heq
          have hm_eq : (m : ZMod n) = (m₀ : ZMod n) := smul_gen_bijective.1 hsub
          simpa [m, m₀, ZMod.natCast_mod, sq] using hm_eq
        · right
          have hsum : (m + m₀) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
          have hsub : ((m + m₀ : ℕ) : ZMod n) • gen = 0 := by
            ext
            rw [zmod_smul_gen_val, ZMod.val_natCast]
            have hmod : ((m + m₀) % n) • G = (m + m₀) • G := by
              conv_rhs => rw [← Nat.div_add_mod (m + m₀) n, mul_comm n ((m + m₀) / n)]
              rw [add_nsmul, mul_nsmul', n_nsmul_G, nsmul_zero, zero_add]
            rw [hmod, hsum]; rfl
          have hz : ((m + m₀ : ℕ) : ZMod n) = 0 :=
            smul_gen_bijective.1 (hsub.trans (zero_smul (ZMod n) gen).symm)
          have hadd : (k : ZMod n) ^ 2 + (k₀ : ZMod n) ^ 2 = 0 := by
            simpa [m, m₀, ZMod.natCast_mod, sq] using hz
          exact eq_neg_of_add_eq_zero_left hadd
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rcases hsq_eq with hpos | hneg
      · have : (k : ZMod n) ^ 4 = ((k : ZMod n) ^ 2) ^ 2 := by ring
        rw [this, hpos]; ring
      · have : (k : ZMod n) ^ 4 = ((k : ZMod n) ^ 2) ^ 2 := by ring
        rw [this, hneg]; ring
    have hinj : Set.InjOn (fun k : ℕ => (k : ZMod n)) (T : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Icc.mp (hT hk₁)
      have h2 := Finset.mem_Icc.mp (hT hk₂)
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : k₁ < n), Nat.mod_eq_of_lt (by omega : k₂ < n)] at hval
      exact hval
    calc T.card = (T.image (fun k : ℕ => (k : ZMod n))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter fun x : ZMod n => Q.eval x = 0).card := Finset.card_le_card himg_sub
      _ ≤ Q.natDegree := card_roots_univ_le Q hQne
      _ ≤ 4 := hQdeg
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 4

/-- Doubling-pair count bound for any univariate polynomial vanishing at `ptX k` on `T ⊆ Icc 1 (n - 1)`:
`T.card ≤ 2 * P.natDegree` whenever `P ≠ 0`. -/
private theorem card_roots_on_Icc_le_two_mul_natDegree {P : (ZMod p)[X]} (hP : P ≠ 0)
    (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 (n - 1)) (hroot : ∀ k ∈ T, P.eval (ptX k) = 0) :
    T.card ≤ 2 * P.natDegree := by
  classical
  have hn_odd : n % 2 = 1 := by decide
  set half := (n - 1) / 2
  set T₁ := T.filter (· ≤ half)
  set T₂ := T.filter (fun k => ¬ k ≤ half)
  have hsplit : T.card = T₁.card + T₂.card :=
    (Finset.card_filter_add_card_filter_not (s := T) (p := (· ≤ half))).symm
  have hT₁_sub : T₁ ⊆ Finset.Icc 1 half := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hmem := Finset.mem_Icc.mp (hT hk.1)
    exact Finset.mem_Icc.mpr ⟨hmem.1, hk.2⟩
  have hT₁_le : T₁.card ≤ P.natDegree := by
    have hinj : Set.InjOn ptX (T₁ : Set ℕ) := ptX_injOn_half.mono (Finset.coe_subset.mpr hT₁_sub)
    have himg : T₁.image ptX ⊆ P.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      exact hroot k (Finset.mem_filter.mp hk).1
    calc T₁.card = (T₁.image ptX).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hT₂_le : T₂.card ≤ P.natDegree := by
    set T₂' := T₂.image (fun k => n - k)
    have hinj_neg : Set.InjOn (fun k => n - k) (T₂ : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := Finset.mem_Icc.mp (hT (Finset.mem_filter.mp hk₁).1)
      have h2 := Finset.mem_Icc.mp (hT (Finset.mem_filter.mp hk₂).1)
      omega
    have hT₂'_sub : T₂' ⊆ Finset.Icc 1 half := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      rw [Finset.mem_filter] at hk
      have hmem := Finset.mem_Icc.mp (hT hk.1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn ptX (T₂' : Set ℕ) := ptX_injOn_half.mono (Finset.coe_subset.mpr hT₂'_sub)
    have himg : T₂'.image ptX ⊆ P.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [Finset.mem_image] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      have hkT := (Finset.mem_filter.mp hk).1
      have hmem := Finset.mem_Icc.mp (hT hkT)
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, (pt_neg hmem.1 (by omega)).1]
      exact hroot k hkT
    calc T₂.card = T₂'.card := (Finset.card_image_of_injOn hinj_neg).symm
      _ = (T₂'.image ptX).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- **Unconditional Non-Generic Square-CDH Doubling-Pair Bound on `secp256k1`:**
For any univariate rational function `A(X) / B(X)` over `𝔽_p` matching `x(k • G) ↦ x(k² • G)` on
every `k ∈ S ⊆ Icc 1 (n - 1)`, the number of doubling pairs
`M = #{k ∈ S | (2 * k) % n ∈ S}` satisfies:
1. `M ≤ 40 * max A.natDegree B.natDegree + 4`, and
2. `2 * S.card ≤ (n - 1) + (40 * max A.natDegree B.natDegree + 4)`. -/
theorem secp256k1_square_cdh_rat_bound (A B : (ZMod p)[X])
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n - 1))
    (hmatch : ∀ k ∈ S, UniRatMatchesSquareCDH A B k) :
    (S.filter fun k => (2 * k) % n ∈ S).card ≤ 40 * max A.natDegree B.natDegree + 4 ∧
    2 * S.card ≤ (n - 1) + (40 * max A.natDegree B.natDegree + 4) := by
  classical
  set T := S.filter fun k => (2 * k) % n ∈ S
  have hT_sub : T ⊆ Finset.Icc 1 (n - 1) := Finset.Subset.trans (Finset.filter_subset _ S) hS
  -- First prove `T.card ≤ 40 * max A.natDegree B.natDegree + 4`.
  have hT_bound : T.card ≤ 40 * max A.natDegree B.natDegree + 4 := by
    by_cases hAB0 : A = 0 ∧ B = 0
    · have hTempty : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        have hm := hmatch k (Finset.mem_filter.mp hk).1
        unfold UniRatMatchesSquareCDH at hm
        rw [hAB0.2, Polynomial.eval_zero] at hm
        exact hm.1 rfl
      rw [hTempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hor : A ≠ 0 ∨ B ≠ 0 := by tauto
      obtain ⟨A', B', hcop, hdeg_le, hred⟩ := exists_coprime_reduction hor
      set d' := max A'.natDegree B'.natDegree
      have hmatch' : ∀ k ∈ T,
          UniRatMatchesSquareCDH A' B' k ∧ UniRatMatchesSquareCDH A' B' ((2 * k) % n) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        obtain ⟨hBk, hAk⟩ := hmatch k hk.1
        obtain ⟨hB2k, hA2k⟩ := hmatch ((2 * k) % n) hk.2
        obtain ⟨hB'k, heq1⟩ := hred (ptX k) hBk
        obtain ⟨hB'2k, heq2⟩ := hred (ptX ((2 * k) % n)) hB2k
        exact ⟨⟨hB'k, heq1.trans hAk⟩, ⟨hB'2k, heq2.trans hA2k⟩⟩
      by_cases hd'0 : d' = 0
      · -- Constant rational function case: at most 4 solutions.
        have hA'deg : A'.natDegree = 0 := by omega
        have hB'deg : B'.natDegree = 0 := by omega
        have hA'C := Polynomial.eq_C_of_natDegree_eq_zero hA'deg
        have hB'C := Polynomial.eq_C_of_natDegree_eq_zero hB'deg
        have hconst : ∀ k ∈ T, ptX ((k * k) % n) = A'.coeff 0 / B'.coeff 0 := by
          intro k hk
          have hm := (hmatch' k hk).1
          unfold UniRatMatchesSquareCDH at hm
          rw [hA'C, hB'C, Polynomial.eval_C, Polynomial.eval_C] at hm
          exact hm.2.symm
        have h4 := card_const_square_cdh_le_four (A'.coeff 0 / B'.coeff 0) T hT_sub hconst
        omega
      · -- Non-constant case `d' ≥ 1`: every `k ∈ T` is a root of the nonzero obstruction of deg ≤ 20 d'.
        have hd'1 : 1 ≤ d' := by omega
        have hobst_ne : squareCDHObstruction A' B' ≠ 0 :=
          squareCDH_obstruction_ne_zero hcop hd'1
        have hobst_deg : (squareCDHObstruction A' B').natDegree ≤ 20 * d' :=
          natDegree_squareCDHObstruction_le A' B'
        have hroot : ∀ k ∈ T, (squareCDHObstruction A' B').eval (ptX k) = 0 := by
          intro k hk
          have hk_mem := Finset.mem_Icc.mp (hT_sub hk)
          have hk_lt : k < n := by omega
          obtain ⟨⟨hB'k, hrat_k⟩, ⟨hB'2k, hrat_2k⟩⟩ := hmatch' k hk
          -- 1. Evaluate `homDbl d' A'` and `homDbl d' B'` at `ptX k`.
          obtain ⟨hg₂_ne, hptX_2k⟩ := ptX_two_mul hk_mem.1 hk_lt
          have hg₂_eval : g₂.eval (ptX k) = 4 * (ptX k ^ 3 + 7) := by
            simp [g₂_eq]
          have hf₂_eval : f₂.eval (ptX k) = ptX k ^ 4 - 56 * ptX k := by
            simp [f₂_eq]
          have hg₂_x : g₂.eval (ptX k) ≠ 0 := by rw [hg₂_eval]; exact hg₂_ne
          have hphi2 : f₂.eval (ptX k) / g₂.eval (ptX k) = ptX ((2 * k) % n) := by
            rw [hf₂_eval, hg₂_eval, ← hptX_2k, ptX_mod]
          have hnum1 : (homDbl d' A').eval (ptX k) =
              g₂.eval (ptX k) ^ d' * A'.eval (ptX ((2 * k) % n)) := by
            rw [eval_homDbl (le_max_left _ _) (ptX k) hg₂_x, hphi2]
          have hden1 : (homDbl d' B').eval (ptX k) =
              g₂.eval (ptX k) ^ d' * B'.eval (ptX ((2 * k) % n)) := by
            rw [eval_homDbl (le_max_right _ _) (ptX k) hg₂_x, hphi2]
          -- 2. Evaluate `quadNum A' B'` and `quadDen A' B'` at `ptX k`.
          set m := (k * k) % n
          obtain ⟨hm1, hmn⟩ := sq_mod_mem_Icc hk_mem.1 hk_lt
          obtain ⟨hm_den, hm_dbl⟩ := ptX_two_mul hm1 hmn
          set m2 := (2 * m) % n
          obtain ⟨hm2_1, hm2_n⟩ := two_mul_mod_mem_Icc hm1 hmn
          obtain ⟨hm2_den, hm2_dbl⟩ := ptX_two_mul hm2_1 hm2_n
          have hstep1 := eval_dbl_div hB'k hrat_k hm_den
          have hstep1_eq : (dblNum A' B').eval (ptX k) / (dblDen A' B').eval (ptX k) = ptX m2 := by
            have hn_ev : (dblNum A' B').eval (ptX k) =
                A'.eval (ptX k) ^ 4 - 56 * A'.eval (ptX k) * B'.eval (ptX k) ^ 3 := by
              simp [dblNum]
            have hd_ev : (dblDen A' B').eval (ptX k) =
                4 * B'.eval (ptX k) * (A'.eval (ptX k) ^ 3 + 7 * B'.eval (ptX k) ^ 3) := by
              simp [dblDen]
            rw [hn_ev, hd_ev, hstep1.2, ← hm_dbl, ptX_mod]
          have hdblDen_ne : (dblDen A' B').eval (ptX k) ≠ 0 := by
            have hd_ev : (dblDen A' B').eval (ptX k) =
                4 * B'.eval (ptX k) * (A'.eval (ptX k) ^ 3 + 7 * B'.eval (ptX k) ^ 3) := by
              simp [dblDen]
            rw [hd_ev]; exact hstep1.1
          have hstep2 := eval_dbl_div hdblDen_ne hstep1_eq hm2_den
          have hquad_eq :
              (quadNum A' B').eval (ptX k) / (quadDen A' B').eval (ptX k) =
              ptX (((2 * k) % n * ((2 * k) % n)) % n) := by
            have hn_ev : (quadNum A' B').eval (ptX k) =
                (dblNum A' B').eval (ptX k) ^ 4 -
                  56 * (dblNum A' B').eval (ptX k) * (dblDen A' B').eval (ptX k) ^ 3 := by
              simp [quadNum, dblNum]
            have hd_ev : (quadDen A' B').eval (ptX k) =
                4 * (dblDen A' B').eval (ptX k) *
                  ((dblNum A' B').eval (ptX k) ^ 3 + 7 * (dblDen A' B').eval (ptX k) ^ 3) := by
              simp [quadDen, dblDen]
            rw [hn_ev, hd_ev, hstep2.2, ← hm2_dbl]
            -- Show `ptX (2 * m2) = ptX (((2 * k) % n * ((2 * k) % n)) % n)` via mod-`n` congruence.
            have hmod_eq : (2 * m2) % n = ((2 * k) % n * ((2 * k) % n)) % n := by
              have h1 : (2 * m2) % n = (4 * (k * k)) % n := by
                simp only [m2, m]
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
                  show 2 * (2 * ((k * k) % n)) = 4 * ((k * k) % n) by ring,
                  Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              have h2 : ((2 * k) % n * ((2 * k) % n)) % n = (4 * (k * k)) % n := by
                rw [← Nat.mul_mod, show (2 * k) * (2 * k) = 4 * (k * k) by ring]
              rw [h1, h2]
            rw [← ptX_mod (2 * m2), hmod_eq]
          have hquadDen_ne : (quadDen A' B').eval (ptX k) ≠ 0 := by
            have hd_ev : (quadDen A' B').eval (ptX k) =
                4 * (dblDen A' B').eval (ptX k) *
                  ((dblNum A' B').eval (ptX k) ^ 3 + 7 * (dblDen A' B').eval (ptX k) ^ 3) := by
              simp [quadDen, dblDen]
            rw [hd_ev]; exact hstep2.1
          -- 3. Combine: both fractions equal `ptX (((2 * k) % n)^2 % n)`, so cross-product vanishes.
          have hden1_ne : (homDbl d' B').eval (ptX k) ≠ 0 := by
            rw [hden1]
            exact mul_ne_zero (pow_ne_zero d' hg₂_x) hB'2k
          have hfrac1 : (homDbl d' A').eval (ptX k) / (homDbl d' B').eval (ptX k) =
              ptX (((2 * k) % n * ((2 * k) % n)) % n) := by
            rw [hnum1, hden1, mul_div_mul_left _ _ (pow_ne_zero d' hg₂_x), hrat_2k]
          have hcross : (homDbl d' A').eval (ptX k) * (quadDen A' B').eval (ptX k) =
              (homDbl d' B').eval (ptX k) * (quadNum A' B').eval (ptX k) := by
            have hEq := hfrac1.trans hquad_eq.symm
            rw [div_eq_div_iff hden1_ne hquadDen_ne] at hEq
            linear_combination hEq
          simp only [squareCDHObstruction, Polynomial.eval_sub, Polynomial.eval_mul]
          exact sub_eq_zero.mpr hcross
        have hcard := card_roots_on_Icc_le_two_mul_natDegree hobst_ne T hT_sub hroot
        omega
  -- Second, prove the pigeonhole relation `2 * S.card ≤ (n - 1) + T.card`.
  set U := Finset.Icc 1 (n - 1)
  set S' := U.filter fun k => (2 * k) % n ∈ S
  have hS'_card : S'.card = S.card := by
    have hinj : Set.InjOn (fun k => (2 * k) % n) (S' : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
      have hz : ((2 * k₁ : ℕ) : ZMod n) = ((2 * k₂ : ℕ) : ZMod n) := by
        rw [← ZMod.natCast_mod (2 * k₁), ← ZMod.natCast_mod (2 * k₂), heq]
      push_cast at hz
      have hk_eq : (k₁ : ZMod n) = (k₂ : ZMod n) :=
        mul_left_cancel₀ (two_ne_zero_of_prime_ne_two secp_n_ne_two) hz
      have hval := congrArg ZMod.val hk_eq
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : k₁ < n), Nat.mod_eq_of_lt (by omega : k₂ < n)] at hval
      exact hval
    have himg : S'.image (fun k => (2 * k) % n) = S := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
      · intro hy
        have hyU := Finset.mem_Icc.mp (hS hy)
        set x : ℕ := ((2 : ZMod n)⁻¹ * (y : ZMod n)).val
        have hy_ne : (y : ZMod n) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff y n).mp h0
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hx_ne_z : (2 : ZMod n)⁻¹ * (y : ZMod n) ≠ 0 :=
          mul_ne_zero (inv_ne_zero (two_ne_zero_of_prime_ne_two secp_n_ne_two)) hy_ne
        have hx_pos : 1 ≤ x := by
          by_contra h0
          have hx0 : x = 0 := by omega
          exact hx_ne_z ((ZMod.val_eq_zero _).mp hx0)
        have hx_lt : x < n := ZMod.val_lt _
        have h2x : (2 * x) % n = y := by
          have hz : ((2 * x : ℕ) : ZMod n) = (y : ZMod n) := by
            push_cast
            simp only [x, ZMod.natCast_zmod_val, ← mul_assoc,
              mul_inv_cancel₀ (two_ne_zero_of_prime_ne_two secp_n_ne_two), one_mul]
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : y < n)] at hval
          exact hval
        refine ⟨x, ?_, h2x⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_Icc.mpr ⟨hx_pos, by omega⟩, h2x ▸ hy⟩
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hT_inter : T = S ∩ S' := by
    ext k
    simp only [T, S', Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨hkS, h2kS⟩ => ⟨hkS, hS hkS, h2kS⟩, fun ⟨hkS, _, h2kS⟩ => ⟨hkS, h2kS⟩⟩
  have hunion : (S ∪ S').card + (S ∩ S').card = S.card + S'.card :=
    Finset.card_union_add_card_inter S S'
  have hunion_le : (S ∪ S').card ≤ n - 1 := by
    calc (S ∪ S').card ≤ U.card := Finset.card_le_card (Finset.union_subset hS (Finset.filter_subset _ U))
      _ = n - 1 := by simp [U, Nat.card_Icc]
  rw [← hT_inter, hS'_card] at hunion
  exact ⟨hT_bound, by omega⟩

/-- **Exact Univariate Square-CDH Exponential Degree Floor on Bitcoin's `secp256k1`:**
Every univariate rational function `A(X) / B(X)` computing exact `x(k • G) ↦ x(k² • G)` on
`secp256k1` satisfies **`2 ^ 249 < max A.natDegree B.natDegree`**. -/
theorem secp256k1_square_cdh_exact_rat_degree (A B : (ZMod p)[X])
    (hmatch : ∀ k : ℕ, 1 ≤ k → k < n → UniRatMatchesSquareCDH A B k) :
    2 ^ 249 < max A.natDegree B.natDegree := by
  have h := (secp256k1_square_cdh_rat_bound A B (Finset.Icc 1 (n - 1)) (Finset.Subset.refl _)
    (fun k hk => by
      have hm := Finset.mem_Icc.mp hk
      exact hmatch k hm.1 (by omega))).2
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp [Nat.card_Icc]
  rw [hcard] at h
  have hsmall : 40 * 2 ^ 249 + 5 < n := by decide
  omega

/-- **`3/4`-Approximate Univariate Square-CDH Exponential Degree Floor on Bitcoin's `secp256k1`:**
Even if `A(X) / B(X)` only matches `x(k • G) ↦ x(k² • G)` on a subset `S ⊆ Icc 1 (n - 1)` of size
at least `3/4` (`4 * S.card ≥ 3 * (n - 1)`), it *still* satisfies
**`2 ^ 248 < max A.natDegree B.natDegree`**. -/
theorem secp256k1_square_cdh_three_quarters_rat_degree (A B : (ZMod p)[X])
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n - 1))
    (hfrac : 3 * (n - 1) ≤ 4 * S.card)
    (hmatch : ∀ k ∈ S, UniRatMatchesSquareCDH A B k) :
    2 ^ 248 < max A.natDegree B.natDegree := by
  have h := (secp256k1_square_cdh_rat_bound A B S hS hmatch).2
  have hsmall : 80 * 2 ^ 248 + 9 < n := by decide
  omega

/-! ## 2.4 Bivariate Rational Functions & `RatArithCircuit` Upgrade (with Division `/` Gates) -/

/-- A bivariate rational function `P(X, Y) / Q(X, Y)` matches Bitcoin's `Square-CDH` map at `k`. -/
def BivarRatMatchesSquareCDH (P Q : MvPolynomial (Fin 2) (ZMod p)) (k : ℕ) : Prop :=
  MvPolynomial.eval ![ptX k, ptY k] Q ≠ 0 ∧
  MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q = ptX ((k * k) % n)

/-- Tight odd-in-`Y` curve-reduction degree bound: whenever `reduceB P ≠ 0`,
`2 * (reduceB P).natDegree + 3 ≤ 3 * P.totalDegree`. -/
private theorem two_mul_natDegree_reduceB_add_three_le (P : MvPolynomial (Fin 2) (ZMod p))
    (hB : reduceB P ≠ 0) :
    2 * (reduceB P).natDegree + 3 ≤ 3 * P.totalDegree := by
  -- Every odd-in-`Y` monomial `(a, 2q + 1) ∈ P.support` satisfies `2 * (a + 3q) + 3 ≤ 3 * (a + 2q + 1) ≤ 3 * totalDegree P`.
  have hterm : ∀ m ∈ P.support,
      (if m 1 % 2 = 1 then
        Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C 7) ^ (m 1 / 2)
      else 0).natDegree ≤ (3 * P.totalDegree - 3) / 2 := by
    intro m hm
    split_ifs with hodd
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
        exact h
      have hdeg : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree ≤
            m 0 + 3 * (m 1 / 2) := by
        have h3 : (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree ≤ 3 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)) ^ (m 1 / 2)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C (7 : ZMod p)).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h3) _
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  have h1 : (reduceB P).natDegree ≤ (3 * P.totalDegree - 3) / 2 :=
    natDegree_sum_le P.support _ _ hterm
  -- Since `reduceB P ≠ 0`, `P.totalDegree ≥ 1` (at least one monomial has `m 1 % 2 = 1`).
  have hD1 : 1 ≤ P.totalDegree := by
    by_contra hD0
    have h0 : P.totalDegree = 0 := by omega
    have hB0 : reduceB P = 0 := by
      unfold reduceB
      refine Finset.sum_eq_zero fun m hm => ?_
      have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
        exact h
      have hm1 : m 1 = 0 := by omega
      simp [hm1]
    exact hB hB0
  omega

/-- Curve-conjugate symmetrization `(R(x, y) + R(x, -y)) / 2` reduces any bivariate rational
function `P(X, Y) / Q(X, Y)` to a univariate rational function `A_sym(X) / B_sym(X)` of degree
at most `3 * max P.totalDegree Q.totalDegree`, matching `Square-CDH` at every `k` where `P / Q`
matches both `k` and `n - k`. -/
theorem symmetrize_bivar_square_cdh (P Q : MvPolynomial (Fin 2) (ZMod p)) :
    ∃ A B : (ZMod p)[X],
      max A.natDegree B.natDegree ≤ 3 * max P.totalDegree Q.totalDegree ∧
      ∀ k : ℕ, 1 ≤ k → k < n →
        BivarRatMatchesSquareCDH P Q k →
        BivarRatMatchesSquareCDH P Q (n - k) →
        UniRatMatchesSquareCDH A B k := by
  set D := max P.totalDegree Q.totalDegree
  set A₁ := reduceA P
  set B₁ := reduceB P
  set A₂ := reduceA Q
  set B₂ := reduceB Q
  set Asym : (ZMod p)[X] := A₁ * A₂ - hP * B₁ * B₂
  set Bsym : (ZMod p)[X] := A₂ ^ 2 - hP * B₂ ^ 2
  have hhP_deg : hP.natDegree = 3 := by
    unfold hP
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hA₁ : 2 * A₁.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le P) (by omega)
  have hA₂ : 2 * A₂.natDegree ≤ 3 * D :=
    le_trans (two_mul_natDegree_reduceA_le Q) (by omega)
  have hAsym_deg : Asym.natDegree ≤ 3 * D := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := A₁) (q := A₂)
      omega
    · by_cases hB₁0 : B₁ = 0
      · simp [hB₁0]
      · by_cases hB₂0 : B₂ = 0
        · simp [hB₂0]
        · have h1 : 2 * B₁.natDegree + 3 ≤ 3 * D :=
            le_trans (two_mul_natDegree_reduceB_add_three_le P hB₁0)
              (Nat.mul_le_mul_left 3 (le_max_left _ _))
          have h2 : 2 * B₂.natDegree + 3 ≤ 3 * D :=
            le_trans (two_mul_natDegree_reduceB_add_three_le Q hB₂0)
              (Nat.mul_le_mul_left 3 (le_max_right _ _))
          have h3 := Polynomial.natDegree_mul_le (p := hP * B₁) (q := B₂)
          have h4 := Polynomial.natDegree_mul_le (p := hP) (q := B₁)
          rw [hhP_deg] at h4
          omega
  have hBsym_deg : Bsym.natDegree ≤ 3 * D := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_pow_le (p := A₂) (n := 2)
      omega
    · by_cases hB₂0 : B₂ = 0
      · simp [hB₂0]
      · have h2 : 2 * B₂.natDegree + 3 ≤ 3 * D :=
          le_trans (two_mul_natDegree_reduceB_add_three_le Q hB₂0)
            (Nat.mul_le_mul_left 3 (le_max_right _ _))
        have h3 := Polynomial.natDegree_mul_le (p := hP) (q := B₂ ^ 2)
        have h4 := Polynomial.natDegree_pow_le (p := B₂) (n := 2)
        rw [hhP_deg] at h3
        omega
  refine ⟨Asym, Bsym, max_le hAsym_deg hBsym_deg, ?_⟩
  intro k hk1 hkn ⟨hQk, hPk⟩ ⟨hQnk, hPnk⟩
  obtain ⟨_, _, _, hcurve⟩ := pt_spec hk1 hkn
  have hneg := pt_neg hk1 hkn
  have hcurve_neg : ptY (n - k) ^ 2 = ptX (n - k) ^ 3 + 7 := by
    rw [hneg.1, hneg.2, neg_sq]; exact hcurve
  have hP_eval : MvPolynomial.eval ![ptX k, ptY k] P =
      A₁.eval (ptX k) + ptY k * B₁.eval (ptX k) := eval_reduce_eq P hcurve
  have hQ_eval : MvPolynomial.eval ![ptX k, ptY k] Q =
      A₂.eval (ptX k) + ptY k * B₂.eval (ptX k) := eval_reduce_eq Q hcurve
  have hP_neg_eval : MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P =
      A₁.eval (ptX k) - ptY k * B₁.eval (ptX k) := by
    rw [eval_reduce_eq P hcurve_neg, hneg.1, hneg.2]; ring
  have hQ_neg_eval : MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q =
      A₂.eval (ptX k) - ptY k * B₂.eval (ptX k) := by
    rw [eval_reduce_eq Q hcurve_neg, hneg.1, hneg.2]; ring
  have hBsym_eval : Bsym.eval (ptX k) =
      MvPolynomial.eval ![ptX k, ptY k] Q * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q := by
    rw [hQ_eval, hQ_neg_eval]
    simp only [Bsym, hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination B₂.eval (ptX k) ^ 2 * hcurve
  have hBsym_ne : Bsym.eval (ptX k) ≠ 0 := by
    rw [hBsym_eval]; exact mul_ne_zero hQk hQnk
  have hsq_neg : ((n - k) * (n - k)) % n = (k * k) % n := by
    have hz : (((n - k) * (n - k) : ℕ) : ZMod n) = ((k * k : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hkn), ZMod.natCast_self, zero_sub]
      ring
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  rw [hsq_neg] at hPnk
  refine ⟨hBsym_ne, ?_⟩
  have h2Asym : 2 * Asym.eval (ptX k) =
      MvPolynomial.eval ![ptX k, ptY k] P * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q +
      MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P * MvPolynomial.eval ![ptX k, ptY k] Q := by
    rw [hP_eval, hQ_eval, hP_neg_eval, hQ_neg_eval]
    simp only [Asym, hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination 2 * B₁.eval (ptX k) * B₂.eval (ptX k) * hcurve
  have hsum_div :
      (2 * Asym.eval (ptX k)) / Bsym.eval (ptX k) = 2 * ptX ((k * k) % n) := by
    rw [h2Asym, hBsym_eval]
    calc (MvPolynomial.eval ![ptX k, ptY k] P * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q +
            MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P * MvPolynomial.eval ![ptX k, ptY k] Q) /
          (MvPolynomial.eval ![ptX k, ptY k] Q * MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q)
        = MvPolynomial.eval ![ptX k, ptY k] P / MvPolynomial.eval ![ptX k, ptY k] Q +
          MvPolynomial.eval ![ptX (n - k), ptY (n - k)] P /
            MvPolynomial.eval ![ptX (n - k), ptY (n - k)] Q := by
          field_simp [hQk, hQnk]
      _ = ptX ((k * k) % n) + ptX ((k * k) % n) := by rw [hPk, hPnk]
      _ = 2 * ptX ((k * k) % n) := by ring
  apply mul_left_cancel₀ two_ne_zero_p
  rw [← mul_div_assoc, hsum_div]

/-- **Exact Bivariate Rational Square-CDH Exponential Degree Floor on Bitcoin's `secp256k1`:**
Every bivariate rational function `P(X, Y) / Q(X, Y)` computing exact `(x_k, y_k) ↦ x(k² • G)`
satisfies **`2 ^ 248 < max P.totalDegree Q.totalDegree`** (and hence `2 ^ 247 < ...`). -/
theorem secp256k1_square_cdh_exact_bivar_rat_degree (P Q : MvPolynomial (Fin 2) (ZMod p))
    (hmatch : ∀ k : ℕ, 1 ≤ k → k < n → BivarRatMatchesSquareCDH P Q k) :
    2 ^ 248 < max P.totalDegree Q.totalDegree := by
  obtain ⟨A, B, hdeg, huni⟩ := symmetrize_bivar_square_cdh P Q
  have hbound := (secp256k1_square_cdh_rat_bound A B (Finset.Icc 1 (n - 1)) (Finset.Subset.refl _)
    (fun k hk => by
      have hm := Finset.mem_Icc.mp hk
      exact huni k hm.1 (by omega) (hmatch k hm.1 (by omega))
        (hmatch (n - k) (by omega) (by omega)))).2
  have hcard : (Finset.Icc 1 (n - 1)).card = n - 1 := by simp [Nat.card_Icc]
  rw [hcard] at hbound
  have hsmall : 120 * 2 ^ 248 + 5 < n := by decide
  omega

/-- **Unconditional Arithmetic-With-Division Depth Floor for Bitcoin's Square-CDH (Exact):**
Every fan-in-2 arithmetic circuit over `𝔽_p` — **even allowing arbitrary field-division (`/`)
gates** (`RatArithCircuit`) — computing exact Bitcoin Square-CDH `(x_k, y_k) ↦ x(k² • G)` must
have **`249 ≤ C.depth`** (and hence `248 ≤ C.depth`). -/
theorem secp256k1_square_cdh_exact_rat_depth_ge_249 (C : RatArithCircuit)
    (hC : ∀ k : ℕ, 1 ≤ k → k < n → C.evalOpt (ptX k) (ptY k) = some (ptX ((k * k) % n))) :
    249 ≤ C.depth := by
  have hPQ : ∀ k : ℕ, 1 ≤ k → k < n → BivarRatMatchesSquareCDH C.toRat.1 C.toRat.2 k :=
    fun k hk1 hkn => C.evalOpt_eq_div (ptX k) (ptY k) (ptX ((k * k) % n)) (hC k hk1 hkn)
  have hgt := secp256k1_square_cdh_exact_bivar_rat_degree C.toRat.1 C.toRat.2 hPQ
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 248 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **`7/8`-Approximate Bivariate Arithmetic-With-Division Depth Floor for Bitcoin's Square-CDH:**
Even allowing errors or division-by-zero on up to `1/8` of the non-zero points of `secp256k1`,
any `RatArithCircuit` computing Square-CDH still requires **`249 ≤ C.depth`**. -/
theorem secp256k1_square_cdh_seven_eighths_rat_depth_ge_249 (C : RatArithCircuit)
    (happrox : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k =>
        C.evalOpt (ptX k) (ptY k) ≠ some (ptX ((k * k) % n))).card) ≤ n - 1) :
    249 ≤ C.depth := by
  classical
  set U := Finset.Icc 1 (n - 1)
  set Bad := U.filter fun k => C.evalOpt (ptX k) (ptY k) ≠ some (ptX ((k * k) % n))
  set BadNeg := U.filter fun k => n - k ∈ Bad
  set GoodSym := U.filter fun k => k ∉ Bad ∧ n - k ∉ Bad
  have hBadNeg_card : BadNeg.card = Bad.card := by
    have hinj : Set.InjOn (fun k => n - k) (BadNeg : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
      omega
    have himg : BadNeg.image (fun k => n - k) = Bad := by
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
      · intro hy
        have hyU := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
        refine ⟨n - y, ?_, by omega⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa [Nat.sub_sub_self (by omega : y ≤ n)] using hy⟩
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hGoodSym_card : 3 * (n - 1) ≤ 4 * GoodSym.card := by
    have hcov : U ⊆ GoodSym ∪ (Bad ∪ BadNeg) := by
      intro k hk
      rw [Finset.mem_union, Finset.mem_union]
      by_cases h1 : k ∈ Bad
      · right; left; exact h1
      · by_cases h2 : n - k ∈ Bad
        · right; right; exact Finset.mem_filter.mpr ⟨hk, h2⟩
        · left; exact Finset.mem_filter.mpr ⟨hk, h1, h2⟩
    have hUcard : U.card = n - 1 := by simp [U, Nat.card_Icc]
    have hle1 := Finset.card_le_card hcov
    have hle2 := Finset.card_union_le GoodSym (Bad ∪ BadNeg)
    have hle3 := Finset.card_union_le Bad BadNeg
    omega
  obtain ⟨A, B, hdeg, huni⟩ := symmetrize_bivar_square_cdh C.toRat.1 C.toRat.2
  have hmatch_sym : ∀ k ∈ GoodSym, UniRatMatchesSquareCDH A B k := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hkU := Finset.mem_Icc.mp hk.1
    have h1 : C.evalOpt (ptX k) (ptY k) = some (ptX ((k * k) % n)) := by
      by_contra hne
      exact hk.2.1 (Finset.mem_filter.mpr ⟨hk.1, hne⟩)
    have hnkU : n - k ∈ U := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h2 : C.evalOpt (ptX (n - k)) (ptY (n - k)) = some (ptX (((n - k) * (n - k)) % n)) := by
      by_contra hne
      exact hk.2.2 (Finset.mem_filter.mpr ⟨hnkU, hne⟩)
    exact huni k hkU.1 (by omega)
      (C.evalOpt_eq_div _ _ _ h1) (C.evalOpt_eq_div _ _ _ h2)
  have hbound := (secp256k1_square_cdh_rat_bound A B GoodSym (Finset.filter_subset _ U) hmatch_sym).2
  have hD_gt : 2 ^ 248 < max C.toRat.1.totalDegree C.toRat.2.totalDegree := by
    have hsmall : 240 * 2 ^ 248 + 9 < n := by decide
    omega
  have hle := C.maxDegree_le_two_pow_depth
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ C.depth ≤ 2 ^ 248 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end RhoFloor.CDHFloor
