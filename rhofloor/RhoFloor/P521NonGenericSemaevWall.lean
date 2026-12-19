module

public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521SeedVerificationAndZeroBackdoorCert
public import RhoFloor.CheonAndWeilDescentRigidity
public import RhoFloor.PadicTwoClockFloor
public import RhoFloor.SemaevS3S4Identities
public import RhoFloor.SemaevPCGroebnerFloor
public import RhoFloor.SemaevAdvancedIPSAndS5Floor
public import RhoFloor.SemaevCoupledS5AndFormulaFloor
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Shield 44 — Bucket 1 Wall 2: All-`m` Non-Generic Classical ECDLP Wall on Literal `NIST P-521`

This self-contained, 0-`sorry`, 0-`admit`, 0-`native_decide` Lean 4 module (all theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
establishes four comprehensive non-generic classical ECDLP walls directly on **literal `NIST P-521`**
(`secp521r1`, `y² = x³ - 3x + p521_b` over `𝔽_{2^521 - 1}`):

1. **Section 1 — All-`m` (`∀ m ≥ 2`) Recursive Semaev Summation Polynomials `S_m`, Exact Degree
   Growth `deg_{x_i}(S_m) = 2^{m-2}` & `totalDegree(S_m) = (m - 1) · 2^{m-2}`, & Bidirectional
   Geometric Characterization (`S_m(x₁,…,x_m) = 0 ↔ ∃ signs, ∑ ±P_i = O`).**
2. **Section 2 — All-`m` (`∀ m ≥ 3`) Dynamic Polynomial Calculus / Gröbner-Basis Lockout,
   Concrete `S₅`/`S₆`/`S₇` PC & Macaulay Floors, & Concrete `S₆` 5-Way Border CP Tensor Rank /
   Border `roABP-IPS` / Unrestricted Formula Leaf-Size Floors on Literal `NIST P-521`.**
3. **Section 3 — All-Extension-Degree Diem / Gaudry / Weil-Restriction Smoothness & Macaulay
   Cost Rigidity for Prime-Field `NIST P-521` (Contrasted with `secp256k1`).**
4. **Section 4 — Arbitrary-Precision `p^k`-Adic Smart–Semaev–Satoh–Araki (SSSA) Anomalous-Lift
   Impossibility (ALL `k ≥ 1`) on Literal `NIST P-521`.**
5. **Section 5 — General-`k` Tate / Weil / Frey–Rück Pairing & Extension-Field `𝔽_{p^k}` Cofactor
   Rigidity.**
6. **Section 6 — Master Export Suite `P521NonGenericWallSuite`.**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521NonGenericSemaevWall

open scoped BigOperators Classical Polynomial
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SeedVerificationAndZeroBackdoorCert
open RhoFloor.CheonAndWeilDescentRigidity
open RhoFloor.SemaevS3S4Identities
open RhoFloor.SemaevPCGroebnerFloor
open RhoFloor.SemaevRoABPIPSAndSplitFloor
open RhoFloor.SemaevTensorIPSBridge
open RhoFloor.SemaevVNPAndRepoBridge
open RhoFloor.SemaevAdvancedIPSAndS5Floor
open RhoFloor.SemaevCoupledS5AndFormulaFloor
open RhoFloor.PadicTwoClockFloor

/-! ## Section 1: All-`m` (`∀ m ≥ 2`) Recursive Semaev Summation Polynomial `S_m`, Exact Degree Growth `2^{m-2}`, & Bidirectional Geometric Characterization -/

/-- Ring homomorphism viewing `MvPolynomial (Fin (n + 1)) R` as a univariate polynomial in its
last variable `X (Fin.last n)` over `MvPolynomial (Fin n) R`. -/
noncomputable def mvSplitLast {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R →+* Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.lastCases Polynomial.X (fun i => Polynomial.C (MvPolynomial.X i)))

/-- Quadratic polynomial `z ↦ S₃(a, b; x₁, x₂, z)` over any commutative ring `R`. -/
noncomputable def semaevS3QuadPoly {R : Type*} [CommRing R] (a b x₁ x₂ : R) : Polynomial R :=
  Polynomial.C (semaevS3A x₁ x₂) * Polynomial.X ^ 2 +
    Polynomial.C (semaevS3B a b x₁ x₂) * Polynomial.X +
    Polynomial.C (semaevS3C a b x₁ x₂)

theorem semaevS3QuadPoly_eval {R : Type*} [CommRing R] (a b x₁ x₂ z : R) :
    (semaevS3QuadPoly a b x₁ x₂).eval z = semaevS3 a b x₁ x₂ z := by
  unfold semaevS3QuadPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact (semaevS3_eq_quad a b x₁ x₂ z).symm

theorem semaevS3QuadPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b x₁ x₂ : R) :
    (semaevS3QuadPoly a b x₁ x₂).map φ = semaevS3QuadPoly (φ a) (φ b) (φ x₁) (φ x₂) := by
  unfold semaevS3QuadPoly
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  have hA : φ (semaevS3A x₁ x₂) = semaevS3A (φ x₁) (φ x₂) := by
    unfold semaevS3A; simp
  have hB : φ (semaevS3B a b x₁ x₂) = semaevS3B (φ a) (φ b) (φ x₁) (φ x₂) := by
    unfold semaevS3B; simp [map_ofNat]
  have hC : φ (semaevS3C a b x₁ x₂) = semaevS3C (φ a) (φ b) (φ x₁) (φ x₂) := by
    unfold semaevS3C; simp [map_ofNat]
  rw [hA, hB, hC]

theorem semaevS3QuadPoly_natDegree_le {R : Type*} [CommRing R] (a b x₁ x₂ : R) :
    (semaevS3QuadPoly a b x₁ x₂).natDegree ≤ 2 := by
  unfold semaevS3QuadPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 2)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le (by omega))
  · exact le_trans (by simp) (Nat.zero_le 2)

theorem semaevS3QuadPoly_coeff {R : Type*} [CommRing R] (a b x₁ x₂ : R) :
    (semaevS3QuadPoly a b x₁ x₂).coeff 2 = semaevS3A x₁ x₂ ∧
    (semaevS3QuadPoly a b x₁ x₂).coeff 1 = semaevS3B a b x₁ x₂ ∧
    (semaevS3QuadPoly a b x₁ x₂).coeff 0 = semaevS3C a b x₁ x₂ := by
  unfold semaevS3QuadPoly
  refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_X, Polynomial.coeff_C]

/-- **Universal Recursive `(k + 2)`-Variable Semaev Summation Polynomial `S_{k+2}` (`∀ k : ℕ`):**
- `k = 0` (`S₂`): `x₀ - x₁`
- `k = 1` (`S₃`): exact cubic-curve summation polynomial `semaevS3`
- `k + 2` (`S_{k+4}`): exact Sylvester resultant `Res_z(S_{k+3}(x₀,…,x_{k+1}, z), S₃(x_{k+2}, x_{k+3}, z))`
  with formal degrees `2 ^ (k + 1)` and `2`. -/
noncomputable def semaevPolyAux {R : Type*} [CommRing R] (a b : R) :
    (k : ℕ) → MvPolynomial (Fin (k + 2)) R
  | 0 => MvPolynomial.X 0 - MvPolynomial.X 1
  | 1 => semaevS3 (MvPolynomial.C a) (MvPolynomial.C b)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
  | k + 2 =>
      let emb : MvPolynomial (Fin (k + 2)) R →+* MvPolynomial (Fin (k + 4)) R :=
        (MvPolynomial.rename (fun i : Fin (k + 2) => i.castSucc.castSucc)).toRingHom
      let f : Polynomial (MvPolynomial (Fin (k + 4)) R) :=
        (mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map emb
      let g : Polynomial (MvPolynomial (Fin (k + 4)) R) :=
        semaevS3QuadPoly (MvPolynomial.C a) (MvPolynomial.C b)
          (MvPolynomial.X (Fin.last (k + 2)).castSucc)
          (MvPolynomial.X (Fin.last (k + 3)))
      Polynomial.resultant f g (2 ^ (k + 1)) 2

/-- `m`-indexed wrapper for the `m`-variable Semaev summation polynomial `S_m` (for `m ≥ 2`). -/
noncomputable def semaevPoly {R : Type*} [CommRing R] (a b : R) (m : ℕ) (hm : 2 ≤ m) :
    MvPolynomial (Fin m) R :=
  MvPolynomial.rename (finCongr (by omega : m - 2 + 2 = m)) (semaevPolyAux a b (m - 2))

/-! ### 1A. Evaluation, Ring-Hom Functoriality, & `mvSplitLast` Properties -/

private theorem mvSplitLast_eval {R S : Type*} [CommRing R] [CommRing S] (n : ℕ)
    (φ : R →+* S) (x : Fin n → S) (z : S) (P : MvPolynomial (Fin (n + 1)) R) :
    ((mvSplitLast n P).map (MvPolynomial.eval₂Hom φ x)).eval z =
      MvPolynomial.eval₂Hom φ (Fin.snoc x z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvSplitLast]
  | add p q hp hq => simp [Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [mvSplitLast, Fin.snoc_last]
    · simp [mvSplitLast, Fin.snoc_castSucc]

private theorem mvSplitLast_map {R S : Type*} [CommRing R] [CommRing S] (n : ℕ)
    (φ : R →+* S) (P : MvPolynomial (Fin (n + 1)) R) :
    mvSplitLast n (MvPolynomial.map φ P) =
      (mvSplitLast n P).map (MvPolynomial.map φ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [mvSplitLast]
  | add p q hp hq => simp [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp, MvPolynomial.map_X]
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [mvSplitLast]
    · simp [mvSplitLast]

private theorem mvSplitLast_coeff {R : Type*} [CommRing R] (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (j : ℕ) (d : Fin n →₀ ℕ) :
    ((mvSplitLast n P).coeff j).coeff d =
      P.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => d i) j)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : mvSplitLast n (MvPolynomial.monomial e c) =
        Polynomial.C (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin n => e i.castSucc)) c) *
          Polynomial.X ^ (e (Fin.last n)) := by
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_castSucc]
      simp only [mvSplitLast, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        map_mul, map_prod, map_pow, MvPolynomial.eval₂Hom_X', Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [← mul_assoc]
      congr 1
      have hprodC : ∀ s : Finset (Fin n),
          (∏ x ∈ s, (Polynomial.C (MvPolynomial.X x : MvPolynomial (Fin n) R)) ^ e x.castSucc) =
            Polynomial.C (∏ x ∈ s, (MvPolynomial.X x : MvPolynomial (Fin n) R) ^ e x.castSucc) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.prod_empty, map_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ← Polynomial.C_pow, ← Polynomial.C_mul]
      rw [hprodC Finset.univ, ← map_mul]
      congr 1
      rw [MvPolynomial.monomial_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_congr rfl fun i _ => by simp
    rw [hmon, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hje
    · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm (fun i : Fin n => e i.castSucc) = d ↔
          e = Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => d i) j) := by
        constructor
        · intro h; ext i
          refine Fin.lastCases ?_ (fun k => ?_) i
          · simp [Fin.snoc_last, hje]
          · have hk := congrArg (fun f : Fin n →₀ ℕ => f k) h
            simpa [Fin.snoc_castSucc] using hk
        · intro h; ext k
          have hk := congrArg (fun f : Fin (n + 1) →₀ ℕ => f k.castSucc) h
          simpa [Fin.snoc_castSucc] using hk
      by_cases h1 : Finsupp.equivFunOnFinite.symm (fun i : Fin n => e i.castSucc) = d
      · simp [hiff.mp h1]
      · simp [h1, mt hiff.mpr h1]
    · simp only [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : e ≠ Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => d i) j) := by
        intro h
        have hl := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) h
        simp [Fin.snoc_last] at hl
        exact hje hl.symm
      simp [hne]
  | add p q hp hq =>
    simp [map_add, hp, hq]

private theorem mvSplitLast_natDegree_le {R : Type*} [CommRing R] (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) :
    (mvSplitLast n P).natDegree ≤ P.degreeOf (Fin.last n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext d
  rw [mvSplitLast_coeff]
  simp only [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hmem : Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => d i) j) ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => d i) j)) (Fin.last n) ≤
      P.degreeOf (Fin.last n) := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e : Fin (n + 1) →₀ ℕ => e (Fin.last n)) hmem
  simp [Fin.snoc_last] at hle
  omega

private theorem mvSplitLast_coeff_degreeOf_le {R : Type*} [CommRing R] (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (j : ℕ) (i : Fin n) :
    ((mvSplitLast n P).coeff j).degreeOf i ≤ P.degreeOf i.castSucc := by
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro d hd
  have hne : P.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun k => d k) j)) ≠ 0 := by
    rw [← mvSplitLast_coeff]; exact MvPolynomial.mem_support_iff.mp hd
  have hmem := MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun k => d k) j)) i.castSucc ≤
      P.degreeOf i.castSucc := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun e : Fin (n + 1) →₀ ℕ => e i.castSucc) hmem
  simpa [Fin.snoc_castSucc] using hle

private theorem mvSplitLast_coeff_totalDegree_le {R : Type*} [CommRing R] (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (j : ℕ) :
    ((mvSplitLast n P).coeff j).totalDegree + j ≤ P.totalDegree ∨
      (mvSplitLast n P).coeff j = 0 := by
  by_cases h0 : (mvSplitLast n P).coeff j = 0
  · exact Or.inr h0
  · left
    have hsup : ((mvSplitLast n P).coeff j).totalDegree ≤ P.totalDegree - j ∧
        j ≤ P.totalDegree := by
      have hne_supp : ((mvSplitLast n P).coeff j).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr h0
      have hall : ∀ d ∈ ((mvSplitLast n P).coeff j).support,
          (d.sum fun _ e => e) + j ≤ P.totalDegree := by
        intro d hd
        have hne : P.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun k => d k) j)) ≠ 0 := by
          rw [← mvSplitLast_coeff]; exact MvPolynomial.mem_support_iff.mp hd
        have hmem := MvPolynomial.mem_support_iff.mpr hne
        have hle := Finset.le_sup (f := fun e : Fin (n + 1) →₀ ℕ => e.sum fun _ k => k) hmem
        have hsum : (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun k => d k) j)).sum (fun _ k => k) =
            (d.sum fun _ k => k) + j := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
            Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsum] at hle
        exact hle
      obtain ⟨d₀, hd₀⟩ := hne_supp
      have hjle : j ≤ P.totalDegree := by have := hall d₀ hd₀; omega
      refine ⟨?_, hjle⟩
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro d hd
      have := hall d hd
      omega
    omega

/-- Ring-hom functoriality of `semaevPolyAux`: `map φ (semaevPolyAux a b k) = semaevPolyAux (φ a) (φ b) k`. -/
theorem semaevPolyAux_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : R) :
    ∀ k : ℕ, MvPolynomial.map φ (semaevPolyAux a b k) = semaevPolyAux (φ a) (φ b) k
  | 0 => by simp [semaevPolyAux]
  | 1 => by
    unfold semaevPolyAux semaevS3
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.map_C, MvPolynomial.map_X]
  | k + 2 => by
    simp only [semaevPolyAux]
    rw [← Polynomial.resultant_map_map]
    congr 1
    · rw [Polynomial.map_map, ← semaevPolyAux_map φ a b (k + 1), mvSplitLast_map, Polynomial.map_map]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    · rw [semaevS3QuadPoly_map]
      simp

/-- Exact recursive evaluation identity for `semaevPolyAux` (`k + 2`, i.e., `m = k + 4 ≥ 4`). -/
theorem semaevPolyAux_eval₂_succ_succ {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (a b : R) (k : ℕ) (x : Fin (k + 4) → S) :
    MvPolynomial.eval₂Hom φ x (semaevPolyAux a b (k + 2)) =
      Polynomial.resultant
        ((mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map
          (MvPolynomial.eval₂Hom φ (fun i : Fin (k + 2) => x i.castSucc.castSucc)))
        (semaevS3QuadPoly (φ a) (φ b) (x (Fin.last (k + 2)).castSucc) (x (Fin.last (k + 3))))
        (2 ^ (k + 1)) 2 := by
  simp only [semaevPolyAux]
  rw [← Polynomial.resultant_map_map]
  congr 1
  · rw [Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  · rw [semaevS3QuadPoly_map]
    simp

/-- Exact match between `semaevPolyAux a b 1` (`S₃`) and `SemaevS3S4Identities.semaevS3`. -/
theorem semaevPolyAux_eval_1 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ : R) :
    MvPolynomial.eval ![x₁, x₂, x₃] (semaevPolyAux a b 1) = semaevS3 a b x₁ x₂ x₃ := by
  unfold semaevPolyAux semaevS3
  simp

/-- Exact match between `Polynomial.resultant` of two quadratics (formal degrees `2, 2`) and `quadResultant`. -/
private theorem resultant_quad_eq_quadResultant {R : Type*} [CommRing R]
    (A₁ B₁ C₁ A₂ B₂ C₂ : R) :
    Polynomial.resultant
      (Polynomial.C A₁ * Polynomial.X ^ 2 + Polynomial.C B₁ * Polynomial.X + Polynomial.C C₁)
      (Polynomial.C A₂ * Polynomial.X ^ 2 + Polynomial.C B₂ * Polynomial.X + Polynomial.C C₂) 2 2 =
      quadResultant A₁ B₁ C₁ A₂ B₂ C₂ := by
  let f : Polynomial R := Polynomial.C A₁ * Polynomial.X ^ 2 + Polynomial.C B₁ * Polynomial.X + Polynomial.C C₁
  let g : Polynomial R := Polynomial.C A₂ * Polynomial.X ^ 2 + Polynomial.C B₂ * Polynomial.X + Polynomial.C C₂
  have hf : f.coeff 0 = C₁ ∧ f.coeff 1 = B₁ ∧ f.coeff 2 = A₁ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [f, Polynomial.coeff_X, Polynomial.coeff_C]
  have hg : g.coeff 0 = C₂ ∧ g.coeff 1 = B₂ ∧ g.coeff 2 = A₂ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [g, Polynomial.coeff_X, Polynomial.coeff_C]
  have hM : f.sylvester g 2 2 = !![C₂, 0, C₁, 0; B₂, C₂, B₁, C₁; A₂, B₂, A₁, B₁; 0, A₂, 0, A₁] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, Set.mem_Icc, hf.1, hf.2.1, hf.2.2, hg.1, hg.2.1, hg.2.2]
  change (f.sylvester g 2 2).det = quadResultant A₁ B₁ C₁ A₂ B₂ C₂
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.castSucc_zero,
    Fin.castSucc_one, Fin.lt_def, Nat.reduceLT, ↓reduceIte, Matrix.of_apply,
    Matrix.cons_val]
  unfold quadResultant
  norm_num
  ring

/-- Exact match between `semaevPolyAux a b 2` (`S₄`) and `SemaevS3S4Identities.semaevS4`. -/
theorem semaevPolyAux_eval_2 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ : R) :
    MvPolynomial.eval ![x₁, x₂, x₃, x₄] (semaevPolyAux a b 2) = semaevS4 a b x₁ x₂ x₃ x₄ := by
  have h := semaevPolyAux_eval₂_succ_succ (RingHom.id R) a b 0 ![x₁, x₂, x₃, x₄]
  have h1 : (mvSplitLast 2 (semaevPolyAux a b 1)).map
      (MvPolynomial.eval₂Hom (RingHom.id R) (fun i : Fin 2 => ![x₁, x₂, x₃, x₄] i.castSucc.castSucc)) =
      semaevS3QuadPoly a b x₁ x₂ := by
    have hX0 : mvSplitLast 2 (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.C (MvPolynomial.X 0) := by
      simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
      exact Fin.lastCases_castSucc (0 : Fin 2)
    have hX1 : mvSplitLast 2 (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.C (MvPolynomial.X 1) := by
      simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
      exact Fin.lastCases_castSucc (1 : Fin 2)
    have hX2 : mvSplitLast 2 (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.X := by
      simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
      exact Fin.lastCases_last
    have hC : ∀ r : R, mvSplitLast 2 (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
      simp [mvSplitLast]
    unfold semaevPolyAux semaevS3QuadPoly semaevS3 semaevS3A semaevS3B semaevS3C
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg, hX0, hX1, hX2, hC,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_C, Polynomial.map_X,
      MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    have hv0 : (![x₁, x₂, x₃, x₄] : Fin 4 → R) (0 : Fin 2).castSucc.castSucc = x₁ := rfl
    have hv1 : (![x₁, x₂, x₃, x₄] : Fin 4 → R) (1 : Fin 2).castSucc.castSucc = x₂ := rfl
    rw [hv0, hv1]
    ring
  change MvPolynomial.eval₂Hom (RingHom.id R) ![x₁, x₂, x₃, x₄] (semaevPolyAux a b 2) = _
  rw [h, h1]
  have hv2 : (![x₁, x₂, x₃, x₄] : Fin 4 → R) (Fin.last 2).castSucc = x₃ := rfl
  have hv3 : (![x₁, x₂, x₃, x₄] : Fin 4 → R) (Fin.last 3) = x₄ := rfl
  rw [hv2, hv3]
  simp only [RingHom.id_apply]
  unfold semaevS4 semaevS3QuadPoly
  exact resultant_quad_eq_quadResultant _ _ _ _ _ _

/-! ### 1B. Sylvester Resultant Degree Bounds, Leading Coefficient Recursion `coeff_{last} = S_{m-1}²`, & Exact Degree Growth `deg_{x_i}(S_m) = 2^{m-2}`, `totalDegree(S_m) = (m - 1) · 2^{m-2}` -/

private theorem totalDegree_sum_le {R σ ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

private theorem coeff_finset_sum {A ι : Type*} [CommRing A] (s : Finset ι)
    (f : ι → Polynomial A) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private theorem totalDegree_prod_le {R σ ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add le_rfl ih)

private theorem coeff_mul_top_of_natDegree_le {A : Type*} [CommRing A] {p q : Polynomial A}
    {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hmem hne
    have hsum : i + j = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    by_cases him : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp him), zero_mul]
    · have hjn : n < j := by
        have : i ≠ m ∨ j ≠ n := by
          by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hjn), mul_zero]
  · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- General per-variable `degreeOf` upper bound for `Polynomial.resultant` over `MvPolynomial σ R`. -/
private theorem resultant_mv_degreeOf_le {R σ : Type*} [CommRing R] [DecidableEq σ]
    (f g : Polynomial (MvPolynomial σ R)) (m n df dg : ℕ) (v : σ)
    (hf : ∀ j, (f.coeff j).degreeOf v ≤ df) (hg : ∀ j, (g.coeff j).degreeOf v ≤ dg) :
    (Polynomial.resultant f g m n).degreeOf v ≤ n * df + m * dg := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine le_trans (MvPolynomial.degreeOf_sum_le v _ _) (Finset.sup_le fun π _ => ?_)
  have hsmul : ((Equiv.Perm.sign π : ℤ) • ∏ i : Fin (m + n), f.sylvester g m n (π i) i).degreeOf v ≤
      (∏ i : Fin (m + n), f.sylvester g m n (π i) i).degreeOf v := by
    rw [zsmul_eq_mul]
    have hC : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ R) = MvPolynomial.C (Equiv.Perm.sign π : R) := by
      simp
    rw [hC]
    exact le_trans (MvPolynomial.degreeOf_mul_le v _ _) (by rw [MvPolynomial.degreeOf_C, zero_add])
  refine le_trans hsmul ?_
  rw [Fin.prod_univ_add]
  refine le_trans (MvPolynomial.degreeOf_mul_le v _ _) ?_
  have h1 : (∏ i : Fin m, f.sylvester g m n (π (Fin.castAdd n i)) (Fin.castAdd n i)).degreeOf v ≤
      m * dg := by
    refine le_trans (MvPolynomial.degreeOf_prod_le v _ _) ?_
    calc ∑ i : Fin m, (f.sylvester g m n (π (Fin.castAdd n i)) (Fin.castAdd n i)).degreeOf v
        ≤ ∑ _i : Fin m, dg := Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact hg _
          · simp
      _ = m * dg := by simp
  have h2 : (∏ i : Fin n, f.sylvester g m n (π (Fin.natAdd m i)) (Fin.natAdd m i)).degreeOf v ≤
      n * df := by
    refine le_trans (MvPolynomial.degreeOf_prod_le v _ _) ?_
    calc ∑ i : Fin n, (f.sylvester g m n (π (Fin.natAdd m i)) (Fin.natAdd m i)).degreeOf v
        ≤ ∑ _i : Fin n, df := Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact hf _
          · simp
      _ = n * df := by simp
  omega

/-- General weighted Bézout `totalDegree` upper bound for `Polynomial.resultant` over `MvPolynomial σ R`. -/
private theorem resultant_mv_totalDegree_bezout_le {R σ : Type*} [CommRing R]
    (f g : Polynomial (MvPolynomial σ R)) (m n Df Dg : ℕ)
    (hf : ∀ j, (f.coeff j).totalDegree + j ≤ Df ∨ f.coeff j = 0)
    (hg : ∀ j, (g.coeff j).totalDegree + j ≤ Dg ∨ g.coeff j = 0) :
    (Polynomial.resultant f g m n).totalDegree ≤ n * Df + m * Dg - m * n := by
  unfold Polynomial.resultant
  rw [Matrix.det_apply]
  refine le_trans (totalDegree_sum_le _ _) (Finset.sup_le fun π _ => ?_)
  have hsmul : ((Equiv.Perm.sign π : ℤ) • ∏ i : Fin (m + n), f.sylvester g m n (π i) i).totalDegree ≤
      (∏ i : Fin (m + n), f.sylvester g m n (π i) i).totalDegree := by
    rw [zsmul_eq_mul]
    have hC : ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ R) = MvPolynomial.C (Equiv.Perm.sign π : R) := by
      simp
    rw [hC]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add])
  refine le_trans hsmul ?_
  by_cases hprod0 : (∏ i : Fin (m + n), f.sylvester g m n (π i) i) = 0
  · rw [hprod0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  have hentry_ne : ∀ i : Fin (m + n), f.sylvester g m n (π i) i ≠ 0 := by
    intro i h0
    exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hle_sum := totalDegree_prod_le (Finset.univ : Finset (Fin (m + n)))
    (fun i => f.sylvester g m n (π i) i)
  rw [Fin.sum_univ_add] at hle_sum
  have hg_term : ∀ j : Fin m,
      j.val ≤ (π (Fin.castAdd n j)).val ∧
      (f.sylvester g m n (π (Fin.castAdd n j)) (Fin.castAdd n j)).totalDegree +
        ((π (Fin.castAdd n j)).val - j.val) ≤ Dg := by
    intro j
    have hne := hentry_ne (Fin.castAdd n j)
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
    by_cases hmem : j.val ≤ (π (Fin.castAdd n j)).val ∧ (π (Fin.castAdd n j)).val ≤ j.val + n
    · refine ⟨hmem.1, ?_⟩
      simp only [hmem] at hne ⊢
      rcases hg ((π (Fin.castAdd n j)).val - j.val) with hle | h0
      · exact hle
      · exact absurd h0 hne
    · simp only [hmem, ↓reduceIte] at hne
      exact absurd rfl hne
  have hf_term : ∀ j : Fin n,
      j.val ≤ (π (Fin.natAdd m j)).val ∧
      (f.sylvester g m n (π (Fin.natAdd m j)) (Fin.natAdd m j)).totalDegree +
        ((π (Fin.natAdd m j)).val - j.val) ≤ Df := by
    intro j
    have hne := hentry_ne (Fin.natAdd m j)
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
    by_cases hmem : j.val ≤ (π (Fin.natAdd m j)).val ∧ (π (Fin.natAdd m j)).val ≤ j.val + m
    · refine ⟨hmem.1, ?_⟩
      simp only [hmem] at hne ⊢
      rcases hf ((π (Fin.natAdd m j)).val - j.val) with hle | h0
      · exact hle
      · exact absurd h0 hne
    · simp only [hmem, ↓reduceIte] at hne
      exact absurd rfl hne
  have hsum_g :
      (∑ j : Fin m, (f.sylvester g m n (π (Fin.castAdd n j)) (Fin.castAdd n j)).totalDegree) +
      (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) ≤ m * Dg := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin m, ((f.sylvester g m n (π (Fin.castAdd n j)) (Fin.castAdd n j)).totalDegree +
            ((π (Fin.castAdd n j)).val - j.val))
        ≤ ∑ _j : Fin m, Dg := Finset.sum_le_sum fun j _ => (hg_term j).2
      _ = m * Dg := by simp
  have hsum_f :
      (∑ j : Fin n, (f.sylvester g m n (π (Fin.natAdd m j)) (Fin.natAdd m j)).totalDegree) +
      (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) ≤ n * Df := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin n, ((f.sylvester g m n (π (Fin.natAdd m j)) (Fin.natAdd m j)).totalDegree +
            ((π (Fin.natAdd m j)).val - j.val))
        ≤ ∑ _j : Fin n, Df := Finset.sum_le_sum fun j _ => (hf_term j).2
      _ = n * Df := by simp
  have hidx_sum :
      (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) +
      (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) = m * n := by
    have hperm : ∑ i : Fin (m + n), (π i).val = ∑ i : Fin (m + n), i.val :=
      Equiv.sum_comp π (fun i : Fin (m + n) => i.val)
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at hperm
    have hg_add : (∑ j : Fin m, ((π (Fin.castAdd n j)).val - j.val)) + ∑ j : Fin m, j.val =
        ∑ j : Fin m, (π (Fin.castAdd n j)).val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hg_term j).1
    have hf_add : (∑ j : Fin n, ((π (Fin.natAdd m j)).val - j.val)) + ∑ j : Fin n, j.val =
        ∑ j : Fin n, (π (Fin.natAdd m j)).val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hf_term j).1
    have hrhs : ∑ j : Fin n, (Fin.natAdd m j).val = m * n + ∑ j : Fin n, j.val := by
      simp only [Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    simp only [Fin.val_castAdd] at hperm
    rw [hrhs] at hperm
    omega
  omega

/-- General top-coefficient extraction for `Polynomial.resultant (f.map C) G d n` over `Polynomial A`. -/
private theorem resultant_poly_top_coeff {A : Type*} [CommRing A]
    (f : Polynomial A) (G : Polynomial (Polynomial A)) (d n r : ℕ)
    (hG : ∀ j, (G.coeff j).natDegree ≤ r) :
    let gTop : Polynomial A := ∑ j ∈ Finset.range (n + 1), Polynomial.C ((G.coeff j).coeff r) * Polynomial.X ^ j
    (Polynomial.resultant (f.map Polynomial.C) G d n).natDegree ≤ d * r ∧
    (Polynomial.resultant (f.map Polynomial.C) G d n).coeff (d * r) =
      Polynomial.resultant f gTop d n := by
  intro gTop
  have hgTop_coeff : ∀ j ≤ n, gTop.coeff j = (G.coeff j).coeff r := by
    intro j hj
    dsimp only [gTop]
    rw [coeff_finset_sum, Finset.sum_eq_single j]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hprod_deg : ∀ π : Equiv.Perm (Fin (d + n)),
      (∏ i : Fin (d + n), (f.map Polynomial.C).sylvester G d n (π i) i).natDegree ≤ d * r ∧
      (∏ i : Fin (d + n), (f.map Polynomial.C).sylvester G d n (π i) i).coeff (d * r) =
        ∏ i : Fin (d + n), f.sylvester gTop d n (π i) i := by
    intro π
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    have hR : ∏ j : Fin n, (f.map Polynomial.C).sylvester G d n (π (Fin.natAdd d j)) (Fin.natAdd d j) =
        Polynomial.C (∏ j : Fin n, f.sylvester gTop d n (π (Fin.natAdd d j)) (Fin.natAdd d j)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Polynomial.coeff_map]
      split_ifs <;> simp
    have hL_entry : ∀ j : Fin d,
        ((f.map Polynomial.C).sylvester G d n (π (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree ≤ r ∧
        ((f.map Polynomial.C).sylvester G d n (π (Fin.castAdd n j)) (Fin.castAdd n j)).coeff r =
          f.sylvester gTop d n (π (Fin.castAdd n j)) (Fin.castAdd n j) := by
      intro j
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with hmem
      · refine ⟨hG _, ?_⟩
        rw [hgTop_coeff _ (by omega)]
      · simp
    have hfin_prod : ∀ (s : Finset (Fin d)) (P : Fin d → Polynomial A),
        (∀ j ∈ s, (P j).natDegree ≤ r) →
        (∏ j ∈ s, P j).natDegree ≤ s.card * r ∧
        (∏ j ∈ s, P j).coeff (s.card * r) = ∏ j ∈ s, (P j).coeff r := by
      intro s P hP
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        obtain ⟨hd_s, hc_s⟩ := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))
        have hd_a : (P a).natDegree ≤ r := hP a (Finset.mem_insert_self a s)
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          Nat.add_mul, one_mul, add_comm (s.card * r) r]
        refine ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hd_a hd_s), ?_⟩
        rw [coeff_mul_top_of_natDegree_le hd_a hd_s, hc_s]
    obtain ⟨hL_deg, hL_coeff⟩ := hfin_prod Finset.univ
      (fun j => (f.map Polynomial.C).sylvester G d n (π (Fin.castAdd n j)) (Fin.castAdd n j))
      (fun j _ => (hL_entry j).1)
    simp only [Finset.card_univ, Fintype.card_fin] at hL_deg hL_coeff
    rw [hR]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, add_zero]; exact hL_deg), ?_⟩
    rw [Polynomial.coeff_mul_C, hL_coeff]
    congr 1
    exact Finset.prod_congr rfl fun j _ => (hL_entry j).2
  unfold Polynomial.resultant
  rw [Matrix.det_apply, Matrix.det_apply]
  refine ⟨?_, ?_⟩
  · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun π _ => ?_)
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    have hC : ((Equiv.Perm.sign π : ℤ) : Polynomial A) = Polynomial.C (Equiv.Perm.sign π : A) := by simp
    rw [hC]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hprod_deg π).1
  · rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      show ((Equiv.Perm.sign π : ℤ) : Polynomial A) = Polynomial.C ((Equiv.Perm.sign π : ℤ) : A) by simp,
      Polynomial.coeff_C_mul, (hprod_deg π).2]

/-- Fast helper: `degreeOf` and `totalDegree` bounds for `semaevS3` on variables in `MvPolynomial σ R`. -/
private theorem semaevS3_mv_degree_bounds {R σ : Type*} [CommRing R] [DecidableEq σ]
    (a b : R) (u v w : σ) :
    (∀ i : σ, (semaevS3 (MvPolynomial.C a) (MvPolynomial.C b)
      (MvPolynomial.X u) (MvPolynomial.X v) (MvPolynomial.X w)).degreeOf i ≤
        (if i = u then 2 else 0) + (if i = v then 2 else 0) + (if i = w then 2 else 0)) ∧
    (semaevS3 (MvPolynomial.C a) (MvPolynomial.C b)
      (MvPolynomial.X u) (MvPolynomial.X v) (MvPolynomial.X w)).totalDegree ≤ 4 := by
  cases subsingleton_or_nontrivial R with
  | inl _ =>
    refine ⟨fun i => by rw [Subsingleton.elim (semaevS3 _ _ _ _ _) 0]; simp, ?_⟩
    rw [Subsingleton.elim (semaevS3 _ _ _ _ _) 0]; simp
  | inr _ =>
  let U : MvPolynomial σ R := MvPolynomial.X u
  let V : MvPolynomial σ R := MvPolynomial.X v
  let W : MvPolynomial σ R := MvPolynomial.X w
  have hdU : ∀ i : σ, U.degreeOf i ≤ (if i = u then 1 else 0) := fun i => by
    simp only [U, MvPolynomial.degreeOf_X]; split_ifs with h <;> simp_all
  have hdV : ∀ i : σ, V.degreeOf i ≤ (if i = v then 1 else 0) := fun i => by
    simp only [V, MvPolynomial.degreeOf_X]; split_ifs with h <;> simp_all
  have hdW : ∀ i : σ, W.degreeOf i ≤ (if i = w then 1 else 0) := fun i => by
    simp only [W, MvPolynomial.degreeOf_X]; split_ifs with h <;> simp_all
  have hdC : ∀ (c : R) (i : σ), (MvPolynomial.C c : MvPolynomial σ R).degreeOf i = 0 :=
    fun c i => MvPolynomial.degreeOf_C c i
  have hmul : ∀ (p q : MvPolynomial σ R) (i : σ) (a1 a2 : ℕ),
      p.degreeOf i ≤ a1 → q.degreeOf i ≤ a2 → (p * q).degreeOf i ≤ a1 + a2 :=
    fun p q i _ _ hp hq => le_trans (MvPolynomial.degreeOf_mul_le i p q) (Nat.add_le_add hp hq)
  have hsq : ∀ (p : MvPolynomial σ R) (i : σ) (a1 : ℕ),
      p.degreeOf i ≤ a1 → (p ^ 2).degreeOf i ≤ 2 * a1 := by
    intro p i a1 hp; rw [sq]; have := hmul p p i a1 a1 hp hp; omega
  have hadd : ∀ (p q : MvPolynomial σ R) (i : σ) (a1 : ℕ),
      p.degreeOf i ≤ a1 → q.degreeOf i ≤ a1 → (p + q).degreeOf i ≤ a1 :=
    fun p q i _ hp hq => le_trans (MvPolynomial.degreeOf_add_le i p q) (max_le hp hq)
  have hsub : ∀ (p q : MvPolynomial σ R) (i : σ) (a1 : ℕ),
      p.degreeOf i ≤ a1 → q.degreeOf i ≤ a1 → (p - q).degreeOf i ≤ a1 :=
    fun p q i _ hp hq => le_trans (MvPolynomial.degreeOf_sub_le i p q) (max_le hp hq)
  have hnat : ∀ (n : ℕ) (i : σ), ((n : MvPolynomial σ R)).degreeOf i = 0 := by
    intro n i; rw [show (n : MvPolynomial σ R) = MvPolynomial.C (n : R) by simp]; exact hdC (n : R) i
  refine ⟨fun i => ?_, ?_⟩
  · unfold semaevS3
    set du := if i = u then 1 else 0
    set dv := if i = v then 1 else 0
    set dw := if i = w then 1 else 0
    have hUV_add : (U + V).degreeOf i ≤ du + dv :=
      hadd U V i _ (le_trans (hdU i) (by omega)) (le_trans (hdV i) (by omega))
    have hUV_sub : (U - V).degreeOf i ≤ du + dv :=
      hsub U V i _ (le_trans (hdU i) (by omega)) (le_trans (hdV i) (by omega))
    have hUV_mul : (U * V).degreeOf i ≤ du + dv := hmul U V i du dv (hdU i) (hdV i)
    have ht1 : ((U - V) ^ 2 * W ^ 2).degreeOf i ≤ 2 * du + 2 * dv + 2 * dw := by
      have := hmul ((U - V) ^ 2) (W ^ 2) i (2 * (du + dv)) (2 * dw) (hsq _ i _ hUV_sub) (hsq _ i _ (hdW i))
      omega
    have ht2 : (2 * ((U + V) * (U * V + MvPolynomial.C a) + 2 * MvPolynomial.C b) * W).degreeOf i ≤
        2 * du + 2 * dv + 2 * dw := by
      have h1 : (U * V + MvPolynomial.C a).degreeOf i ≤ du + dv :=
        hadd _ _ i _ hUV_mul (by rw [hdC]; omega)
      have h2 : ((U + V) * (U * V + MvPolynomial.C a)).degreeOf i ≤ 2 * (du + dv) := by
        have := hmul _ _ i _ _ hUV_add h1; omega
      have h3 : ((U + V) * (U * V + MvPolynomial.C a) + 2 * MvPolynomial.C b).degreeOf i ≤ 2 * (du + dv) :=
        hadd _ _ i _ h2 (by have := hmul 2 (MvPolynomial.C b) i 0 0 (le_of_eq (hnat 2 i)) (le_of_eq (hdC b i)); omega)
      have h4 := hmul 2 _ i 0 (2 * (du + dv)) (le_of_eq (hnat 2 i)) h3
      have h5 := hmul _ W i _ dw h4 (hdW i)
      omega
    have ht3 : ((U * V - MvPolynomial.C a) ^ 2).degreeOf i ≤ 2 * du + 2 * dv + 2 * dw := by
      have h1 : (U * V - MvPolynomial.C a).degreeOf i ≤ du + dv :=
        hsub _ _ i _ hUV_mul (by rw [hdC]; omega)
      have := hsq _ i _ h1; omega
    have ht4 : (4 * MvPolynomial.C b * (U + V)).degreeOf i ≤ 2 * du + 2 * dv + 2 * dw := by
      have h4b : (4 * MvPolynomial.C b).degreeOf i ≤ 0 :=
        hmul 4 (MvPolynomial.C b) i 0 0 (le_of_eq (hnat 4 i)) (le_of_eq (hdC b i))
      have := hmul _ _ i 0 (du + dv) h4b hUV_add; omega
    have hfinal := hsub _ _ i _ (hadd _ _ i _ (hsub _ _ i _ ht1 ht2) ht3) ht4
    have hgoal : 2 * du + 2 * dv + 2 * dw =
        (if i = u then 2 else 0) + (if i = v then 2 else 0) + (if i = w then 2 else 0) := by
      dsimp only [du, dv, dw]; split_ifs <;> omega
    rwa [← hgoal]
  · unfold semaevS3
    have htmul : ∀ (p q : MvPolynomial σ R) (a1 a2 : ℕ),
        p.totalDegree ≤ a1 → q.totalDegree ≤ a2 → (p * q).totalDegree ≤ a1 + a2 :=
      fun p q _ _ hp hq => le_trans (MvPolynomial.totalDegree_mul p q) (Nat.add_le_add hp hq)
    have htsq : ∀ (p : MvPolynomial σ R) (a1 : ℕ), p.totalDegree ≤ a1 → (p ^ 2).totalDegree ≤ 2 * a1 := by
      intro p a1 hp; rw [sq]; have := htmul p p a1 a1 hp hp; omega
    have htadd : ∀ (p q : MvPolynomial σ R) (a1 : ℕ),
        p.totalDegree ≤ a1 → q.totalDegree ≤ a1 → (p + q).totalDegree ≤ a1 :=
      fun p q _ hp hq => le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq)
    have htsub : ∀ (p q : MvPolynomial σ R) (a1 : ℕ),
        p.totalDegree ≤ a1 → q.totalDegree ≤ a1 → (p - q).totalDegree ≤ a1 :=
      fun p q _ hp hq => le_trans (MvPolynomial.totalDegree_sub p q) (max_le hp hq)
    have htX : ∀ s : σ, (MvPolynomial.X s : MvPolynomial σ R).totalDegree ≤ 1 := fun s =>
      le_of_eq (MvPolynomial.totalDegree_X s)
    have htnat : ∀ n : ℕ, ((n : MvPolynomial σ R)).totalDegree ≤ 0 := fun n => by
      rw [show (n : MvPolynomial σ R) = MvPolynomial.C (n : R) by simp]
      exact le_of_eq (MvPolynomial.totalDegree_C (n : R))
    have hU1 := htX u; have hV1 := htX v; have hW1 := htX w
    have hUV1 : (U + V).totalDegree ≤ 1 := htadd U V 1 hU1 hV1
    have hUVs1 : (U - V).totalDegree ≤ 1 := htsub U V 1 hU1 hV1
    have hUVm2 : (U * V).totalDegree ≤ 2 := htmul U V 1 1 hU1 hV1
    have ht1 : ((U - V) ^ 2 * W ^ 2).totalDegree ≤ 4 :=
      htmul _ _ 2 2 (htsq _ 1 hUVs1) (htsq _ 1 hW1)
    have ht2 : (2 * ((U + V) * (U * V + MvPolynomial.C a) + 2 * MvPolynomial.C b) * W).totalDegree ≤ 4 := by
      have h1 : (U * V + MvPolynomial.C a).totalDegree ≤ 2 := htadd _ _ 2 hUVm2 (by simp)
      have h2 : ((U + V) * (U * V + MvPolynomial.C a)).totalDegree ≤ 3 := htmul _ _ 1 2 hUV1 h1
      have h3 : ((U + V) * (U * V + MvPolynomial.C a) + 2 * MvPolynomial.C b).totalDegree ≤ 3 :=
        htadd _ _ 3 h2 (le_trans (htmul 2 (MvPolynomial.C b) 0 0 (htnat 2) (by simp)) (by omega))
      exact htmul _ W 3 1 (htmul 2 _ 0 3 (htnat 2) h3) hW1
    have ht3 : ((U * V - MvPolynomial.C a) ^ 2).totalDegree ≤ 4 :=
      htsq _ 2 (htsub _ _ 2 hUVm2 (by simp))
    have ht4 : (4 * MvPolynomial.C b * (U + V)).totalDegree ≤ 4 :=
      le_trans (htmul _ _ 0 1 (htmul 4 (MvPolynomial.C b) 0 0 (htnat 4) (by simp)) hUV1) (by omega)
    exact htsub _ _ 4 (htadd _ _ 4 (htsub _ _ 4 ht1 ht2) ht3) ht4

/-- Fast helper for `semaevS3QuadPoly` coefficients' `degreeOf` and `totalDegree` bounds. -/
private theorem semaevS3QuadPoly_mv_coeff_bounds {R σ : Type*} [CommRing R] [DecidableEq σ]
    (a b : R) (u v : σ) (huv : u ≠ v) :
    (∀ j i, ((semaevS3QuadPoly (MvPolynomial.C a) (MvPolynomial.C b)
      (MvPolynomial.X u) (MvPolynomial.X v)).coeff j).degreeOf i ≤
        (if i = u then 2 else 0) + (if i = v then 2 else 0)) ∧
    (∀ j, ((semaevS3QuadPoly (MvPolynomial.C a) (MvPolynomial.C b)
      (MvPolynomial.X u) (MvPolynomial.X v)).coeff j).totalDegree + j ≤ 4 ∨
      (semaevS3QuadPoly (MvPolynomial.C a) (MvPolynomial.C b)
      (MvPolynomial.X u) (MvPolynomial.X v)).coeff j = 0) := by
  cases subsingleton_or_nontrivial R with
  | inl _ =>
    refine ⟨fun j i => by rw [Subsingleton.elim ((semaevS3QuadPoly _ _ _ _).coeff j) 0]; simp,
      fun j => Or.inr (Subsingleton.elim _ 0)⟩
  | inr _ =>
  let U : MvPolynomial σ R := MvPolynomial.X u
  let V : MvPolynomial σ R := MvPolynomial.X v
  have hdU : ∀ i : σ, U.degreeOf i ≤ (if i = u then 1 else 0) := fun i => by
    simp only [U, MvPolynomial.degreeOf_X]; split_ifs with h <;> simp_all
  have hdV : ∀ i : σ, V.degreeOf i ≤ (if i = v then 1 else 0) := fun i => by
    simp only [V, MvPolynomial.degreeOf_X]; split_ifs with h <;> simp_all
  have hdC : ∀ (c : R) (i : σ), (MvPolynomial.C c : MvPolynomial σ R).degreeOf i = 0 :=
    fun c i => MvPolynomial.degreeOf_C c i
  have hnat : ∀ (n : ℕ) (i : σ), ((n : MvPolynomial σ R)).degreeOf i = 0 := by
    intro n i; rw [show (n : MvPolynomial σ R) = MvPolynomial.C (n : R) by simp]; exact hdC (n : R) i
  have hmul : ∀ (p q : MvPolynomial σ R) (i : σ) (a1 a2 : ℕ),
      p.degreeOf i ≤ a1 → q.degreeOf i ≤ a2 → (p * q).degreeOf i ≤ a1 + a2 :=
    fun p q i _ _ hp hq => le_trans (MvPolynomial.degreeOf_mul_le i p q) (Nat.add_le_add hp hq)
  have hsq : ∀ (p : MvPolynomial σ R) (i : σ) (a1 : ℕ),
      p.degreeOf i ≤ a1 → (p ^ 2).degreeOf i ≤ 2 * a1 := by
    intro p i a1 hp; rw [sq]; have := hmul p p i a1 a1 hp hp; omega
  have hadd : ∀ (p q : MvPolynomial σ R) (i : σ) (a1 : ℕ),
      p.degreeOf i ≤ a1 → q.degreeOf i ≤ a1 → (p + q).degreeOf i ≤ a1 :=
    fun p q i _ hp hq => le_trans (MvPolynomial.degreeOf_add_le i p q) (max_le hp hq)
  have hsub : ∀ (p q : MvPolynomial σ R) (i : σ) (a1 : ℕ),
      p.degreeOf i ≤ a1 → q.degreeOf i ≤ a1 → (p - q).degreeOf i ≤ a1 :=
    fun p q i _ hp hq => le_trans (MvPolynomial.degreeOf_sub_le i p q) (max_le hp hq)
  have htmul : ∀ (p q : MvPolynomial σ R) (a1 a2 : ℕ),
      p.totalDegree ≤ a1 → q.totalDegree ≤ a2 → (p * q).totalDegree ≤ a1 + a2 :=
    fun p q _ _ hp hq => le_trans (MvPolynomial.totalDegree_mul p q) (Nat.add_le_add hp hq)
  have htsq : ∀ (p : MvPolynomial σ R) (a1 : ℕ), p.totalDegree ≤ a1 → (p ^ 2).totalDegree ≤ 2 * a1 := by
    intro p a1 hp; rw [sq]; have := htmul p p a1 a1 hp hp; omega
  have htadd : ∀ (p q : MvPolynomial σ R) (a1 : ℕ),
      p.totalDegree ≤ a1 → q.totalDegree ≤ a1 → (p + q).totalDegree ≤ a1 :=
    fun p q _ hp hq => le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq)
  have htsub : ∀ (p q : MvPolynomial σ R) (a1 : ℕ),
      p.totalDegree ≤ a1 → q.totalDegree ≤ a1 → (p - q).totalDegree ≤ a1 :=
    fun p q _ hp hq => le_trans (MvPolynomial.totalDegree_sub p q) (max_le hp hq)
  have htnat : ∀ n : ℕ, ((n : MvPolynomial σ R)).totalDegree ≤ 0 := fun n => by
    rw [show (n : MvPolynomial σ R) = MvPolynomial.C (n : R) by simp]
    exact le_of_eq (MvPolynomial.totalDegree_C (n : R))
  have hneg_deg : ∀ (p : MvPolynomial σ R) (i : σ) (a1 : ℕ), p.degreeOf i ≤ a1 → (-p).degreeOf i ≤ a1 := by
    intro p i a1 hp
    rw [neg_eq_neg_one_mul, show (-1 : MvPolynomial σ R) = MvPolynomial.C (-1 : R) by simp]
    exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (by rw [hdC, zero_add]; exact hp)
  have hneg_tot : ∀ (p : MvPolynomial σ R) (a1 : ℕ), p.totalDegree ≤ a1 → (-p).totalDegree ≤ a1 := by
    intro p a1 hp
    rw [neg_eq_neg_one_mul, show (-1 : MvPolynomial σ R) = MvPolynomial.C (-1 : R) by simp]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hp])
  have _ := huv
  refine ⟨fun j i => ?_, fun j => ?_⟩
  · set du := if i = u then 1 else 0
    set dv := if i = v then 1 else 0
    have hgoal : 2 * du + 2 * dv = (if i = u then 2 else 0) + (if i = v then 2 else 0) := by
      dsimp only [du, dv]; split_ifs <;> omega
    rw [← hgoal]
    have hUV_add : (U + V).degreeOf i ≤ du + dv :=
      hadd U V i _ (le_trans (hdU i) (by omega)) (le_trans (hdV i) (by omega))
    have hUV_sub : (U - V).degreeOf i ≤ du + dv :=
      hsub U V i _ (le_trans (hdU i) (by omega)) (le_trans (hdV i) (by omega))
    have hUV_mul : (U * V).degreeOf i ≤ du + dv := hmul U V i du dv (hdU i) (hdV i)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj3
    · rw [(semaevS3QuadPoly_coeff _ _ _ _).2.2]; unfold semaevS3C
      have h1 : ((U * V - MvPolynomial.C a) ^ 2).degreeOf i ≤ 2 * du + 2 * dv := by
        have := hsq _ i _ (hsub _ _ i _ hUV_mul (by rw [hdC a i]; omega)); omega
      have h2 : (4 * MvPolynomial.C b * (U + V)).degreeOf i ≤ 2 * du + 2 * dv := by
        have h4b : (4 * MvPolynomial.C b).degreeOf i ≤ 0 :=
          hmul 4 (MvPolynomial.C b) i 0 0 (le_of_eq (hnat 4 i)) (le_of_eq (hdC b i))
        have := hmul _ _ i 0 (du + dv) h4b hUV_add; omega
      exact hsub _ _ i _ h1 h2
    · rw [(semaevS3QuadPoly_coeff _ _ _ _).2.1]; unfold semaevS3B
      have h1 : (U * V + MvPolynomial.C a).degreeOf i ≤ du + dv :=
        hadd _ _ i _ hUV_mul (by rw [hdC a i]; omega)
      have h2 : ((U + V) * (U * V + MvPolynomial.C a) + 2 * MvPolynomial.C b).degreeOf i ≤ 2 * du + 2 * dv := by
        have hm := hmul _ _ i _ _ hUV_add h1
        have h2b : (2 * MvPolynomial.C b).degreeOf i ≤ 0 :=
          hmul 2 (MvPolynomial.C b) i 0 0 (le_of_eq (hnat 2 i)) (le_of_eq (hdC b i))
        exact hadd _ _ i _ (by omega) (by omega)
      have h3 := hmul (-2) _ i 0 (2 * du + 2 * dv) (hneg_deg 2 i 0 (le_of_eq (hnat 2 i))) h2
      simpa only [zero_add] using h3
    · rw [(semaevS3QuadPoly_coeff _ _ _ _).1]; unfold semaevS3A
      have h2 := hsq _ i _ hUV_sub
      change ((U - V) ^ 2).degreeOf i ≤ 2 * du + 2 * dv
      omega
    · have h0 : (semaevS3QuadPoly (MvPolynomial.C a) (MvPolynomial.C b) U V).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (semaevS3QuadPoly_natDegree_le _ _ _ _) (by omega))
      rw [h0]; simp
  · have hU1 : U.totalDegree ≤ 1 := le_of_eq (MvPolynomial.totalDegree_X u)
    have hV1 : V.totalDegree ≤ 1 := le_of_eq (MvPolynomial.totalDegree_X v)
    have hUV1 : (U + V).totalDegree ≤ 1 := htadd U V 1 hU1 hV1
    have hUVs1 : (U - V).totalDegree ≤ 1 := htsub U V 1 hU1 hV1
    have hUVm2 : (U * V).totalDegree ≤ 2 := htmul U V 1 1 hU1 hV1
    have hCa : (MvPolynomial.C a : MvPolynomial σ R).totalDegree ≤ 0 := le_of_eq (MvPolynomial.totalDegree_C a)
    have hCb : (MvPolynomial.C b : MvPolynomial σ R).totalDegree ≤ 0 := le_of_eq (MvPolynomial.totalDegree_C b)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj3
    · left; rw [(semaevS3QuadPoly_coeff _ _ _ _).2.2, add_zero]; unfold semaevS3C
      exact htsub _ _ 4 (htsq _ 2 (htsub _ _ 2 hUVm2 (le_trans hCa (by omega))))
        (le_trans (htmul _ _ 0 1 (htmul 4 (MvPolynomial.C b) 0 0 (htnat 4) hCb) hUV1) (by omega))
    · left; rw [(semaevS3QuadPoly_coeff _ _ _ _).2.1]; unfold semaevS3B
      have h1 : (U * V + MvPolynomial.C a).totalDegree ≤ 2 := htadd _ _ 2 hUVm2 (le_trans hCa (by omega))
      have h2 : ((U + V) * (U * V + MvPolynomial.C a) + 2 * MvPolynomial.C b).totalDegree ≤ 3 :=
        htadd _ _ 3 (htmul _ _ 1 2 hUV1 h1)
          (le_trans (htmul 2 (MvPolynomial.C b) 0 0 (htnat 2) hCb) (by omega))
      have h3 := htmul (-2) _ 0 3 (hneg_tot 2 0 (htnat 2)) h2
      change (-2 * ((U + V) * (U * V + MvPolynomial.C a) + 2 * MvPolynomial.C b)).totalDegree + 1 ≤ 4
      omega
    · left; rw [(semaevS3QuadPoly_coeff _ _ _ _).1]; unfold semaevS3A
      have h2 := htsq _ 1 hUVs1
      change ((U - V) ^ 2).totalDegree + 2 ≤ 4
      omega
    · right
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (semaevS3QuadPoly_natDegree_le _ _ _ _) (by omega))

/-- **Exact Leading-Coefficient Recursion & Degree Bounds for ALL `m ≥ 3` (`semaevPolyAux_degree_profile`):**
For EVERY commutative ring `R`, EVERY `a, b : R`, and EVERY `k : ℕ` (`m = k + 3 ≥ 3`):
1. `∀ i : Fin (k + 3), (semaevPolyAux a b (k + 1)).degreeOf i ≤ 2 ^ (k + 1)`
2. `(semaevPolyAux a b (k + 1)).totalDegree ≤ (k + 2) * 2 ^ (k + 1)`
3. `(mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).coeff (2 ^ (k + 1)) = (semaevPolyAux a b k) ^ 2`! -/
theorem semaevPolyAux_degree_profile {R : Type*} [CommRing R] (a b : R) :
    ∀ k : ℕ,
      (∀ i : Fin (k + 3), (semaevPolyAux a b (k + 1)).degreeOf i ≤ 2 ^ (k + 1)) ∧
      (semaevPolyAux a b (k + 1)).totalDegree ≤ (k + 2) * 2 ^ (k + 1) ∧
      (mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).coeff (2 ^ (k + 1)) =
        (semaevPolyAux a b k) ^ 2
  | 0 => by
    obtain ⟨hd, ht⟩ := semaevS3_mv_degree_bounds (σ := Fin 3) a b 0 1 2
    have hdeg_le : ∀ i : Fin 3, (semaevPolyAux a b 1).degreeOf i ≤ 2 := fun i => by
      have hi := hd i
      fin_cases i <;> simp at hi <;> exact hi
    have hlc : (mvSplitLast 2 (semaevPolyAux a b 1)).coeff 2 = (semaevPolyAux a b 0) ^ 2 := by
      have hX0 : mvSplitLast 2 (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.C (MvPolynomial.X 0) := by
        simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
        exact Fin.lastCases_castSucc (0 : Fin 2)
      have hX1 : mvSplitLast 2 (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.C (MvPolynomial.X 1) := by
        simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
        exact Fin.lastCases_castSucc (1 : Fin 2)
      have hX2 : mvSplitLast 2 (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.X := by
        simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
        exact Fin.lastCases_last
      have hC : ∀ r : R, mvSplitLast 2 (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
        simp [mvSplitLast]
      have hsplit : mvSplitLast 2 (semaevPolyAux a b 1) =
          Polynomial.C ((MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (-2 * ((MvPolynomial.X 0 + MvPolynomial.X 1) *
            (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C a) +
            2 * MvPolynomial.C b)) * Polynomial.X +
          Polynomial.C ((MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a) ^ 2 -
            4 * MvPolynomial.C b * (MvPolynomial.X 0 + MvPolynomial.X 1)) := by
        unfold semaevPolyAux semaevS3
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hX0, hX1, hX2, hC]
        ring
      have hquad_c2 : ∀ c2 c1 c0 : MvPolynomial (Fin 2) R,
          (Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0).coeff 2 = c2 :=
        fun c2 c1 c0 => by simp
      rw [hsplit, hquad_c2]
      rfl
    exact ⟨hdeg_le, ht, hlc⟩
  | k + 1 => by
    obtain ⟨ih_deg, ih_tot, _⟩ := semaevPolyAux_degree_profile a b k
    let d := 2 ^ (k + 1)
    let emb : MvPolynomial (Fin (k + 2)) R →+* MvPolynomial (Fin (k + 4)) R :=
      (MvPolynomial.rename (fun i : Fin (k + 2) => i.castSucc.castSucc)).toRingHom
    let f₀ : Polynomial (MvPolynomial (Fin (k + 2)) R) :=
      mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))
    let f : Polynomial (MvPolynomial (Fin (k + 4)) R) := f₀.map emb
    let uA : Fin (k + 4) := (Fin.last (k + 2)).castSucc
    let uB : Fin (k + 4) := Fin.last (k + 3)
    let g : Polynomial (MvPolynomial (Fin (k + 4)) R) :=
      semaevS3QuadPoly (MvPolynomial.C a) (MvPolynomial.C b) (MvPolynomial.X uA) (MvPolynomial.X uB)
    have hdef : semaevPolyAux a b (k + 2) = Polynomial.resultant f g d 2 := rfl
    have huv : uA ≠ uB := by intro h; have := congrArg Fin.val h; simp [uA, uB] at this
    obtain ⟨hg_deg_all, hg_tot_all⟩ := semaevS3QuadPoly_mv_coeff_bounds a b uA uB huv
    have hdeg_le : ∀ i : Fin (k + 4), (semaevPolyAux a b (k + 2)).degreeOf i ≤ 2 ^ (k + 2) := by
      intro i
      rw [hdef, show 2 ^ (k + 2) = 2 * d by dsimp only [d]; ring]
      by_cases hi1 : i = uB
      · subst hi1
        have hf0 : ∀ j, (f.coeff j).degreeOf uB ≤ 0 := fun j => by
          rw [Polynomial.coeff_map, MvPolynomial.degreeOf_eq_sup]
          refine Finset.sup_le fun e he => ?_
          have hne : (MvPolynomial.rename (fun r : Fin (k + 2) => r.castSucc.castSucc) (f₀.coeff j)).coeff e ≠ 0 :=
            MvPolynomial.mem_support_iff.mp he
          by_contra hpos
          apply hne
          rw [MvPolynomial.coeff_rename_eq_zero]
          intro u hu
          have hval := congrArg (fun q : Fin (k + 4) →₀ ℕ => q uB) hu
          have hnotin : uB ∉ Set.range (fun r : Fin (k + 2) => r.castSucc.castSucc) := by
            rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp [uB] at this; omega
          have hzero : Finsupp.mapDomain (fun r : Fin (k + 2) => r.castSucc.castSucc) u uB = 0 :=
            Finsupp.mapDomain_of_notMem_range u uB hnotin
          omega
        have hg2 : ∀ j, (g.coeff j).degreeOf uB ≤ 2 := fun j => by
          have := hg_deg_all j uB; simp [huv.symm] at this; exact this
        have hres := resultant_mv_degreeOf_le f g d 2 0 2 uB hf0 hg2
        omega
      · by_cases hi2 : i = uA
        · subst hi2
          have hf0 : ∀ j, (f.coeff j).degreeOf uA ≤ 0 := fun j => by
            rw [Polynomial.coeff_map, MvPolynomial.degreeOf_eq_sup]
            refine Finset.sup_le fun e he => ?_
            have hne : (MvPolynomial.rename (fun r : Fin (k + 2) => r.castSucc.castSucc) (f₀.coeff j)).coeff e ≠ 0 :=
              MvPolynomial.mem_support_iff.mp he
            by_contra hpos
            apply hne
            rw [MvPolynomial.coeff_rename_eq_zero]
            intro u hu
            have hval := congrArg (fun q : Fin (k + 4) →₀ ℕ => q uA) hu
            have hnotin : uA ∉ Set.range (fun r : Fin (k + 2) => r.castSucc.castSucc) := by
              rintro ⟨r, hr⟩; have := congrArg Fin.val hr; simp [uA] at this; omega
            have hzero : Finsupp.mapDomain (fun r : Fin (k + 2) => r.castSucc.castSucc) u uA = 0 :=
              Finsupp.mapDomain_of_notMem_range u uA hnotin
            omega
          have hg2 : ∀ j, (g.coeff j).degreeOf uA ≤ 2 := fun j => by
            have := hg_deg_all j uA; simp [huv] at this; exact this
          have hres := resultant_mv_degreeOf_le f g d 2 0 2 uA hf0 hg2
          omega
        · have hi_lt : i.val < k + 2 := by
            have hlt := i.isLt
            have h1 : i.val ≠ k + 3 := fun h => hi1 (Fin.ext h)
            have h2 : i.val ≠ k + 2 := fun h => hi2 (Fin.ext h)
            omega
          let i₀ : Fin (k + 2) := ⟨i.val, hi_lt⟩
          have hi_eq : i = i₀.castSucc.castSucc := Fin.ext rfl
          have hf_d : ∀ j, (f.coeff j).degreeOf i ≤ d := fun j => by
            rw [Polynomial.coeff_map]
            have hinj : Function.Injective (fun r : Fin (k + 2) => r.castSucc.castSucc) :=
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
            have hren : (emb (f₀.coeff j)).degreeOf i = (f₀.coeff j).degreeOf i₀ := by
              rw [hi_eq]; exact MvPolynomial.degreeOf_rename_of_injective hinj i₀
            rw [hren]
            exact le_trans (mvSplitLast_coeff_degreeOf_le _ _ _ _) (ih_deg _)
          have hg0 : ∀ j, (g.coeff j).degreeOf i ≤ 0 := fun j => by
            have := hg_deg_all j i; simp [hi1, hi2] at this; exact le_of_eq this
          have hres := resultant_mv_degreeOf_le f g d 2 d 0 i hf_d hg0
          omega
    have htot_le : (semaevPolyAux a b (k + 2)).totalDegree ≤ (k + 3) * 2 ^ (k + 2) := by
      rw [hdef]
      have hf_bez : ∀ j, (f.coeff j).totalDegree + j ≤ (k + 2) * d ∨ f.coeff j = 0 := fun j => by
        rw [Polynomial.coeff_map]
        rcases mvSplitLast_coeff_totalDegree_le (k + 2) (semaevPolyAux a b (k + 1)) j with hle | h0
        · left
          exact le_trans (Nat.add_le_add_right (MvPolynomial.totalDegree_rename_le _ _) j) (le_trans hle ih_tot)
        · right; rw [h0, map_zero]
      have hres := resultant_mv_totalDegree_bezout_le f g d 2 ((k + 2) * d) 4 hf_bez hg_tot_all
      have hmath : 2 * ((k + 2) * d) + d * 4 - d * 2 = (k + 3) * 2 ^ (k + 2) := by
        have h1 : 2 ^ (k + 2) = 2 * d := by dsimp only [d]; ring
        have h2 : 2 * ((k + 2) * d) + d * 4 = (k + 3) * (2 * d) + d * 2 := by ring
        rw [h1]; omega
      rwa [hmath] at hres
    have hlc : (mvSplitLast (k + 3) (semaevPolyAux a b (k + 2))).coeff (2 ^ (k + 2)) =
        (semaevPolyAux a b (k + 1)) ^ 2 := by
      rw [hdef, ← Polynomial.resultant_map_map]
      let emb' : MvPolynomial (Fin (k + 2)) R →+* MvPolynomial (Fin (k + 3)) R :=
        (MvPolynomial.rename (fun i : Fin (k + 2) => i.castSucc)).toRingHom
      have hf_map : f.map (mvSplitLast (k + 3)) = (f₀.map emb').map Polynomial.C := by
        dsimp only [f]
        rw [Polynomial.map_map, Polynomial.map_map]
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro r; simp [mvSplitLast, emb, emb']
        · intro i; simp [mvSplitLast, emb, emb', Fin.lastCases_castSucc]
      rw [hf_map]
      let G := g.map (mvSplitLast (k + 3))
      let xL : MvPolynomial (Fin (k + 3)) R := MvPolynomial.X (Fin.last (k + 2))
      have hG_eval : G = semaevS3QuadPoly (Polynomial.C (MvPolynomial.C a)) (Polynomial.C (MvPolynomial.C b))
          (Polynomial.C xL) Polynomial.X := by
        dsimp only [G, g]; rw [semaevS3QuadPoly_map]
        congr 1
        · simp [mvSplitLast]
        · simp [mvSplitLast]
        · simp [mvSplitLast, uA, xL, Fin.lastCases_castSucc]
        · simp [mvSplitLast, uB, Fin.lastCases_last]
      have hG_c2 : G.coeff 2 = Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (-2 * xL) * Polynomial.X + Polynomial.C (xL ^ 2) := by
        rw [hG_eval, (semaevS3QuadPoly_coeff _ _ _ _).1]; unfold semaevS3A
        simp only [map_one, one_mul, map_mul, map_neg, map_ofNat, map_pow]; ring
      have hG_c1 : G.coeff 1 = Polynomial.C (-2 * xL) * Polynomial.X ^ 2 +
          Polynomial.C (-2 * (xL ^ 2 + MvPolynomial.C a)) * Polynomial.X +
          Polynomial.C (-2 * (xL * MvPolynomial.C a + 2 * MvPolynomial.C b)) := by
        rw [hG_eval, (semaevS3QuadPoly_coeff _ _ _ _).2.1]; unfold semaevS3B
        simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]; ring
      have hG_c0 : G.coeff 0 = Polynomial.C (xL ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (-2 * xL * MvPolynomial.C a - 4 * MvPolynomial.C b) * Polynomial.X +
          Polynomial.C (MvPolynomial.C a ^ 2 - 4 * MvPolynomial.C b * xL) := by
        rw [hG_eval, (semaevS3QuadPoly_coeff _ _ _ _).2.2]; unfold semaevS3C
        simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring
      have hquad_deg : ∀ c2 c1 c0 : MvPolynomial (Fin (k + 3)) R,
          (Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree ≤ 2 := fun c2 c1 c0 =>
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans (Polynomial.natDegree_add_le _ _)
            (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le 2))
              (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le (by omega)))))
            (by simp))
      have hquad_c2 : ∀ c2 c1 c0 : MvPolynomial (Fin (k + 3)) R,
          (Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0).coeff 2 = c2 := fun c2 c1 c0 => by
        simp
      have hG_deg2 : ∀ j, (G.coeff j).natDegree ≤ 2 := fun j => by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj3
        · rw [hG_c0]; exact hquad_deg _ _ _
        · rw [hG_c1]; exact hquad_deg _ _ _
        · rw [hG_c2]; exact hquad_deg _ _ _
        · rw [hG_eval, Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (semaevS3QuadPoly_natDegree_le _ _ _ _) (by omega))]; simp
      have htop := (resultant_poly_top_coeff (f₀.map emb') G d 2 2 hG_deg2).2
      rw [show 2 ^ (k + 2) = d * 2 by dsimp only [d]; ring, htop]
      have hgTop_eq :
          (∑ j ∈ Finset.range 3, Polynomial.C ((G.coeff j).coeff 2) * Polynomial.X ^ j) =
            (Polynomial.X - Polynomial.C xL) ^ 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, hG_c0, hG_c1, hG_c2, hquad_c2, hquad_c2, hquad_c2]
        simp only [pow_zero, mul_one, pow_one, map_one, one_mul, map_mul, map_neg, map_ofNat, map_pow]
        ring
      rw [hgTop_eq]
      have hf_deg : (f₀.map emb').natDegree ≤ d :=
        le_trans Polynomial.natDegree_map_le
          (le_trans (mvSplitLast_natDegree_le _ _) (ih_deg (Fin.last (k + 2))))
      rw [Polynomial.resultant_X_sub_C_pow_right _ xL d 2 hf_deg]
      have hsign : ((-1 : MvPolynomial (Fin (k + 3)) R) ^ (d * 2)) = 1 := by
        rw [mul_comm d 2, pow_mul, neg_one_sq, one_pow]
      rw [hsign, one_mul]
      have heval_id : (f₀.map emb').eval xL = semaevPolyAux a b (k + 1) := by
        have hcomp : ∀ P : MvPolynomial (Fin (k + 3)) R,
            ((mvSplitLast (k + 2) P).map emb').eval xL = P := by
          intro P
          induction P using MvPolynomial.induction_on with
          | C c => simp [mvSplitLast, emb']
          | add p q hp hq => simp [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
          | mul_X p i hp =>
            simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
            congr 1
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [mvSplitLast, xL]
            · simp [mvSplitLast, emb']
        exact hcomp _
      rw [heval_id]
    exact ⟨hdeg_le, htot_le, hlc⟩

/-- **Exact Leading Monomial Coefficient `= 1` for ALL `m ≥ 3` (`semaevPolyAux_top_monomial_coeff`).** -/
theorem semaevPolyAux_top_monomial_coeff {R : Type*} [CommRing R] (a b : R) :
    ∀ k : ℕ,
      (semaevPolyAux a b (k + 1)).coeff
        (Finsupp.equivFunOnFinite.symm
          (Fin.snoc (fun _ : Fin (k + 2) => 2 ^ (k + 1)) 0)) = 1 ∧
      (semaevPolyAux a b (k + 1)).coeff
        (Finsupp.equivFunOnFinite.symm
          (Fin.snoc (Fin.snoc (fun _ : Fin (k + 1) => 2 ^ (k + 1)) 0) (2 ^ (k + 1)))) = 1 := by
  have hfirst : ∀ k : ℕ,
      (semaevPolyAux a b (k + 1)).coeff
        (Finsupp.equivFunOnFinite.symm
          (Fin.snoc (fun _ : Fin (k + 2) => 2 ^ (k + 1)) 0)) = 1 := by
    intro k
    induction k with
    | zero =>
      have hrew := mvSplitLast_coeff 2 (semaevPolyAux a b 1) 0
        (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 2))
      have hidx : Finsupp.equivFunOnFinite.symm (Fin.snoc (fun _ : Fin 2 => 2 ^ (0 + 1)) 0) =
          Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin 2 => (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 2)) i) 0) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hidx, ← hrew]
      have h0 : (mvSplitLast 2 (semaevPolyAux a b 1)).coeff 0 =
          (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a) ^ 2 -
          4 * MvPolynomial.C b * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        have hX0 : mvSplitLast 2 (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.C (MvPolynomial.X 0) := by
          simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
          exact Fin.lastCases_castSucc (0 : Fin 2)
        have hX1 : mvSplitLast 2 (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.C (MvPolynomial.X 1) := by
          simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
          exact Fin.lastCases_castSucc (1 : Fin 2)
        have hX2 : mvSplitLast 2 (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R) = Polynomial.X := by
          simp only [mvSplitLast, MvPolynomial.eval₂Hom_X']
          exact Fin.lastCases_last
        have hC : ∀ r : R, mvSplitLast 2 (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
          simp [mvSplitLast]
        unfold semaevPolyAux semaevS3
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hX0, hX1, hX2, hC,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
        ring
      rw [h0]
      nontriviality R
      have hexp : ((MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C a) ^ 2 -
          4 * MvPolynomial.C b * (MvPolynomial.X 0 + MvPolynomial.X 1) : MvPolynomial (Fin 2) R) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 2)) 1 +
          (-MvPolynomial.C (2 * a) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
           MvPolynomial.C (a ^ 2) - MvPolynomial.C (4 * b) * (MvPolynomial.X 0 + MvPolynomial.X 1)) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        have hf0 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 2)) 0 = 2 := rfl
        have hf1 : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 2)) 1 = 2 := rfl
        rw [hf0, hf1]
        simp only [map_mul, map_pow, map_ofNat]
        ring
      rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
      have hlow : (-MvPolynomial.C (2 * a) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (a ^ 2) - MvPolynomial.C (4 * b) * (MvPolynomial.X 0 + MvPolynomial.X 1) :
          MvPolynomial (Fin 2) R).totalDegree ≤ 2 := by
        have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R).totalDegree = 1 := MvPolynomial.totalDegree_X 0
        have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R).totalDegree = 1 := MvPolynomial.totalDegree_X 1
        have h1 : (-MvPolynomial.C (2 * a) * (MvPolynomial.X 0 * MvPolynomial.X 1) : MvPolynomial (Fin 2) R).totalDegree ≤ 2 := by
          rw [← map_neg]
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega))
        have h2 : (MvPolynomial.C (4 * b) * (MvPolynomial.X 0 + MvPolynomial.X 1) : MvPolynomial (Fin 2) R).totalDegree ≤ 1 :=
          le_trans (MvPolynomial.totalDegree_mul _ _) (by
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact le_trans (MvPolynomial.totalDegree_add _ _) (by omega))
        have h3 : (MvPolynomial.C (a ^ 2) : MvPolynomial (Fin 2) R).totalDegree = 0 := MvPolynomial.totalDegree_C _
        exact le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 (by omega))) (by omega))
      have h0low : (-MvPolynomial.C (2 * a) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (a ^ 2) - MvPolynomial.C (4 * b) * (MvPolynomial.X 0 + MvPolynomial.X 1) :
          MvPolynomial (Fin 2) R).coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 2)) = 0 := by
        by_contra hne
        have hmem := MvPolynomial.mem_support_iff.mpr hne
        have hle := Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e.sum fun _ n => n) hmem
        have hsum : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 => 2)).sum (fun _ n => n) = 4 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; rfl
        have hle' : 4 ≤ (-MvPolynomial.C (2 * a) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (a ^ 2) - MvPolynomial.C (4 * b) * (MvPolynomial.X 0 + MvPolynomial.X 1) :
          MvPolynomial (Fin 2) R).totalDegree := by
          rw [← hsum]
          exact MvPolynomial.le_totalDegree hmem
        omega
      rw [h0low, add_zero]
    | succ k ih =>
      let ev0 : MvPolynomial (Fin (k + 4)) R →+* MvPolynomial (Fin (k + 3)) R :=
        MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)
      have hev0_coeff : ∀ P : MvPolynomial (Fin (k + 4)) R, ∀ d : Fin (k + 3) →₀ ℕ,
          (ev0 P).coeff d = P.coeff (Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i => d i) 0)) := by
        intro P d
        rw [← mvSplitLast_coeff]
        have heq : ev0 P = (mvSplitLast (k + 3) P).coeff 0 := by
          induction P using MvPolynomial.induction_on with
          | C c => simp [ev0, mvSplitLast]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p i hp =>
            simp only [map_mul, hp]
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [ev0, mvSplitLast]
            · simp [ev0, mvSplitLast]
        rw [heq]
      have hidx : Finsupp.equivFunOnFinite.symm (Fin.snoc (fun _ : Fin (k + 3) => 2 ^ (k + 1 + 1)) 0) =
          Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (k + 3) =>
            (Finsupp.equivFunOnFinite.symm (fun _ : Fin (k + 3) => 2 ^ (k + 1 + 1))) i) 0) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hidx, ← hev0_coeff]
      let assign0 : Fin (k + 4) → MvPolynomial (Fin (k + 3)) R :=
        Fin.lastCases (motive := fun _ => MvPolynomial (Fin (k + 3)) R) 0 MvPolynomial.X
      have hev_res := semaevPolyAux_eval₂_succ_succ MvPolynomial.C a b k assign0
      change (MvPolynomial.eval₂Hom MvPolynomial.C assign0 (semaevPolyAux a b (k + 2))).coeff _ = 1
      rw [hev_res]
      have hlast0 : assign0 (Fin.last (k + 3)) = 0 := Fin.lastCases_last
      have hcastA : assign0 (Fin.last (k + 2)).castSucc = MvPolynomial.X (Fin.last (k + 2)) :=
        Fin.lastCases_castSucc (Fin.last (k + 2))
      rw [hlast0, hcastA]
      have hidx2 : Finsupp.equivFunOnFinite.symm (fun _ : Fin (k + 3) => 2 ^ (k + 1 + 1)) =
          Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (k + 2) =>
            (Finsupp.equivFunOnFinite.symm (fun _ : Fin (k + 2) => 2 ^ (k + 1 + 1))) i) (2 ^ (k + 1 + 1))) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hidx2, ← mvSplitLast_coeff, ← Polynomial.resultant_map_map]
      let f₀ : Polynomial (MvPolynomial (Fin (k + 2)) R) :=
        mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))
      have hf_map : ((mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map
          (MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin (k + 2) =>
            (Fin.lastCases 0 MvPolynomial.X : Fin (k + 4) → MvPolynomial (Fin (k + 3)) R) i.castSucc.castSucc)).map
          (mvSplitLast (k + 2)) = f₀.map Polynomial.C := by
        rw [Polynomial.map_map]
        congr 1
        apply MvPolynomial.ringHom_ext
        · intro r; simp [mvSplitLast]
        · intro i; simp [mvSplitLast, Fin.lastCases_castSucc]
      rw [hf_map]
      let G := (semaevS3QuadPoly (MvPolynomial.C a) (MvPolynomial.C b)
        (MvPolynomial.X (Fin.last (k + 2))) 0).map (mvSplitLast (k + 2))
      have hG_eval : G = semaevS3QuadPoly (Polynomial.C (MvPolynomial.C a)) (Polynomial.C (MvPolynomial.C b))
          Polynomial.X 0 := by
        dsimp only [G]; rw [semaevS3QuadPoly_map]; simp [mvSplitLast, Fin.lastCases_last]
      have hG_c2 : G.coeff 2 = Polynomial.X ^ 2 := by
        rw [hG_eval, (semaevS3QuadPoly_coeff _ _ _ _).1]; unfold semaevS3A; ring
      have hG_c1 : G.coeff 1 = Polynomial.C (-2 * MvPolynomial.C a) * Polynomial.X + Polynomial.C (-4 * MvPolynomial.C b) := by
        rw [hG_eval, (semaevS3QuadPoly_coeff _ _ _ _).2.1]; unfold semaevS3B
        simp only [map_mul, map_neg, map_ofNat]; ring
      have hG_c0 : G.coeff 0 = Polynomial.C (-4 * MvPolynomial.C b) * Polynomial.X + Polynomial.C (MvPolynomial.C a ^ 2) := by
        rw [hG_eval, (semaevS3QuadPoly_coeff _ _ _ _).2.2]; unfold semaevS3C
        simp only [map_mul, map_neg, map_pow, map_ofNat]; ring
      have hG_deg2 : ∀ j, (G.coeff j).natDegree ≤ 2 := fun j => by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj3
        · rw [hG_c0]
          exact le_trans (Polynomial.natDegree_add_le _ _)
            (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le (by omega)))
              (le_trans (le_of_eq (Polynomial.natDegree_C _)) (Nat.zero_le 2)))
        · rw [hG_c1]
          exact le_trans (Polynomial.natDegree_add_le _ _)
            (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_X_le (by omega)))
              (le_trans (le_of_eq (Polynomial.natDegree_C _)) (Nat.zero_le 2)))
        · rw [hG_c2]; exact Polynomial.natDegree_X_pow_le 2
        · rw [hG_eval, Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (semaevS3QuadPoly_natDegree_le _ _ _ _) (by omega))]; simp
      have htop := (resultant_poly_top_coeff f₀ G (2 ^ (k + 1)) 2 2 hG_deg2).2
      rw [show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 by ring, htop]
      have hgTop_eq :
          (∑ j ∈ Finset.range 3, Polynomial.C ((G.coeff j).coeff 2) * Polynomial.X ^ j) =
            Polynomial.X ^ 2 := by
        have hlin_c2 : ∀ c1 c0 : MvPolynomial (Fin (k + 2)) R,
            (Polynomial.C c1 * Polynomial.X + Polynomial.C c0).coeff 2 = 0 := fun c1 c0 => by
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
          simp
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, hG_c0, hG_c1, hG_c2, hlin_c2, hlin_c2]
        simp
      rw [hgTop_eq]
      have hf0_deg : f₀.natDegree ≤ 2 ^ (k + 1) :=
        le_trans (mvSplitLast_natDegree_le _ _) ((semaevPolyAux_degree_profile a b k).1 (Fin.last (k + 2)))
      rw [Polynomial.resultant_X_pow_right f₀ (2 ^ (k + 1)) 2 hf0_deg]
      have hsign : ((-1 : MvPolynomial (Fin (k + 2)) R) ^ (2 ^ (k + 1) * 2)) = 1 := by
        rw [mul_comm (2 ^ (k + 1)) 2, pow_mul, neg_one_sq, one_pow]
      rw [hsign, one_mul, sq, MvPolynomial.coeff_mul]
      let topE : Fin (k + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => 2 ^ (k + 1))
      have htop_sum : topE + topE = Finsupp.equivFunOnFinite.symm (fun _ : Fin (k + 2) => 2 ^ (k + 1) * 2) := by
        ext i; simp [topE]; ring
      rw [← htop_sum, Finset.sum_eq_single (topE, topE)]
      · have hih_eq : (f₀.coeff 0).coeff topE = 1 := by
          rw [mvSplitLast_coeff]
          exact ih
        rw [hih_eq, mul_one]
      · rintro ⟨e₁, e₂⟩ hmem hne
        have hsum : e₁ + e₂ = topE + topE := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
        by_cases h1 : e₁ ∈ (f₀.coeff 0).support
        · by_cases h2 : e₂ ∈ (f₀.coeff 0).support
          · exfalso; apply hne
            have hle1 : ∀ i, e₁ i ≤ 2 ^ (k + 1) := fun i =>
              le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun e => e i) h1)
                (le_trans (mvSplitLast_coeff_degreeOf_le _ _ _ _) ((semaevPolyAux_degree_profile a b k).1 i.castSucc))
            have hle2 : ∀ i, e₂ i ≤ 2 ^ (k + 1) := fun i =>
              le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun e => e i) h2)
                (le_trans (mvSplitLast_coeff_degreeOf_le _ _ _ _) ((semaevPolyAux_degree_profile a b k).1 i.castSucc))
            have he1 : e₁ = topE := by
              ext i
              have hi := congrArg (fun f : Fin (k + 2) →₀ ℕ => f i) hsum
              have := hle1 i; have := hle2 i
              simp [topE] at hi ⊢; omega
            have he2 : e₂ = topE := by
              ext i
              have hi := congrArg (fun f : Fin (k + 2) →₀ ℕ => f i) hsum
              have := hle1 i; have := hle2 i
              simp [topE] at hi ⊢; omega
            exact Prod.ext he1 he2
          · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
      · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  intro k
  refine ⟨hfirst k, ?_⟩
  let d₀ : Fin (k + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.snoc (fun _ : Fin (k + 1) => 2 ^ (k + 1)) 0)
  have hidx : Finsupp.equivFunOnFinite.symm
      (Fin.snoc (Fin.snoc (fun _ : Fin (k + 1) => 2 ^ (k + 1)) 0) (2 ^ (k + 1))) =
      Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i : Fin (k + 2) => d₀ i) (2 ^ (k + 1))) := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [d₀]
  rw [hidx, ← mvSplitLast_coeff, (semaevPolyAux_degree_profile a b k).2.2]
  cases k with
  | zero =>
    have hexp : (semaevPolyAux a b 0 : MvPolynomial (Fin 2) R) ^ 2 =
        MvPolynomial.monomial d₀ 1 +
        (-MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) := by
      unfold semaevPolyAux
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp [d₀, Fin.snoc, map_ofNat]; ring
    rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial]
    simp only [↓reduceIte]
    have h0 : (-MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) R).coeff d₀ = 0 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h1 : (-MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R).coeff d₀ = 0 := by
        have hm : (-MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 1]) (-2) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          simp [map_neg, map_ofNat]; ring
        rw [hm, MvPolynomial.coeff_monomial]
        have hne : Finsupp.equivFunOnFinite.symm ![1, 1] ≠ d₀ := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d₀, Fin.snoc] at this
        simp [hne]
      have h2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) R).coeff d₀ = 0 := by
        have hm : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) R) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![0, 2]) 1 := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          simp
        rw [hm, MvPolynomial.coeff_monomial]
        have hne : Finsupp.equivFunOnFinite.symm ![0, 2] ≠ d₀ := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [d₀, Fin.snoc] at this
        simp [hne]
      rw [h1, h2, add_zero]
    rw [h0, add_zero]
  | succ k =>
    rw [sq, MvPolynomial.coeff_mul]
    let topE : Fin (k + 3) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Fin.snoc (fun _ : Fin (k + 2) => 2 ^ (k + 1)) 0)
    have htop_sum : topE + topE = d₀ := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [topE, d₀]
      · simp [topE, d₀]; ring
    rw [← htop_sum, Finset.sum_eq_single (topE, topE)]
    · rw [hfirst k, mul_one]
    · rintro ⟨e₁, e₂⟩ hmem hne
      have hsum : e₁ + e₂ = topE + topE := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      by_cases h1 : e₁ ∈ (semaevPolyAux a b (k + 1)).support
      · by_cases h2 : e₂ ∈ (semaevPolyAux a b (k + 1)).support
        · exfalso; apply hne
          have hle1 : ∀ i, e₁ i ≤ 2 ^ (k + 1) := fun i =>
            le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun e => e i) h1)
              ((semaevPolyAux_degree_profile a b k).1 i)
          have hle2 : ∀ i, e₂ i ≤ 2 ^ (k + 1) := fun i =>
            le_trans (by rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.le_sup (f := fun e => e i) h2)
              ((semaevPolyAux_degree_profile a b k).1 i)
          have he1 : e₁ = topE := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · have hi := congrArg (fun f : Fin (k + 3) →₀ ℕ => f (Fin.last (k + 2))) hsum
              simp [topE] at hi ⊢; omega
            · have hi := congrArg (fun f : Fin (k + 3) →₀ ℕ => f j.castSucc) hsum
              have := hle1 j.castSucc; have := hle2 j.castSucc
              simp [topE] at hi ⊢; omega
          have he2 : e₂ = topE := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i
            · have hi := congrArg (fun f : Fin (k + 3) →₀ ℕ => f (Fin.last (k + 2))) hsum
              simp [topE] at hi ⊢; omega
            · have hi := congrArg (fun f : Fin (k + 3) →₀ ℕ => f j.castSucc) hsum
              have := hle1 j.castSucc; have := hle2 j.castSucc
              simp [topE] at hi ⊢; omega
          exact Prod.ext he1 he2
        · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- **HEADLINE 1A — Exact Exponential Degree Growth `deg_{x_i}(S_m) = 2^{m-2}` & `totalDegree(S_m) = (m - 1) · 2^{m-2}` for EVERY `m ≥ 3`:** -/
theorem semaevPoly_exact_degree_growth {R : Type*} [CommRing R] [Nontrivial R] (a b : R)
    (m : ℕ) (hm : 3 ≤ m) :
    (∀ i : Fin m, (semaevPoly a b m (by omega)).degreeOf i = 2 ^ (m - 2)) ∧
    (semaevPoly a b m (by omega)).totalDegree = (m - 1) * 2 ^ (m - 2) := by
  have haux : ∀ k : ℕ,
      (∀ i : Fin (k + 3), (semaevPolyAux a b (k + 1)).degreeOf i = 2 ^ (k + 1)) ∧
      (semaevPolyAux a b (k + 1)).totalDegree = (k + 2) * 2 ^ (k + 1) := by
    intro k
    obtain ⟨hdeg_le, htot_le, _⟩ := semaevPolyAux_degree_profile a b k
    obtain ⟨hcoeff1, hcoeff2⟩ := semaevPolyAux_top_monomial_coeff a b k
    refine ⟨fun i => le_antisymm (hdeg_le i) ?_, le_antisymm htot_le ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · have hmem : Finsupp.equivFunOnFinite.symm
            (Fin.snoc (Fin.snoc (fun _ : Fin (k + 1) => 2 ^ (k + 1)) 0) (2 ^ (k + 1))) ∈
            (semaevPolyAux a b (k + 1)).support :=
          MvPolynomial.mem_support_iff.mpr (by rw [hcoeff2]; exact one_ne_zero)
        rw [MvPolynomial.degreeOf_eq_sup]
        have hle := Finset.le_sup (f := fun e : Fin (k + 3) →₀ ℕ => e (Fin.last (k + 2))) hmem
        simpa [Fin.snoc_last] using hle
      · have hmem : Finsupp.equivFunOnFinite.symm
            (Fin.snoc (fun _ : Fin (k + 2) => 2 ^ (k + 1)) 0) ∈
            (semaevPolyAux a b (k + 1)).support :=
          MvPolynomial.mem_support_iff.mpr (by rw [hcoeff1]; exact one_ne_zero)
        rw [MvPolynomial.degreeOf_eq_sup]
        have hle := Finset.le_sup (f := fun e : Fin (k + 3) →₀ ℕ => e j.castSucc) hmem
        simpa [Fin.snoc_castSucc] using hle
    · have hmem : Finsupp.equivFunOnFinite.symm
          (Fin.snoc (fun _ : Fin (k + 2) => 2 ^ (k + 1)) 0) ∈
          (semaevPolyAux a b (k + 1)).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff1]; exact one_ne_zero)
      have hle := Finset.le_sup (f := fun e : Fin (k + 3) →₀ ℕ => e.sum fun _ n => n) hmem
      have hsum : (Finsupp.equivFunOnFinite.symm
          (Fin.snoc (fun _ : Fin (k + 2) => 2 ^ (k + 1)) 0)).sum (fun _ n => n) =
          (k + 2) * 2 ^ (k + 1) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
      change _ ≤ (semaevPolyAux a b (k + 1)).totalDegree at hle
      rwa [hsum] at hle
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨hd, ht⟩ := haux k
  unfold semaevPoly
  have hsub1 : k + 3 - 2 = k + 1 := by omega
  have hsub2 : k + 3 - 1 = k + 2 := by omega
  let e : Fin (k + 3 - 2 + 2) ≃ Fin (k + 3) := finCongr (by omega)
  have heq_deg : ∀ i : Fin (k + 3),
      (MvPolynomial.rename e (semaevPolyAux a b (k + 3 - 2))).degreeOf i =
        (semaevPolyAux a b (k + 3 - 2)).degreeOf (e.symm i) := fun i => by
    have h1 := MvPolynomial.degreeOf_rename_of_injective (p := semaevPolyAux a b (k + 3 - 2)) e.injective (e.symm i)
    simpa using h1
  have heq_tot :
      (MvPolynomial.rename e (semaevPolyAux a b (k + 3 - 2))).totalDegree =
        (semaevPolyAux a b (k + 3 - 2)).totalDegree := by
    refine le_antisymm (MvPolynomial.totalDegree_rename_le _ _) ?_
    have hinv := MvPolynomial.totalDegree_rename_le e.symm (MvPolynomial.rename e (semaevPolyAux a b (k + 3 - 2)))
    rwa [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id] at hinv
  refine ⟨fun i => ?_, ?_⟩
  · rw [heq_deg i]
    exact hd (e.symm i)
  · rw [heq_tot, hsub1, hsub2]
    exact ht

/-! ### 1C. Universal Diagonal Collapse & Unconditional Bidirectional Geometric Characterization (`∀ m ≥ 2`) -/

/-- Helper: `Res_z(f, C A * (z - r₁) * (z - r₂)) = A ^ d * f(r₁) * f(r₂)` over any field `K`. -/
private theorem resultant_quad_split {K : Type*} [Field K] (f : Polynomial K) (d : ℕ)
    (hf : f.natDegree ≤ d) (A r₁ r₂ : K) :
    Polynomial.resultant f
      (Polynomial.C A * (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) d 2 =
      A ^ d * f.eval r₁ * f.eval r₂ := by
  have hrw : Polynomial.C A * (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
      Polynomial.C A * ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by ring
  rw [hrw, Polynomial.resultant_C_mul_right]
  have h1 : (Polynomial.X - Polynomial.C r₁).natDegree = 1 := Polynomial.natDegree_X_sub_C r₁
  have h2 : (Polynomial.X - Polynomial.C r₂).natDegree = 1 := Polynomial.natDegree_X_sub_C r₂
  have hmul := Polynomial.resultant_mul_right f (Polynomial.X - Polynomial.C r₁)
    (Polynomial.X - Polynomial.C r₂) d hf
  rw [h1, h2] at hmul
  rw [show (2 : ℕ) = 1 + 1 by rfl, hmul,
    Polynomial.resultant_X_sub_C_right f d r₁ hf, Polynomial.resultant_X_sub_C_right f d r₂ hf]
  have hsign : ((-1 : K) ^ d) * ((-1 : K) ^ d) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc A ^ d * ((-1) ^ d * f.eval r₁ * ((-1) ^ d * f.eval r₂))
      = A ^ d * (((-1) ^ d * (-1) ^ d) * f.eval r₁ * f.eval r₂) := by ring
    _ = A ^ d * f.eval r₁ * f.eval r₂ := by rw [hsign]; ring

/-- Helper: `Res_z(f, C B * (z - r₀))` with formal degrees `(d, 2)` equals
`(-1)^d * f.coeff d * B^d * f(r₀)`! -/
private theorem resultant_linear_deg2 {R : Type*} [CommRing R] (f : Polynomial R) (d : ℕ)
    (hf : f.natDegree ≤ d) (B r₀ : R) :
    Polynomial.resultant f (Polynomial.C B * (Polynomial.X - Polynomial.C r₀)) d 2 =
      (-1) ^ d * f.coeff d * B ^ d * f.eval r₀ := by
  have hg1 : (Polynomial.C B * (Polynomial.X - Polynomial.C r₀)).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_sub_C_le r₀)
  rw [show (2 : ℕ) = 1 + 1 by rfl, Polynomial.resultant_add_right_deg f _ d 1 1 hg1, pow_one,
    Polynomial.resultant_C_mul_right, Polynomial.resultant_X_sub_C_right f d r₀ hf]
  ring

/-- **EXACT UNIVERSAL DIAGONAL COLLAPSE OF `S_{k+4}` FOR EVERY `k : ℕ` (`semaevPolyAux_diag_last_eq`):** -/
theorem semaevPolyAux_diag_last_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K)
    (k : ℕ) (xs : Fin (k + 2) → K) (x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0) :
    MvPolynomial.eval (Fin.snoc (Fin.snoc xs x_R) x_R) (semaevPolyAux a b (k + 2)) =
      (-4 * (x_R ^ 3 + a * x_R + b)) ^ (2 ^ (k + 1)) *
        (MvPolynomial.eval xs (semaevPolyAux a b k)) ^ 2 *
        MvPolynomial.eval (Fin.snoc xs (doubleAbscissa a b x_R)) (semaevPolyAux a b (k + 1)) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hden : 4 * (x_R ^ 3 + a * x_R + b) ≠ 0 := mul_ne_zero h4 hR
  have hres := semaevPolyAux_eval₂_succ_succ (RingHom.id K) a b k (Fin.snoc (Fin.snoc xs x_R) x_R)
  change MvPolynomial.eval₂Hom (RingHom.id K) (Fin.snoc (Fin.snoc xs x_R) x_R) (semaevPolyAux a b (k + 2)) = _
  rw [hres]
  have hsn1 : (fun i : Fin (k + 2) =>
      Fin.snoc (α := fun _ => K) (Fin.snoc (α := fun _ => K) xs x_R) x_R i.castSucc.castSucc) = xs := by
    funext i; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hsn2 : Fin.snoc (α := fun _ => K) (Fin.snoc (α := fun _ => K) xs x_R) x_R (Fin.last (k + 2)).castSucc = x_R := by
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have hsn3 : Fin.snoc (α := fun _ => K) (Fin.snoc (α := fun _ => K) xs x_R) x_R (Fin.last (k + 3)) = x_R :=
    Fin.snoc_last _ _
  rw [hsn1, hsn2, hsn3]
  simp only [RingHom.id_apply]
  set f := (mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map (MvPolynomial.eval₂Hom (RingHom.id K) xs)
  have hf_deg : f.natDegree ≤ 2 ^ (k + 1) :=
    le_trans Polynomial.natDegree_map_le
      (le_trans (mvSplitLast_natDegree_le _ _) ((semaevPolyAux_degree_profile a b k).1 (Fin.last (k + 2))))
  have hg_lin : semaevS3QuadPoly a b x_R x_R =
      Polynomial.C (-4 * (x_R ^ 3 + a * x_R + b)) *
        (Polynomial.X - Polynomial.C (doubleAbscissa a b x_R)) := by
    unfold semaevS3QuadPoly semaevS3A semaevS3B semaevS3C
    have hA : (x_R - x_R) ^ 2 = 0 := by ring
    have hB : -2 * ((x_R + x_R) * (x_R * x_R + a) + 2 * b) = -4 * (x_R ^ 3 + a * x_R + b) := by ring
    have hC : (x_R * x_R - a) ^ 2 - 4 * b * (x_R + x_R) =
        -(-4 * (x_R ^ 3 + a * x_R + b)) * doubleAbscissa a b x_R := by
      unfold doubleAbscissa
      have hneg : -(-4 * (x_R ^ 3 + a * x_R + b)) = 4 * (x_R ^ 3 + a * x_R + b) := by ring
      rw [hneg, mul_div_cancel₀ _ hden]; ring
    rw [hA, hB, hC, map_zero, zero_mul, zero_add]
    simp only [map_mul, map_neg]
    ring
  rw [hg_lin, resultant_linear_deg2 f (2 ^ (k + 1)) hf_deg]
  have hsign : ((-1 : K) ^ (2 ^ (k + 1))) = 1 := by
    rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring, pow_mul, neg_one_sq, one_pow]
  rw [hsign, one_mul]
  have hfc : f.coeff (2 ^ (k + 1)) = (MvPolynomial.eval xs (semaevPolyAux a b k)) ^ 2 := by
    dsimp only [f]
    rw [Polynomial.coeff_map, (semaevPolyAux_degree_profile a b k).2.2, map_pow]
    rfl
  have hfe : f.eval (doubleAbscissa a b x_R) =
      MvPolynomial.eval (Fin.snoc xs (doubleAbscissa a b x_R)) (semaevPolyAux a b (k + 1)) := by
    dsimp only [f]
    exact mvSplitLast_eval (k + 2) (RingHom.id K) xs (doubleAbscissa a b x_R) (semaevPolyAux a b (k + 1))
  rw [hfc, hfe]
  ring

/-! #### Bidirectional Geometric Characterization on Short Weierstrass Curves (`∀ m ≥ 2`) -/

section ShortWeierstrassAllM

variable {K : Type*} [Field K]

private theorem sw_equation_iff {W : WeierstrassCurve.Affine K} {a b : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (x y : K) : W.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃, ha₄, ha₆]
  constructor <;> intro h <;> linear_combination h

private theorem sw_negY {W : WeierstrassCurve.Affine K}
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (x y : K) : W.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, ha₁, ha₃]; ring

private theorem sw_addX {W : WeierstrassCurve.Affine K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (x₁ x₂ ℓ : K) : W.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, ha₁, ha₂]; ring

private theorem sw_twoTorsion_deriv_ne_zero {W : WeierstrassCurve.Affine K} {a : K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a)
    {x : K} (hns : W.Nonsingular x 0) : 3 * x ^ 2 + a ≠ 0 := by
  rcases ((W.nonsingular_iff x 0).mp hns).2 with hX | hY
  · rw [ha₁, ha₂, ha₄] at hX
    intro h0; apply hX; linear_combination -h0
  · exfalso; apply hY; rw [ha₁, ha₃]; ring

private theorem sw_some_X_eq_iff {W : WeierstrassCurve.Affine K}
    {x₁ y₁ x₂ y₂ : K} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂} :
    x₁ = x₂ ↔
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ ∨
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  constructor
  · intro hx
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 hx with hy | hy
    · left; subst hx; subst hy; rfl
    · right; rw [WeierstrassCurve.Affine.Point.neg_some]; subst hx; subst hy; rfl
  · rintro (heq | hneg)
    · cases heq; rfl
    · rw [WeierstrassCurve.Affine.Point.neg_some] at hneg; cases hneg; rfl

/-- Helper: secant factorization of `semaevS3QuadPoly` in `K[X]`. -/
private theorem semaevS3QuadPoly_secant {a b x₁ y₁ x₂ y₂ : K}
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b)
    (hx : x₁ ≠ x₂) :
    semaevS3QuadPoly a b x₁ x₂ =
      Polynomial.C ((x₁ - x₂) ^ 2) *
        (Polynomial.X - Polynomial.C (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) *
        (Polynomial.X - Polynomial.C (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)) := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  set r₁ := ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
  set r₂ := ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂
  have hne2 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hr1 : (x₁ - x₂) ^ 2 * r₁ = (y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    dsimp only [r₁]; rw [div_pow, mul_sub, mul_sub, mul_div_cancel₀ _ hne2]; ring
  have hr2 : (x₁ - x₂) ^ 2 * r₂ = (y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    dsimp only [r₂]; rw [div_pow, mul_sub, mul_sub, mul_div_cancel₀ _ hne2]; ring
  have hB : semaevS3B a b x₁ x₂ = -((x₁ - x₂) ^ 2 * (r₁ + r₂)) := by
    unfold semaevS3B
    rw [mul_add ((x₁ - x₂) ^ 2), hr1, hr2]
    linear_combination 2 * heq₁ + 2 * heq₂
  have hC : semaevS3C a b x₁ x₂ = (x₁ - x₂) ^ 2 * (r₁ * r₂) := by
    apply mul_left_cancel₀ hne2
    have hlhs : (x₁ - x₂) ^ 2 * ((x₁ - x₂) ^ 2 * (r₁ * r₂)) =
        ((x₁ - x₂) ^ 2 * r₁) * ((x₁ - x₂) ^ 2 * r₂) := by ring
    rw [hlhs, hr1, hr2]
    have hprod : ((y₁ - y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) *
        ((y₁ + y₂) ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) =
        (y₁ ^ 2 + y₂ ^ 2 - (x₁ + x₂) * (x₁ - x₂) ^ 2) ^ 2 - 4 * y₁ ^ 2 * y₂ ^ 2 := by ring
    rw [hprod, heq₁, heq₂]; unfold semaevS3C; ring
  unfold semaevS3QuadPoly semaevS3A
  rw [hB, hC]
  simp only [map_neg, map_mul, map_add]
  ring

/-- Helper: tangent-doubling factorization of `semaevS3QuadPoly` in `K[X]`. -/
private theorem semaevS3QuadPoly_tangent {a b x₁ y₁ : K}
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b) (h2 : (2 : K) ≠ 0) (hy₁ : y₁ ≠ 0) :
    semaevS3QuadPoly a b x₁ x₁ =
      Polynomial.C (-(4 * y₁ ^ 2)) *
        (Polynomial.X - Polynomial.C (((3 * x₁ ^ 2 + a) / (2 * y₁)) ^ 2 - x₁ - x₁)) := by
  have h2y : 2 * y₁ ≠ 0 := mul_ne_zero h2 hy₁
  set r₀ := ((3 * x₁ ^ 2 + a) / (2 * y₁)) ^ 2 - x₁ - x₁
  have hA : semaevS3A x₁ x₁ = 0 := by unfold semaevS3A; ring
  have hB : semaevS3B a b x₁ x₁ = -(4 * y₁ ^ 2) := by unfold semaevS3B; rw [heq₁]; ring
  have hC : semaevS3C a b x₁ x₁ = -(-(4 * y₁ ^ 2) * r₀) := by
    have h2y2 : (2 * y₁) ^ 2 ≠ 0 := pow_ne_zero 2 h2y
    have h4eq : 4 * y₁ ^ 2 = (2 * y₁) ^ 2 := by ring
    have hr : (2 * y₁) ^ 2 * r₀ = (3 * x₁ ^ 2 + a) ^ 2 - 2 * x₁ * (2 * y₁) ^ 2 := by
      dsimp only [r₀]; rw [div_pow, mul_sub, mul_sub, mul_div_cancel₀ _ h2y2]; ring
    unfold semaevS3C
    rw [neg_mul, neg_neg, h4eq, hr]
    have hsq : (2 * y₁) ^ 2 = 4 * (x₁ ^ 3 + a * x₁ + b) := by rw [← h4eq, heq₁]
    rw [hsq]; ring
  unfold semaevS3QuadPoly
  rw [hA, hB, hC, map_zero, zero_mul, zero_add]
  simp only [map_neg, map_mul]
  ring

/-- Helper: 2-torsion constant evaluation of `semaevS3QuadPoly` in `K[X]`. -/
private theorem semaevS3QuadPoly_twoTorsion {a b x₁ : K}
    (hroot : x₁ ^ 3 + a * x₁ + b = 0) :
    semaevS3QuadPoly a b x₁ x₁ = Polynomial.C ((3 * x₁ ^ 2 + a) ^ 2) := by
  have hA : semaevS3A x₁ x₁ = 0 := by unfold semaevS3A; ring
  have hB : semaevS3B a b x₁ x₁ = 0 := by unfold semaevS3B; linear_combination (-4 : K) * hroot
  have hC : semaevS3C a b x₁ x₁ = (3 * x₁ ^ 2 + a) ^ 2 := by
    unfold semaevS3C; linear_combination (-8 * x₁) * hroot
  unfold semaevS3QuadPoly
  rw [hA, hB, hC, map_zero, zero_mul, zero_add, zero_mul, zero_add]

variable [DecidableEq K]

/-- **HEADLINE 1B — Unconditional All-`m` (`∀ m ≥ 2`) Bidirectional Geometric Characterization of
Semaev's Summation Polynomial `S_m` on ANY Short Weierstrass Curve Over ANY Field `K` (`2 ≠ 0`):** -/
theorem semaevPolyAux_eval_eq_zero_iff_signed_sum_zero
    {W : WeierstrassCurve.Affine K} {a b : K} (h2 : (2 : K) ≠ 0)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b) :
    ∀ (k : ℕ) (x y : Fin (k + 2) → K) (hns : ∀ i : Fin (k + 2), W.Nonsingular (x i) (y i)),
      MvPolynomial.eval x (semaevPolyAux a b k) = 0 ↔
        ∃ ε : Fin (k + 2) → Bool,
          ∑ i : Fin (k + 2),
            (if ε i then WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
             else -(WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i))) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      intro x y hns
      simp only [semaevPolyAux, map_sub, MvPolynomial.eval_X, sub_eq_zero]
      rw [sw_some_X_eq_iff (h₁ := hns 0) (h₂ := hns 1)]
      constructor
      · rintro (heq | hneg)
        · refine ⟨![true, false], ?_⟩
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
          rw [heq, add_neg_cancel]
        · refine ⟨![true, true], ?_⟩
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
          rw [hneg, neg_add_cancel]
      · rintro ⟨ε, hsum⟩
        rw [Fin.sum_univ_two] at hsum
        cases h0 : ε 0 <;> cases h1 : ε 1 <;> simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hsum
        · right; exact eq_neg_of_add_eq_zero_left (by rw [← neg_add, neg_eq_zero] at hsum; exact hsum)
        · left; exact (sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact hsum)).symm
        · left; exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hsum)
        · right; exact eq_neg_of_add_eq_zero_left hsum
    | 1 =>
      intro x y hns
      let P : Fin 3 → W.Point := fun i => WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
      have heval : MvPolynomial.eval x (semaevPolyAux a b 1) = semaevS3 a b (x 0) (x 1) (x 2) := by
        unfold semaevPolyAux semaevS3; simp
      rw [heval, ← semaevS3QuadPoly_eval]
      have heq0 : y 0 ^ 2 = x 0 ^ 3 + a * x 0 + b := (sw_equation_iff ha₁ ha₂ ha₃ ha₄ ha₆ _ _).mp (hns 0).1
      have heq1 : y 1 ^ 2 = x 1 ^ 3 + a * x 1 + b := (sw_equation_iff ha₁ ha₂ ha₃ ha₄ ha₆ _ _).mp (hns 1).1
      by_cases hx01 : x 0 = x 1
      · have hP1 : P 1 = P 0 ∨ P 1 = -P 0 := by
          rcases (sw_some_X_eq_iff (h₁ := hns 0) (h₂ := hns 1)).mp hx01 with h | h
          · left; exact h.symm
          · right; exact neg_eq_iff_eq_neg.mp h.symm
        by_cases hy0 : y 0 = 0
        · have hroot : x 0 ^ 3 + a * x 0 + b = 0 := by rw [← heq0, hy0]; ring
          rw [hx01, semaevS3QuadPoly_twoTorsion (hx01 ▸ hroot), Polynomial.eval_C]
          have hd_ne : (3 * x 1 ^ 2 + a) ^ 2 ≠ 0 := by
            rw [← hx01]
            exact pow_ne_zero 2 (sw_twoTorsion_deriv_ne_zero ha₁ ha₂ ha₃ ha₄ (hy0 ▸ hns 0))
          refine ⟨fun h => absurd h hd_ne, fun ⟨ε, hsum⟩ => ?_⟩
          exfalso
          have hnegP0 : -P 0 = P 0 := by
            dsimp only [P]
            rw [WeierstrassCurve.Affine.Point.neg_some]
            congr 1; rw [sw_negY ha₁ ha₃, hy0, neg_zero]
          have hP0_add : P 0 + P 0 = 0 := by
            conv_lhs => rhs; rw [← hnegP0]
            exact add_neg_cancel _
          have hP1_eq : P 1 = P 0 := by rcases hP1 with h | h <;> [exact h; rw [h, hnegP0]]
          have h01_zero : ∀ b0 b1 : Bool, (if b0 then P 0 else -P 0) + (if b1 then P 1 else -P 1) = 0 := by
            intro b0 b1
            cases b0 <;> cases b1 <;> simp [hP1_eq, hnegP0, hP0_add]
          rw [Fin.sum_univ_three] at hsum
          have h20 : (if ε 2 then P 2 else -P 2) = 0 := by
            have := h01_zero (ε 0) (ε 1)
            change (if ε 0 then P 0 else -P 0) + (if ε 1 then P 1 else -P 1) + (if ε 2 then P 2 else -P 2) = 0 at hsum
            rwa [this, zero_add] at hsum
          cases hε2 : ε 2 <;> simp only [hε2, Bool.false_eq_true, ↓reduceIte] at h20
          · rw [neg_eq_zero] at h20; exact WeierstrassCurve.Affine.Point.some_ne_zero (hns 2) h20
          · exact WeierstrassCurve.Affine.Point.some_ne_zero (hns 2) h20
        · rw [← hx01, semaevS3QuadPoly_tangent heq0 h2 hy0]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
          have hc_ne : -(4 * y 0 ^ 2) ≠ 0 := by
            have h4 : (4 : K) ≠ 0 := by
              have : (4 : K) = 2 * 2 := by ring
              rw [this]; exact mul_ne_zero h2 h2
            exact neg_ne_zero.mpr (mul_ne_zero h4 (pow_ne_zero 2 hy0))
          rw [mul_eq_zero, or_iff_right hc_ne, sub_eq_zero]
          have hyneg : y 0 ≠ W.negY (x 0) (y 0) := by
            rw [sw_negY ha₁ ha₃]; intro h
            have : 2 * y 0 = 0 := by linear_combination h
            exact (mul_ne_zero h2 hy0) this
          have h2P : P 0 + P 0 = WeierstrassCurve.Affine.Point.some
              (W.addX (x 0) (x 0) (W.slope (x 0) (x 0) (y 0) (y 0)))
              (W.addY (x 0) (x 0) (y 0) (W.slope (x 0) (x 0) (y 0) (y 0)))
              (W.nonsingular_add (hns 0) (hns 0) (fun h => hyneg h.2)) :=
            WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg
          have haddX_eq : W.addX (x 0) (x 0) (W.slope (x 0) (x 0) (y 0) (y 0)) =
              ((3 * x 0 ^ 2 + a) / (2 * y 0)) ^ 2 - x 0 - x 0 := by
            rw [sw_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg,
              sw_negY ha₁ ha₃, ha₁, ha₂, ha₄]
            congr 2; ring
          rw [← haddX_eq, sw_some_X_eq_iff (h₁ := hns 2) (h₂ := W.nonsingular_add (hns 0) (hns 0) (fun h => hyneg h.2)),
            ← h2P]
          constructor
          · rintro (heq | hneg)
            · rcases hP1 with h10 | h1neg
              · refine ⟨![true, true, false], ?_⟩
                rw [Fin.sum_univ_three]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ↓reduceIte]
                change P 0 + P 1 + -P 2 = 0; rw [h10]; dsimp only [P] at heq ⊢; rw [← heq, add_neg_cancel]
              · refine ⟨![true, false, false], ?_⟩
                rw [Fin.sum_univ_three]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Bool.false_eq_true, ↓reduceIte]
                change P 0 + -P 1 + -P 2 = 0; rw [h1neg, neg_neg]; dsimp only [P] at heq ⊢; rw [← heq, add_neg_cancel]
            · rcases hP1 with h10 | h1neg
              · refine ⟨![true, true, true], ?_⟩
                rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, ↓reduceIte]
                change P 0 + P 1 + P 2 = 0; rw [h10]; dsimp only [P] at hneg ⊢; rw [hneg, add_neg_cancel]
              · refine ⟨![true, false, true], ?_⟩
                rw [Fin.sum_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val_two, Bool.false_eq_true, ↓reduceIte]
                change P 0 + -P 1 + P 2 = 0; rw [h1neg, neg_neg]; dsimp only [P] at hneg ⊢; rw [hneg, add_neg_cancel]
          · rintro ⟨ε, hsum⟩
            rw [Fin.sum_univ_three] at hsum
            change (if ε 0 then P 0 else -P 0) + (if ε 1 then P 1 else -P 1) +
              (if ε 2 then P 2 else -P 2) = 0 at hsum
            have hP2_ne : P 2 ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero (hns 2)
            rcases hP1 with h10 | h1neg
            · rw [h10] at hsum
              cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2' : ε 2 <;>
                simp only [h0, h1, h2', Bool.false_eq_true, ↓reduceIte] at hsum
              · right; exact eq_neg_of_add_eq_zero_left (by rw [← neg_add, ← neg_add, neg_eq_zero] at hsum; rwa [add_comm] at hsum)
              · left; rw [← neg_add] at hsum; exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hsum))
              · exfalso; rw [neg_add_cancel, zero_add, neg_eq_zero] at hsum; exact hP2_ne hsum
              · exfalso; rw [neg_add_cancel, zero_add] at hsum; exact hP2_ne hsum
              · exfalso; rw [add_neg_cancel, zero_add, neg_eq_zero] at hsum; exact hP2_ne hsum
              · exfalso; rw [add_neg_cancel, zero_add] at hsum; exact hP2_ne hsum
              · left; exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hsum)).symm
              · right; exact eq_neg_of_add_eq_zero_right hsum
            · rw [h1neg] at hsum
              cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2' : ε 2 <;>
                simp only [h0, h1, h2', Bool.false_eq_true, ↓reduceIte, neg_neg] at hsum
              · exfalso; rw [neg_add_cancel, zero_add, neg_eq_zero] at hsum; exact hP2_ne hsum
              · exfalso; rw [neg_add_cancel, zero_add] at hsum; exact hP2_ne hsum
              · right; exact eq_neg_of_add_eq_zero_left (by rw [← neg_add, ← neg_add, neg_eq_zero] at hsum; rwa [add_comm] at hsum)
              · left; rw [← neg_add] at hsum; exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hsum))
              · left; exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hsum)).symm
              · right; exact eq_neg_of_add_eq_zero_right hsum
              · exfalso; rw [add_neg_cancel, zero_add, neg_eq_zero] at hsum; exact hP2_ne hsum
              · exfalso; rw [add_neg_cancel, zero_add] at hsum; exact hP2_ne hsum
      · rw [semaevS3QuadPoly_secant heq0 heq1 hx01]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
        have hc_ne : (x 0 - x 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx01)
        rw [mul_assoc, mul_eq_zero, or_iff_right hc_ne, mul_eq_zero, sub_eq_zero, sub_eq_zero]
        have hPadd : P 0 + P 1 = WeierstrassCurve.Affine.Point.some
            (W.addX (x 0) (x 1) (W.slope (x 0) (x 1) (y 0) (y 1)))
            (W.addY (x 0) (x 1) (y 0) (W.slope (x 0) (x 1) (y 0) (y 1)))
            (W.nonsingular_add (hns 0) (hns 1) (fun h => hx01 h.1)) :=
          WeierstrassCurve.Affine.Point.add_of_X_ne hx01
        have hPsub : P 0 - P 1 = WeierstrassCurve.Affine.Point.some
            (W.addX (x 0) (x 1) (W.slope (x 0) (x 1) (y 0) (W.negY (x 1) (y 1))))
            (W.addY (x 0) (x 1) (y 0) (W.slope (x 0) (x 1) (y 0) (W.negY (x 1) (y 1))))
            (W.nonsingular_add (hns 0) ((W.nonsingular_neg (x 1) (y 1)).mpr (hns 1)) (fun h => hx01 h.1)) := by
          rw [sub_eq_add_neg]; dsimp only [P]; rw [WeierstrassCurve.Affine.Point.neg_some]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hx01
        have hxAdd : W.addX (x 0) (x 1) (W.slope (x 0) (x 1) (y 0) (y 1)) =
            ((y 0 - y 1) / (x 0 - x 1)) ^ 2 - x 0 - x 1 := by
          rw [sw_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_X_ne hx01]
        have hxSub : W.addX (x 0) (x 1) (W.slope (x 0) (x 1) (y 0) (W.negY (x 1) (y 1))) =
            ((y 0 + y 1) / (x 0 - x 1)) ^ 2 - x 0 - x 1 := by
          rw [sw_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_X_ne hx01, sw_negY ha₁ ha₃, sub_neg_eq_add]
        rw [← hxAdd, ← hxSub,
          sw_some_X_eq_iff (h₁ := hns 2) (h₂ := W.nonsingular_add (hns 0) (hns 1) (fun h => hx01 h.1)),
          sw_some_X_eq_iff (h₁ := hns 2) (h₂ := W.nonsingular_add (hns 0) ((W.nonsingular_neg (x 1) (y 1)).mpr (hns 1)) (fun h => hx01 h.1)),
          ← hPadd, ← hPsub]
        constructor
        · rintro ((heq | hneg) | (heq | hneg))
          · refine ⟨![true, true, false], ?_⟩
            rw [Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ↓reduceIte]
            change P 0 + P 1 + -P 2 = 0; dsimp only [P] at heq ⊢; rw [heq, add_neg_cancel]
          · refine ⟨![true, true, true], ?_⟩
            rw [Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ↓reduceIte]
            change P 0 + P 1 + P 2 = 0; dsimp only [P] at hneg ⊢; rw [hneg, add_neg_cancel]
          · refine ⟨![true, false, false], ?_⟩
            rw [Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Bool.false_eq_true, ↓reduceIte]
            change P 0 + -P 1 + -P 2 = 0; rw [← sub_eq_add_neg]; change (P 0 - P 1) + -(WeierstrassCurve.Affine.Point.some (x 2) (y 2) (hns 2)) = 0; rw [heq, add_neg_cancel]
          · refine ⟨![true, false, true], ?_⟩
            rw [Fin.sum_univ_three]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Bool.false_eq_true, ↓reduceIte]
            change P 0 + -P 1 + P 2 = 0; rw [← sub_eq_add_neg]; change (P 0 - P 1) + WeierstrassCurve.Affine.Point.some (x 2) (y 2) (hns 2) = 0; rw [hneg, add_neg_cancel]
        · rintro ⟨ε, hsum⟩
          rw [Fin.sum_univ_three] at hsum
          change (if ε 0 then P 0 else -P 0) + (if ε 1 then P 1 else -P 1) + (if ε 2 then P 2 else -P 2) = 0 at hsum
          cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2' : ε 2 <;>
            simp only [h0, h1, h2', Bool.false_eq_true, ↓reduceIte] at hsum
          · left; right; change P 2 = -(P 0 + P 1)
            rw [← sub_eq_zero]; calc P 2 - -(P 0 + P 1) = -(-P 0 + -P 1 + -P 2) := by abel
              _ = -0 := by rw [hsum]
              _ = 0 := neg_zero
          · left; left; change P 2 = P 0 + P 1
            rw [← sub_eq_zero]; calc P 2 - (P 0 + P 1) = -P 0 + -P 1 + P 2 := by abel
              _ = 0 := hsum
          · right; right; change P 2 = -(P 0 - P 1)
            rw [← sub_eq_zero]; calc P 2 - -(P 0 - P 1) = -(-P 0 + P 1 + -P 2) := by abel
              _ = -0 := by rw [hsum]
              _ = 0 := neg_zero
          · right; left; change P 2 = P 0 - P 1
            rw [← sub_eq_zero]; calc P 2 - (P 0 - P 1) = -P 0 + P 1 + P 2 := by abel
              _ = 0 := hsum
          · right; left; change P 2 = P 0 - P 1
            rw [← sub_eq_zero]; calc P 2 - (P 0 - P 1) = -(P 0 + -P 1 + -P 2) := by abel
              _ = -0 := by rw [hsum]
              _ = 0 := neg_zero
          · right; right; change P 2 = -(P 0 - P 1)
            rw [← sub_eq_zero]; calc P 2 - -(P 0 - P 1) = P 0 + -P 1 + P 2 := by abel
              _ = 0 := hsum
          · left; left; change P 2 = P 0 + P 1
            rw [← sub_eq_zero]; calc P 2 - (P 0 + P 1) = -(P 0 + P 1 + -P 2) := by abel
              _ = -0 := by rw [hsum]
              _ = 0 := neg_zero
          · left; right; change P 2 = -(P 0 + P 1)
            rw [← sub_eq_zero]; calc P 2 - -(P 0 + P 1) = P 0 + P 1 + P 2 := by abel
              _ = 0 := hsum
    | k + 2 =>
      intro x y hns
      let P : Fin (k + 4) → W.Point := fun i => WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
      let xPref : Fin (k + 2) → K := fun i => x i.castSucc.castSucc
      let yPref : Fin (k + 2) → K := fun i => y i.castSucc.castSucc
      let hnsPref : ∀ i : Fin (k + 2), W.Nonsingular (xPref i) (yPref i) := fun i => hns i.castSucc.castSucc
      let iA : Fin (k + 4) := (Fin.last (k + 2)).castSucc
      let iB : Fin (k + 4) := Fin.last (k + 3)
      let xA := x iA; let yA := y iA; let hnsA := hns iA
      let xB := x iB; let yB := y iB; let hnsB := hns iB
      have hres := semaevPolyAux_eval₂_succ_succ (RingHom.id K) a b k x
      change MvPolynomial.eval₂Hom (RingHom.id K) x (semaevPolyAux a b (k + 2)) = 0 ↔ _
      rw [hres]
      simp only [RingHom.id_apply]
      set f := (mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map (MvPolynomial.eval₂Hom (RingHom.id K) xPref)
      have hf_deg : f.natDegree ≤ 2 ^ (k + 1) :=
        le_trans Polynomial.natDegree_map_le
          (le_trans (mvSplitLast_natDegree_le _ _) ((semaevPolyAux_degree_profile a b k).1 (Fin.last (k + 2))))
      have hf_eval : ∀ z : K, f.eval z = MvPolynomial.eval (Fin.snoc xPref z) (semaevPolyAux a b (k + 1)) :=
        fun z => mvSplitLast_eval (k + 2) (RingHom.id K) xPref z (semaevPolyAux a b (k + 1))
      have hf_lc : f.coeff (2 ^ (k + 1)) = (MvPolynomial.eval xPref (semaevPolyAux a b k)) ^ 2 := by
        dsimp only [f]; rw [Polynomial.coeff_map, (semaevPolyAux_degree_profile a b k).2.2, map_pow]
        rfl
      have hsum_split : ∀ ε : Fin (k + 4) → Bool,
          (∑ i : Fin (k + 4), if ε i then P i else -P i) =
            (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
            (if ε iA then P iA else -P iA) + (if ε iB then P iB else -P iB) := by
        intro ε
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have heqA : yA ^ 2 = xA ^ 3 + a * xA + b := (sw_equation_iff ha₁ ha₂ ha₃ ha₄ ha₆ _ _).mp hnsA.1
      have heqB : yB ^ 2 = xB ^ 3 + a * xB + b := (sw_equation_iff ha₁ ha₂ ha₃ ha₄ ha₆ _ _).mp hnsB.1
      by_cases hxAB : xA = xB
      · have hPB : P iB = P iA ∨ P iB = -P iA := by
          rcases (sw_some_X_eq_iff (h₁ := hnsA) (h₂ := hnsB)).mp hxAB with h | h
          · left; exact h.symm
          · right; exact neg_eq_iff_eq_neg.mp h.symm
        by_cases hyA : yA = 0
        · have hroot : xA ^ 3 + a * xA + b = 0 := by rw [← heqA, hyA]; ring
          change Polynomial.resultant f (semaevS3QuadPoly a b xA xB) (2 ^ (k + 1)) 2 = 0 ↔ _
          rw [← hxAB, semaevS3QuadPoly_twoTorsion hroot, Polynomial.resultant_C_right, hf_lc]
          have hd_ne : ((3 * xA ^ 2 + a) ^ 2) ^ (2 ^ (k + 1)) ≠ 0 :=
            pow_ne_zero _ (pow_ne_zero 2 (sw_twoTorsion_deriv_ne_zero ha₁ ha₂ ha₃ ha₄ (hyA ▸ hnsA)))
          rw [mul_eq_zero, or_iff_left hd_ne, pow_eq_zero_iff (by norm_num), pow_eq_zero_iff (by norm_num)]
          rw [ih k (by omega) xPref yPref hnsPref]
          have hnegA : -P iA = P iA := by
            dsimp only [P]; rw [WeierstrassCurve.Affine.Point.neg_some]
            congr 1; rw [sw_negY ha₁ ha₃]; change -yA = yA; rw [hyA, neg_zero]
          have h2A : P iA + P iA = 0 := by
            conv_lhs => rhs; rw [← hnegA]
            exact add_neg_cancel _
          have hPB_eq : P iB = P iA := by rcases hPB with h | h <;> [exact h; rw [h, hnegA]]
          have hAB0 : ∀ bA bB : Bool, (if bA then P iA else -P iA) + (if bB then P iB else -P iB) = 0 := by
            intro bA bB; cases bA <;> cases bB <;> simp [hPB_eq, hnegA, h2A]
          constructor
          · rintro ⟨ε₀, hε₀⟩
            let ε' : Fin (k + 4) → Bool := Fin.snoc (α := fun _ => Bool) (Fin.snoc (α := fun _ => Bool) ε₀ true) true
            refine ⟨ε', ?_⟩
            rw [hsum_split, add_assoc]
            have h1 : ∀ i : Fin (k + 2), ε' i.castSucc.castSucc = ε₀ i := fun i => by
              dsimp only [ε']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            have h2 : ε' iA = true := by
              dsimp only [ε', iA]; rw [Fin.snoc_castSucc, Fin.snoc_last]
            have h3 : ε' iB = true := Fin.snoc_last _ _
            rw [h2, h3, hAB0 true true, add_zero]
            have hsum_eq : (∑ i : Fin (k + 2),
                if ε' i.castSucc.castSucc = true then P i.castSucc.castSucc else -P i.castSucc.castSucc) =
                ∑ i : Fin (k + 2), if ε₀ i = true then P i.castSucc.castSucc else -P i.castSucc.castSucc :=
              Finset.sum_congr rfl fun i _ => by rw [h1 i]
            rw [hsum_eq]; exact hε₀
          · rintro ⟨ε, hε⟩
            refine ⟨fun i => ε i.castSucc.castSucc, ?_⟩
            rw [hsum_split, add_assoc, hAB0 (ε iA) (ε iB), add_zero] at hε
            exact hε
        · change Polynomial.resultant f (semaevS3QuadPoly a b xA xB) (2 ^ (k + 1)) 2 = 0 ↔ _
          rw [← hxAB, semaevS3QuadPoly_tangent heqA h2 hyA, resultant_linear_deg2 f (2 ^ (k + 1)) hf_deg, hf_lc]
          have hsign : ((-1 : K) ^ (2 ^ (k + 1))) = 1 := by
            rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring, pow_mul, neg_one_sq, one_pow]
          have h4 : (4 : K) ≠ 0 := by
            have : (4 : K) = 2 * 2 := by ring
            rw [this]; exact mul_ne_zero h2 h2
          have hc_ne : (-(4 * yA ^ 2)) ^ (2 ^ (k + 1)) ≠ 0 :=
            pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero h4 (pow_ne_zero 2 hyA)))
          rw [hsign, one_mul, mul_assoc, mul_eq_zero, pow_eq_zero_iff (by norm_num),
            mul_eq_zero, or_iff_right hc_ne, hf_eval]
          have hyneg : yA ≠ W.negY xA yA := by
            rw [sw_negY ha₁ ha₃]; intro h
            exact (mul_ne_zero h2 hyA) (by linear_combination h)
          let x2A := W.addX xA xA (W.slope xA xA yA yA)
          let y2A := W.addY xA xA yA (W.slope xA xA yA yA)
          let hns2A : W.Nonsingular x2A y2A := W.nonsingular_add hnsA hnsA (fun h => hyneg h.2)
          have h2P : P iA + P iA = WeierstrassCurve.Affine.Point.some x2A y2A hns2A :=
            WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg
          have hx2A_eq : x2A = ((3 * xA ^ 2 + a) / (2 * yA)) ^ 2 - xA - xA := by
            dsimp only [x2A]
            rw [sw_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg,
              sw_negY ha₁ ha₃, ha₁, ha₂, ha₄]
            congr 2; ring
          have hnsSnoc2A : ∀ i : Fin (k + 3),
              W.Nonsingular (Fin.snoc (α := fun _ => K) xPref x2A i) (Fin.snoc (α := fun _ => K) yPref y2A i) :=
            Fin.lastCases (motive := fun i => W.Nonsingular (Fin.snoc (α := fun _ => K) xPref x2A i) (Fin.snoc (α := fun _ => K) yPref y2A i))
              (by rw [Fin.snoc_last, Fin.snoc_last]; exact hns2A)
              (fun j => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hnsPref j)
          rw [← hx2A_eq, ih k (by omega) xPref yPref hnsPref,
            ih (k + 1) (by omega) (Fin.snoc xPref x2A) (Fin.snoc yPref y2A) hnsSnoc2A]
          constructor
          · rintro (⟨ε₀, hε₀⟩ | ⟨ε₁, hε₁⟩)
            · rcases hPB with hBA | hBneg
              · refine ⟨Fin.snoc (Fin.snoc ε₀ true) false, ?_⟩
                rw [hsum_split]; simp only [iA, iB, Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true, ↓reduceIte]
                rw [add_assoc, hBA, add_neg_cancel, add_zero]; exact hε₀
              · refine ⟨Fin.snoc (Fin.snoc ε₀ true) true, ?_⟩
                rw [hsum_split]; simp only [iA, iB, Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte]
                rw [add_assoc, hBneg, add_neg_cancel, add_zero]; exact hε₀
            · rw [Fin.sum_univ_castSucc] at hε₁
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at hε₁
              have hlast : (if ε₁ (Fin.last (k + 2)) then WeierstrassCurve.Affine.Point.some x2A y2A (by simpa using hns2A)
                  else -(WeierstrassCurve.Affine.Point.some x2A y2A (by simpa using hns2A))) =
                  (if ε₁ (Fin.last (k + 2)) then P iA + P iA else -(P iA + P iA)) := by
                rw [h2P]
              rw [hlast] at hε₁
              rcases hPB with hBA | hBneg
              · refine ⟨Fin.snoc (Fin.snoc (fun i => ε₁ i.castSucc) (ε₁ (Fin.last (k + 2)))) (ε₁ (Fin.last (k + 2))), ?_⟩
                rw [hsum_split]; simp only [iA, iB, Fin.snoc_last, Fin.snoc_castSucc]
                rw [add_assoc, hBA]
                cases hL : ε₁ (Fin.last (k + 2)) <;> simp only [hL, Bool.false_eq_true, ↓reduceIte] at hε₁ ⊢
                · rw [neg_add] at hε₁; exact hε₁
                · exact hε₁
              · refine ⟨Fin.snoc (Fin.snoc (fun i => ε₁ i.castSucc) (ε₁ (Fin.last (k + 2)))) (!(ε₁ (Fin.last (k + 2)))), ?_⟩
                rw [hsum_split]; simp only [iA, iB, Fin.snoc_last, Fin.snoc_castSucc]
                rw [add_assoc, hBneg]
                cases hL : ε₁ (Fin.last (k + 2)) <;> simp only [hL, Bool.not_false, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte, neg_neg] at hε₁ ⊢
                · rw [neg_add] at hε₁; exact hε₁
                · exact hε₁
          · rintro ⟨ε, hε⟩
            rw [hsum_split, add_assoc] at hε
            rcases hPB with hBA | hBneg
            · rw [hBA] at hε
              cases hA : ε iA <;> cases hB : ε iB <;>
                simp only [hA, hB, Bool.false_eq_true, ↓reduceIte] at hε
              · right; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) false, ?_⟩
                rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
                change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
                  -(WeierstrassCurve.Affine.Point.some x2A y2A hns2A) = 0
                rw [← h2P, neg_add]; exact hε
              · left; refine ⟨fun i => ε i.castSucc.castSucc, ?_⟩
                rwa [neg_add_cancel, add_zero] at hε
              · left; refine ⟨fun i => ε i.castSucc.castSucc, ?_⟩
                rwa [add_neg_cancel, add_zero] at hε
              · right; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) true, ?_⟩
                rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
                change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
                  WeierstrassCurve.Affine.Point.some x2A y2A hns2A = 0
                rw [← h2P]; exact hε
            · rw [hBneg] at hε
              cases hA : ε iA <;> cases hB : ε iB <;>
                simp only [hA, hB, Bool.false_eq_true, ↓reduceIte, neg_neg] at hε
              · left; refine ⟨fun i => ε i.castSucc.castSucc, ?_⟩
                rwa [neg_add_cancel, add_zero] at hε
              · right; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) false, ?_⟩
                rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
                change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
                  -(WeierstrassCurve.Affine.Point.some x2A y2A hns2A) = 0
                rw [← h2P, neg_add]; exact hε
              · right; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) true, ?_⟩
                rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
                change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
                  WeierstrassCurve.Affine.Point.some x2A y2A hns2A = 0
                rw [← h2P]; exact hε
              · left; refine ⟨fun i => ε i.castSucc.castSucc, ?_⟩
                rwa [add_neg_cancel, add_zero] at hε
      · change Polynomial.resultant f (semaevS3QuadPoly a b xA xB) (2 ^ (k + 1)) 2 = 0 ↔ _
        rw [semaevS3QuadPoly_secant heqA heqB hxAB, resultant_quad_split f (2 ^ (k + 1)) hf_deg]
        have hc_ne : ((xA - xB) ^ 2) ^ (2 ^ (k + 1)) ≠ 0 :=
          pow_ne_zero _ (pow_ne_zero 2 (sub_ne_zero.mpr hxAB))
        rw [mul_assoc, mul_eq_zero, or_iff_right hc_ne, mul_eq_zero, hf_eval, hf_eval]
        let xAdd := W.addX xA xB (W.slope xA xB yA yB)
        let yAdd := W.addY xA xB yA (W.slope xA xB yA yB)
        let hnsAdd : W.Nonsingular xAdd yAdd := W.nonsingular_add hnsA hnsB (fun h => hxAB h.1)
        let xSub := W.addX xA xB (W.slope xA xB yA (W.negY xB yB))
        let ySub := W.addY xA xB yA (W.slope xA xB yA (W.negY xB yB))
        let hnsSub : W.Nonsingular xSub ySub := W.nonsingular_add hnsA ((W.nonsingular_neg xB yB).mpr hnsB) (fun h => hxAB h.1)
        have hPadd : P iA + P iB = WeierstrassCurve.Affine.Point.some xAdd yAdd hnsAdd :=
          WeierstrassCurve.Affine.Point.add_of_X_ne hxAB
        have hPsub : P iA - P iB = WeierstrassCurve.Affine.Point.some xSub ySub hnsSub := by
          rw [sub_eq_add_neg]; dsimp only [P]; rw [WeierstrassCurve.Affine.Point.neg_some]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hxAB
        have hxAdd_eq : xAdd = ((yA - yB) / (xA - xB)) ^ 2 - xA - xB := by
          dsimp only [xAdd]; rw [sw_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_X_ne hxAB]
        have hxSub_eq : xSub = ((yA + yB) / (xA - xB)) ^ 2 - xA - xB := by
          dsimp only [xSub]
          rw [sw_addX ha₁ ha₂, WeierstrassCurve.Affine.slope_of_X_ne hxAB, sw_negY ha₁ ha₃, sub_neg_eq_add]
        have hnsSnocAdd : ∀ i : Fin (k + 3),
            W.Nonsingular (Fin.snoc (α := fun _ => K) xPref xAdd i) (Fin.snoc (α := fun _ => K) yPref yAdd i) :=
          Fin.lastCases (motive := fun i => W.Nonsingular (Fin.snoc (α := fun _ => K) xPref xAdd i) (Fin.snoc (α := fun _ => K) yPref yAdd i))
            (by rw [Fin.snoc_last, Fin.snoc_last]; exact hnsAdd)
            (fun j => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hnsPref j)
        have hnsSnocSub : ∀ i : Fin (k + 3),
            W.Nonsingular (Fin.snoc (α := fun _ => K) xPref xSub i) (Fin.snoc (α := fun _ => K) yPref ySub i) :=
          Fin.lastCases (motive := fun i => W.Nonsingular (Fin.snoc (α := fun _ => K) xPref xSub i) (Fin.snoc (α := fun _ => K) yPref ySub i))
            (by rw [Fin.snoc_last, Fin.snoc_last]; exact hnsSub)
            (fun j => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hnsPref j)
        rw [← hxAdd_eq, ← hxSub_eq,
          ih (k + 1) (by omega) (Fin.snoc xPref xAdd) (Fin.snoc yPref yAdd) hnsSnocAdd,
          ih (k + 1) (by omega) (Fin.snoc xPref xSub) (Fin.snoc yPref ySub) hnsSnocSub]
        constructor
        · rintro (⟨ε₁, hε₁⟩ | ⟨ε₁, hε₁⟩)
          · rw [Fin.sum_univ_castSucc] at hε₁
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hε₁
            refine ⟨Fin.snoc (Fin.snoc (fun i => ε₁ i.castSucc) (ε₁ (Fin.last (k + 2)))) (ε₁ (Fin.last (k + 2))), ?_⟩
            rw [hsum_split, add_assoc]
            simp only [iA, iB, Fin.snoc_last, Fin.snoc_castSucc]
            cases hL : ε₁ (Fin.last (k + 2)) <;> simp only [hL, Bool.false_eq_true, ↓reduceIte] at hε₁ ⊢
            · rw [← hPadd, neg_add] at hε₁; exact hε₁
            · rw [← hPadd] at hε₁; exact hε₁
          · rw [Fin.sum_univ_castSucc] at hε₁
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hε₁
            refine ⟨Fin.snoc (Fin.snoc (fun i => ε₁ i.castSucc) (ε₁ (Fin.last (k + 2)))) (!(ε₁ (Fin.last (k + 2)))), ?_⟩
            rw [hsum_split, add_assoc]
            simp only [iA, iB, Fin.snoc_last, Fin.snoc_castSucc]
            cases hL : ε₁ (Fin.last (k + 2)) <;> simp only [hL, Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte] at hε₁ ⊢
            · rw [← hPsub, neg_sub, sub_eq_add_neg, add_comm (P iB) (-P iA)] at hε₁; exact hε₁
            · rw [← hPsub, sub_eq_add_neg] at hε₁; exact hε₁
        · rintro ⟨ε, hε⟩
          rw [hsum_split, add_assoc] at hε
          cases hA : ε iA <;> cases hB : ε iB <;>
            simp only [hA, hB, Bool.false_eq_true, ↓reduceIte] at hε
          · left; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) false, ?_⟩
            rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
            change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
              -(WeierstrassCurve.Affine.Point.some xAdd yAdd hnsAdd) = 0
            rw [← hPadd, neg_add]; exact hε
          · right; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) false, ?_⟩
            rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
            change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
              -(WeierstrassCurve.Affine.Point.some xSub ySub hnsSub) = 0
            rw [← hPsub, neg_sub, sub_eq_add_neg, add_comm (P iB) (-P iA)]; exact hε
          · right; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) true, ?_⟩
            rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
            change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
              WeierstrassCurve.Affine.Point.some xSub ySub hnsSub = 0
            rw [← hPsub, sub_eq_add_neg]; exact hε
          · left; refine ⟨Fin.snoc (fun i => ε i.castSucc.castSucc) true, ?_⟩
            rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]
            change (∑ i : Fin (k + 2), if ε i.castSucc.castSucc then P i.castSucc.castSucc else -P i.castSucc.castSucc) +
              WeierstrassCurve.Affine.Point.some xAdd yAdd hnsAdd = 0
            rw [← hPadd]; exact hε

/-- Generic all-`m` (`m ≥ 2`) bidirectional characterization for `semaevPoly`. -/
theorem semaevPoly_eval_eq_zero_iff_signed_sum_zero
    {W : WeierstrassCurve.Affine K} {a b : K} (h2 : (2 : K) ≠ 0)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → K)
    (hns : ∀ i : Fin m, W.Nonsingular (x i) (y i)) :
    MvPolynomial.eval x (semaevPoly a b m hm) = 0 ↔
      ∃ ε : Fin m → Bool,
        ∑ i : Fin m,
          (if ε i then WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
           else -(WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i))) = 0 := by
  let e : Fin (m - 2 + 2) ≃ Fin m := finCongr (by omega)
  unfold semaevPoly
  rw [MvPolynomial.eval_rename]
  have hiff := semaevPolyAux_eval_eq_zero_iff_signed_sum_zero (W := W)
    (a := a) (b := b) h2 ha₁ ha₂ ha₃ ha₄ ha₆
    (m - 2) (x ∘ e) (y ∘ e) (fun i => hns (e i))
  rw [hiff]
  let P : Fin m → W.Point := fun i => WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨ε ∘ e.symm, ?_⟩
    rw [← hε]
    exact (Equiv.sum_comp e (fun j : Fin m => if (ε ∘ e.symm) j then P j else -P j)).symm.trans
      (Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply, Equiv.symm_apply_apply]; rfl)
  · rintro ⟨ε, hε⟩
    refine ⟨ε ∘ e, ?_⟩
    rw [← hε]
    exact Equiv.sum_comp e (fun j : Fin m => if ε j then P j else -P j)

end ShortWeierstrassAllM

private theorem zmod_semaevPoly_iff (p : ℕ) [hp : Fact p.Prime]
    (W : WeierstrassCurve.Affine (ZMod p)) (a b : ZMod p) (h2 : (2 : ZMod p) ≠ 0)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → ZMod p)
    (hns : ∀ i : Fin m, W.Nonsingular (x i) (y i)) :
    MvPolynomial.eval x (semaevPoly a b m hm) = 0 ↔
      ∃ ε : Fin m → Bool,
        ∑ i : Fin m,
          (if ε i then WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
           else -(WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i))) = 0 := by
  cases p with
  | zero => exact absurd hp.out Nat.not_prime_zero
  | succ n =>
    exact semaevPoly_eval_eq_zero_iff_signed_sum_zero h2 ha₁ ha₂ ha₃ ha₄ ha₆ m hm x y hns

/-- **Direct Instantiation on Literal `NIST P-521` (`p521_affCurve`) for EVERY `m ≥ 2`:** -/
theorem p521_semaevPoly_iff_signed_sum_zero (m : ℕ) (hm : 2 ≤ m)
    (x y : Fin m → ZMod p521_p)
    (hns : ∀ i : Fin m, p521_affCurve.Nonsingular (x i) (y i)) :
    MvPolynomial.eval x (semaevPoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) m hm) = 0 ↔
      ∃ ε : Fin m → Bool,
        ∑ i : Fin m,
          (if ε i then WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
           else -(WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i))) = 0 := by
  have h2 : (2 : ZMod p521_p) ≠ 0 := by
    intro h0
    have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
    have hle : p521_p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hgt : 2 < p521_p := by decide
    omega
  exact zmod_semaevPoly_iff p521_p p521_affCurve (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
    h2 rfl rfl rfl rfl rfl m hm x y hns

/-! ## Section 2 — All-`m` Dynamic PC / Gröbner Lockout, `S₅`/`S₆`/`S₇` Concrete Floors, & `S₆` IPS / Border Tensor / Formula Floors -/

/-! ### 2A. All-`m` (`∀ m ≥ 3`) `BoxAlg` Top-Part Theorem & Dynamic PC / Sparse PC Size Lockout -/

/-- Scalar ring homomorphism `K →+* BoxAlg K hB rem`. -/
def boxConstHom {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) : K →+* BoxAlg K hB rem where
  toFun := boxConst hB rem
  map_one' := BoxAlg.ext (one_smul K _)
  map_mul' x y := BoxAlg.ext (by
    change (x * y) • mBoxOne hB = polyMul hB rem (x • mBoxOne hB) (y • mBoxOne hB)
    rw [polyMul_smul_left, polyMul_smul_right, polyMul_one_left, smul_smul])
  map_zero' := BoxAlg.ext (zero_smul K _)
  map_add' x y := BoxAlg.ext (add_smul x y _)

/-- All-`m` (`m = km + 3`, `t = km + 2` variable blocks) Semaev polynomial
`S_{km+3}(X_0, …, X_{km+1}, xR)` evaluated inside `BoxAlg K hB rem`. -/
noncomputable def semaevBoxAux {K : Type*} [CommRing K] (km : ℕ)
    {k : Fin (km + 2) → ℕ} {B : ∀ a : Fin (km + 2), Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (a b xR : K) (c : Fin (km + 2) → K) (w : ∀ i : Fin (km + 2), Fin (k i) → K) :
    BoxAlg K hB rem :=
  MvPolynomial.eval₂Hom (boxConstHom hB rem)
    (Fin.snoc (α := fun _ => BoxAlg K hB rem)
      (fun i : Fin (km + 2) => boxAffine hB rem (c i) w i) (boxConst hB rem xR))
    (semaevPolyAux a b (km + 1))

/-- Wrapper for arbitrary `m ≥ 3` (`t = m - 1` variable blocks) evaluating `semaevPoly a b m`
inside `BoxAlg K hB rem`. -/
noncomputable def semaevBox {K : Type*} [CommRing K] (m : ℕ) (hm : 3 ≤ m)
    {k : Fin (m - 1) → ℕ} {B : ∀ a : Fin (m - 1), Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (a b xR : K) (c : Fin (m - 1) → K) (w : ∀ i : Fin (m - 1), Fin (k i) → K) :
    BoxAlg K hB rem :=
  MvPolynomial.eval₂Hom (boxConstHom hB rem)
    (Fin.snoc (α := fun _ => BoxAlg K hB rem)
      (fun i : Fin (m - 1) => boxAffine hB rem (c i) w i) (boxConst hB rem xR) ∘
      finCongr (by omega : m = (m - 1) + 1))
    (semaevPoly a b m (by omega))

private lemma boxDeg_boxDec_loc {n : ℕ} {B : Fin n → ℕ} (e : BoxIdx B) (i : Fin n)
    (h : 0 < (e i).val) : boxDeg (boxDec e i h) + 1 = boxDeg e := by
  unfold boxDeg boxDec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => (e j).val) (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, (Function.update e i ⟨(e i).val - 1, by
      have := (e i).isLt; omega⟩ j).val =
      ∑ j ∈ Finset.univ.erase i, (e j).val :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum, Function.update_self]; dsimp only; omega

private lemma boxDeg_le_mBoxTop_loc {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (e : MBoxIdx B) (a : Fin t) (j : Fin (k a)) :
    boxDeg (e a) ≤ boxDeg (mBoxTop hB e a j a) := by
  unfold boxDeg mBoxTop
  simp only [Function.update_self]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = j
  · subst hi; simp; have := (e a i).isLt; omega
  · simp [Function.update_of_ne hi]

private lemma mRaiseOp_eq_sum_varMul_one {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) :
    mRaiseOp w a (mBoxOne hB) =
      ∑ j : Fin (k a), if 1 < B a j then w a j • varMul hB rem a j (mBoxOne hB) else 0 := by
  funext e
  simp only [mRaiseOp, wRaiseOp, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hB1 : 1 < B a j
  · simp only [hB1, ↓reduceIte, Pi.smul_apply, smul_eq_mul, varMul]
    have htop0 : mBoxOne (K := K) hB (mBoxTop hB e a j) = 0 := by
      unfold mBoxOne mBoxDelta
      have hne : mBoxTop hB e a j ≠ mBoxZero hB := by
        intro heq
        have hval := congrArg (fun x : MBoxIdx B => (x a j).val) heq
        simp only [mBoxTop, Function.update_self, mBoxZero, boxZero] at hval
        omega
      simp [hne]
    rw [htop0, mul_zero, add_zero]
    split_ifs with h0
    · congr 1
    · rw [mul_zero]
  · simp only [hB1, ↓reduceIte]
    have h0 : ¬ 0 < (e a j).val := by have := (e a j).isLt; omega
    simp [h0]

private lemma polyMul_sum_left {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) {ι : Type*} (s : Finset ι)
    (F : ι → MBoxPoly K B) (P : MBoxPoly K B) :
    polyMul hB rem (∑ i ∈ s, F i) P = ∑ i ∈ s, polyMul hB rem (F i) P := by
  induction s using Finset.induction_on with
  | empty => simp [polyMul_zero_left]
  | insert x s hx ih => rw [Finset.sum_insert hx, polyMul_add_left, ih, Finset.sum_insert hx]

private lemma boxAffine_mul_val {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) (w : ∀ a : Fin t, Fin (k a) → K)
    (a : Fin t) (f : BoxAlg K hB rem) :
    (boxAffine hB rem c w a * f).val =
      c • f.val + ∑ j : Fin (k a), if 1 < B a j then w a j • varMul hB rem a j f.val else 0 := by
  change polyMul hB rem (c • mBoxOne hB + mRaiseOp w a (mBoxOne hB)) f.val = _
  rw [polyMul_add_left, polyMul_smul_left, polyMul_one_left,
      mRaiseOp_eq_sum_varMul_one hB rem w a, polyMul_sum_left]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hB1
  · rw [polyMul_smul_left, ← varMul_polyMul, polyMul_one_left]
  · rw [polyMul_zero_left]

private lemma hasMultidegLe_varMul_loc {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (a : Fin t) (j : Fin (k a))
    {D : Fin t → ℕ} {f : MBoxPoly K B} (hf : HasMultidegLe D f) :
    HasMultidegLe (Function.update D a (D a + 1)) (varMul hB rem a j f) := by
  intro e ⟨b, hb⟩
  unfold varMul
  by_cases hba : b = a
  · subst hba
    rw [Function.update_self] at hb
    have htop0 : f (mBoxTop hB e b j) = 0 :=
      hf _ ⟨b, lt_of_lt_of_le (by omega) (boxDeg_le_mBoxTop_loc hB e b j)⟩
    rw [htop0, mul_zero, add_zero]
    split_ifs with h0
    · apply hf; refine ⟨b, ?_⟩
      have hdec := boxDeg_boxDec_loc (e b) j h0
      simp only [mBoxDec, Function.update_self]; omega
    · rfl
  · rw [Function.update_of_ne hba] at hb
    have htop0 : f (mBoxTop hB e a j) = 0 :=
      hf _ ⟨b, by simp only [mBoxTop, Function.update_of_ne hba]; exact hb⟩
    rw [htop0, mul_zero, add_zero]
    split_ifs with h0
    · exact hf _ ⟨b, by simp only [mBoxDec, Function.update_of_ne hba]; exact hb⟩
    · rfl

private lemma hasMultidegLe_boxAffine_mul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) (w : ∀ a : Fin t, Fin (k a) → K)
    (a : Fin t) {D : Fin t → ℕ} {f : BoxAlg K hB rem} (hf : HasMultidegLe D f.val) :
    HasMultidegLe (Function.update D a (D a + 1)) (boxAffine hB rem c w a * f).val := by
  rw [boxAffine_mul_val]
  intro e ⟨b, hb⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hf0 : f.val e = 0 := by
    apply hf e; refine ⟨b, ?_⟩
    by_cases hba : b = a
    · subst hba; rw [Function.update_self] at hb; omega
    · rw [Function.update_of_ne hba] at hb; exact hb
  have hsum0 : ∑ j : Fin (k a),
      (if 1 < B a j then w a j • varMul hB rem a j f.val else 0) e = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hB1
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hasMultidegLe_varMul_loc hB rem a j hf e ⟨b, hb⟩, mul_zero]
    · rfl
  rw [hf0, mul_zero, zero_add, hsum0]

private lemma hasTopPart_boxAffine_mul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) (w : ∀ a : Fin t, Fin (k a) → K)
    (a : Fin t) {s : Fin t → ℕ} {top : MBoxPoly K B} {f : BoxAlg K hB rem}
    (hf : HasTopPart s top f) :
    HasTopPart (Function.update s a (s a + 1)) (mRaiseOp w a top) (boxAffine hB rem c w a * f) := by
  refine ⟨hasMultidegLe_boxAffine_mul hB rem c w a hf.1, fun e hall => ?_⟩
  rw [boxAffine_mul_val]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hea : boxDeg (e a) = s a + 1 := by simpa [Function.update_self] using hall a
  have hf0 : f.val e = 0 := hf.1 e ⟨a, by omega⟩
  rw [hf0, mul_zero, zero_add]
  unfold mRaiseOp wRaiseOp
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hB1 : 1 < B a j
  · simp only [hB1, ↓reduceIte, Pi.smul_apply, smul_eq_mul, varMul]
    have htop0 : f.val (mBoxTop hB e a j) = 0 :=
      hf.1 _ ⟨a, lt_of_lt_of_le (by omega) (boxDeg_le_mBoxTop_loc hB e a j)⟩
    rw [htop0, mul_zero, add_zero]
    split_ifs with h0
    · congr 1
      apply hf.2
      intro b
      by_cases hba : b = a
      · subst hba
        have hdec := boxDeg_boxDec_loc (e b) j h0
        simp only [mBoxDec, Function.update_self]; omega
      · have hb := hall b; rw [Function.update_of_ne hba] at hb
        simp only [mBoxDec, Function.update_of_ne hba]; exact hb
    · rw [mul_zero]
  · simp only [hB1, ↓reduceIte]
    have h0 : ¬ 0 < (e a j).val := by have := (e a j).isLt; omega
    simp [h0]

private lemma hasTopPart_boxAffine_pow_mul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) (w : ∀ a : Fin t, Fin (k a) → K)
    (a : Fin t) (n : ℕ) {s : Fin t → ℕ} {top : MBoxPoly K B} {f : BoxAlg K hB rem}
    (hf : HasTopPart s top f) :
    HasTopPart (Function.update s a (s a + n)) ((mRaiseOp w a)^[n] top)
      ((boxAffine hB rem c w a) ^ n * f) := by
  induction n with
  | zero =>
    have hu : Function.update s a (s a + 0) = s := by
      funext b; by_cases h : b = a <;> simp [h]
    simpa [hu] using hf
  | succ n ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply']
    have hstep := hasTopPart_boxAffine_mul hB rem c w a ih
    have hu : Function.update (Function.update s a (s a + n)) a
        (Function.update s a (s a + n) a + 1) = Function.update s a (s a + (n + 1)) := by
      funext b; by_cases h : b = a
      · subst h; simp only [Function.update_self]; omega
      · simp [Function.update_of_ne h]
    rwa [hu] at hstep

private lemma hasTopPart_prod_boxAffine_pow {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : Fin t → K) (w : ∀ a : Fin t, Fin (k a) → K)
    (s : Fin t → ℕ) :
    HasTopPart s (mRaiseProd w s (mBoxOne hB))
      (∏ a : Fin t, (boxAffine hB rem (c a) w a) ^ (s a)) := by
  have hfold : ∀ (l : List (Fin t)), l.Nodup →
      HasTopPart (fun a => if a ∈ l then s a else 0)
        (l.foldr (fun a acc => (mRaiseOp w a)^[s a] acc) (mBoxOne hB))
        (l.foldr (fun a acc => (boxAffine hB rem (c a) w a) ^ (s a) * acc) 1) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨fun e ⟨a, ha⟩ => ?_, fun _ _ => rfl⟩
      dsimp only at ha
      change mBoxOne (K := K) hB e = 0
      unfold mBoxOne mBoxDelta
      have hne : e ≠ mBoxZero hB := by
        intro heq; subst heq; unfold mBoxZero boxZero boxDeg at ha; simp at ha
      simp [hne]
    | cons a tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons]
      have hstep := hasTopPart_boxAffine_pow_mul hB rem (c a) w a (s a) (ih hnd.2)
      have hu : Function.update (fun b => if b ∈ tl then s b else 0) a
          ((if a ∈ tl then s a else 0) + s a) =
          (fun b => if b ∈ a :: tl then s b else 0) := by
        funext b
        by_cases hba : b = a
        · subst hba; simp [hnd.1]
        · simp [hba]
      rwa [hu] at hstep
  have hfin := hfold (List.finRange t) (List.nodup_finRange t)
  have hdeg_eq : (fun a : Fin t => if a ∈ List.finRange t then s a else 0) = s := by
    funext a; simp [List.mem_finRange]
  have hprod_eq : (List.finRange t).foldr
      (fun a acc => (boxAffine hB rem (c a) w a) ^ (s a) * acc) (1 : BoxAlg K hB rem) =
      ∏ a : Fin t, (boxAffine hB rem (c a) w a) ^ (s a) := by
    have hlist : ∀ (l : List (Fin t)),
        l.foldr (fun a acc => (boxAffine hB rem (c a) w a) ^ (s a) * acc) (1 : BoxAlg K hB rem) =
        (l.map (fun a => (boxAffine hB rem (c a) w a) ^ (s a))).prod := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => simp [List.foldr_cons, ih]
    rw [hlist, ← Fin.prod_univ_def]
  rw [hdeg_eq, hprod_eq] at hfin
  exact hfin

private lemma hasMultidegLe_boxConst_mul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) {D : Fin t → ℕ} {f : BoxAlg K hB rem}
    (hf : HasMultidegLe D f.val) :
    HasMultidegLe D (boxConst hB rem c * f).val := by
  change HasMultidegLe D (polyMul hB rem (c • mBoxOne hB) f.val)
  rw [polyMul_smul_left, polyMul_one_left]
  intro e he; simp [hf e he]

/-- **ALL-`m` (`∀ m ≥ 3`) EXACT TOP MULTIDEGREE THEOREM IN `BoxAlg` (`semaevBoxAux_hasTopPart`):**
For EVERY `km : ℕ` (`m = km + 3`, `t = km + 2` variable blocks), EVERY commutative ring `K`,
EVERY curve parameters `a, b, xR : K`, and EVERY mixed-radix affine factor-base encoding
`X_i = c_i + ∑_j w_{i,j} z_{i,j}`:
`S_{km+3}(X_0, …, X_{km+1}, xR)` has multidegree `≤ (2^{km+1}, …, 2^{km+1})` and exact top
multidegree slice `1 • ∏_{i=0}^{km+1} L_i^{2^{km+1}}`! -/
theorem semaevBoxAux_hasTopPart {K : Type*} [CommRing K] (km : ℕ)
    {k : Fin (km + 2) → ℕ} {B : ∀ a : Fin (km + 2), Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (a b xR : K) (c : Fin (km + 2) → K) (w : ∀ i : Fin (km + 2), Fin (k i) → K) :
    HasTopPart (fun _ : Fin (km + 2) => 2 ^ (km + 1))
      (mRaiseProd w (fun _ : Fin (km + 2) => 2 ^ (km + 1)) (mBoxOne hB))
      (semaevBoxAux km hB rem a b xR c w) := by
  let P := semaevPolyAux a b (km + 1)
  let vals : Fin (km + 3) → BoxAlg K hB rem :=
    Fin.snoc (α := fun _ => BoxAlg K hB rem)
      (fun i : Fin (km + 2) => boxAffine hB rem (c i) w i) (boxConst hB rem xR)
  let ev := MvPolynomial.eval₂Hom (boxConstHom hB rem) vals
  let dtop : Fin (km + 3) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.snoc (fun _ : Fin (km + 2) => 2 ^ (km + 1)) 0)
  obtain ⟨hdeg_le, htot_le, _⟩ := semaevPolyAux_degree_profile a b km
  have htop_c : P.coeff dtop = 1 := (semaevPolyAux_top_monomial_coeff a b km).1
  -- Expand `ev P` over `P.support`!
  have hev_sum : semaevBoxAux km hB rem a b xR c w =
      ∑ d ∈ P.support, ev (MvPolynomial.monomial d (P.coeff d)) := by
    change ev P = _
    conv_lhs => rw [P.as_sum]
    exact map_sum ev _ _
  have hmon_eval : ∀ d : Fin (km + 3) →₀ ℕ,
      ev (MvPolynomial.monomial d (P.coeff d)) =
        boxConst hB rem (P.coeff d * xR ^ (d (Fin.last (km + 2)))) *
          ∏ i : Fin (km + 2), (boxAffine hB rem (c i) w i) ^ (d i.castSucc) := by
    intro d
    change MvPolynomial.eval₂Hom (boxConstHom hB rem) vals (MvPolynomial.monomial d (P.coeff d)) = _
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_castSucc]
    have hlast : vals (Fin.last (km + 2)) = boxConst hB rem xR := Fin.snoc_last _ _
    have hcast : ∀ i : Fin (km + 2), vals i.castSucc = boxAffine hB rem (c i) w i :=
      fun i => Fin.snoc_castSucc _ _ i
    simp_rw [hlast, hcast]
    change boxConstHom hB rem (P.coeff d) *
      ((∏ i : Fin (km + 2), boxAffine hB rem (c i) w i ^ d i.castSucc) *
        (boxConstHom hB rem xR) ^ d (Fin.last (km + 2))) = _
    rw [← map_pow (boxConstHom hB rem)]
    have hmul : boxConstHom hB rem (P.coeff d) *
        ((∏ i : Fin (km + 2), boxAffine hB rem (c i) w i ^ d i.castSucc) *
          boxConstHom hB rem (xR ^ d (Fin.last (km + 2)))) =
        (boxConstHom hB rem (P.coeff d) * boxConstHom hB rem (xR ^ d (Fin.last (km + 2)))) *
          ∏ i : Fin (km + 2), boxAffine hB rem (c i) w i ^ d i.castSucc := by ring
    rw [hmul, ← map_mul (boxConstHom hB rem)]
    rfl
  have hmon_deg : ∀ d ∈ P.support,
      HasMultidegLe (fun i : Fin (km + 2) => d i.castSucc)
        (ev (MvPolynomial.monomial d (P.coeff d))).val := by
    intro d _
    rw [hmon_eval d]
    exact hasMultidegLe_boxConst_mul hB rem _
      (hasTopPart_prod_boxAffine_pow hB rem c w (fun i => d i.castSucc)).1
  have hd_le_pow : ∀ d ∈ P.support, ∀ i : Fin (km + 2), d i.castSucc ≤ 2 ^ (km + 1) := by
    intro d hd i
    have h2 : d i.castSucc ≤ P.degreeOf i.castSucc := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun e : Fin (km + 3) →₀ ℕ => e i.castSucc) hd
    exact le_trans h2 (hdeg_le i.castSucc)
  have hsum_val : ∀ (s : Finset (Fin (km + 3) →₀ ℕ)) (F : (Fin (km + 3) →₀ ℕ) → BoxAlg K hB rem),
      (∑ d ∈ s, F d).val = ∑ d ∈ s, (F d).val := by
    intro s F; induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg ((F x).val + ·) ih
  have hdeg_all : HasMultidegLe (fun _ : Fin (km + 2) => 2 ^ (km + 1))
      (semaevBoxAux km hB rem a b xR c w).val := by
    rw [hev_sum, hsum_val]
    intro e ⟨i, hi⟩
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    exact hmon_deg d hd e ⟨i, lt_of_le_of_lt (hd_le_pow d hd i) hi⟩
  refine ⟨hdeg_all, fun e hall => ?_⟩
  rw [hev_sum, hsum_val, Finset.sum_apply]
  have hlow_zero : ∀ d ∈ P.support, d ≠ dtop →
      (ev (MvPolynomial.monomial d (P.coeff d))).val e = 0 := by
    intro d hd hne
    have hex : ∃ i : Fin (km + 2), d i.castSucc < 2 ^ (km + 1) := by
      by_contra hnot
      push Not at hnot
      have halleq : ∀ i : Fin (km + 2), d i.castSucc = 2 ^ (km + 1) :=
        fun i => le_antisymm (hd_le_pow d hd i) (hnot i)
      have htot_d : d.sum (fun _ n => n) ≤ (km + 2) * 2 ^ (km + 1) :=
        le_trans (MvPolynomial.le_totalDegree hd) htot_le
      have hsum_d : d.sum (fun _ n => n) = (km + 2) * 2 ^ (km + 1) + d (Fin.last (km + 2)) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
        simp [halleq]
      have hlast0 : d (Fin.last (km + 2)) = 0 := by omega
      apply hne; ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [dtop, Fin.snoc_last] using hlast0
      · simpa [dtop, Fin.snoc_castSucc] using halleq i
    rcases hex with ⟨i, hi⟩
    exact hmon_deg d hd e ⟨i, by rw [hall i]; exact hi⟩
  by_cases hmem : dtop ∈ P.support
  · rw [Finset.sum_eq_single dtop (fun d hd hne => hlow_zero d hd hne) (fun h => (h hmem).elim)]
    rw [hmon_eval dtop, htop_c]
    have hdtop_last : dtop (Fin.last (km + 2)) = 0 := by simp [dtop, Fin.snoc_last]
    have hprod_dtop :
        (∏ i : Fin (km + 2), boxAffine hB rem (c i) w i ^ dtop i.castSucc) =
        ∏ i : Fin (km + 2), boxAffine hB rem (c i) w i ^ (2 ^ (km + 1)) :=
      Finset.prod_congr rfl fun i _ => by simp [dtop, Fin.snoc_castSucc]
    rw [hdtop_last, pow_zero, mul_one, hprod_dtop]
    have hconst1 : boxConst hB rem (1 : K) = 1 := BoxAlg.ext (one_smul K _)
    rw [hconst1, one_mul]
    exact (hasTopPart_prod_boxAffine_pow hB rem c w (fun _ => 2 ^ (km + 1))).2 e hall
  · have h10 : (1 : K) = 0 := by
      have h0 := MvPolynomial.notMem_support_iff.mp hmem
      rwa [htop_c] at h0
    have hsub : Subsingleton K := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _

/-- Wrapper `HasTopPart` theorem for `semaevBox` at ANY `m ≥ 3` (`t = m - 1`). -/
theorem semaevBox_hasTopPart {K : Type*} [CommRing K] (m : ℕ) (hm : 3 ≤ m)
    {k : Fin (m - 1) → ℕ} {B : ∀ a : Fin (m - 1), Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (a b xR : K) (c : Fin (m - 1) → K) (w : ∀ i : Fin (m - 1), Fin (k i) → K) :
    HasTopPart (fun _ : Fin (m - 1) => 2 ^ (m - 2))
      (mRaiseProd w (fun _ : Fin (m - 1) => 2 ^ (m - 2)) (mBoxOne hB))
      (semaevBox m hm hB rem a b xR c w) := by
  obtain ⟨km, rfl⟩ : ∃ km, m = km + 3 := ⟨m - 3, by omega⟩
  have heq : semaevBox (km + 3) hm hB rem a b xR c w = semaevBoxAux km hB rem a b xR c w := by
    unfold semaevBox semaevBoxAux semaevPoly
    rw [MvPolynomial.eval₂Hom_rename]
    congr 1
  rw [heq]
  exact semaevBoxAux_hasTopPart km hB rem a b xR c w

/-- **HEADLINE 2A — ALL-`m` (`∀ m ≥ 3`) UNCONDITIONAL DYNAMIC PC / GRÖBNER-BASIS DEGREE &
EXPONENTIAL SPARSE PC MONOMIAL-SIZE LOCKOUT FOR SEMAEV `S_m`:**
Over ANY field `K`, for EVERY `m ≥ 3` (`t = m - 1` variable blocks, per-variable degree
`d = 2^(m-2)`, total degree `d0 = (m - 1) * 2^(m-2)`), ANY curve parameters `a, b, xR : K`,
and ANY binary affine factor-base encoding (`w ≠ 0`, `rem a j 0 = 0`, `k < char K`):
1. **Total-degree PC lockout:** `1` CANNOT be derived in total degree `D` whenever
   `d0 ≤ D` and `2 * (D - d0) + d + 1 ≤ k`.
2. **Multidegree PC lockout:** `1` CANNOT be derived in multidegree `D : Fin (m-1) → ℕ` whenever
   `∀ i, d ≤ D i` and `∀ i, 2 * (D i - d) + d + 1 ≤ k`.
3. **Unbounded-degree sparse PC size (multidegree):**
   `Nat.choose k (D + 1) ≤ proofMonomialSize L * Nat.choose (k - T) (D + 1)`.
4. **Unbounded-degree sparse PC size (total-degree Schur-concave):**
   `(Nat.choose k T) ^ (m - 1) ≤ proofMonomialSize L * ...`. -/
theorem semaevPoly_all_m_pc_unconditional {K : Type*} [Field K] (m : ℕ) (hm : 3 ≤ m) {k : ℕ}
    (hB2 : ∀ (_a : Fin (m - 1)) (_j : Fin k), 1 ≤ (2 : ℕ))
    (hchar : ∀ r : ℕ, 1 ≤ r → r ≤ k → (r : K) ≠ 0)
    (rem : ∀ (_a : Fin (m - 1)) (_j : Fin k), Fin 2 → K)
    (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
    (a b xR : K) (c : Fin (m - 1) → K)
    (w : ∀ _i : Fin (m - 1), Fin k → K) (hw : ∀ i j, w i j ≠ 0) :
    let d := 2 ^ (m - 2)
    let d0 := (m - 1) * d
    let P := (semaevBox m hm hB2 rem a b xR c w).val
    (∀ D : ℕ, d0 ≤ D → 2 * (D - d0) + d + 1 ≤ k →
      ¬ TotalDegPC (k := fun _ => k) hB2 rem D P (mBoxOne (k := fun _ => k) hB2)) ∧
    (∀ D : Fin (m - 1) → ℕ, (∀ i, d ≤ D i) → (∀ i, 2 * (D i - d) + d + 1 ≤ k) →
      ¬ MultidegPC (k := fun _ => k) hB2 rem D P (mBoxOne (k := fun _ => k) hB2)) ∧
    (∀ (T D : ℕ) (L : List (MBoxPoly K (fun (_ : Fin (m - 1)) (_ : Fin k) => 2))),
      T ≤ k → d ≤ D → 2 * (D - d) + d + 1 ≤ k - T →
      PCStep (k := fun _ => k) hB2 rem P L → mBoxOne (k := fun _ => k) hB2 ∈ L →
      Nat.choose k (D + 1) ≤ proofMonomialSize L * Nat.choose (k - T) (D + 1)) ∧
    (∀ (T D : ℕ) (L : List (MBoxPoly K (fun (_ : Fin (m - 1)) (_ : Fin k) => 2))),
      d0 ≤ D → 2 * (D - d0) + d + 1 ≤ k - T →
      PCStep (k := fun _ => k) hB2 rem P L → mBoxOne (k := fun _ => k) hB2 ∈ L →
      (Nat.choose k T) ^ (m - 1) ≤
        proofMonomialSize L *
          ((Nat.choose (k - ((D + 1) / (m - 1) + 1)) T) ^ ((D + 1) % (m - 1)) *
           (Nat.choose (k - (D + 1) / (m - 1)) T) ^ ((m - 1) - (D + 1) % (m - 1)))) := by
  intro d d0 P
  have htop := semaevBox_hasTopPart m hm hB2 rem a b xR c w
  have hmax : ∀ i : Fin (m - 1), boxMaxDeg (fun _ : Fin k => 2) = k := by
    intro _; unfold boxMaxDeg; simp
  have hchar' : ∀ (i : Fin (m - 1)) (r : ℕ),
      1 ≤ r → r ≤ boxMaxDeg (fun _ : Fin k => 2) → (r : K) ≠ 0 := by
    intro i r hr1 hr2; rw [hmax i] at hr2; exact hchar r hr1 hr2
  have hsum_s : ∑ _i : Fin (m - 1), d = d0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, d0]
  have hd_pos : 0 < d := Nat.pow_pos (by omega)
  have hs_pos : 0 < ∑ _i : Fin (m - 1), d := by rw [hsum_s]; exact Nat.mul_pos (by omega) hd_pos
  have htop1 : ∀ e, (∀ i : Fin (m - 1), boxDeg (e i) = d) →
      P e = (1 : K) * mRaiseProd (k := fun _ => k) w (fun _ => d)
        (mBoxOne (k := fun _ => k) hB2) e := by
    intro e hall; rw [one_mul]; exact htop.2 e hall
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hd0 hD
    exact (totalDegPC_lockout hB2 hchar' rem w hw (fun _ => d) D hs_pos
      (by rw [hsum_s]; exact hd0)
      (fun i => by rw [hsum_s, hmax i]; exact hD)
      1 one_ne_zero P htop.1 htop1).2
  · intro D hd hD
    exact (multidegPC_lockout hB2 hchar' rem w hw (fun _ => d) D hs_pos hd
      (fun i => by rw [hmax i]; exact hD i)
      1 one_ne_zero P htop.1 htop1).2
  · intro T D L hTk hd hDT hL h1
    exact (pc_multideg_size_lb (by omega : 0 < m - 1) hB2 hchar rem hrem0 w hw (fun _ => d)
      hs_pos 1 one_ne_zero P htop.1 htop1 T D hTk (fun _ => hd) (fun _ => hDT) L hL h1).2
  · intro T D L hd0 hDT hL h1
    exact pc_totalDeg_size_lb (by omega : 0 < m - 1) hB2 hchar rem hrem0 w hw (fun _ => d)
      hs_pos 1 one_ne_zero P htop.1 htop1 T D (by rw [hsum_s]; exact hd0)
      (fun _ => by rw [hsum_s]; exact hDT) L hL h1

private lemma lt_choose_of_mul_lt_descFactorial_loc {n r c : ℕ}
    (h : c * r.factorial < n.descFactorial r) : c < Nat.choose n r := by
  have hmul : c * r.factorial < Nat.choose n r * r.factorial := by
    rwa [Nat.mul_comm (Nat.choose n r), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_eq_of_descFactorial_loc {n r v : ℕ}
    (h : n.descFactorial r = v * r.factorial) : Nat.choose n r = v := by
  have h1 : r.factorial * Nat.choose n r = r.factorial * v := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, h, Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) h1

private lemma p521_natCast_ne_zero_of_lt {r : ℕ} (hr1 : 1 ≤ r) (hlt : r < p521_p) :
    (r : ZMod p521_p) ≠ 0 := by
  intro h
  have hdvd : p521_p ∣ r := (ZMod.natCast_eq_zero_iff r p521_p).mp h
  have hle : p521_p ≤ r := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **HEADLINE 2B — CONCRETE `NIST P-521` SEMAEV `S₅`, `S₆`, & `S₇` DYNAMIC PC, MACAULAY, &
EXPONENTIAL SPARSE PC MONOMIAL-SIZE FLOORS (EXTENDING SHIELDS 3/4/8/11 BEYOND `S₅`!):**
1. **`NIST P-521` `S₅` (`m = 5`, `4 × 104 = 416` bits):** PC degree locked at `D = 79` (`D_PC ≥ 80`),
   Macaulay width `C(416, 80) > 2^289`, unbounded-degree sparse PC size `> 2^145`.
2. **`NIST P-521` `S₆` (`m = 6`, `5 × 87 = 435` bits):** PC degree locked at `D = 115` (`D_PC ≥ 116`),
   Macaulay width `C(435, 116) > 2^359`, unbounded-degree sparse PC size **`> 2^269`** (beats
   Pollard rho `2^260` EVEN for unbounded-degree sparse PC!).
3. **`NIST P-521` `S₇` (`m = 7`, `6 × 74 = 444` bits):** PC degree locked at `D = 212` (`D_PC ≥ 213`),
   Macaulay width `C(444, 213) > 2^438`, unbounded-degree sparse PC size **`> 2^392`**! -/
theorem p521_semaev_S5_S6_S7_pc_and_macaulay_floors :
    -- (A) Kernel-verified Macaulay widths on `NIST P-521` (`S₅`, `S₆`, `S₇`):
    (2 ^ 289 < Nat.choose 416 80 ∧
     2 ^ 359 < Nat.choose 435 116 ∧
     2 ^ 438 < Nat.choose 444 213) ∧
    -- (B) Literal `NIST P-521` Semaev `S₅` (`m = 5`, `k = 104`):
    (∀ (rem : ∀ (_ : Fin 4) (_ : Fin 104), Fin 2 → ZMod p521_p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR : ZMod p521_p) (c : Fin 4 → ZMod p521_p)
       (w : ∀ _ : Fin 4, Fin 104 → ZMod p521_p) (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 4) (_ : Fin 104), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevBox 5 (by decide) hB2 rem (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c w).val
      ¬ TotalDegPC (k := fun _ => 104) hB2 rem 79 P (mBoxOne (k := fun _ => 104) hB2) ∧
      ∀ L, PCStep (k := fun _ => 104) hB2 rem P L → mBoxOne (k := fun _ => 104) hB2 ∈ L →
        2 ^ 145 < proofMonomialSize L) ∧
    -- (C) Literal `NIST P-521` Semaev `S₆` (`m = 6`, `k = 87`):
    (∀ (rem : ∀ (_ : Fin 5) (_ : Fin 87), Fin 2 → ZMod p521_p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR : ZMod p521_p) (c : Fin 5 → ZMod p521_p)
       (w : ∀ _ : Fin 5, Fin 87 → ZMod p521_p) (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 5) (_ : Fin 87), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevBox 6 (by decide) hB2 rem (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c w).val
      ¬ TotalDegPC (k := fun _ => 87) hB2 rem 115 P (mBoxOne (k := fun _ => 87) hB2) ∧
      ∀ L, PCStep (k := fun _ => 87) hB2 rem P L → mBoxOne (k := fun _ => 87) hB2 ∈ L →
        2 ^ 269 < proofMonomialSize L) ∧
    -- (D) Literal `NIST P-521` Semaev `S₇` (`m = 7`, `k = 74`):
    (∀ (rem : ∀ (_ : Fin 6) (_ : Fin 74), Fin 2 → ZMod p521_p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR : ZMod p521_p) (c : Fin 6 → ZMod p521_p)
       (w : ∀ _ : Fin 6, Fin 74 → ZMod p521_p) (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 6) (_ : Fin 74), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevBox 7 (by decide) hB2 rem (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c w).val
      ¬ TotalDegPC (k := fun _ => 74) hB2 rem 212 P (mBoxOne (k := fun _ => 74) hB2) ∧
      ∀ L, PCStep (k := fun _ => 74) hB2 rem P L → mBoxOne (k := fun _ => 74) hB2 ∈ L →
        2 ^ 392 < proofMonomialSize L) := by
  have hp_gt : 200 < p521_p := by
    unfold p521_p
    have hpow : 2 ^ 8 ≤ 2 ^ 521 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨⟨lt_choose_of_mul_lt_descFactorial_loc (by decide),
           lt_choose_of_mul_lt_descFactorial_loc (by decide),
           lt_choose_of_mul_lt_descFactorial_loc (by decide)⟩, ?_, ?_, ?_⟩
  · -- (B) P-521 S₅ (m = 5, k = 104): locked at D = 79; size at T = 95, D = 32
    intro rem hrem0 xR c w hw hB2 P
    have hchar : ∀ r : ℕ, 1 ≤ r → r ≤ 104 → (r : ZMod p521_p) ≠ 0 :=
      fun r h1 h2 => p521_natCast_ne_zero_of_lt h1 (by omega)
    have hS5 := semaevPoly_all_m_pc_unconditional 5 (by decide) hB2 hchar rem hrem0
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c w hw
    refine ⟨hS5.1 79 (by decide) (by decide), fun L hL h1 => ?_⟩
    have hsz := hS5.2.2.2 95 32 L (by decide) (by decide) hL h1
    have hC104 : Nat.choose 104 95 = 2747472247520 := by
      rw [← Nat.choose_symm (by omega : 95 ≤ 104)]
      exact choose_eq_of_descFactorial_loc (by decide)
    have hC96 : Nat.choose 96 95 = 96 := by
      rw [← Nat.choose_symm (by omega : 95 ≤ 96)]; decide
    have hC95 : Nat.choose 95 95 = 1 := Nat.choose_self 95
    have hsz' : Nat.choose 104 95 ^ 4 ≤ proofMonomialSize L * (Nat.choose 95 95 ^ 1 * Nat.choose 96 95 ^ 3) := hsz
    rw [hC104, hC96, hC95, pow_one, one_mul] at hsz'
    have hlt : 2 ^ 145 * 96 ^ 3 < 2747472247520 ^ 4 := by decide
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hsz')
  · -- (C) P-521 S₆ (m = 6, k = 87): locked at D = 115; size at T = 70, D = 80
    intro rem hrem0 xR c w hw hB2 P
    have hchar : ∀ r : ℕ, 1 ≤ r → r ≤ 87 → (r : ZMod p521_p) ≠ 0 :=
      fun r h1 h2 => p521_natCast_ne_zero_of_lt h1 (by omega)
    have hS6 := semaevPoly_all_m_pc_unconditional 6 (by decide) hB2 hchar rem hrem0
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c w hw
    refine ⟨hS6.1 115 (by decide) (by decide), fun L hL h1 => ?_⟩
    have hsz := hS6.2.2.2 70 80 L (by decide) (by decide) hL h1
    have hC87 : Nat.choose 87 70 = 494705855605882455 := by
      rw [← Nat.choose_symm (by omega : 70 ≤ 87)]
      exact choose_eq_of_descFactorial_loc (by decide)
    have hC71 : Nat.choose 71 70 = 71 := by
      rw [← Nat.choose_symm (by omega : 70 ≤ 71)]; decide
    have hC70 : Nat.choose 70 70 = 1 := Nat.choose_self 70
    have hsz' : Nat.choose 87 70 ^ 5 ≤ proofMonomialSize L * (Nat.choose 70 70 ^ 1 * Nat.choose 71 70 ^ 4) := hsz
    rw [hC87, hC71, hC70, pow_one, one_mul] at hsz'
    have hlt : 2 ^ 269 * 71 ^ 4 < 494705855605882455 ^ 5 := by decide
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hsz')
  · -- (D) P-521 S₇ (m = 7, k = 74): locked at D = 212; size at T = 41, D = 192
    intro rem hrem0 xR c w hw hB2 P
    have hchar : ∀ r : ℕ, 1 ≤ r → r ≤ 74 → (r : ZMod p521_p) ≠ 0 :=
      fun r h1 h2 => p521_natCast_ne_zero_of_lt h1 (by omega)
    have hS7 := semaevPoly_all_m_pc_unconditional 7 (by decide) hB2 hchar rem hrem0
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c w hw
    refine ⟨hS7.1 212 (by decide) (by decide), fun L hL h1 => ?_⟩
    have hsz := hS7.2.2.2 41 192 L (by decide) (by decide) hL h1
    have hC74 : Nat.choose 74 41 = 1138769557831010496972 := by
      rw [← Nat.choose_symm (by omega : 41 ≤ 74)]
      exact choose_eq_of_descFactorial_loc (by decide)
    have hC42 : Nat.choose 42 41 = 42 := by
      rw [← Nat.choose_symm (by omega : 41 ≤ 42)]; decide
    have hC41 : Nat.choose 41 41 = 1 := Nat.choose_self 41
    have hsz' : Nat.choose 74 41 ^ 6 ≤ proofMonomialSize L * (Nat.choose 41 41 ^ 1 * Nat.choose 42 41 ^ 5) := hsz
    rw [hC74, hC42, hC41, pow_one, one_mul] at hsz'
    have hlt : 2 ^ 392 * 42 ^ 5 < 1138769557831010496972 ^ 6 := by decide
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hlt hsz')

/-! ### 2B. Universal Semaev `S₆` Double-Diagonal Collapse, 5-Way Border CP Tensor Rank, Border `roABP-IPS`, & 3-Block Unrestricted Formula Floors on `NIST P-521` -/

/-- Literal `NIST P-521` has NO 2-torsion points over `𝔽_{2^521 - 1}`: `x³ - 3x + b₅₂₁ ≠ 0`
for EVERY `x : ZMod p521_p`! (Discharges all non-2-torsion hypotheses automatically!) -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  intro h
  have heq : p521_affCurve.Equation x 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (0 : ZMod p521_p) ^ 2 + 0 * x * 0 + 0 * 0 =
      x ^ 3 + 0 * x ^ 2 + (-3) * x + p521_b
    linear_combination -h
  have hns : p521_affCurve.Nonsingular x 0 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp heq
  let P : p521_affCurve.Point := .some x 0 hns
  have hneg : -P = P := by
    have hy : -(p521_affCurve.a₁ * x) - p521_affCurve.a₃ = 0 := by
      change -(0 * x) - 0 = 0; ring
    dsimp only [P]
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp [hy]
  have h2P : 2 • P = 0 := by
    rw [two_nsmul]; exact (congrArg (P + ·) hneg.symm).trans (add_neg_cancel P)
  have hcard : p521_n • P = 0 := by
    rw [← p521_fintype_card_eq_n]; exact card_nsmul_eq_zero
  have hodd : p521_n = 2 * (p521_n / 2) + 1 := by decide
  have hP0 : P = 0 := by
    calc P = (p521_n / 2) • (2 • P) + P := by rw [h2P, nsmul_zero, zero_add]
      _ = (2 * (p521_n / 2)) • P + P := by rw [← mul_nsmul]
      _ = (2 * (p521_n / 2) + 1) • P := by rw [add_nsmul, one_nsmul]
      _ = p521_n • P := by rw [← hodd]
      _ = 0 := hcard
  exact WeierstrassCurve.Affine.Point.some_ne_zero hns hP0

/-- Exact 6-variable Semaev summation polynomial `S₆(a, b; x₁, x₂, x₃, x₄, x₅, x₆)` defined
directly from the recursive `semaevPolyAux a b 4`. -/
noncomputable def semaevS6 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ x₅ x₆ : R) : R :=
  MvPolynomial.eval ![x₁, x₂, x₃, x₄, x₅, x₆] (semaevPolyAux a b 4)

/-- Symmetry in the first two coordinates propagates inductively to ALL `semaevPolyAux a b (k + 1)`! -/
theorem semaevPolyAux_swap01 {R : Type*} [CommRing R] (a b : R) :
    ∀ (k : ℕ) (xs : Fin (k + 3) → R),
      MvPolynomial.eval (fun i =>
        if i = 0 then xs 1 else if i = 1 then xs 0 else xs i) (semaevPolyAux a b (k + 1)) =
      MvPolynomial.eval xs (semaevPolyAux a b (k + 1))
  | 0, xs => by
    have hv1 : (fun i : Fin 3 => if i = 0 then xs 1 else if i = 1 then xs 0 else xs i) =
        ![xs 1, xs 0, xs 2] := by funext i; fin_cases i <;> rfl
    have hv2 : xs = ![xs 0, xs 1, xs 2] := by funext i; fin_cases i <;> rfl
    rw [hv1, semaevPolyAux_eval_1]
    conv_rhs => rw [hv2]
    rw [semaevPolyAux_eval_1]
    exact (semaevS3_swap12 a b (xs 1) (xs 0) (xs 2)).symm
  | k + 1, xs => by
    let sw : Fin (k + 4) → R := fun i => if i = 0 then xs 1 else if i = 1 then xs 0 else xs i
    change MvPolynomial.eval₂Hom (RingHom.id R) sw (semaevPolyAux a b (k + 2)) =
      MvPolynomial.eval₂Hom (RingHom.id R) xs (semaevPolyAux a b (k + 2))
    rw [semaevPolyAux_eval₂_succ_succ (RingHom.id R) a b k sw,
        semaevPolyAux_eval₂_succ_succ (RingHom.id R) a b k xs]
    have hlast : sw (Fin.last (k + 3)) = xs (Fin.last (k + 3)) := by
      dsimp only [sw]
      have h0 : (Fin.last (k + 3) : Fin (k + 4)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
      have h1 : (Fin.last (k + 3) : Fin (k + 4)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
      simp [h0, h1]
    have hpen : sw (Fin.last (k + 2)).castSucc = xs (Fin.last (k + 2)).castSucc := by
      dsimp only [sw]
      have h0 : ((Fin.last (k + 2)).castSucc : Fin (k + 4)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
      have h1 : ((Fin.last (k + 2)).castSucc : Fin (k + 4)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
      simp [h0, h1]
    rw [hlast, hpen]
    congr 1
    let swPref : Fin (k + 2) → R := fun i => sw i.castSucc.castSucc
    let xsPref : Fin (k + 2) → R := fun i => xs i.castSucc.castSucc
    have hpoly_eq :
        (mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map
          (MvPolynomial.eval₂Hom (RingHom.id R) swPref) =
        (mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map
          (MvPolynomial.eval₂Hom (RingHom.id R) xsPref) := by
      have hev_eq : ∀ pref : Fin (k + 2) → R,
          (mvSplitLast (k + 2) (semaevPolyAux a b (k + 1))).map (MvPolynomial.eval₂Hom (RingHom.id R) pref) =
          MvPolynomial.eval (Fin.snoc (α := fun _ => Polynomial R) (fun i => Polynomial.C (pref i)) Polynomial.X)
            (semaevPolyAux (Polynomial.C a) (Polynomial.C b) (k + 1)) := by
        intro pref
        rw [← semaevPolyAux_map Polynomial.C a b (k + 1), MvPolynomial.eval_map]
        have hcomp : ∀ Q : MvPolynomial (Fin (k + 3)) R,
            (mvSplitLast (k + 2) Q).map (MvPolynomial.eval₂Hom (RingHom.id R) pref) =
            MvPolynomial.eval₂Hom Polynomial.C
              (Fin.snoc (α := fun _ => Polynomial R) (fun i => Polynomial.C (pref i)) Polynomial.X) Q := by
          intro Q
          induction Q using MvPolynomial.induction_on with
          | C r => simp [mvSplitLast]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p j hp =>
            rw [map_mul, Polynomial.map_mul, map_mul, hp]
            congr 1
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp [mvSplitLast, Fin.snoc_last]
            · simp [mvSplitLast, Fin.snoc_castSucc]
        exact hcomp _
      rw [hev_eq swPref, hev_eq xsPref]
      have hsw_snoc :
          Fin.snoc (α := fun _ => Polynomial R) (fun i => Polynomial.C (swPref i)) Polynomial.X =
          (fun j : Fin (k + 3) =>
            if j = 0 then Fin.snoc (α := fun _ => Polynomial R) (fun i => Polynomial.C (xsPref i)) Polynomial.X 1
            else if j = 1 then Fin.snoc (α := fun _ => Polynomial R) (fun i => Polynomial.C (xsPref i)) Polynomial.X 0
            else Fin.snoc (α := fun _ => Polynomial R) (fun i => Polynomial.C (xsPref i)) Polynomial.X j) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · have h0 : (Fin.last (k + 2) : Fin (k + 3)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
          have h1 : (Fin.last (k + 2) : Fin (k + 3)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
          simp [h0, h1, Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
          by_cases hi0 : i.val = 0
          · have hi_eq : i = 0 := Fin.ext hi0
            subst hi_eq
            have hj0 : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := Fin.ext rfl
            have h1eq : (1 : Fin (k + 3)) = (1 : Fin (k + 2)).castSucc := Fin.ext rfl
            simp only [hj0, ↓reduceIte, h1eq, Fin.snoc_castSucc]
            dsimp only [swPref, xsPref, sw]
            have hc0 : (0 : Fin (k + 2)).castSucc.castSucc = (0 : Fin (k + 4)) := Fin.ext rfl
            have hc1 : (1 : Fin (k + 2)).castSucc.castSucc = (1 : Fin (k + 4)) := Fin.ext rfl
            simp only [hc0, ↓reduceIte, hc1]
          · by_cases hi1 : i.val = 1
            · have hi_eq : i = 1 := Fin.ext hi1
              subst hi_eq
              have hj0 : ((1 : Fin (k + 2)).castSucc : Fin (k + 3)) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this
              have hj1 : ((1 : Fin (k + 2)).castSucc : Fin (k + 3)) = 1 := Fin.ext rfl
              have h0eq : (0 : Fin (k + 3)) = (0 : Fin (k + 2)).castSucc := Fin.ext rfl
              have hne10 : (1 : Fin (k + 3)) ≠ 0 := by rw [← hj1]; exact hj0
              simp only [hj1, hne10, ↓reduceIte]
              rw [h0eq, Fin.snoc_castSucc]
              dsimp only [swPref, xsPref, sw]
              have hc1 : ((1 : Fin (k + 2)).castSucc.castSucc : Fin (k + 4)) = 1 := Fin.ext rfl
              have hne10' : (1 : Fin (k + 4)) ≠ 0 := by
                intro h; have := congrArg Fin.val h; simp at this
              have hc00 : (0 : Fin (k + 2)).castSucc.castSucc = (0 : Fin (k + 4)) := Fin.ext rfl
              simp only [hc1, hne10', ↓reduceIte, hc00]
            · have hj0 : i.castSucc ≠ (0 : Fin (k + 3)) := fun h => hi0 (by simpa using congrArg Fin.val h)
              have hj1 : i.castSucc ≠ (1 : Fin (k + 3)) := fun h => hi1 (by simpa using congrArg Fin.val h)
              simp only [hj0, hj1, ↓reduceIte, Fin.snoc_castSucc]
              dsimp only [swPref, xsPref, sw]
              have hc0 : i.castSucc.castSucc ≠ (0 : Fin (k + 4)) := fun h => hi0 (by simpa using congrArg Fin.val h)
              have hc1 : i.castSucc.castSucc ≠ (1 : Fin (k + 4)) := fun h => hi1 (by simpa using congrArg Fin.val h)
              simp only [hc0, hc1, ↓reduceIte]
      rw [hsw_snoc]
      exact semaevPolyAux_swap01 (Polynomial.C a) (Polynomial.C b) k _
    exact hpoly_eq

/-- Symmetry of `semaevS6` in its first two arguments `(x₁, x₂)`. -/
theorem semaevS6_swap12 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ x₅ x₆ : R) :
    semaevS6 a b x₂ x₁ x₃ x₄ x₅ x₆ = semaevS6 a b x₁ x₂ x₃ x₄ x₅ x₆ := by
  unfold semaevS6
  have h := semaevPolyAux_swap01 a b 3 ![x₁, x₂, x₃, x₄, x₅, x₆]
  have hvec : ![x₂, x₁, x₃, x₄, x₅, x₆] =
      (fun i : Fin 6 => if i = 0 then ![x₁, x₂, x₃, x₄, x₅, x₆] 1
        else if i = 1 then ![x₁, x₂, x₃, x₄, x₅, x₆] 0 else ![x₁, x₂, x₃, x₄, x₅, x₆] i) := by
    funext i; fin_cases i <;> rfl
  rw [hvec]; exact h

/-- Explicit univariate degree-16 double-diagonal polynomial for `S₆(a, b; x₁, c₀, Y, x(2R), x_R, x_R)`. -/
noncomputable def semaevS6DoubleDiagPoly {K : Type*} [Field K] (a b x₁ c₀ x_R : K) : K[X] :=
  let x2R := doubleAbscissa a b x_R
  let x4R := doubleAbscissa a b x2R
  Polynomial.C ((-4 * (x_R ^ 3 + a * x_R + b)) ^ 8 * (-4 * (x2R ^ 3 + a * x2R + b)) ^ 4) *
    (semaevS3Poly a b x₁ c₀) ^ 2 *
    (semaevS4Poly a b x₁ c₀ x2R) ^ 2 *
    semaevS4Poly a b x₁ c₀ x4R

/-- **EXACT DOUBLE-DIAGONAL COLLAPSE OF `S₆` (`semaevS6_double_diag_eq`):**
`S₆(a, b; x₁, c₀, y, x(2R), x_R, x_R) = (-4 d_R)⁸ (-4 d_{2R})⁴ · S₃(x₁, c₀, y)² · S₄(x₁, c₀, y, x(2R))² · S₄(x₁, c₀, y, x(4R))`! -/
theorem semaevS6_double_diag_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b x₁ c₀ y x_R : K)
    (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0) :
    semaevS6 a b x₁ c₀ y (doubleAbscissa a b x_R) x_R x_R =
      (semaevS6DoubleDiagPoly a b x₁ c₀ x_R).eval y := by
  let x2R := doubleAbscissa a b x_R
  let x4R := doubleAbscissa a b x2R
  have hvec6 : ![x₁, c₀, y, x2R, x_R, x_R] =
      Fin.snoc (α := fun _ => K) (Fin.snoc (α := fun _ => K) ![x₁, c₀, y, x2R] x_R) x_R := by
    funext i; fin_cases i <;> rfl
  have hvec5 : Fin.snoc (α := fun _ => K) ![x₁, c₀, y, x2R] x2R =
      Fin.snoc (α := fun _ => K) (Fin.snoc (α := fun _ => K) ![x₁, c₀, y] x2R) x2R := by
    funext i; fin_cases i <;> rfl
  have hvec4_4R : Fin.snoc (α := fun _ => K) ![x₁, c₀, y] x4R = ![x₁, c₀, y, x4R] := by
    funext i; fin_cases i <;> rfl
  unfold semaevS6
  rw [hvec6, semaevPolyAux_diag_last_eq h2 a b 2 ![x₁, c₀, y, x2R] x_R hR]
  rw [hvec5, semaevPolyAux_diag_last_eq h2 a b 1 ![x₁, c₀, y] x2R h2R]
  rw [hvec4_4R, semaevPolyAux_eval_1, semaevPolyAux_eval_2, semaevPolyAux_eval_2]
  change (-4 * (x_R ^ 3 + a * x_R + b)) ^ 8 * (semaevS4 a b x₁ c₀ y x2R) ^ 2 *
      ((-4 * (x2R ^ 3 + a * x2R + b)) ^ 4 * (semaevS3 a b x₁ c₀ y) ^ 2 *
        semaevS4 a b x₁ c₀ y x4R) = _
  unfold semaevS6DoubleDiagPoly
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_C,
      semaevS3Poly_eval, semaevS4Poly_eval, semaevS4Poly_eval]
  have hs3 : semaevS3 a b x₁ y c₀ = semaevS3 a b x₁ c₀ y := by unfold semaevS3; ring
  rw [hs3]
  have hring : ∀ (u₁ u₂ u₃ u₄ u₅ : K),
      u₁ * u₂ ^ 2 * (u₃ * u₄ ^ 2 * u₅) = u₁ * u₃ * u₄ ^ 2 * u₂ ^ 2 * u₅ := fun _ _ _ _ _ => by ring
  exact hring _ _ _ _ _

/-- **UNIVERSAL `1 / S₆` PARTIAL-FRACTION EVALUATION-MATRIX FACTOR-RANK LOWER BOUND:**
For ANY field `K` (`2 ≠ 0`), ANY non-2-torsion `c₀`, `x_R`, `x(2R)`, `x(4R)`, and ANY finite sets
`A₁, A₃ ⊆ K` on which `S₆(x₁, c₀, x₃, x(2R), x_R, x_R) ≠ 0`, EVERY factor-rank-`r` decomposition
of the evaluation matrix `(x₁, x₃) ↦ (S₆(x₁, c₀, x₃, x(2R), x_R, x_R))⁻¹` satisfies:
`min (((A₁.card - 5) + 144) / 145) ((A₃.card + 15) / 16) ≤ r`! -/
theorem semaevS6_inv_evalMatrix_factorRank_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0)
    (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    (h4R : (doubleAbscissa a b (doubleAbscissa a b x_R)) ^ 3 +
      a * (doubleAbscissa a b (doubleAbscissa a b x_R)) + b ≠ 0)
    (A₁ A₃ : Finset K)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₃ ∈ A₃,
      semaevS6 a b x₁ c₀ x₃ (doubleAbscissa a b x_R) x_R x_R ≠ 0)
    (r : ℕ)
    (hfac : HasFactorRank (fun (x₁ : {x // x ∈ A₁}) (x₃ : {y // y ∈ A₃}) =>
      (semaevS6 a b x₁.1 c₀ x₃.1 (doubleAbscissa a b x_R) x_R x_R)⁻¹) r) :
    min (((A₁.card - 5) + 144) / 145) ((A₃.card + 15) / 16) ≤ r := by
  classical
  let x2R := doubleAbscissa a b x_R
  let x4R := doubleAbscissa a b x2R
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hc_ne : (-4 * (x_R ^ 3 + a * x_R + b)) ^ 8 * (-4 * (x2R ^ 3 + a * x2R + b)) ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 8 (mul_ne_zero (neg_ne_zero.mpr h4) hR))
      (pow_ne_zero 4 (mul_ne_zero (neg_ne_zero.mpr h4) h2R))
  -- Exclude the ≤ 5 elements of `A₁` where `x₁ = c₀` (≤ 1), `S₃(x₁, c₀, x2R) = 0` (≤ 2), or `S₃(x₁, c₀, x4R) = 0` (≤ 2).
  let S := A₁.filter (fun x₁ => x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0 ∧ semaevS3 a b x₁ c₀ x4R ≠ 0)
  have hS_card : A₁.card - 5 ≤ S.card := by
    let bad1 := A₁.filter (fun x₁ => x₁ = c₀)
    let bad2 := A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ x2R = 0)
    let bad3 := A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ x4R = 0)
    have hbad1_le : bad1.card ≤ 1 :=
      le_trans (Finset.card_le_card (fun x hx => by simp [(Finset.mem_filter.mp hx).2] : bad1 ⊆ {c₀})) (by simp)
    have hbad_s3 : ∀ z : K, z ^ 3 + a * z + b ≠ 0 →
        (A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ z = 0)).card ≤ 2 := by
      intro z hz
      have ⟨hQ_ne, hQ_deg⟩ := semaevS3_poly_ne_zero_of_non2Torsion h2 a b z c₀ hz
      have hsub : (A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ z = 0)).val ≤ (semaevS3Poly a b c₀ z).roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro x hx
        have h0 : semaevS3 a b x c₀ z = 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
        exact (Polynomial.mem_roots hQ_ne).mpr
          (by rw [Polynomial.IsRoot, semaevS3Poly_eval, semaevS3_swap12]; exact h0)
      exact le_trans (Multiset.card_le_card hsub) (le_trans (Polynomial.card_roots' _) hQ_deg)
    have hbad2_le : bad2.card ≤ 2 := hbad_s3 x2R h2R
    have hbad3_le : bad3.card ≤ 2 := hbad_s3 x4R h4R
    have hpart := Finset.card_filter_add_card_filter_not (s := A₁)
      (p := fun x₁ => x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0 ∧ semaevS3 a b x₁ c₀ x4R ≠ 0)
    have hcomp_sub : A₁.filter (fun x₁ => ¬ (x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0 ∧ semaevS3 a b x₁ c₀ x4R ≠ 0)) ⊆
        bad1 ∪ (bad2 ∪ bad3) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hnot⟩
      by_cases hxc : x = c₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hxc⟩)
      · by_cases hs2 : semaevS3 a b x c₀ x2R = 0
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hs2⟩))
        · have hs4 : semaevS3 a b x c₀ x4R = 0 := by
            by_contra hne; exact hnot ⟨hxc, hs2, hne⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, hs4⟩))
    have hcomp_le : (A₁.filter (fun x₁ => ¬ (x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0 ∧ semaevS3 a b x₁ c₀ x4R ≠ 0))).card ≤ 5 :=
      le_trans (Finset.card_le_card hcomp_sub)
        (le_trans (Finset.card_union_le _ _)
          (le_trans (Nat.add_le_add_left (Finset.card_union_le _ _) _) (by omega)))
    have hS_eq : (A₁.filter (fun x₁ => x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0 ∧ semaevS3 a b x₁ c₀ x4R ≠ 0)).card = S.card := rfl
    rw [hS_eq] at hpart; omega
  let P : K → K[X] := fun x₁ => semaevS6DoubleDiagPoly a b x₁ c₀ x_R
  have hdeg16 : ∀ x₁ ∈ S, (P x₁).natDegree = 16 := fun x₁ hx₁ => by
    rcases (Finset.mem_filter.mp hx₁).2 with ⟨hne, hs2ne, hs4ne⟩
    have hd3 : (semaevS3Poly a b x₁ c₀).natDegree = 2 := semaevS3Poly_natDegree a b x₁ c₀ hne
    have h3ne : semaevS3Poly a b x₁ c₀ ≠ 0 := by intro h0; simp [h0] at hd3
    have hd4a : (semaevS4Poly a b x₁ c₀ x2R).natDegree = 4 := semaevS4Poly_natDegree_eq_four a b x₁ c₀ x2R hs2ne
    have h4ane : semaevS4Poly a b x₁ c₀ x2R ≠ 0 := by intro h0; simp [h0] at hd4a
    have hd4b : (semaevS4Poly a b x₁ c₀ x4R).natDegree = 4 := semaevS4Poly_natDegree_eq_four a b x₁ c₀ x4R hs4ne
    have h4bne : semaevS4Poly a b x₁ c₀ x4R ≠ 0 := by intro h0; simp [h0] at hd4b
    have hCne : Polynomial.C ((-4 * (x_R ^ 3 + a * x_R + b)) ^ 8 * (-4 * (x2R ^ 3 + a * x2R + b)) ^ 4) ≠ (0 : K[X]) :=
      Polynomial.C_ne_zero.mpr hc_ne
    have h3sq_ne : (semaevS3Poly a b x₁ c₀) ^ 2 ≠ 0 := pow_ne_zero 2 h3ne
    have h4asq_ne : (semaevS4Poly a b x₁ c₀ x2R) ^ 2 ≠ 0 := pow_ne_zero 2 h4ane
    unfold P semaevS6DoubleDiagPoly
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hCne h3sq_ne) h4asq_ne) h4bne,
        Polynomial.natDegree_mul (mul_ne_zero hCne h3sq_ne) h4asq_ne,
        Polynomial.natDegree_mul hCne h3sq_ne,
        Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        hd3, hd4a, hd4b]
  -- Every irreducible factor `q` divides at most `2 + 4 + 4 = 10` polynomials `P x₂` (`x₂ ∈ S`).
  have hirr_bound : ∀ x₁ ∈ S, ∀ q : K[X], Irreducible q → q ∣ P x₁ →
      (S.filter (fun x₂ => q ∣ P x₂)).card ≤ 10 := by
    intro _ _ q hq _
    have : Fact (Irreducible q) := ⟨hq⟩
    let L := AdjoinRoot q
    let f : K →+* L := AdjoinRoot.of q
    let α : L := AdjoinRoot.root q
    have h2L : (2 : L) ≠ 0 := by
      have hmap : f 2 = (2 : L) := map_ofNat f 2
      rw [← hmap]; intro h0; exact h2 (f.injective (by simpa using h0))
    have hc₀L : (f c₀) ^ 3 + f a * (f c₀) + f b ≠ 0 := by
      have hmap : f (c₀ ^ 3 + a * c₀ + b) = (f c₀) ^ 3 + f a * (f c₀) + f b := by simp
      rw [← hmap]; intro h0; exact hc₀ (f.injective (by simpa using h0))
    have h2RL : (f x2R) ^ 3 + f a * (f x2R) + f b ≠ 0 := by
      have hmap : f (x2R ^ 3 + a * x2R + b) = (f x2R) ^ 3 + f a * (f x2R) + f b := by simp
      rw [← hmap]; intro h0; exact h2R (f.injective (by simpa using h0))
    have h4RL : (f x4R) ^ 3 + f a * (f x4R) + f b ≠ 0 := by
      have hmap : f (x4R ^ 3 + a * x4R + b) = (f x4R) ^ 3 + f a * (f x4R) + f b := by simp
      rw [← hmap]; intro h0; exact h4R (f.injective (by simpa using h0))
    have hcL : f ((-4 * (x_R ^ 3 + a * x_R + b)) ^ 8 * (-4 * (x2R ^ 3 + a * x2R + b)) ^ 4) ≠ 0 := by
      intro h0; exact hc_ne (f.injective (by simpa using h0))
    have ⟨hF3_ne, hF3_deg⟩ := semaevS3_poly_ne_zero_of_non2Torsion h2L (f a) (f b) (f c₀) α hc₀L
    have ⟨hF4a_ne, hF4a_deg⟩ := semaevS4_poly_ne_zero_everywhere h2L (f a) (f b) (f c₀) (f x2R) α hc₀L h2RL
    have ⟨hF4b_ne, hF4b_deg⟩ := semaevS4_poly_ne_zero_everywhere h2L (f a) (f b) (f c₀) (f x4R) α hc₀L h4RL
    let F3 : L[X] := semaevS3Poly (f a) (f b) α (f c₀)
    let F4a : L[X] := semaevS4Poly (f a) (f b) α (f x2R) (f c₀)
    let F4b : L[X] := semaevS4Poly (f a) (f b) α (f x4R) (f c₀)
    let S3hit := S.filter (fun x₂ => F3.eval (f x₂) = 0)
    let S4ahit := S.filter (fun x₂ => F4a.eval (f x₂) = 0)
    let S4bhit := S.filter (fun x₂ => F4b.eval (f x₂) = 0)
    have hcov : S.filter (fun x₂ => q ∣ P x₂) ⊆ S3hit ∪ (S4ahit ∪ S4bhit) := by
      intro x₂ hx₂
      rcases Finset.mem_filter.mp hx₂ with ⟨hx₂S, hqdvd⟩
      have hev0 : (P x₂).eval₂ f α = 0 := by
        obtain ⟨g, hg⟩ := hqdvd
        rw [hg, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
      unfold P semaevS6DoubleDiagPoly at hev0
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
        semaevS3Poly_eval₂, semaevS4Poly_eval₂] at hev0
      rcases mul_eq_zero.mp hev0 with hleft | h4b0
      · rcases mul_eq_zero.mp hleft with hleft2 | h4asq0
        · rcases mul_eq_zero.mp hleft2 with hc0 | h3sq0
          · exact absurd hc0 hcL
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx₂S, ?_⟩)
            rw [semaevS3Poly_eval, semaevS3_swap12]
            exact sq_eq_zero_iff.mp h3sq0
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx₂S, ?_⟩))
          rw [semaevS4Poly_eval, semaevS4_swap12_34]
          exact sq_eq_zero_iff.mp h4asq0
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx₂S, ?_⟩))
        rw [semaevS4Poly_eval, semaevS4_swap12_34]
        exact h4b0
    have hhit_le : ∀ (F : L[X]) (d : ℕ), F ≠ 0 → F.natDegree ≤ d →
        (S.filter (fun x₂ => F.eval (f x₂) = 0)).card ≤ d := by
      intro F d hFne hFdeg
      have hsub : ((S.filter (fun x₂ => F.eval (f x₂) = 0)).image f).val ≤ F.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro z hz
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
        exact (Polynomial.mem_roots hFne).mpr (Finset.mem_filter.mp hx₂).2
      calc (S.filter (fun x₂ => F.eval (f x₂) = 0)).card
          = ((S.filter (fun x₂ => F.eval (f x₂) = 0)).image f).card :=
              (Finset.card_image_of_injective _ f.injective).symm
        _ ≤ F.roots.card := Multiset.card_le_card hsub
        _ ≤ F.natDegree := Polynomial.card_roots' _
        _ ≤ d := hFdeg
    have h1 : S3hit.card ≤ 2 := hhit_le F3 2 hF3_ne hF3_deg
    have h2' : S4ahit.card ≤ 4 := hhit_le F4a 4 hF4a_ne hF4a_deg
    have h3' : S4bhit.card ≤ 4 := hhit_le F4b 4 hF4b_ne hF4b_deg
    exact le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le _ _)
        (le_trans (Nat.add_le_add_left (Finset.card_union_le _ _) _) (by omega)))
  -- Greedy independent set: degree ≤ 16 * (10 - 1) = 144 → |T| ≥ (|S| + 144) / 145.
  have hdeg_noncop : ∀ x₁ ∈ S,
      (S.filter (fun x₂ => x₂ ≠ x₁ ∧ ¬ IsCoprime (P x₁) (P x₂))).card ≤ 144 := fun x₁ hx₁ => by
    have h := normalizedFactors_noncoprime_card_le S P 16 10
      (fun x hx => by rw [hdeg16 x hx]; omega)
      (fun x hx => by rw [hdeg16 x hx])
      hirr_bound x₁ hx₁
    omega
  obtain ⟨T, hTsub, hTcop, hTcard⟩ :=
    greedy_indep_set_card (fun x₁ x₂ => ¬ IsCoprime (P x₁) (P x₂))
      (fun _ _ h hcop => h (IsCoprime.symm hcop)) 144 S hdeg_noncop
  have hT_sub_A₁ : ∀ x : {a // a ∈ T}, x.1 ∈ A₁ := fun x => (Finset.mem_filter.mp (hTsub x.2)).1
  have hfac_T : HasFactorRank (fun (x₁ : {x // x ∈ T}) (x₃ : {y // y ∈ A₃}) =>
      ((P x₁.1).eval x₃.1)⁻¹) r := by
    refine hasFactorRank_congr
      (hasFactorRank_submatrix hfac (fun x : {a // a ∈ T} => ⟨x.1, hT_sub_A₁ x⟩) id) fun x y => ?_
    change (semaevS6 a b x.1 c₀ y.1 x2R x_R x_R)⁻¹ = ((P x.1).eval y.1)⁻¹
    rw [semaevS6_double_diag_eq h2 a b x.1 c₀ y.1 x_R hR h2R]
  have hpf := partial_fraction_factorRank_lb T P 16 (by omega) A₃
    (fun x₁ hx₁ => by rw [hdeg16 x₁ (hTsub hx₁)]; omega)
    (fun x₁ hx₁ => by rw [hdeg16 x₁ (hTsub hx₁)])
    (fun x₁ hx₁ x₂ hx₂ hne => by by_contra hnc; exact hTcop x₁ hx₁ x₂ hx₂ hne hnc)
    (fun x₁ hx₁ y hy => by
      rw [← semaevS6_double_diag_eq h2 a b x₁ c₀ y x_R hR h2R]
      exact hnz x₁ (hT_sub_A₁ ⟨x₁, hx₁⟩) y hy)
    r hfac_T
  have hTlb : ((A₁.card - 5) + 144) / 145 ≤ T.card := by
    have : (A₁.card - 5) ≤ (144 + 1) * T.card := le_trans hS_card hTcard
    omega
  have hmin_eq : (A₃.card + 16 - 1) / 16 = (A₃.card + 15) / 16 := by congr 1
  rw [hmin_eq] at hpf
  exact le_trans (min_le_min hTlb le_rfl) hpf

/-- **Algebraic Border 5-Way CP Tensor Rank `≤ r` Over ANY Commutative Ring `K`:**
`∑ t : Fin r, U₁ i₁ t * U₂ i₂ t * U₃ i₃ t * U₄ i₄ t * U₅ i₅ t = X^e * C(T i₁ i₂ i₃ i₄ i₅) + X^(e+1) * E`. -/
def HasBorderTensorRank5 {K I₁ I₂ I₃ I₄ I₅ : Type*} [CommRing K]
    (T : I₁ → I₂ → I₃ → I₄ → I₅ → K) (r : ℕ) : Prop :=
  ∃ (e : ℕ) (U₁ : I₁ → Fin r → K[X]) (U₂ : I₂ → Fin r → K[X])
    (U₃ : I₃ → Fin r → K[X]) (U₄ : I₄ → Fin r → K[X]) (U₅ : I₅ → Fin r → K[X])
    (E : I₁ → I₂ → I₃ → I₄ → I₅ → K[X]),
    ∀ i₁ i₂ i₃ i₄ i₅,
      ∑ t : Fin r, U₁ i₁ t * U₂ i₂ t * U₃ i₃ t * U₄ i₄ t * U₅ i₅ t =
        Polynomial.X ^ e * Polynomial.C (T i₁ i₂ i₃ i₄ i₅) + Polynomial.X ^ (e + 1) * E i₁ i₂ i₃ i₄ i₅

/-- Fixing modes 2, 4, 5 of a border 5-way CP rank-`r` tensor yields a border factor-rank-`r` slice. -/
theorem borderSlice_modes245_of_hasBorderTensorRank5 {K I₁ I₂ I₃ I₄ I₅ : Type*} [CommRing K]
    {T : I₁ → I₂ → I₃ → I₄ → I₅ → K} {r : ℕ} (hb : HasBorderTensorRank5 T r)
    (j₂ : I₂) (j₄ : I₄) (j₅ : I₅) :
    HasBorderFactorRank (fun i₁ i₃ => T i₁ j₂ i₃ j₄ j₅) r := by
  obtain ⟨e, U₁, U₂, U₃, U₄, U₅, E, hT⟩ := hb
  refine ⟨e, fun i₁ t => U₁ i₁ t * U₂ j₂ t * U₄ j₄ t * U₅ j₅ t, fun t i₃ => U₃ i₃ t,
    fun i₁ i₃ => E i₁ j₂ i₃ j₄ j₅, fun i₁ i₃ => ?_⟩
  have h := hT i₁ j₂ i₃ j₄ j₅
  have hre : (∑ t : Fin r, (U₁ i₁ t * U₂ j₂ t * U₄ j₄ t * U₅ j₅ t) * U₃ i₃ t) =
      ∑ t : Fin r, U₁ i₁ t * U₂ j₂ t * U₃ i₃ t * U₄ j₄ t * U₅ j₅ t :=
    Finset.sum_congr rfl fun t _ => by ring
  rw [hre, h]

private theorem two_ne_zero_p521_s44 : (2 : ZMod p521_p) ≠ 0 := by
  intro h
  have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h
  have hle : p521_p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  unfold p521_p at hle; omega

/-- **HEADLINE 2C — `NIST P-521` `1 / S₆` 5-Way Border CP Tensor Rank `> 2^79` (`k = 87`, ZERO non-2-torsion hypotheses!):** -/
theorem p521_S6_borderTensorRank5_gt_2_pow_79
    (x_R : ZMod p521_p)
    (A₁ A₂ A₃ A₄ A₅ : Finset (ZMod p521_p))
    (hA₁ : 2 ^ 87 ≤ A₁.card) (hA₃ : 2 ^ 87 ≤ A₃.card)
    (c₀ : ZMod p521_p) (hc₀_mem : c₀ ∈ A₂)
    (hx2R_mem : doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R ∈ A₄)
    (hxR_mem : x_R ∈ A₅)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃, ∀ x₄ ∈ A₄, ∀ x₅ ∈ A₅,
      semaevS6 (-3) (p521_b : ZMod p521_p) x₁ x₂ x₃ x₄ x₅ x_R ≠ 0)
    (r : ℕ)
    (hb : HasBorderTensorRank5
      (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) (x₃ : {z // z ∈ A₃})
           (x₄ : {w // w ∈ A₄}) (x₅ : {u // u ∈ A₅}) =>
        (semaevS6 (-3) (p521_b : ZMod p521_p) x₁.1 x₂.1 x₃.1 x₄.1 x₅.1 x_R)⁻¹) r) :
    2 ^ 79 < r := by
  have hslice := borderSlice_modes245_of_hasBorderTensorRank5 hb
    ⟨c₀, hc₀_mem⟩ ⟨doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R, hx2R_mem⟩ ⟨x_R, hxR_mem⟩
  have hexact := hasFactorRank_of_hasBorderFactorRank hslice
  have hlb := semaevS6_inv_evalMatrix_factorRank_lb two_ne_zero_p521_s44
    (-3) (p521_b : ZMod p521_p) c₀ x_R
    (p521_cubic_ne_zero c₀) (p521_cubic_ne_zero x_R)
    (p521_cubic_ne_zero _) (p521_cubic_ne_zero _)
    A₁ A₃ (fun x₁ hx₁ x₃ hx₃ => hnz x₁ hx₁ c₀ hc₀_mem x₃ hx₃ _ hx2R_mem x_R hxR_mem) r hexact
  have hnum : 2 ^ 79 < min (((2 ^ 87 - 5) + 144) / 145) ((2 ^ 87 + 15) / 16) := by decide
  have hmono : min (((2 ^ 87 - 5) + 144) / 145) ((2 ^ 87 + 15) / 16) ≤
      min (((A₁.card - 5) + 144) / 145) ((A₃.card + 15) / 16) := by omega
  exact lt_of_lt_of_le (lt_of_lt_of_le hnum hmono) hlb

private theorem hasFactorRank_inv_image_of_mul_eq_one_s44 {K : Type*} [Field K] [DecidableEq K]
    {α β : Type*} [Fintype α] [Fintype β] (enc₁ : α → K) (enc₂ : β → K)
    (P : K → K → K) {M : Matrix α β K} {r : ℕ}
    (hfac : HasFactorRank M r)
    (hips : ∀ u v, M u v * P (enc₁ u) (enc₂ v) = 1) :
    let S₁ : Finset K := Finset.univ.image enc₁
    let S₂ : Finset K := Finset.univ.image enc₂
    (∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, P x₁ x₂ ≠ 0) ∧
    HasFactorRank (fun (x : {x // x ∈ S₁}) (y : {y // y ∈ S₂}) => (P x.1 y.1)⁻¹) r := by
  classical
  intro S₁ S₂
  refine ⟨?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  · let inv₁ : {x // x ∈ S₁} → α := fun x => Classical.choose (Finset.mem_image.mp x.2)
    let inv₂ : {y // y ∈ S₂} → β := fun y => Classical.choose (Finset.mem_image.mp y.2)
    have hinv₁ : ∀ x, enc₁ (inv₁ x) = x.1 := fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    have hinv₂ : ∀ y, enc₂ (inv₂ y) = y.1 := fun y => (Classical.choose_spec (Finset.mem_image.mp y.2)).2
    refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
    have h1 := hips (inv₁ x) (inv₂ y); rw [hinv₁, hinv₂] at h1
    exact eq_inv_of_mul_eq_one_left h1

/-- **HEADLINE 2D — `NIST P-521` `S₆` (`k = 87`) Multi-Order Sums of `s` Arbitrary-Order Border
`roABP`s `IPS_lin` Floor (Any-Order Single Border `roABP` `> 2^35`; Sum of 2 `> 2^13`):** -/
theorem p521_S6_sum_multiOrder_border_roABP_IPS_lb
    (c₀ x_R : ZMod p521_p) {s : ℕ}
    (ords : Fin s → ((Fin 87 ⊕ Fin 87) ≃ Fin (2 * 87))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin 87 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 87 ⊕ Fin 87 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS6 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j)))
        (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 87 ⊕ Fin 87) s ords W C) :
    min (((2 ^ (87 / 2 ^ s) - 5) + 144) / 145) ((2 ^ (87 / 2 ^ s) + 15) / 16) ≤ ∑ t : Fin s, W t := by
  classical
  let A₀ : Finset (Fin 87 ⊕ Fin 87) := Finset.univ.image Sum.inl
  let B₀ : Finset (Fin 87 ⊕ Fin 87) := Finset.univ.image Sum.inr
  have hA₀ : 87 ≤ A₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hB₀ : 87 ≤ B₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, B, hAsub, hBsub, hAc, hBc, hsep⟩ :=
    simultaneous_multiOrder_cut_separation A₀ B₀ 87 hA₀ hB₀ s ords
  obtain ⟨R, hRborder, hCsum⟩ := hsum
  let patch : ({a // a ∈ A} → Bool) → ({b // b ∈ B} → Bool) → (Fin 87 ⊕ Fin 87 → Bool) :=
    fun u v x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false
  have hfac_each : ∀ t : Fin s, HasFactorRank (fun u v => R t (patch u v)) (W t) := fun t => by
    obtain ⟨_, _, hdir⟩ := hsep t
    exact factorRank_on_separated_subsets
      (anyOrderRoABP_of_anyOrderBorderRoABP (hRborder t)) A B hdir
  let M : Fin s → Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) (ZMod p521_p) :=
    fun t u v => R t (patch u v)
  have hfac_sum : HasFactorRank (fun u v => C (patch u v)) (∑ t : Fin s, W t) := by
    refine hasFactorRank_congr (hasFactorRank_sum_pieces M W hfac_each) fun u v => ?_
    rw [Matrix.sum_apply, hCsum (patch u v)]
  let pad₁ : ({a // a ∈ A} → Bool) → (Fin 87 → Bool) := fun u i =>
    if hA : (Sum.inl i : Fin 87 ⊕ Fin 87) ∈ A then u ⟨Sum.inl i, hA⟩ else false
  let pad₂ : ({b // b ∈ B} → Bool) → (Fin 87 → Bool) := fun v j =>
    if hB : (Sum.inr j : Fin 87 ⊕ Fin 87) ∈ B then v ⟨Sum.inr j, hB⟩ else false
  have hpad₁_inj : Function.Injective pad₁ := by
    intro u₁ u₂ heq; funext ⟨x, hxA⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hAsub hxA)
    simpa [pad₁, hxA] using congrFun heq i
  have hpad₂_inj : Function.Injective pad₂ := by
    intro v₁ v₂ heq; funext ⟨x, hxB⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hBsub hxB)
    simpa [pad₂, hxB] using congrFun heq j
  have hpatch_inl : ∀ u v i, patch u v (Sum.inl i) = pad₁ u i := by
    intro u v i; dsimp only [patch, pad₁]
    by_cases hA : (Sum.inl i : Fin 87 ⊕ Fin 87) ∈ A
    · simp [hA]
    · have hB : (Sum.inl i : Fin 87 ⊕ Fin 87) ∉ B := fun hb => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hBsub hb); exact Sum.inl_ne_inr hj.symm
      simp [hA, hB]
  have hpatch_inr : ∀ u v j, patch u v (Sum.inr j) = pad₂ v j := by
    intro u v j; dsimp only [patch, pad₂]
    have hA : (Sum.inr j : Fin 87 ⊕ Fin 87) ∉ A := fun ha => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hAsub ha); exact Sum.inl_ne_inr hi
    by_cases hB : (Sum.inr j : Fin 87 ⊕ Fin 87) ∈ B <;> simp [hA, hB]
  let P6 : ZMod p521_p → ZMod p521_p → ZMod p521_p := fun x₁ x₃ =>
    semaevS6 (-3) (p521_b : ZMod p521_p) x₁ c₀ x₃ (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R
  have hips' : ∀ u v, C (patch u v) * P6 (enc₁ (pad₁ u)) (enc₂ (pad₂ v)) = 1 := fun u v => by
    simpa only [P6, hpatch_inl, hpatch_inr] using hips (patch u v)
  obtain ⟨hnz, hfac_P⟩ := hasFactorRank_inv_image_of_mul_eq_one_s44
    (fun u => enc₁ (pad₁ u)) (fun v => enc₂ (pad₂ v)) P6 hfac_sum hips'
  have hS1 : 2 ^ (87 / 2 ^ s) ≤ (Finset.univ.image (fun u => enc₁ (pad₁ u))).card := by
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => hpad₁_inj (h1_inj h)), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hAc
  have hS2 : 2 ^ (87 / 2 ^ s) ≤ (Finset.univ.image (fun v => enc₂ (pad₂ v))).card := by
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => hpad₂_inj (h2_inj h)), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hBc
  have hlb := semaevS6_inv_evalMatrix_factorRank_lb two_ne_zero_p521_s44
    (-3) (p521_b : ZMod p521_p) c₀ x_R
    (p521_cubic_ne_zero c₀) (p521_cubic_ne_zero x_R)
    (p521_cubic_ne_zero _) (p521_cubic_ne_zero _) _ _ hnz (∑ t : Fin s, W t) hfac_P
  exact le_trans (min_le_min (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))) hlb

/-- **CONCRETE — `NIST P-521` `S₆` (`k = 87`) Any-Order Border `roABP-IPS` `> 2^35` AND
Sum of 2 Arbitrary-Order Border `roABP`s `> 2^13`:** -/
theorem p521_S6_border_roABP_concrete_floors :
    (∀ (c₀ x_R : ZMod p521_p)
       (ords : Fin 1 → ((Fin 87 ⊕ Fin 87) ≃ Fin (2 * 87))) (W : Fin 1 → ℕ)
       {enc₁ enc₂ : (Fin 87 → Bool) → ZMod p521_p}
       (_h1 : Function.Injective enc₁) (_h2 : Function.Injective enc₂)
       {C : (Fin 87 ⊕ Fin 87 → Bool) → ZMod p521_p},
       IsFunctionalIPSLin
         (fun z => semaevS6 (-3) (p521_b : ZMod p521_p)
           (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j)))
           (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R) C →
       IsSumOfBorderRoABPs (ZMod p521_p) (Fin 87 ⊕ Fin 87) 1 ords W C →
       2 ^ 35 < ∑ t : Fin 1, W t) ∧
    (∀ (c₀ x_R : ZMod p521_p)
       (ords : Fin 2 → ((Fin 87 ⊕ Fin 87) ≃ Fin (2 * 87))) (W : Fin 2 → ℕ)
       {enc₁ enc₂ : (Fin 87 → Bool) → ZMod p521_p}
       (_h1 : Function.Injective enc₁) (_h2 : Function.Injective enc₂)
       {C : (Fin 87 ⊕ Fin 87 → Bool) → ZMod p521_p},
       IsFunctionalIPSLin
         (fun z => semaevS6 (-3) (p521_b : ZMod p521_p)
           (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j)))
           (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R) C →
       IsSumOfBorderRoABPs (ZMod p521_p) (Fin 87 ⊕ Fin 87) 2 ords W C →
       2 ^ 13 < ∑ t : Fin 2, W t) := by
  refine ⟨?_, ?_⟩
  · intro c₀ x_R ords W enc₁ enc₂ h1 h2 C hips hsum
    have hlb := p521_S6_sum_multiOrder_border_roABP_IPS_lb c₀ x_R ords W h1 h2 hips hsum
    have hnum : 2 ^ 35 < min (((2 ^ (87 / 2 ^ 1) - 5) + 144) / 145) ((2 ^ (87 / 2 ^ 1) + 15) / 16) := by decide
    exact lt_of_lt_of_le hnum hlb
  · intro c₀ x_R ords W enc₁ enc₂ h1 h2 C hips hsum
    have hlb := p521_S6_sum_multiOrder_border_roABP_IPS_lb c₀ x_R ords W h1 h2 hips hsum
    have hnum : 2 ^ 13 < min (((2 ^ (87 / 2 ^ 2) - 5) + 144) / 145) ((2 ^ (87 / 2 ^ 2) + 15) / 16) := by decide
    exact lt_of_lt_of_le hnum hlb

/-- **HEADLINE 2E — `NIST P-521` `S₆` (`3 × 87` bits) 3-Block Unrestricted Algebraic Formula
Leaf-Size Floor `> 239` (ZERO depth, ZERO multilinearity, ZERO homogeneity, ZERO non-2-torsion hypotheses!):** -/
theorem p521_S6_multiBlock_formula_leafSize_gt_239
    (x_R : ZMod p521_p)
    (enc : Fin 3 → (Fin 87 → Bool) → ZMod p521_p)
    (hinj : ∀ j : Fin 3, Function.Injective (enc j))
    (F : ArithFormula (ZMod p521_p) (Fin 3 × Fin 87))
    (hips : IsFunctionalIPSLin
      (fun z => semaevS6 (-3) (p521_b : ZMod p521_p)
        (enc 0 (fun i => z (0, i)))
        (enc 1 (fun i => z (1, i)))
        (enc 2 (fun i => z (2, i)))
        (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R)
      F.eval) :
    239 < F.leafSize := by
  classical
  let B : Fin 3 → Finset (Fin 3 × Fin 87) := fun j => Finset.univ.filter (fun p => p.1 = j)
  let zeroVec : Fin 87 → Bool := fun _ => false
  have hdisj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hslice_fac : ∀ (j j' : Fin 3), j ≠ j' →
      HasFactorRank
        (fun (u v : Fin 87 → Bool) =>
          F.eval (fun p => if p.1 = j then u p.2 else if p.1 = j' then v p.2 else zeroVec p.2))
        (2 ^ formulaBlockLeaves (B j) F) := by
    intro j j' hne
    have hblock_raw := hasSpanWithOne_to_factorRank (arithFormula_block_hasSpanWithOne (B j) F)
    have hpow_eq : 2 ^ formulaBlockLeaves (B j) F - 1 + 1 = 2 ^ formulaBlockLeaves (B j) F :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
    have hblock : HasFactorRank (fun u v => F.eval (mergeBlock (B j) u v))
        (2 ^ formulaBlockLeaves (B j) F) := hpow_eq ▸ hblock_raw
    let embL : (Fin 87 → Bool) → ({p : Fin 3 × Fin 87 // p ∈ B j} → Bool) := fun u p => u p.1.2
    let embR : (Fin 87 → Bool) → ({p : Fin 3 × Fin 87 // p ∉ B j} → Bool) :=
      fun v p => if p.1.1 = j' then v p.1.2 else zeroVec p.1.2
    refine hasFactorRank_congr (hasFactorRank_submatrix hblock embL embR) fun u v => ?_
    dsimp only [Matrix.submatrix, Matrix.of_apply]
    congr 1; funext p
    dsimp only [mergeBlock, embL, embR, B]
    by_cases hpj : p.1 = j
    · have hmem : p ∈ Finset.univ.filter (fun q : Fin 3 × Fin 87 => q.1 = j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpj⟩
      simp [hmem, hpj]
    · have hnmem : p ∉ Finset.univ.filter (fun q : Fin 3 × Fin 87 => q.1 = j) :=
        fun h => hpj (Finset.mem_filter.mp h).2
      simp [hnmem, hpj]
  have hcard_enc : ∀ j : Fin 3, (Finset.univ.image (enc j)).card = 2 ^ 87 := fun j => by
    rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  have hrank_of_eq : ∀ (j j' : Fin 3) (hne : j ≠ j') (c₀ : ZMod p521_p),
      (∀ u v, F.eval (fun p => if p.1 = j then u p.2 else if p.1 = j' then v p.2 else zeroVec p.2) *
        semaevS6 (-3) (p521_b : ZMod p521_p) (enc j u) c₀ (enc j' v)
          (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R = 1) →
      min (((2 ^ 87 - 5) + 144) / 145) ((2 ^ 87 + 15) / 16) ≤ 2 ^ formulaBlockLeaves (B j) F := by
    intro j j' hne c₀ hslice
    obtain ⟨hnz, hfac⟩ := hasFactorRank_inv_image_of_mul_eq_one_s44 (enc j) (enc j')
      (fun x₁ x₃ => semaevS6 (-3) (p521_b : ZMod p521_p) x₁ c₀ x₃
        (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R)
      (hslice_fac j j' hne) hslice
    have hlb := semaevS6_inv_evalMatrix_factorRank_lb two_ne_zero_p521_s44
      (-3) (p521_b : ZMod p521_p) c₀ x_R
      (p521_cubic_ne_zero c₀) (p521_cubic_ne_zero x_R)
      (p521_cubic_ne_zero _) (p521_cubic_ne_zero _) _ _ hnz _ hfac
    rwa [hcard_enc j, hcard_enc j'] at hlb
  have hrank_of_eq_T : ∀ (j j' : Fin 3) (hne : j ≠ j') (c₀ : ZMod p521_p),
      (∀ u v, F.eval (fun p => if p.1 = j then u p.2 else if p.1 = j' then v p.2 else zeroVec p.2) *
        semaevS6 (-3) (p521_b : ZMod p521_p) (enc j' v) c₀ (enc j u)
          (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R = 1) →
      min (((2 ^ 87 - 5) + 144) / 145) ((2 ^ 87 + 15) / 16) ≤ 2 ^ formulaBlockLeaves (B j) F := by
    intro j j' hne c₀ hslice
    obtain ⟨hnz, hfac⟩ := hasFactorRank_inv_image_of_mul_eq_one_s44 (enc j') (enc j)
      (fun x₁ x₃ => semaevS6 (-3) (p521_b : ZMod p521_p) x₁ c₀ x₃
        (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R)
      (hasFactorRank_transpose (hslice_fac j j' hne)) (fun v u => hslice u v)
    have hlb := semaevS6_inv_evalMatrix_factorRank_lb two_ne_zero_p521_s44
      (-3) (p521_b : ZMod p521_p) c₀ x_R
      (p521_cubic_ne_zero c₀) (p521_cubic_ne_zero x_R)
      (p521_cubic_ne_zero _) (p521_cubic_ne_zero _) _ _ hnz _ hfac
    rwa [hcard_enc j', hcard_enc j] at hlb
  have hL : ∀ j : Fin 3,
      min (((2 ^ 87 - 5) + 144) / 145) ((2 ^ 87 + 15) / 16) ≤ 2 ^ formulaBlockLeaves (B j) F := by
    intro j; fin_cases j
    · refine hrank_of_eq 0 2 (by decide) (enc 1 zeroVec) fun u v => ?_
      simpa [zeroVec] using hips (fun p => if p.1 = 0 then u p.2 else if p.1 = 2 then v p.2 else zeroVec p.2)
    · refine hrank_of_eq 1 2 (by decide) (enc 0 zeroVec) fun u v => ?_
      have h := hips (fun p => if p.1 = 1 then u p.2 else if p.1 = 2 then v p.2 else zeroVec p.2)
      simp only [Fin.reduceEq, ↓reduceIte] at h
      rwa [semaevS6_swap12]
    · refine hrank_of_eq_T 2 0 (by decide) (enc 1 zeroVec) fun u v => ?_
      simpa [zeroVec] using hips (fun p => if p.1 = 2 then u p.2 else if p.1 = 0 then v p.2 else zeroVec p.2)
  have hnum : 2 ^ 79 < min (((2 ^ 87 - 5) + 144) / 145) ((2 ^ 87 + 15) / 16) := by decide
  have hge80 : ∀ j : Fin 3, 80 ≤ formulaBlockLeaves (B j) F := fun j => by
    by_contra hlt
    have hpow : 2 ^ formulaBlockLeaves (B j) F ≤ 2 ^ 79 := Nat.pow_le_pow_right (by omega) (by omega)
    have hj := hL j; omega
  have hsum_le := formula_sum_blockLeaves_le_leafSize B hdisj F
  have h3 : 240 ≤ ∑ j : Fin 3, formulaBlockLeaves (B j) F := by
    calc 240 = ∑ _j : Fin 3, 80 := by decide
      _ ≤ ∑ j : Fin 3, formulaBlockLeaves (B j) F := Finset.sum_le_sum fun j _ => hge80 j
  omega

/-! ## Section 3 — All-Extension-Degree Diem / Gaudry / Weil-Restriction Smoothness & Macaulay Cost Rigidity (`NIST P-521` vs `secp256k1`) -/

/-- **HEADLINE 3A — Prime-Field Weil-Restriction & Subfield-Descent Impossibility on `NIST P-521`:**
Because `p521_p = 2^521 - 1` is a Mersenne prime:
1. `ZMod p521_p` has ZERO proper subfields (`∀ K : Subfield (ZMod p521_p), K = ⊤`),
2. `p521_p ≠ q ^ m` for EVERY `q ≥ 2, m ≥ 2` (ruling out Diem / Joux–Vitse / GHS extension-field
   Weil restriction over `𝔽_{q^m}`!), AND
3. Any nonzero univariate polynomial vanishing on a factor base `S ⊆ ZMod p521_p` has `deg ≥ |S|`
   (and any multivariate polynomial vanishing on a grid `∏ A_i` with `deg_i < |A_i|` is `0`),
   forcing full bit/radix decomposition in prime-field index calculus! -/
theorem p521_weil_restriction_and_factorBase_rigidity :
    (∀ K : Subfield (ZMod p521_p), K = ⊤) ∧
    (∀ q m : ℕ, 2 ≤ q → 2 ≤ m → q ^ m ≠ p521_p) ∧
    (∀ (S : Finset (ZMod p521_p)) (g : Polynomial (ZMod p521_p)),
      g ≠ 0 → (∀ x ∈ S, g.eval x = 0) → S.card ≤ g.natDegree) ∧
    (∀ (m : ℕ) (A : Fin m → Finset (ZMod p521_p)) (P : MvPolynomial (Fin m) (ZMod p521_p)),
      (∀ i : Fin m, P.degreeOf i < (A i).card) →
      (∀ x : Fin m → ZMod p521_p, (∀ i : Fin m, x i ∈ A i) → MvPolynomial.eval x P = 0) →
      P = 0) :=
  ⟨p521_ghs_weil_descent_impossible.1, p521_ghs_weil_descent_impossible.2,
   primeField_factorBase_min_degree.1, primeField_factorBase_min_degree.2⟩

/-- The signed pool `{0} ∪ F ∪ (-F)` of a factor base `F` in an additive abelian group `G`. -/
def signedPool {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G) : Finset G :=
  insert 0 (F ∪ F.image Neg.neg)

/-- The set of all `m`-fold signed sums `∑_{i < m} ±P_i` (allowing up to `m` elements of `F`,
padded with `0`) in an additive abelian group `G`. -/
def signedSumset {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G) (m : ℕ) : Finset G :=
  (Finset.univ : Finset (Sym (signedPool F) m)).image (fun s => (s.val.map Subtype.val).sum)

/-- Every `m`-term signed sum of points in `F` lies in `signedSumset F m`. -/
theorem signed_sum_mem_signedSumset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (m : ℕ) (P : Fin m → G) (hP : ∀ i, P i ∈ F) (ε : Fin m → Bool) :
    (∑ i : Fin m, if ε i then P i else -P i) ∈ signedSumset F m := by
  let f : Fin m → signedPool F := fun i =>
    ⟨if ε i then P i else -P i, by
      dsimp only [signedPool]
      apply Finset.mem_insert_of_mem
      cases ε i
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hP i))
      · exact Finset.mem_union_left _ (hP i)⟩
  let s : Sym (signedPool F) m :=
    ⟨Multiset.ofList (List.ofFn f), by simp⟩
  rw [signedSumset, Finset.mem_image]
  refine ⟨s, Finset.mem_univ s, ?_⟩
  change ((Multiset.ofList (List.ofFn f)).map Subtype.val).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **Exact Stars-and-Bars Smooth-Target Cardinality Bound (`signedSumset_card_le`):**
In ANY abelian group `G` and for EVERY factor base `F` of size `B = F.card` and EVERY `m : ℕ`,
the set of `m`-decomposable targets has cardinality at most `Nat.choose (2 * B + m) m`! -/
theorem signedSumset_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F : Finset G) (m : ℕ) :
    (signedSumset F m).card ≤ Nat.choose (2 * F.card + m) m := by
  have hpool_pos : 1 ≤ (signedPool F).card :=
    Finset.one_le_card.mpr ⟨0, Finset.mem_insert_self 0 _⟩
  have hpool_le : (signedPool F).card ≤ 2 * F.card + 1 := by
    unfold signedPool
    calc (insert (0 : G) (F ∪ F.image Neg.neg)).card
        ≤ (F ∪ F.image Neg.neg).card + 1 := Finset.card_insert_le _ _
      _ ≤ (F.card + (F.image Neg.neg).card) + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (F.card + F.card) + 1 := Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) 1
      _ = 2 * F.card + 1 := by omega
  calc (signedSumset F m).card
      ≤ (Finset.univ : Finset (Sym (signedPool F) m)).card := Finset.card_image_le
    _ = Fintype.card (Sym (signedPool F) m) := Finset.card_univ
    _ = Nat.choose (Fintype.card (signedPool F) + m - 1) m := Sym.card_sym_eq_choose m
    _ = Nat.choose ((signedPool F).card + m - 1) m := by rw [Fintype.card_coe]
    _ ≤ Nat.choose (2 * F.card + m) m := Nat.choose_le_choose m (by omega)

/-- **Exact Combinatorial Monotonicity (`choose_two_mul_add_div_mono`):**
For every `m ≥ 2` and `1 ≤ B ≤ B₀`, the average per-relation smooth-hit ratio `C(2B+m, m) / B`
is non-decreasing in `B`: `B₀ * C(2B + m, m) ≤ B * C(2B₀ + m, m)`! -/
theorem choose_two_mul_add_div_mono {m : ℕ} (hm : 2 ≤ m) :
    ∀ {B B₀ : ℕ}, 1 ≤ B → B ≤ B₀ →
      B₀ * Nat.choose (2 * B + m) m ≤ B * Nat.choose (2 * B₀ + m) m := by
  have hstep : ∀ B : ℕ, 1 ≤ B →
      (B + 1) * Nat.choose (2 * B + m) m ≤ B * Nat.choose (2 * (B + 1) + m) m := by
    intro B hB
    -- Multiply both sides by `(2B + 2) * (2B + 1)` and apply `Nat.choose_succ_right_eq` twice!
    have h1 : Nat.choose (2 * B + m + 1) m * (2 * B + 1) =
        (2 * B + m + 1) * Nat.choose (2 * B + m) m := by
      have hid := Nat.choose_mul_succ_eq (2 * B + m) m
      rw [show 2 * B + m + 1 - m = 2 * B + 1 by omega] at hid
      rw [Nat.mul_comm (2 * B + m + 1)]; exact hid.symm
    have h2 : Nat.choose (2 * B + m + 2) m * (2 * B + 2) =
        (2 * B + m + 2) * Nat.choose (2 * B + m + 1) m := by
      have hid := Nat.choose_mul_succ_eq (2 * B + m + 1) m
      rw [show 2 * B + m + 1 + 1 - m = 2 * B + 2 by omega] at hid
      rw [Nat.mul_comm (2 * B + m + 2)]; exact hid.symm
    have hpos : 0 < (2 * B + 1) * (2 * B + 2) := by positivity
    apply Nat.le_of_mul_le_mul_right _ hpos
    have hR : B * Nat.choose (2 * (B + 1) + m) m * ((2 * B + 1) * (2 * B + 2)) =
        B * (2 * B + m + 2) * (2 * B + m + 1) * Nat.choose (2 * B + m) m := by
      rw [show 2 * (B + 1) + m = 2 * B + m + 2 by omega]
      calc B * Nat.choose (2 * B + m + 2) m * ((2 * B + 1) * (2 * B + 2))
          = B * (Nat.choose (2 * B + m + 2) m * (2 * B + 2)) * (2 * B + 1) := by ring
        _ = B * ((2 * B + m + 2) * Nat.choose (2 * B + m + 1) m) * (2 * B + 1) := by rw [h2]
        _ = B * (2 * B + m + 2) * (Nat.choose (2 * B + m + 1) m * (2 * B + 1)) := by ring
        _ = B * (2 * B + m + 2) * ((2 * B + m + 1) * Nat.choose (2 * B + m) m) := by rw [h1]
        _ = B * (2 * B + m + 2) * (2 * B + m + 1) * Nat.choose (2 * B + m) m := by ring
    have hL : (B + 1) * Nat.choose (2 * B + m) m * ((2 * B + 1) * (2 * B + 2)) =
        (B + 1) * (2 * B + 1) * (2 * B + 2) * Nat.choose (2 * B + m) m := by ring
    rw [hL, hR]
    refine Nat.mul_le_mul_right _ ?_
    -- Since `m ≥ 2`, `B * (2B + m + 2) * (2B + m + 1) ≥ B * (2B + 4) * (2B + 3) ≥ (B + 1) * (2B + 1) * (2B + 2)`!
    have hcmp : (B + 1) * (2 * B + 1) * (2 * B + 2) ≤ B * (2 * B + 4) * (2 * B + 3) := by nlinarith
    have hm1 : 2 * B + 4 ≤ 2 * B + m + 2 := by omega
    have hm2 : 2 * B + 3 ≤ 2 * B + m + 1 := by omega
    exact le_trans hcmp (Nat.mul_le_mul (Nat.mul_le_mul_left B hm1) hm2)
  intro B B₀ hB hle
  induction B₀ with
  | zero => omega
  | succ B₀ ih =>
    by_cases heq : B = B₀ + 1
    · subst heq; exact le_rfl
    · have hle' : B ≤ B₀ := by omega
      have hB₀ : 1 ≤ B₀ := by omega
      have h1 := ih hle'
      have h2 := hstep B₀ hB₀
      -- `B₀ * ((B₀ + 1) * C(2B + m, m)) = (B₀ + 1) * (B₀ * C(2B + m, m)) ≤ (B₀ + 1) * (B * C(2B₀ + m, m)) = B * ((B₀ + 1) * C(2B₀ + m, m)) ≤ B * (B₀ * C(2(B₀+1) + m, m))`!
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B₀)
      calc B₀ * ((B₀ + 1) * Nat.choose (2 * B + m) m)
          = (B₀ + 1) * (B₀ * Nat.choose (2 * B + m) m) := by ring
        _ ≤ (B₀ + 1) * (B * Nat.choose (2 * B₀ + m) m) := Nat.mul_le_mul_left _ h1
        _ = B * ((B₀ + 1) * Nat.choose (2 * B₀ + m) m) := by ring
        _ ≤ B * (B₀ * Nat.choose (2 * (B₀ + 1) + m) m) := Nat.mul_le_mul_left _ h2
        _ = B₀ * (B * Nat.choose (2 * (B₀ + 1) + m) m) := by ring

/-- **Universal All-`B` Free-Oracle Gaudry Index-Calculus Threshold Lemma (`gaudry_freeOracle_threshold_lb`):**
For ANY group order `n`, ANY decomposition degree `m ≥ 2`, ANY factor-base size `B ≥ 1`, and ANY
total work `W` satisfying BOTH:
1. Relation-collection smoothness cost: `B * n ≤ W * Nat.choose (2 * B + m) m` (collecting `B`
   relations when at most `C(2B+m, m) / n` of targets are `m`-decomposable), AND
2. Sparse linear-algebra cost: `B ^ 2 ≤ W`,
if a threshold `B₀ ≥ 1` satisfies `W_lb < B₀ ^ 2` AND `W_lb * (2 * B₀ + m).descFactorial m < m! * B₀ * n`,
then **`W_lb < W`** for **EVERY** factor-base size `B ≥ 1`! -/
theorem gaudry_freeOracle_threshold_lb {n m B W B₀ W_lb : ℕ}
    (hm : 2 ≤ m) (hB : 1 ≤ B) (hB₀ : 1 ≤ B₀)
    (hrel : B * n ≤ W * Nat.choose (2 * B + m) m)
    (hla : B ^ 2 ≤ W)
    (h_la_lb : W_lb < B₀ ^ 2)
    (h_rel_lb : W_lb * (2 * B₀ + m).descFactorial m < m.factorial * B₀ * n) :
    W_lb < W := by
  by_cases hle : B ≤ B₀
  · -- Small factor base (`1 ≤ B ≤ B₀`): relation-collection bottleneck!
    have hmono := choose_two_mul_add_div_mono hm hB hle
    have hchoose_pos : 0 < Nat.choose (2 * B₀ + m) m := Nat.choose_pos (by omega)
    have hfac_pos : 0 < m.factorial := Nat.factorial_pos m
    -- From `h_rel_lb`: `W_lb * C(2B₀ + m, m) < B₀ * n`
    have hlt_choose : W_lb * Nat.choose (2 * B₀ + m) m < B₀ * n := by
      apply Nat.lt_of_mul_lt_mul_left (a := m.factorial)
      calc m.factorial * (W_lb * Nat.choose (2 * B₀ + m) m)
          = W_lb * (m.factorial * Nat.choose (2 * B₀ + m) m) := by ring
        _ = W_lb * (2 * B₀ + m).descFactorial m := by rw [← Nat.descFactorial_eq_factorial_mul_choose]
        _ < m.factorial * B₀ * n := h_rel_lb
        _ = m.factorial * (B₀ * n) := by ring
    -- Scale by `B`: `W_lb * (B * C(2B₀ + m, m)) < B * (B₀ * n) = B₀ * (B * n) ≤ W * (B₀ * C(2B + m, m)) ≤ W * (B * C(2B₀ + m, m))`!
    have hB_pos : 0 < B := by omega
    apply Nat.lt_of_mul_lt_mul_right (a := B * Nat.choose (2 * B₀ + m) m)
    calc W_lb * (B * Nat.choose (2 * B₀ + m) m)
        = B * (W_lb * Nat.choose (2 * B₀ + m) m) := by ring
      _ < B * (B₀ * n) := Nat.mul_lt_mul_of_pos_left hlt_choose hB_pos
      _ = B₀ * (B * n) := by ring
      _ ≤ B₀ * (W * Nat.choose (2 * B + m) m) := Nat.mul_le_mul_left B₀ hrel
      _ = W * (B₀ * Nat.choose (2 * B + m) m) := by ring
      _ ≤ W * (B * Nat.choose (2 * B₀ + m) m) := Nat.mul_le_mul_left W hmono
  · -- Large factor base (`B₀ < B`): sparse linear-algebra bottleneck `B² > B₀² > W_lb`!
    have hlt : B₀ < B := by omega
    have hsq : B₀ ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact lt_of_lt_of_le (lt_of_lt_of_le h_la_lb hsq) hla

/-- **HEADLINE 3B — Concrete Free-Oracle Gaudry Index-Calculus Floors on Literal `NIST P-521` (`m = 2..10`, ALL `B ≥ 1`):**
Even with a zero-cost `O(1)` Semaev Gröbner oracle, for EVERY factor-base size `B ≥ 1`:
- `m = 2`: `W > 2^346`  (`> 2^260`, strictly worse than Pollard rho!)
- `m = 3`: `W > 2^259`  (never beats Pollard rho!)
- `m = 4`: `W > 2^208`, `m = 5`: `W > 2^173`, `m = 6`: `W > 2^149`,
- `m = 7`: `W > 2^131`, `m = 8`: `W > 2^117`, `m = 9`: `W > 2^105`, `m = 10`: `W > 2^96`! -/
theorem p521_gaudry_freeOracle_floors :
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 2) 2 → B ^ 2 ≤ W → 2 ^ 346 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 3) 3 → B ^ 2 ≤ W → 2 ^ 259 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 4) 4 → B ^ 2 ≤ W → 2 ^ 208 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 5) 5 → B ^ 2 ≤ W → 2 ^ 173 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 6) 6 → B ^ 2 ≤ W → 2 ^ 149 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 7) 7 → B ^ 2 ≤ W → 2 ^ 131 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 8) 8 → B ^ 2 ≤ W → 2 ^ 117 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 9) 9 → B ^ 2 ≤ W → 2 ^ 105 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * p521_n ≤ W * Nat.choose (2 * B + 10) 10 → B ^ 2 ≤ W → 2 ^ 96 < W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 5 * 2 ^ 171) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 127) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 5 * 2 ^ 102) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 84) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 72) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 63) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 3 * 2 ^ 57) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 50) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 5 * 2 ^ 46) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)

/-- **HEADLINE 3C — Concrete `secp256k1` Free-Oracle Gaudry Contrast (`m = 2..7`, ALL `B ≥ 1`):**
Quantifies the exact ~2× bit-margin of `NIST P-521` over Bitcoin's `secp256k1` across every `m`:
- `m = 2`: `> 2^169` (`P-521`: `> 2^346`), `m = 3`: `> 2^127` (`P-521`: `> 2^259`),
- `m = 4`: `> 2^102` (`P-521`: `> 2^208`), `m = 5`: `> 2^85` (`P-521`: `> 2^173`),
- `m = 6`: `> 2^73` (`P-521`: `> 2^149`), `m = 7`: `> 2^65` (`P-521`: `> 2^131`). -/
theorem secp256k1_gaudry_freeOracle_contrast :
    (∀ B W : ℕ, 1 ≤ B → B * Secp256k1.n ≤ W * Nat.choose (2 * B + 2) 2 → B ^ 2 ≤ W → 2 ^ 169 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * Secp256k1.n ≤ W * Nat.choose (2 * B + 3) 3 → B ^ 2 ≤ W → 2 ^ 127 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * Secp256k1.n ≤ W * Nat.choose (2 * B + 4) 4 → B ^ 2 ≤ W → 2 ^ 102 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * Secp256k1.n ≤ W * Nat.choose (2 * B + 5) 5 → B ^ 2 ≤ W → 2 ^ 85 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * Secp256k1.n ≤ W * Nat.choose (2 * B + 6) 6 → B ^ 2 ≤ W → 2 ^ 73 < W) ∧
    (∀ B W : ℕ, 1 ≤ B → B * Secp256k1.n ≤ W * Nat.choose (2 * B + 7) 7 → B ^ 2 ≤ W → 2 ^ 65 < W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 82) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 61) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 5 * 2 ^ 49) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 40) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 7 * 2 ^ 34) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)
  · intro B W hB hrel hla
    exact gaudry_freeOracle_threshold_lb (B₀ := 3 * 2 ^ 31) (by decide) hB (by decide) hrel hla
      (by decide) (by decide)

/-- Number of monomials of degree `≤ D` in `v` variables (Macaulay-matrix column dimension
`C(v + D, D) = C(v + D, v)`). -/
def macaulayCols (v D : ℕ) : ℕ :=
  Nat.choose (v + D) D

/-- Monotonicity of `macaulayCols v D = C(v + D, v)` in both `v` and `D`. -/
theorem macaulayCols_mono {v₁ v₂ D₁ D₂ : ℕ} (hv : v₁ ≤ v₂) (hD : D₁ ≤ D₂) :
    macaulayCols v₁ D₁ ≤ macaulayCols v₂ D₂ := by
  unfold macaulayCols
  have hstepD : Nat.choose (v₁ + D₁) D₁ ≤ Nat.choose (v₁ + D₂) D₂ := by
    rw [← Nat.choose_symm (by omega : D₁ ≤ v₁ + D₁), show v₁ + D₁ - D₁ = v₁ by omega,
        ← Nat.choose_symm (by omega : D₂ ≤ v₁ + D₂), show v₁ + D₂ - D₂ = v₁ by omega]
    exact Nat.choose_le_choose v₁ (by omega)
  exact le_trans hstepD (Nat.choose_le_choose D₂ (by omega))

/-- **HEADLINE 3D — ALL-`m` (`∀ m ≥ 2`), ALL-`B` (`∀ B ≥ 1`) COMBINED GAUDRY + SEMAEV MACAULAY
EXPONENTIAL DOUBLE-WALL ON LITERAL `NIST P-521`:**
For **EVERY** decomposition parameter `m ≥ 2` (unbounded `m`!) and **EVERY** factor-base size `B ≥ 1`,
combining the free-oracle relation/LA cost `W` with the degree-`totalDeg(S_{m+1}) = m · 2^{m-1}`
Macaulay column dimension `M_m = macaulayCols m (m * 2^(m-1))` (using our Section 1 exact total degree
`(m + 1 - 1) * 2^(m + 1 - 2) = m * 2^(m-1)`!):
1. **Linear-in-Macaulay double wall (`∀ m ≥ 2, ∀ B ≥ 1`):**
   `2 ^ 101 < max W (macaulayCols m (m * 2 ^ (m - 1)))`!
   (For `m ≤ 9`, `W > 2^105`; for `m ≥ 10`, `M_m ≥ M_10 = C(5130, 10) > 2^101`!)
2. **Quadratic-in-Macaulay double wall (`∀ m ≥ 2, ∀ B ≥ 1`):**
   `2 ^ 129 < max W (macaulayCols m (m * 2 ^ (m - 1)) ^ 2)`!
   (For `m ≤ 7`, `W > 2^131`; for `m ≥ 8`, `M_m² ≥ M_8² = C(1032, 8)² > 2^129`!) -/
theorem p521_all_m_gaudry_macaulay_exponential_floor
    (m B W : ℕ) (hm : 2 ≤ m) (hB : 1 ≤ B)
    (hrel : B * p521_n ≤ W * Nat.choose (2 * B + m) m) (hla : B ^ 2 ≤ W) :
    2 ^ 101 < max W (macaulayCols m (m * 2 ^ (m - 1))) ∧
    2 ^ 129 < max W (macaulayCols m (m * 2 ^ (m - 1)) ^ 2) := by
  have hF := p521_gaudry_freeOracle_floors
  have h101 : 2 ^ 101 < max W (macaulayCols m (m * 2 ^ (m - 1))) := by
    by_cases hm9 : m ≤ 9
    · have hW : 2 ^ 101 < W := by
        interval_cases m
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 346) (hF.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 259) (hF.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 208) (hF.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 173) (hF.2.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 149) (hF.2.2.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 131) (hF.2.2.2.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 117) (hF.2.2.2.2.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 101 < 2 ^ 105) (hF.2.2.2.2.2.2.2.1 B W hB hrel hla)
      exact lt_of_lt_of_le hW (le_max_left _ _)
    · have hm10 : 10 ≤ m := by omega
      have hD10 : 10 * 2 ^ 9 ≤ m * 2 ^ (m - 1) :=
        Nat.mul_le_mul hm10 (Nat.pow_le_pow_right (by omega) (by omega))
      have hmono := macaulayCols_mono hm10 hD10
      have hM10 : 2 ^ 101 < macaulayCols 10 (10 * 2 ^ 9) := by
        unfold macaulayCols
        rw [show 10 + 10 * 2 ^ 9 = 5130 by decide, show 10 * 2 ^ 9 = 5120 by decide,
            ← Nat.choose_symm (by decide : 5120 ≤ 5130), show 5130 - 5120 = 10 by decide]
        exact lt_choose_of_mul_lt_descFactorial_loc (by decide)
      exact lt_of_lt_of_le (lt_of_lt_of_le hM10 hmono) (le_max_right _ _)
  have h129 : 2 ^ 129 < max W (macaulayCols m (m * 2 ^ (m - 1)) ^ 2) := by
    by_cases hm7 : m ≤ 7
    · have hW : 2 ^ 129 < W := by
        interval_cases m
        · exact lt_trans (by decide : 2 ^ 129 < 2 ^ 346) (hF.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 129 < 2 ^ 259) (hF.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 129 < 2 ^ 208) (hF.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 129 < 2 ^ 173) (hF.2.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 129 < 2 ^ 149) (hF.2.2.2.2.1 B W hB hrel hla)
        · exact lt_trans (by decide : 2 ^ 129 < 2 ^ 131) (hF.2.2.2.2.2.1 B W hB hrel hla)
      exact lt_of_lt_of_le hW (le_max_left _ _)
    · have hm8 : 8 ≤ m := by omega
      have hD8 : 8 * 2 ^ 7 ≤ m * 2 ^ (m - 1) :=
        Nat.mul_le_mul hm8 (Nat.pow_le_pow_right (by omega) (by omega))
      have hmono := Nat.pow_le_pow_left (macaulayCols_mono hm8 hD8) 2
      have hM8 : macaulayCols 8 (8 * 2 ^ 7) = 31053118674088663425 := by
        unfold macaulayCols
        rw [show 8 + 8 * 2 ^ 7 = 1032 by decide, show 8 * 2 ^ 7 = 1024 by decide,
            ← Nat.choose_symm (by decide : 1024 ≤ 1032), show 1032 - 1024 = 8 by decide]
        exact choose_eq_of_descFactorial_loc (by decide)
      have hM8_sq : 2 ^ 129 < macaulayCols 8 (8 * 2 ^ 7) ^ 2 := by
        rw [hM8]; decide
      exact lt_of_lt_of_le (lt_of_lt_of_le hM8_sq hmono) (le_max_right _ _)
  exact ⟨h101, h129⟩

/-! ## Section 4 — Arbitrary-Precision `p^k`-Adic Smart–Semaev–Satoh–Araki (SSSA) Anomalous-Lift Impossibility (`∀ k ≥ 1`) -/

/-- Exact integer Frobenius trace `t₅₂₁ = p₅₂₁ + 1 - n₅₂₁` of literal `NIST P-521`. -/
def p521_trace_frob : ℤ :=
  (p521_p : ℤ) + 1 - (p521_n : ℤ)

/-- Every point on literal `NIST P-521` is annihilated by `p521_n`. -/
theorem p521_point_nsmul_n (P : p521_affCurve.Point) : p521_n • P = 0 := by
  rw [← p521_fintype_card_eq_n]
  exact card_nsmul_eq_zero

/-- **HEADLINE 4A — Literal `NIST P-521` Non-Anomalous, Non-Supersingular, & All-`k` Coprimality Certificate:**
1. `#E_{P-521}(𝔽_p) = p521_n ≠ p521_p` (NOT anomalous),
2. `t₅₂₁ ≢ 0 (mod p521_p)` (ordinary, NOT supersingular),
3. `t₅₂₁ ≢ 1 (mod p521_p)` (NOT anomalous: `t₅₂₁ - 1 ≡ -n₅₂₁ ≢ 0 (mod p521_p)`), AND
4. `∀ k : ℕ, Nat.Coprime p521_n (p521_p ^ k)`! -/
theorem p521_non_anomalous_trace_and_coprime_all_k :
    Fintype.card p521_affCurve.Point = p521_n ∧
    Fintype.card p521_affCurve.Point ≠ p521_p ∧
    (p521_trace_frob : ZMod p521_p) ≠ 0 ∧
    (p521_trace_frob : ZMod p521_p) ≠ 1 ∧
    ∀ k : ℕ, Nat.Coprime p521_n (p521_p ^ k) := by
  have hne : p521_n ≠ p521_p := by decide
  have hcop1 : Nat.Coprime p521_n p521_p :=
    (Nat.coprime_primes p521_n_prime p521_p_prime).mpr hne
  have ht0 : (p521_trace_frob : ZMod p521_p) ≠ 0 := by
    intro h0
    have hdvd : (p521_p : ℤ) ∣ p521_trace_frob :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd p521_trace_frob p521_p).mp h0
    have hnot : ¬ ((p521_p : ℤ) ∣ p521_trace_frob) := by decide
    exact hnot hdvd
  have ht1 : (p521_trace_frob : ZMod p521_p) ≠ 1 := by
    intro h1
    have hsub : ((p521_trace_frob - 1 : ℤ) : ZMod p521_p) = 0 := by
      rw [Int.cast_sub, Int.cast_one, h1, sub_self]
    have hdvd : (p521_p : ℤ) ∣ (p521_trace_frob - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (p521_trace_frob - 1) p521_p).mp hsub
    have hnot : ¬ ((p521_p : ℤ) ∣ (p521_trace_frob - 1)) := by decide
    exact hnot hdvd
  exact ⟨p521_fintype_card_eq_n, by rw [p521_fintype_card_eq_n]; exact hne, ht0, ht1,
         fun k => hcop1.pow_right k⟩

/-- The `p^k`-adic formal-group reduction kernel `E₁(ℤ/p^kℤ) ≅ p · (ℤ/p^kℤ)` at arbitrary
precision `k : ℕ`, modeling the formal-group logarithm codomain `pℤ_p / p^kℤ_p`. -/
def FormalGroupKernel (p k : ℕ) : Type :=
  { t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ∣ t }

instance (p k : ℕ) : AddCommGroup (FormalGroupKernel p k) where
  zero := ⟨0, dvd_zero _⟩
  add x y := ⟨x.1 + y.1, dvd_add x.2 y.2⟩
  neg x := ⟨-x.1, dvd_neg.mpr x.2⟩
  sub x y := ⟨x.1 - y.1, dvd_sub x.2 y.2⟩
  sub_eq_add_neg x y := Subtype.ext (sub_eq_add_neg x.1 y.1)
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (zero_add x.1)
  add_zero x := Subtype.ext (add_zero x.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.1)
  nsmul m x := ⟨m • x.1, by rw [nsmul_eq_mul]; exact dvd_mul_of_dvd_right x.2 _⟩
  nsmul_zero x := Subtype.ext (zero_nsmul x.1)
  nsmul_succ m x := Subtype.ext (succ_nsmul x.1 m)
  zsmul z x := ⟨z • x.1, by rw [zsmul_eq_mul]; exact dvd_mul_of_dvd_right x.2 _⟩
  zsmul_zero' x := Subtype.ext (zero_zsmul x.1)
  zsmul_succ' n x := Subtype.ext (by
    change ((n.succ : ℕ) : ℤ) • x.1 = (n : ℤ) • x.1 + x.1
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := Subtype.ext (by
    change Int.negSucc n • x.1 = -(((n.succ : ℕ) : ℤ) • x.1)
    rw [negSucc_zsmul, natCast_zsmul])

/-- Every element of `FormalGroupKernel p k` is annihilated by `p ^ k`. -/
theorem formalGroupKernel_nsmul_eq_zero (p k : ℕ) (t : FormalGroupKernel p k) :
    (p ^ k) • t = 0 := by
  apply Subtype.ext
  change (p ^ k) • t.1 = (0 : ZMod (p ^ k))
  exact zmod_nsmul_self (p ^ k) t.1

/-- Sharper annihilation for `k ≥ 1`: `FormalGroupKernel p k = p(ℤ/p^kℤ)` is already annihilated
by `p ^ (k - 1)`! -/
theorem formalGroupKernel_nsmul_pred_eq_zero (p k : ℕ) (hk : 1 ≤ k) (t : FormalGroupKernel p k) :
    (p ^ (k - 1)) • t = 0 := by
  rcases t.2 with ⟨u, hu⟩
  apply Subtype.ext
  change (p ^ (k - 1)) • t.1 = (0 : ZMod (p ^ k))
  rw [hu, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← pow_succ,
      show k - 1 + 1 = k by omega, ZMod.natCast_self, zero_mul]

/-- Whenever `Nat.Coprime n (p ^ k)`, multiplication by `n` on `FormalGroupKernel p k` is
bijective (and hence has trivial `n`-torsion `{0}`). -/
theorem formalGroupKernel_nsmul_bijective_of_coprime {p k n : ℕ}
    (hcop : Nat.Coprime n (p ^ k)) :
    Function.Bijective (fun t : FormalGroupKernel p k => n • t) ∧
    (∀ t : FormalGroupKernel p k, n • t = 0 → t = 0) := by
  have hbez : Nat.gcdA n (p ^ k) * (n : ℤ) + Nat.gcdB n (p ^ k) * ((p ^ k : ℕ) : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab n (p ^ k)
    rw [hcop.gcd_eq_one, Nat.cast_one] at h; linarith
  let inv : FormalGroupKernel p k → FormalGroupKernel p k := fun t => Nat.gcdA n (p ^ k) • t
  have hleft : Function.LeftInverse inv (fun t => n • t) := fun t => by
    dsimp only [inv]
    have hpk : (Nat.gcdB n (p ^ k) * ((p ^ k : ℕ) : ℤ)) • t = 0 := by
      rw [mul_zsmul, natCast_zsmul, formalGroupKernel_nsmul_eq_zero, zsmul_zero]
    calc Nat.gcdA n (p ^ k) • (n • t)
        = (Nat.gcdA n (p ^ k) * (n : ℤ)) • t := by rw [mul_zsmul, natCast_zsmul]
      _ = (Nat.gcdA n (p ^ k) * (n : ℤ)) • t + (Nat.gcdB n (p ^ k) * ((p ^ k : ℕ) : ℤ)) • t := by
            rw [hpk, add_zero]
      _ = (Nat.gcdA n (p ^ k) * (n : ℤ) + Nat.gcdB n (p ^ k) * ((p ^ k : ℕ) : ℤ)) • t := by
            rw [← add_zsmul]
      _ = (1 : ℤ) • t := by rw [hbez]
      _ = t := one_zsmul t
  have hright : Function.RightInverse inv (fun t => n • t) := fun t => by
    dsimp only [inv]
    have hcomm : n • (Nat.gcdA n (p ^ k) • t) = Nat.gcdA n (p ^ k) • (n • t) := by
      rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul]
    rw [hcomm]; exact hleft t
  have hbij : Function.Bijective (fun t : FormalGroupKernel p k => n • t) :=
    Function.bijective_iff_has_inverse.mpr ⟨inv, hleft, hright⟩
  refine ⟨hbij, fun t ht => ?_⟩
  apply hbij.1
  change n • t = n • (0 : FormalGroupKernel p k)
  rw [ht, smul_zero]

/-- **HEADLINE 4B — ARBITRARY-PRECISION `p^k`-ADIC SSSA / GREENBERG / SATOH-LIFT IMPOSSIBILITY
ON LITERAL `NIST P-521` (FOR EVERY `k ≥ 1`):**
For **EVERY** precision `k ≥ 1` and **EVERY** `p^k`-adic elliptic lift thickening
`0 → FormalGroupKernel p521_p k → E → p521_affCurve.Point → 0`:
1. **Unique Serre–Tate / Hensel Splitting:** `ext.Splits` and
   `E ≃+ FormalGroupKernel p521_p k × p521_affCurve.Point` with unique canonical order-`p521_n`
   section `σ`.
2. **Trivial Formal-Group Kernel ∩ `p521_n`-Torsion at EVERY Precision `p^k`:**
   `∀ e : E, e ∈ Set.range ext.ι → p521_n • e = 0 → e = 0` (and `e ∈ Set.range σ ↔ p521_n • e = 0`).
3. **Complete Formal-Group Logarithm Blindness:** EVERY `p`-adic logarithm homomorphism
   `φ : E →+ ZMod (p521_p ^ k)` vanishes identically on the entire canonical lift (`∀ P, φ (σ P) = 0`),
   factors solely through the arbitrary lift defect (`∀ e, φ e = φ (ext.ι (ρ e))`), AND every
   homomorphism `ψ : p521_affCurve.Point →+ ZMod (p521_p ^ k)` is identically zero!
4. **All-`j` `p^j`-Multiplication Kernel Miss (`0%` hit rate):** For EVERY `j : ℕ` and EVERY
   non-identity lift `e : E` (`ext.π e ≠ 0`), `(p521_p ^ j) • e ∉ Set.range ext.ι`!
5. **Bijective Lift-Perturbation Blindness at Precision `p^k`:** Perturbing any lift `e` by `ext.ι u`
   preserves `ext.π` while sweeping `100%` of `FormalGroupKernel p521_p k` bijectively! -/
theorem p521_sssa_padic_all_precision_impossibility (k : ℕ) (_hk : 1 ≤ k)
    {E : Type*} [AddCommGroup E]
    (ext : AbelianExt (FormalGroupKernel p521_p k) E p521_affCurve.Point) :
    let hcop : Nat.Coprime (p521_p ^ k) p521_n :=
      (p521_non_anomalous_trace_and_coprime_all_k.2.2.2.2 k).symm
    let σ := twoClockSection ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop
    let ρ := twoClockRetract ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop
    ext.Splits ∧
    Nonempty (E ≃+ FormalGroupKernel p521_p k × p521_affCurve.Point) ∧
    (∀ e : E, e ∈ Set.range ext.ι → p521_n • e = 0 → e = 0) ∧
    (∀ e : E, e ∈ Set.range σ ↔ p521_n • e = 0) ∧
    (∀ φ : E →+ ZMod (p521_p ^ k),
      (∀ P : p521_affCurve.Point, φ (σ P) = 0) ∧
      (∀ e : E, φ e = φ (ext.ι (ρ e)))) ∧
    (∀ ψ : p521_affCurve.Point →+ ZMod (p521_p ^ k), ∀ P : p521_affCurve.Point, ψ P = 0) ∧
    (∀ (j : ℕ) (e : E), ext.π e ≠ 0 → (p521_p ^ j) • e ∉ Set.range ext.ι) ∧
    (∀ e : E,
      (∀ u : FormalGroupKernel p521_p k, ext.π (e + ext.ι u) = ext.π e) ∧
      Function.Bijective (fun u : FormalGroupKernel p521_p k => ρ (e + ext.ι u))) := by
  have hcop_n : Nat.Coprime p521_n (p521_p ^ k) := p521_non_anomalous_trace_and_coprime_all_k.2.2.2.2 k
  have hcop : Nat.Coprime (p521_p ^ k) p521_n := hcop_n.symm
  have hsp := two_clock_extension_splits ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop
  have htor := two_clock_unique_order_n_subgroup ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop
  have hker_triv : ∀ e : E, e ∈ Set.range ext.ι → p521_n • e = 0 → e = 0 := by
    rintro e ⟨t, rfl⟩ hne
    have ht0 : p521_n • t = 0 := by
      apply ext.ι_injective
      rw [map_nsmul, hne, map_zero]
    have hteq : t = 0 := (formalGroupKernel_nsmul_bijective_of_coprime hcop_n).2 t ht0
    rw [hteq, map_zero]
  have hlog : ∀ φ : E →+ ZMod (p521_p ^ k),
      (∀ P : p521_affCurve.Point,
        φ (twoClockSection ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop P) = 0) ∧
      (∀ e : E,
        φ e = φ (ext.ι (twoClockRetract ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop e))) := by
    intro φ
    have hvan : ∀ P : p521_affCurve.Point,
        φ (twoClockSection ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop P) = 0 := fun P =>
      coprime_hom_eq_zero (zmod_nsmul_self (p521_p ^ k)) p521_point_nsmul_n hcop
        (φ.comp (twoClockSection ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop)) P
    refine ⟨hvan, fun e => ?_⟩
    conv_lhs => rw [← twoClock_decomp ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop e]
    rw [map_add, hvan (ext.π e), add_zero]
  have hpsi : ∀ ψ : p521_affCurve.Point →+ ZMod (p521_p ^ k), ∀ P : p521_affCurve.Point, ψ P = 0 :=
    fun ψ P => coprime_hom_eq_zero (zmod_nsmul_self (p521_p ^ k)) p521_point_nsmul_n hcop ψ P
  have hmiss : ∀ (j : ℕ) (e : E), ext.π e ≠ 0 → (p521_p ^ j) • e ∉ Set.range ext.ι := fun j e hne =>
    two_clock_mul_m_misses_kernel ext p521_point_nsmul_n
      (p521_non_anomalous_trace_and_coprime_all_k.2.2.2.2 j).symm hne
  have hpert : ∀ e : E,
      (∀ u : FormalGroupKernel p521_p k, ext.π (e + ext.ι u) = ext.π e) ∧
      Function.Bijective (fun u : FormalGroupKernel p521_p k =>
        twoClockRetract ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop (e + ext.ι u)) := by
    intro e
    refine ⟨fun u => by rw [map_add, ext.π_comp_ι, add_zero], ?_⟩
    have hshift : (fun u : FormalGroupKernel p521_p k =>
        twoClockRetract ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop (e + ext.ι u)) =
        fun u => twoClockRetract ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop e + u := by
      funext u
      rw [map_add, twoClockRetract_comp_ι]
    rw [hshift]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun v => v - twoClockRetract ext (formalGroupKernel_nsmul_eq_zero p521_p k) p521_point_nsmul_n hcop e,
       fun u => by dsimp only; rw [add_comm, add_sub_cancel_right],
       fun v => by dsimp only; rw [add_comm, sub_add_cancel]⟩
  exact ⟨hsp.1, hsp.2.2.2.2.2, hker_triv, htor, hlog, hpsi, hmiss, hpert⟩

/-! ## Section 5 — General-`k` Tate / Weil / Frey–Rück Pairing & Extension-Field `𝔽_{p^k}` Cofactor Rigidity -/

/-- **Exact Divisibility Equivalence for `NIST P-521` Extension Fields (`p521_dvd_p_pow_sub_one_iff`):**
For EVERY `k : ℕ`, `p521_n ∣ (p521_p ^ k - 1) ↔ ((p521_n - 1) / 4) ∣ k`! -/
theorem p521_dvd_p_pow_sub_one_iff (k : ℕ) :
    p521_n ∣ (p521_p ^ k - 1) ↔ ((p521_n - 1) / 4) ∣ k := by
  have h1le : 1 ≤ p521_p ^ k := Nat.one_le_pow k p521_p p521_p_prime.pos
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, sub_eq_zero,
      ← orderOf_dvd_iff_pow_eq_one, p521_embedding_degree_exact.1]

/-- **HEADLINE 5A — All-`k` (`1 ≤ k ≤ 2^518`) Extension-Field `𝔽_{p^k}` Cofactor Lockout:**
For EVERY extension degree `1 ≤ k ≤ 2 ^ 518`, `p521_n ∤ (p521_p ^ k - 1)`! -/
theorem p521_not_dvd_p_pow_sub_one_le_2_518 (k : ℕ) (hk1 : 1 ≤ k) (hkle : k ≤ 2 ^ 518) :
    ¬ p521_n ∣ (p521_p ^ k - 1) := by
  rw [p521_dvd_p_pow_sub_one_iff]
  intro hdvd
  have hle : (p521_n - 1) / 4 ≤ k := Nat.le_of_dvd (by omega) hdvd
  have hgt : 2 ^ 518 < (p521_n - 1) / 4 := by
    rw [← p521_embedding_degree_exact.1]; exact p521_embedding_degree_exact.2
  omega

/-- **HEADLINE 5B — Triviality of `μ_{p521_n}(𝔽_{p^k})` for ALL `1 ≤ k ≤ 2^518`:**
For ANY finite field `F` of cardinality `p521_p ^ k` with `1 ≤ k ≤ 2 ^ 518`, the ONLY `p521_n`-th
root of unity in `Fˣ` is `1`! -/
theorem p521_mu_n_trivial_le_2_518 {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (hcard : Fintype.card F = p521_p ^ k) (hk1 : 1 ≤ k) (hkle : k ≤ 2 ^ 518)
    (u : Fˣ) (hu : u ^ p521_n = 1) :
    u = 1 := by
  have hord_n : orderOf u ∣ p521_n := orderOf_dvd_iff_pow_eq_one.mpr hu
  have hcard_u : Fintype.card Fˣ = p521_p ^ k - 1 := by
    rw [Fintype.card_units, hcard]
  have hpow_u : u ^ (p521_p ^ k - 1) = 1 := by
    rw [← hcard_u]; exact pow_card_eq_one
  have hord_pk : orderOf u ∣ (p521_p ^ k - 1) := orderOf_dvd_iff_pow_eq_one.mpr hpow_u
  rcases p521_n_prime.eq_one_or_self_of_dvd (orderOf u) hord_n with h1 | hn
  · exact orderOf_eq_one_iff.mp h1
  · rw [hn] at hord_pk
    exact absurd hord_pk (p521_not_dvd_p_pow_sub_one_le_2_518 k hk1 hkle)

/-- **HEADLINE 5C — General-`k` Non-Degenerate Bilinear Pairing (MOV / Frey–Rück / Tate / Ate)
Impossibility Below `k > 2^518` & Field Size `> 2^{521 · 2^518}`:**
For ANY finite field `F` with `Fintype.card F = p521_p ^ k` (`k ≥ 1`) and ANY bilinear pairing
`e : p521_affCurve.Point → p521_affCurve.Point → Fˣ` that is non-trivial (`∃ P Q, e P Q ≠ 1`):
1. `((p521_n - 1) / 4) ∣ k` (exact 519-bit MOV embedding degree divides `k`),
2. `2 ^ 518 < k`, AND
3. `2 ^ (521 * 2 ^ 518) < Fintype.card F` (target extension field exceeds `2^{521 · 2^518}` elements)! -/
theorem p521_bilinear_pairing_requires_deg_gt_2_518 {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (hcard : Fintype.card F = p521_p ^ k) (hk1 : 1 ≤ k)
    (e : p521_affCurve.Point → p521_affCurve.Point → Fˣ)
    (hbilL : ∀ P₁ P₂ Q, e (P₁ + P₂) Q = e P₁ Q * e P₂ Q)
    (_hbilR : ∀ P Q₁ Q₂, e P (Q₁ + Q₂) = e P Q₁ * e P Q₂)
    (hnondeg : ∃ P Q, e P Q ≠ 1) :
    ((p521_n - 1) / 4) ∣ k ∧
    2 ^ 518 < k ∧
    2 ^ (521 * 2 ^ 518) < Fintype.card F := by
  obtain ⟨P, Q, hne1⟩ := hnondeg
  have he0 : e 0 Q = 1 := by
    have h := hbilL 0 0 Q
    rw [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one (e 0 Q)).symm)
  have hensmul : ∀ m : ℕ, e (m • P) Q = (e P Q) ^ m := by
    intro m; induction m with
    | zero => simp [he0]
    | succ m ih => rw [succ_nsmul, hbilL, ih, pow_succ]
  have hun : (e P Q) ^ p521_n = 1 := by
    rw [← hensmul p521_n, p521_point_nsmul_n P, he0]
  have hord_n : orderOf (e P Q) ∣ p521_n := orderOf_dvd_iff_pow_eq_one.mpr hun
  have hcard_u : Fintype.card Fˣ = p521_p ^ k - 1 := by
    rw [Fintype.card_units, hcard]
  have hord_pk : orderOf (e P Q) ∣ (p521_p ^ k - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [← hcard_u]; exact pow_card_eq_one)
  have hdvd_n : p521_n ∣ (p521_p ^ k - 1) := by
    rcases p521_n_prime.eq_one_or_self_of_dvd (orderOf (e P Q)) hord_n with h1 | hn
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · rwa [hn] at hord_pk
  have hdvd_k : ((p521_n - 1) / 4) ∣ k := (p521_dvd_p_pow_sub_one_iff k).mp hdvd_n
  have hle_k : (p521_n - 1) / 4 ≤ k := Nat.le_of_dvd (by omega) hdvd_k
  have hk_gt : 2 ^ 518 < k := by
    have hgt : 2 ^ 518 < (p521_n - 1) / 4 := by
      rw [← p521_embedding_degree_exact.1]; exact p521_embedding_degree_exact.2
    omega
  have h3_le : 3 * 2 ^ 517 ≤ k := by
    have hgt3 : 3 * 2 ^ 517 < (p521_n - 1) / 4 := by decide
    omega
  have hp_gt : 2 ^ 520 < p521_p := by decide
  have hpow_sym : ∀ (e : ℕ), 0 < e → 3 * e ≤ k → 2 ^ (521 * (2 * e)) < p521_p ^ k := by
    intro e he h3k
    have hexp : 521 * (2 * e) ≤ 520 * (3 * e) := by omega
    calc 2 ^ (521 * (2 * e))
        ≤ 2 ^ (520 * (3 * e)) := Nat.pow_le_pow_right (by omega) hexp
      _ = (2 ^ 520) ^ (3 * e) := Nat.pow_mul 2 520 (3 * e)
      _ < p521_p ^ (3 * e) := Nat.pow_lt_pow_left hp_gt (by omega)
      _ ≤ p521_p ^ k := Nat.pow_le_pow_right p521_p_prime.pos h3k
  have hcard_gt : 2 ^ (521 * 2 ^ 518) < Fintype.card F := by
    rw [hcard, show 521 * 2 ^ 518 = 521 * (2 * 2 ^ 517) by ring]
    exact hpow_sym (2 ^ 517) (Nat.pow_pos (by omega)) h3_le
  exact ⟨hdvd_k, hk_gt, hcard_gt⟩

/-- **HEADLINE 5D — Quadratic-Twist Extension-Field Pairing Lockout (`1 ≤ k ≤ 2^457`):**
For EVERY `1 ≤ k ≤ 2 ^ 457`, the twist prime order `p521_q_twist` does NOT divide `p521_p ^ k - 1`! -/
theorem p521_twist_not_dvd_p_pow_sub_one_le_2_457 (k : ℕ) (hk1 : 1 ≤ k) (hkle : k ≤ 2 ^ 457) :
    ¬ p521_q_twist ∣ (p521_p ^ k - 1) := by
  intro hdvd
  have h1le : 1 ≤ p521_p ^ k := Nat.one_le_pow k p521_p p521_p_prime.pos
  have hpow1 : (p521_p : ZMod p521_q_twist) ^ k = 1 := by
    have h0 : ((p521_p ^ k - 1 : ℕ) : ZMod p521_q_twist) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hdvd_k : orderOf (p521_p : ZMod p521_q_twist) ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hle : orderOf (p521_p : ZMod p521_q_twist) ≤ k := Nat.le_of_dvd (by omega) hdvd_k
  have hgt : 2 ^ 457 < orderOf (p521_p : ZMod p521_q_twist) := p521_twist_embedding_degree_exact.2
  omega

/-! ## Section 6 — Master Export Suite (`P521NonGenericWallSuite`) -/

/-- **MASTER EXPORT SUITE — Shield 44 (`P521NonGenericWallSuite`):**
Unifies all four 100% unconditional non-generic classical ECDLP walls on literal `NIST P-521`:
1. **All-`m` Semaev Summation Polynomials `S_m` (`∀ m ≥ 2` / `m ≥ 3`):** exact exponential degree
   growth `deg_{x_i}(S_m) = 2^{m-2}` & `totalDegree(S_m) = (m - 1) · 2^{m-2}`, bidirectional
   geometric characterization on literal `p521_affCurve`, and `S₅`/`S₆`/`S₇` PC + Macaulay +
   unbounded-degree sparse PC floors (`S₅ > 2^145`, `S₆ > 2^269`, `S₇ > 2^392`) plus `S₆` border
   `roABP-IPS` (`> 2^35`, sum of 2 `> 2^13`).
2. **Prime-Field Weil-Restriction & All-`m`/All-`B` Gaudry + Macaulay Rigidity:** zero proper
   subfields, `p521_p ≠ q^m`, factor-base degree barrier, free-oracle floors (`m = 2..10`,
   contrasted with `secp256k1`), and all-`m`/all-`B` double walls (`> 2^101` linear Macaulay,
   `> 2^129` quadratic Macaulay).
3. **Arbitrary-Precision `p^k`-Adic SSSA Anomalous-Lift Impossibility (ALL `k ≥ 1`):**
   `#E = p521_n ≠ p521_p`, `t₅₂₁ ≢ 0, 1 (mod p)`, `∀ k, gcd(p521_n, p521_p^k) = 1`, and for EVERY
   `k ≥ 1` unique Serre–Tate splitting with trivial `E₁ ∩ E[n]`, zero formal-group logarithm
   leakage, `0%` `p^j`-multiplication hit rate, and bijective lift-perturbation blindness.
4. **General-`k` Tate / Weil / Frey–Rück Pairing & Extension-Field `𝔽_{p^k}` Cofactor Rigidity:**
   `∀ 1 ≤ k ≤ 2^518, p521_n ∤ (p521_p^k - 1)`, `μ_n(𝔽_{p^k}) = {1}`, non-degenerate bilinear
   pairings require `k > 2^518` and `|𝔽_{p^k}| > 2^{521 · 2^518}`, plus twist lockout up to `2^457`. -/
abbrev P521NonGenericWallSuite : Prop :=
  -- Pillar 1A: Exact all-`m` degree growth on `NIST P-521`
  (∀ (m : ℕ) (hm : 3 ≤ m),
    (∀ i : Fin m, (semaevPoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) m (by omega)).degreeOf i = 2 ^ (m - 2)) ∧
    (semaevPoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) m (by omega)).totalDegree = (m - 1) * 2 ^ (m - 2)) ∧
  -- Pillar 1B: Exact all-`m` geometric characterization on literal `p521_affCurve`
  (∀ (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → ZMod p521_p)
     (hns : ∀ i : Fin m, p521_affCurve.Nonsingular (x i) (y i)),
    MvPolynomial.eval x (semaevPoly (-3 : ZMod p521_p) (p521_b : ZMod p521_p) m hm) = 0 ↔
      ∃ ε : Fin m → Bool,
        ∑ i : Fin m,
          (if ε i then WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i)
           else -(WeierstrassCurve.Affine.Point.some (x i) (y i) (hns i))) = 0) ∧
  -- Pillar 1C: Concrete `S₅`/`S₆`/`S₇` Macaulay widths & unbounded-degree sparse PC floors
  (2 ^ 289 < Nat.choose 416 80 ∧ 2 ^ 359 < Nat.choose 435 116 ∧ 2 ^ 438 < Nat.choose 444 213) ∧
  -- Pillar 1D: Concrete `S₆` border `roABP-IPS` floors (`> 2^35` single, `> 2^13` sum of 2)
  (∀ (c₀ x_R : ZMod p521_p)
     (ords : Fin 1 → ((Fin 87 ⊕ Fin 87) ≃ Fin (2 * 87))) (W : Fin 1 → ℕ)
     {enc₁ enc₂ : (Fin 87 → Bool) → ZMod p521_p},
     Function.Injective enc₁ → Function.Injective enc₂ →
     ∀ {C : (Fin 87 ⊕ Fin 87 → Bool) → ZMod p521_p},
       IsFunctionalIPSLin
         (fun z => semaevS6 (-3) (p521_b : ZMod p521_p)
           (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j)))
           (doubleAbscissa (-3) (p521_b : ZMod p521_p) x_R) x_R x_R) C →
       IsSumOfBorderRoABPs (ZMod p521_p) (Fin 87 ⊕ Fin 87) 1 ords W C →
       2 ^ 35 < ∑ t : Fin 1, W t) ∧
  -- Pillar 2A: Prime-field Weil-restriction impossibility & factor-base degree barrier
  ((∀ K : Subfield (ZMod p521_p), K = ⊤) ∧
   (∀ q m : ℕ, 2 ≤ q → 2 ≤ m → q ^ m ≠ p521_p)) ∧
  -- Pillar 2B: All-`m` (`∀ m ≥ 2`), all-`B` (`∀ B ≥ 1`) combined Gaudry + Macaulay exponential double wall
  (∀ m B W : ℕ, 2 ≤ m → 1 ≤ B →
    B * p521_n ≤ W * Nat.choose (2 * B + m) m → B ^ 2 ≤ W →
    2 ^ 101 < max W (macaulayCols m (m * 2 ^ (m - 1))) ∧
    2 ^ 129 < max W (macaulayCols m (m * 2 ^ (m - 1)) ^ 2)) ∧
  -- Pillar 3: Arbitrary-precision `p^k`-adic SSSA anomalous-lift impossibility (`∀ k ≥ 1`)
  (Fintype.card p521_affCurve.Point = p521_n ∧
   Fintype.card p521_affCurve.Point ≠ p521_p ∧
   (p521_trace_frob : ZMod p521_p) ≠ 0 ∧
   (p521_trace_frob : ZMod p521_p) ≠ 1 ∧
   (∀ k : ℕ, Nat.Coprime p521_n (p521_p ^ k))) ∧
  -- Pillar 4: General-`k` pairing & extension-field `𝔽_{p^k}` cofactor rigidity (plus twist lockout)
  ((∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ 518 → ¬ p521_n ∣ (p521_p ^ k - 1)) ∧
   (∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ 457 → ¬ p521_q_twist ∣ (p521_p ^ k - 1)))

/-- **SHIELD 44 MASTER THEOREM (`p521_non_generic_wall_suite`):**
100% unconditional, 0-`sorry`, 0-`native_decide` proof of `P521NonGenericWallSuite` on literal
`NIST P-521` (axioms strictly within `[propext, Classical.choice, Quot.sound]`). -/
theorem p521_non_generic_wall_suite : P521NonGenericWallSuite :=
  ⟨fun m hm => semaevPoly_exact_degree_growth (-3 : ZMod p521_p) (p521_b : ZMod p521_p) m hm,
   fun m hm x y hns => p521_semaevPoly_iff_signed_sum_zero m hm x y hns,
   p521_semaev_S5_S6_S7_pc_and_macaulay_floors.1,
   fun c₀ x_R ords W _ _ h1 h2 _ hips hsum =>
     p521_S6_border_roABP_concrete_floors.1 c₀ x_R ords W h1 h2 hips hsum,
   ⟨p521_weil_restriction_and_factorBase_rigidity.1,
    p521_weil_restriction_and_factorBase_rigidity.2.1⟩,
   fun m B W hm hB hrel hla =>
     p521_all_m_gaudry_macaulay_exponential_floor m B W hm hB hrel hla,
   p521_non_anomalous_trace_and_coprime_all_k,
   ⟨fun k hk1 hkle => p521_not_dvd_p_pow_sub_one_le_2_518 k hk1 hkle,
    fun k hk1 hkle => p521_twist_not_dvd_p_pow_sub_one_le_2_457 k hk1 hkle⟩⟩

end RhoFloor.P521NonGenericSemaevWall
