module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.NormNum.Prime
public import AlgebraicRigidityIPS.Statements.PolynomialModels

@[expose] public section

namespace AlgebraicRigidityIPS.PolynomialModels

open Finset MvPolynomial Matrix

open scoped BigOperators

private theorem finsupp_sum_apply_nat {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

/-- Two polynomials are **Boolean-equivalent** (`BoolEquiv f g`) if they agree at every point of
the Boolean hypercube `{0, 1}^V`. -/
def BoolEquiv {R V : Type*} [CommSemiring R] (f g : MvPolynomial V R) : Prop :=
  ∀ x : V → Bool, MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) f =
    MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) g

/-- **Grochow–Pitassi / FSTW21 `IPS_LIN` → Functional Inverse Reduction:**
For ANY single unsatisfiable axiom `f` over ANY field `K`, the cofactor `g = pf.cofactors 0` of
any `IPSLinRefutation` computes the exact functional inverse `g(x) = (f(x))⁻¹` on ALL of `{0, 1}^V`! -/
theorem ipsLin_single_axiom_gives_functional_inverse {K V : Type*} [Field K] [Fintype V]
    (f : MvPolynomial V K) (pf : IPSLinRefutation K V ![f]) (x : V → Bool) :
    MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (pf.cofactors 0) =
      (MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) f)⁻¹ := by
  have h1 := congrArg (MvPolynomial.eval (fun v => boolToRing (R := K) (x v))) pf.refutes
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_add, map_sum, map_mul, map_sub,
    map_pow, eval_X, map_one] at h1
  have hB : (∑ v : V, MvPolynomial.eval (fun u => boolToRing (x u)) (pf.boolCofactors v) *
      (boolToRing (R := K) (x v) ^ 2 - boolToRing (x v))) = 0 :=
    Finset.sum_eq_zero fun v _ => by cases x v <;> simp [boolToRing]
  rw [hB, add_zero] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- A polynomial is **multilinear** if every monomial in its support has exponent `≤ 1` in every variable. -/
def IsMultilinear {R V : Type*} [CommSemiring R] (f : MvPolynomial V R) : Prop :=
  ∀ m ∈ f.support, ∀ v : V, m v ≤ 1

/-- Indicator monomial `∏_{v : s v = true} X v` of a Boolean subset `s : V → Bool`. -/
noncomputable def boolMonom {V : Type*} [Fintype V] (s : V → Bool) : V →₀ ℕ :=
  ∑ v : V, if s v then Finsupp.single v 1 else 0

theorem boolMonom_apply {V : Type*} [Fintype V] (s : V → Bool) (v : V) :
    boolMonom s v = if s v then 1 else 0 := by
  classical
  unfold boolMonom
  rw [finsupp_sum_apply_nat, Finset.sum_eq_single v]
  · cases s v <;> simp
  · intro u _ huv
    cases s u <;> simp [huv]
  · intro h; exact absurd (Finset.mem_univ v) h

theorem boolMonom_injective {V : Type*} [Fintype V] : Function.Injective (boolMonom (V := V)) := by
  intro s₁ s₂ h
  funext v
  have hv := DFunLike.congr_fun h v
  rw [boolMonom_apply, boolMonom_apply] at hv
  cases h1 : s₁ v <;> cases h2 : s₂ v <;> simp_all

theorem eval_boolMonom {R V : Type*} [CommSemiring R] [Fintype V]
    (s x : V → Bool) (c : R) :
    MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) (MvPolynomial.monomial (boolMonom s) c) =
      if s ≤ x then c else 0 := by
  classical
  rw [MvPolynomial.eval_monomial]
  have hprod : ((boolMonom s).prod fun v e => boolToRing (R := R) (x v) ^ e) =
      if s ≤ x then 1 else 0 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    by_cases hle : s ≤ x
    · simp only [hle, ite_true]
      refine Finset.prod_eq_one fun v _ => ?_
      rw [boolMonom_apply]
      cases hs : s v
      · simp
      · have hx : x v = true := by
          have hv := hle v
          rw [hs] at hv
          exact Bool.eq_true_of_true_le hv
        simp [hx, boolToRing]
    · simp only [hle, ite_false]
      have hex : ∃ v : V, s v = true ∧ x v = false := by
        by_contra hall
        push Not at hall
        apply hle
        intro v
        cases hs : s v
        · simp
        · cases hx : x v
          · exact absurd hx (hall v hs)
          · simp
      obtain ⟨v, hsv, hxv⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp [boolMonom_apply, hsv, hxv, boolToRing]
  rw [hprod]
  split_ifs <;> simp

/-- **Exact Boolean Zeta Matrix** `Z_A[x, s] = 1` if `s ≤ x` else `0`. -/
noncomputable def boolZetaMatrix (R A : Type*) [Zero R] [One R] : Matrix (A → Bool) (A → Bool) R :=
  open Classical in
  Matrix.of fun x s => if s ≤ x then 1 else 0

/-- **Exact Boolean Möbius Matrix** `M_A[x, s] = (-1)^{|{i | x i ≠ s i}|}` if `s ≤ x` else `0`. -/
noncomputable def boolMobiusMatrix (R A : Type*) [CommRing R] [Fintype A] :
    Matrix (A → Bool) (A → Bool) R :=
  open Classical in
  Matrix.of fun x s =>
    if s ≤ x then (-1 : R) ^ (Finset.univ.filter fun i : A => x i ≠ s i).card else 0

/-- **Exact Boolean Möbius Inversion Over EVERY Commutative Ring `R` (Including `ZMod 2`!):**
`boolMobiusMatrix R A * boolZetaMatrix R A = 1` via a fixed-point-free bit-flip involution. -/
theorem boolMobius_mul_boolZeta (R A : Type*) [CommRing R] [Fintype A] [DecidableEq A] :
    boolMobiusMatrix R A * boolZetaMatrix R A = 1 := by
  classical
  ext x t
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases htx : t ≤ x
  · by_cases heq : x = t
    · subst heq
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.sum_eq_single x]
      · simp [boolMobiusMatrix, boolZetaMatrix]
      · intro s _ hne
        by_cases h1 : s ≤ x
        · by_cases h2 : x ≤ s
          · exact absurd (le_antisymm h1 h2) hne
          · simp [boolZetaMatrix, h2]
        · simp [boolMobiusMatrix, h1]
      · intro h; exact absurd (Finset.mem_univ x) h
    · simp only [heq, ite_false]
      have hex : ∃ i₀ : A, t i₀ = false ∧ x i₀ = true := by
        by_contra hall
        push Not at hall
        apply heq
        funext i
        cases ht : t i
        · cases hx : x i
          · rfl
          · exact absurd hx (hall i ht)
        · have hv := htx i
          rw [ht] at hv
          exact Bool.eq_true_of_true_le hv
      obtain ⟨i₀, hti0, hxi0⟩ := hex
      let flip : (A → Bool) → (A → Bool) := fun s => Function.update s i₀ (!s i₀)
      have hflip_invol : ∀ s, flip (flip s) = s := fun s => by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [flip]
        · simp [flip, hi]
      have hflip_neg : ∀ s : A → Bool,
          boolMobiusMatrix R A x (flip s) * boolZetaMatrix R A (flip s) t =
            -(boolMobiusMatrix R A x s * boolZetaMatrix R A s t) := by
        intro s
        have hle1 : flip s ≤ x ↔ s ≤ x := by
          constructor <;> intro h i <;> by_cases hi : i = i₀
          · subst hi; simp [hxi0]
          · simpa [flip, hi] using h i
          · subst hi; simp [hxi0]
          · simpa [flip, hi] using h i
        have hle2 : t ≤ flip s ↔ t ≤ s := by
          constructor <;> intro h i <;> by_cases hi : i = i₀
          · subst hi; simp [hti0]
          · simpa [flip, hi] using h i
          · subst hi; simp [hti0]
          · simpa [flip, hi] using h i
        by_cases hcond : s ≤ x ∧ t ≤ s
        · have hcf : flip s ≤ x ∧ t ≤ flip s := ⟨hle1.mpr hcond.1, hle2.mpr hcond.2⟩
          simp only [boolMobiusMatrix, boolZetaMatrix, Matrix.of_apply,
            hcond.1, hcond.2, hcf.1, hcf.2, ite_true, mul_one]
          set S1 := Finset.univ.filter fun i : A => x i ≠ s i
          set S2 := Finset.univ.filter fun i : A => x i ≠ flip s i
          cases hs0 : s i₀
          · have hS1_eq : S1 = insert i₀ S2 := by
              ext i; by_cases hi : i = i₀
              · subst hi; simp [S1, S2, flip, hxi0, hs0]
              · simp [S1, S2, flip, hi]
            have hi_not : i₀ ∉ S2 := by simp [S2, flip, hxi0, hs0]
            rw [hS1_eq, Finset.card_insert_of_notMem hi_not, pow_succ]
            ring
          · have hS2_eq : S2 = insert i₀ S1 := by
              ext i; by_cases hi : i = i₀
              · subst hi; simp [S1, S2, flip, hxi0, hs0]
              · simp [S1, S2, flip, hi]
            have hi_not : i₀ ∉ S1 := by simp [S1, hxi0, hs0]
            rw [hS2_eq, Finset.card_insert_of_notMem hi_not, pow_succ]
            ring
        · by_cases h1 : s ≤ x
          · have h2 : ¬ t ≤ s := fun h => hcond ⟨h1, h⟩
            have h2f : ¬ t ≤ flip s := fun h => h2 (hle2.mp h)
            simp [boolZetaMatrix, h2, h2f]
          · have h1f : ¬ flip s ≤ x := fun h => h1 (hle1.mp h)
            simp [boolMobiusMatrix, h1, h1f]
      let F0 := Finset.univ.filter fun s : A → Bool => s i₀ = false
      let F1 := Finset.univ.filter fun s : A → Bool => s i₀ = true
      have hunion : F0 ∪ F1 = Finset.univ := by
        ext s; simp only [F0, F1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases s i₀ <;> simp
      have hdisj : Disjoint F0 F1 := by
        rw [Finset.disjoint_left]
        intro s h0 h1
        simp only [F0, F1, Finset.mem_filter] at h0 h1
        exact Bool.false_ne_true (h0.2.symm.trans h1.2)
      rw [← hunion, Finset.sum_union hdisj]
      have hbij : ∑ s ∈ F1, boolMobiusMatrix R A x s * boolZetaMatrix R A s t =
          ∑ s ∈ F0, -(boolMobiusMatrix R A x s * boolZetaMatrix R A s t) := by
        symm
        refine Finset.sum_bij (fun s _ => flip s) ?_ ?_ ?_ (fun s _ => (hflip_neg s).symm)
        · intro s hs; simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          simp [flip, hs]
        · intro s₁ _ s₂ _ h; rw [← hflip_invol s₁, ← hflip_invol s₂, h]
        · intro s hs; refine ⟨flip s, ?_, hflip_invol s⟩
          simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          simp [flip, hs]
      rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  · have hne : x ≠ t := fun h => htx (h ▸ le_rfl)
    simp only [hne, ite_false]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : s ≤ x
    · have h2 : ¬ t ≤ s := fun h2 => htx (le_trans h2 h1)
      simp [boolZetaMatrix, h2]
    · simp [boolMobiusMatrix, h1]

theorem multilinear_as_boolSum {R V : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {f : MvPolynomial V R} (hml : IsMultilinear f) :
    f = ∑ s : V → Bool, MvPolynomial.monomial (boolMonom s) (f.coeff (boolMonom s)) := by
  classical
  conv_lhs => rw [f.as_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun s _ _ => boolMonom s) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro s _ hnz
    exact MvPolynomial.mem_support_iff.mpr (fun h0 => hnz (by rw [h0, MvPolynomial.monomial_zero]))
  · intro s₁ _ _ s₂ _ _ h; exact boolMonom_injective h
  · intro m hm hnz
    let s : V → Bool := fun v => decide (m v = 1)
    have hms : boolMonom s = m := by
      ext v
      rw [boolMonom_apply]
      have hle := hml m hm v
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [s, h0]
      · simp [s, h1]
    refine ⟨s, Finset.mem_univ s, ?_, hms⟩
    rw [hms]; exact hnz

theorem eval_multilinear_eq_zeta_mul {R V : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {f : MvPolynomial V R} (hml : IsMultilinear f) (x : V → Bool) :
    MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) f =
      ∑ s : V → Bool, boolZetaMatrix R V x s * f.coeff (boolMonom s) := by
  classical
  conv_lhs => rw [multilinear_as_boolSum hml]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_boolMonom]
  simp only [boolZetaMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- Exact Boolean evaluation matrix `E_{A|B}(f)[a, b] = f(a, b)` over `{0, 1}^A × {0, 1}^B`. -/
noncomputable def BoolEvalMatrix (K A B : Type*) [CommSemiring K]
    (f : MvPolynomial (A ⊕ B) K) : Matrix (A → Bool) (B → Bool) K :=
  Matrix.of fun a b =>
    MvPolynomial.eval (fun v => boolToRing (R := K) (Sum.elim a b v)) f

/-- **Unconditional Functional `roABP` Width Lower Bound (100% Immune to `x_i² = x_i` Ghosts!):**
Over EVERY field `K` (including `𝔽₂ = ZMod 2`), ANY width-`w` `CutRoABP` computing a polynomial `f`
functionally on `{0, 1}^{A ⊕ B}` MUST satisfy `rank(BoolEvalMatrix K A B f) ≤ w`! -/
theorem roabp_width_ge_evalMatrix_rank {K A B : Type*} [Field K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {w : ℕ} {f : MvPolynomial (A ⊕ B) K} (P : CutRoABP K A B w)
    (hcomp : ∀ a b, P.evalBool a b =
      MvPolynomial.eval (fun v => boolToRing (R := K) (Sum.elim a b v)) f) :
    (BoolEvalMatrix K A B f).rank ≤ w := by
  let L : Matrix (A → Bool) (Fin w) K := Matrix.of P.leftEval
  let R : Matrix (Fin w) (B → Bool) K := Matrix.of P.rightEval
  have hfac : BoolEvalMatrix K A B f = L * R := by
    ext a b
    rw [BoolEvalMatrix, Matrix.of_apply, ← hcomp a b, CutRoABP.evalBool, Matrix.mul_apply]
    rfl
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width L).trans_eq (Fintype.card_fin w))

end AlgebraicRigidityIPS.PolynomialModels
