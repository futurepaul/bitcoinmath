module

public import AlgebraicRigidityIPS.Expansion
public import AlgebraicRigidityIPS.LocalMaps
public import AlgebraicRigidityIPS.PolynomialCalculus
public import AlgebraicRigidityIPS.Statements.BooleanPolynomials

@[expose] public section

namespace AlgebraicRigidityIPS.BooleanPolynomials

open AlgebraicRigidityIPS.LocalMaps

open AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.PolynomialCalculus

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

namespace BoolPoly

theorem coeff_eq_zero_iff {m : ℕ} (p : BoolPoly m) (S : Finset (Fin m)) :
    p.coeff S = 0 ↔ S ∉ p.supp := by
  unfold coeff
  by_cases h : S ∈ p.supp
  · simp [h]
  · simp [h]

@[simp] theorem coeff_monomial {m : ℕ} (T S : Finset (Fin m)) :
    (monomial T).coeff S = if S = T then 1 else 0 := by
  simp [monomial, coeff]

@[simp] theorem supp_zero {m : ℕ} : (0 : BoolPoly m).supp = ∅ := rfl

@[simp] theorem supp_one {m : ℕ} : (1 : BoolPoly m).supp = {∅} := rfl

@[simp] theorem add_self {m : ℕ} (p : BoolPoly m) : p + p = 0 :=
  ext_coeff fun S => by simp [f2_add_self]

@[simp] theorem sub_eq_add {m : ℕ} (p q : BoolPoly m) : p - q = p + q := rfl

@[simp] theorem coeff_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m)
    (S : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

@[simp] theorem monomial_empty {m : ℕ} : (monomial (∅ : Finset (Fin m))) = 1 := rfl

@[simp] theorem monomial_mul_monomial {m : ℕ} (A B : Finset (Fin m)) :
    monomial A * monomial B = monomial (A ∪ B) := by
  apply ext_coeff
  intro S
  simp only [coeff_mul, coeff_monomial]
  rw [Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · simp [eq_comm]
    · intro B' _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ B)).elim
  · intro A' _ hne
    refine Finset.sum_eq_zero fun B' _ => ?_
    simp [hne]
  · intro h; exact (h (Finset.mem_univ A)).elim

/-- Every `BoolPoly m` equals the sum of its support monomials. -/
theorem eq_sum_monomial {m : ℕ} (p : BoolPoly m) :
    p = ∑ S ∈ p.supp, monomial S := by
  apply ext_coeff
  intro T
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hT : T ∈ p.supp
  · rw [Finset.sum_eq_single T]
    · simp [coeff, hT]
    · intro S _ hne; simp [Ne.symm hne]
    · intro h; exact (h hT).elim
  · rw [Finset.sum_eq_zero]
    · simp [coeff, hT]
    · intro S hS
      have hne : T ≠ S := fun h => hT (h ▸ hS)
      simp [hne]

/-- **Boolean-Ring Idempotence (`BoolPoly.mul_self`):**
Every polynomial `p ∈ B_m = 𝔽₂[x]/(x_j² - x_j)` satisfies `p * p = p`! -/
theorem mul_self {m : ℕ} (p : BoolPoly m) : p * p = p := by
  rw [eq_sum_monomial p]
  induction p.supp using Finset.induction_on with
  | empty => simp
  | insert A s hA ih =>
    rw [Finset.sum_insert hA]
    calc (monomial A + ∑ S ∈ s, monomial S) * (monomial A + ∑ S ∈ s, monomial S)
        = monomial A * monomial A +
          (monomial A * ∑ S ∈ s, monomial S + monomial A * ∑ S ∈ s, monomial S) +
          (∑ S ∈ s, monomial S) * (∑ S ∈ s, monomial S) := by ring
      _ = monomial (A ∪ A) + 0 + ∑ S ∈ s, monomial S := by
          rw [monomial_mul_monomial, add_self, ih]
      _ = monomial A + ∑ S ∈ s, monomial S := by simp

theorem smul_eq_const_mul {m : ℕ} (c : ZMod 2) (p : BoolPoly m) :
    c • p = const c * p := by
  apply ext_coeff
  intro S
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp [const, show zero m = 0 from rfl]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [const, h10, show one m = 1 from rfl]

/-- Evaluation of `p : BoolPoly m` at a Boolean point `x : Fin m → ZMod 2`. -/
def eval {m : ℕ} (x : Fin m → ZMod 2) (p : BoolPoly m) : ZMod 2 :=
  ∑ S ∈ p.supp, ∏ j ∈ S, x j

theorem eval_eq_univ_sum {m : ℕ} (x : Fin m → ZMod 2) (p : BoolPoly m) :
    p.eval x = ∑ S : Finset (Fin m), p.coeff S * ∏ j ∈ S, x j := by
  unfold eval
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  · refine Finset.sum_congr rfl fun S hS => by simp [coeff, hS]
  · intro S _ hS; simp [coeff, hS]

@[simp] theorem eval_zero {m : ℕ} (x : Fin m → ZMod 2) : (0 : BoolPoly m).eval x = 0 := by
  change (zero m).eval x = 0; simp [zero, eval]

@[simp] theorem eval_one {m : ℕ} (x : Fin m → ZMod 2) : (1 : BoolPoly m).eval x = 1 := by
  change (one m).eval x = 1; simp [one, eval]

@[simp] theorem eval_monomial {m : ℕ} (x : Fin m → ZMod 2) (S : Finset (Fin m)) :
    (monomial S).eval x = ∏ j ∈ S, x j := by
  simp [monomial, eval]

@[simp] theorem eval_var {m : ℕ} (x : Fin m → ZMod 2) (a : Fin m) :
    (var a).eval x = x a := by
  simp [var]

@[simp] theorem eval_const {m : ℕ} (x : Fin m → ZMod 2) (c : ZMod 2) :
    (const c).eval x = c := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp [const, zero, eval]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [const, h10, one, eval]

@[simp] theorem eval_add {m : ℕ} (x : Fin m → ZMod 2) (p q : BoolPoly m) :
    (p + q).eval x = p.eval x + q.eval x := by
  rw [eval_eq_univ_sum, eval_eq_univ_sum, eval_eq_univ_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [coeff_add, add_mul]

private theorem prod_union_f2 {m : ℕ} (x : Fin m → ZMod 2) (A B : Finset (Fin m)) :
    (∏ j ∈ A, x j) * (∏ j ∈ B, x j) = ∏ j ∈ A ∪ B, x j := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_assoc, ih, Finset.insert_union]
    by_cases hmem : a ∈ s ∪ B
    · rw [Finset.insert_eq_of_mem hmem, ← Finset.mul_prod_erase (s ∪ B) _ hmem, ← mul_assoc]
      have hsq : x a * x a = x a := by rcases f2_eq_zero_or_one (x a) with h | h <;> simp [h]
      rw [hsq]
    · rw [Finset.prod_insert hmem]

@[simp] theorem eval_mul {m : ℕ} (x : Fin m → ZMod 2) (p q : BoolPoly m) :
    (p * q).eval x = p.eval x * q.eval x := by
  rw [eval_eq_univ_sum, eval_eq_univ_sum, eval_eq_univ_sum]
  simp_rw [coeff_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  trans (∑ A : Finset (Fin m), ∑ B : Finset (Fin m),
    p.coeff A * q.coeff B * (∏ j ∈ A ∪ B, x j))
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_eq_single (A ∪ B)]
    · simp
    · intro S _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← prod_union_f2]
    ring

@[simp] theorem eval_sum {m : ℕ} {ι : Type*} (x : Fin m → ZMod 2) (s : Finset ι)
    (f : ι → BoolPoly m) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

@[simp] theorem deg_zero {m : ℕ} : (0 : BoolPoly m).deg = 0 := rfl

@[simp] theorem deg_one {m : ℕ} : (1 : BoolPoly m).deg = 0 := by
  change (one m).deg = 0; simp [one, deg]

@[simp] theorem deg_monomial {m : ℕ} (S : Finset (Fin m)) : (monomial S).deg = S.card := by
  simp [monomial, deg]

@[simp] theorem deg_var {m : ℕ} (a : Fin m) : (var a).deg = 1 := by
  simp [var]

@[simp] theorem deg_const {m : ℕ} (c : ZMod 2) : (const c : BoolPoly m).deg = 0 := by
  unfold const; split_ifs <;> simp [zero, one, deg]

theorem card_le_deg {m : ℕ} {p : BoolPoly m} {S : Finset (Fin m)} (hS : S ∈ p.supp) :
    S.card ≤ p.deg :=
  Finset.le_sup (f := Finset.card) hS

theorem deg_le_iff {m : ℕ} {p : BoolPoly m} {d : ℕ} :
    p.deg ≤ d ↔ ∀ S ∈ p.supp, S.card ≤ d :=
  Finset.sup_le_iff

theorem deg_add_le {m : ℕ} (p q : BoolPoly m) : (p + q).deg ≤ max p.deg q.deg := by
  rw [deg_le_iff]
  intro S hS
  have hmem : S ∈ symmDiff p.supp q.supp := hS
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨hp, _⟩ | ⟨hq, _⟩
  · exact le_trans (card_le_deg hp) (le_max_left _ _)
  · exact le_trans (card_le_deg hq) (le_max_right _ _)

theorem deg_mul_le {m : ℕ} (p q : BoolPoly m) : (p * q).deg ≤ p.deg + q.deg := by
  rw [deg_le_iff]
  intro S hS
  have hmem := (Finset.mem_filter.mp hS).1
  rcases Finset.mem_biUnion.mp hmem with ⟨A, hA, hImg⟩
  rcases Finset.mem_image.mp hImg with ⟨B, hB, rfl⟩
  exact le_trans (Finset.card_union_le A B) (Nat.add_le_add (card_le_deg hA) (card_le_deg hB))

theorem deg_sum_le {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BoolPoly m) (d : ℕ)
    (h : ∀ i ∈ s, (f i).deg ≤ d) : (∑ i ∈ s, f i).deg ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (deg_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Pointwise evaluation uniqueness over `𝔽₂`: two `BoolPoly m` with identical truth tables on
`Fin m → ZMod 2` are EQUAL in `BoolPoly m`! -/
theorem ext_eval {m : ℕ} {p q : BoolPoly m}
    (h : ∀ x : Fin m → ZMod 2, p.eval x = q.eval x) : p = q := by
  -- Prove by Möbius inversion / strong induction on `|S|` that `(p + q).coeff S = 0` for all `S`.
  suffices hzero : ∀ k : ℕ, ∀ S : Finset (Fin m), S.card = k → (p + q).coeff S = 0 by
    apply ext_coeff
    intro S
    have h0 := hzero S.card S rfl
    rw [coeff_add] at h0
    exact (f2_add_eq_zero_iff _ _).mp h0
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard
    let xS : Fin m → ZMod 2 := fun j => if j ∈ S then 1 else 0
    have hev0 : (p + q).eval xS = 0 := by
      rw [eval_add, h xS, f2_add_self]
    rw [eval_eq_univ_sum] at hev0
    have hprod : ∀ T : Finset (Fin m), (∏ j ∈ T, xS j) = if T ⊆ S then 1 else 0 := by
      intro T
      by_cases hTS : T ⊆ S
      · simp only [hTS, ↓reduceIte]
        exact Finset.prod_eq_one fun j hj => by simp [xS, hTS hj]
      · simp only [hTS, ↓reduceIte]
        rw [Finset.not_subset] at hTS
        obtain ⟨j₀, hj₀T, hj₀NotS⟩ := hTS
        exact Finset.prod_eq_zero hj₀T (by simp [xS, hj₀NotS])
    simp_rw [hprod] at hev0
    have hsingle : (∑ T : Finset (Fin m), (p + q).coeff T * (if T ⊆ S then 1 else 0)) =
        (p + q).coeff S := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne
        by_cases hTS : T ⊆ S
        · have hlt : T.card < n := by
            rw [← hScard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS, hne⟩)
          rw [ih T.card hlt T rfl, zero_mul]
        · simp [hTS]
      · intro hnot; exact (hnot (Finset.mem_univ S)).elim
    rw [hsingle] at hev0
    exact hev0

end BoolPoly

theorem eval_quadToBoolPoly {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) (x : Fin m → ZMod 2) :
    (quadToBoolPoly G i).eval x = G.eval x i := by
  unfold quadToBoolPoly QuadPrinter.eval
  simp only [BoolPoly.eval_add, BoolPoly.eval_const, BoolPoly.eval_sum, BoolPoly.smul_eq_const_mul,
    BoolPoly.eval_mul, BoolPoly.eval_var, BoolPoly.eval_monomial]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := ne_of_lt ((mem_upperPairs p).mp hp)
  rw [Finset.prod_pair hne, mul_assoc]

theorem eval_pinPoly {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (i : Fin N)
    (x : Fin m → ZMod 2) :
    (pinPoly G y i).eval x = G.eval x i + y i := by
  rw [pinPoly, BoolPoly.eval_add, eval_quadToBoolPoly, BoolPoly.eval_const]

theorem deg_quadToBoolPoly_le_two {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) :
    (quadToBoolPoly G i).deg ≤ 2 := by
  unfold quadToBoolPoly
  refine le_trans (BoolPoly.deg_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (BoolPoly.deg_add_le _ _) (max_le (by simp) ?_)
    refine BoolPoly.deg_sum_le _ _ 2 fun a _ => ?_
    rw [BoolPoly.smul_eq_const_mul]
    exact le_trans (BoolPoly.deg_mul_le _ _) (by simp)
  · refine BoolPoly.deg_sum_le _ _ 2 fun p _ => ?_
    rw [BoolPoly.smul_eq_const_mul]
    refine le_trans (BoolPoly.deg_mul_le _ _) ?_
    simp only [BoolPoly.deg_const, zero_add, BoolPoly.deg_monomial]
    exact Finset.card_le_two

theorem deg_pinPoly_le_two {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) (i : Fin N) :
    (pinPoly G y i).deg ≤ 2 := by
  unfold pinPoly
  exact le_trans (BoolPoly.deg_add_le _ _) (max_le (deg_quadToBoolPoly_le_two G i) (by simp))

/-- Monotonicity in degree: `D₁ ≤ D₂` lifts any `SyzygyDegDCert D₁` to `SyzygyDegDCert D₂`. -/
def SyzygyDegDCert.mono {D₁ D₂ m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (hD : D₁ ≤ D₂) (cert : SyzygyDegDCert D₁ G y) : SyzygyDegDCert D₂ G y where
  q := cert.q
  hDeg i := le_trans (cert.hDeg i) hD
  hSum := cert.hSum

/-- Exact embedding `BeamNullCert G y → SyzygyDegDCert 2 G y`. -/
def beamNullToSyzygyDeg2 {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : BeamNullCert G y) : SyzygyDegDCert 2 G y where
  q i := BoolPoly.const (cert.v i)
  hDeg i := by simp
  hSum := by
    apply BoolPoly.ext_eval
    intro x
    rw [BoolPoly.eval_sum, BoolPoly.eval_one]
    have hL : (∑ i : Fin N, (BoolPoly.const (cert.v i) * pinPoly G y i).eval x) =
        ∑ i : Fin N, cert.v i * (G.eval x i + y i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [BoolPoly.eval_mul, BoolPoly.eval_const, eval_pinPoly]
    rw [hL]
    calc (∑ i : Fin N, cert.v i * (G.eval x i + y i))
        = (∑ i : Fin N, cert.v i * G.eval x i) + (∑ i : Fin N, cert.v i * y i) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ i : Fin N, cert.v i * G.constBit i) +
          (∑ a : Fin m, (∑ i : Fin N, cert.v i * G.lin i a) * x a) +
          (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G.quad i p.1 p.2) * x p.1 * x p.2) +
          (∑ i : Fin N, cert.v i * y i) := by rw [beam_linear_comb_eval]
      _ = (∑ i : Fin N, cert.v i * G.constBit i) + 0 + 0 + (∑ i : Fin N, cert.v i * y i) := by
          have hl : (∑ a : Fin m, (∑ i : Fin N, cert.v i * G.lin i a) * x a) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [cert.hLin a, zero_mul]
          have hq : (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G.quad i p.1 p.2) * x p.1 * x p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by rw [cert.hQuad p.1 p.2 ((mem_upperPairs p).mp hp), zero_mul, zero_mul]
          rw [hl, hq]
      _ = ∑ i : Fin N, cert.v i * (G.constBit i + y i) := by
          simp only [add_zero, mul_add, Finset.sum_add_distrib]
      _ = 1 := cert.hMismatch

/-- Single-step dial-gluing combinator: gluing a `SyzygyDegDCert D` on `G.subst h 0` and a
`SyzygyDegDCert D` on `G.subst h 1` produces a single **zero-split** `SyzygyDegDCert (D + 1) G y`
with multipliers `(1 + x_h) q₀ + x_h q₁`! -/
def glueSyzygyBranch {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (h : Fin m)
    (c0 : SyzygyDegDCert D (G.subst h 0) y)
    (c1 : SyzygyDegDCert D (G.subst h 1) y) :
    SyzygyDegDCert (D + 1) G y where
  q i := (1 + BoolPoly.var h) * c0.q i + BoolPoly.var h * c1.q i
  hDeg i := by
    have h1v : (1 + BoolPoly.var h : BoolPoly m).deg ≤ 1 :=
      le_trans (BoolPoly.deg_add_le _ _) (by simp)
    have hL : ((1 + BoolPoly.var h) * c0.q i).deg ≤ 1 + (c0.q i).deg :=
      le_trans (BoolPoly.deg_mul_le _ _) (Nat.add_le_add_right h1v _)
    have hR : (BoolPoly.var h * c1.q i).deg ≤ 1 + (c1.q i).deg := by
      simpa using BoolPoly.deg_mul_le (BoolPoly.var h) (c1.q i)
    have hD0 := c0.hDeg i
    have hD1 := c1.hDeg i
    have htot := BoolPoly.deg_add_le ((1 + BoolPoly.var h) * c0.q i) (BoolPoly.var h * c1.q i)
    omega
  hSum := by
    apply BoolPoly.ext_eval
    intro x
    rw [BoolPoly.eval_sum, BoolPoly.eval_one]
    have hterm : ∀ i : Fin N,
        (((1 + BoolPoly.var h) * c0.q i + BoolPoly.var h * c1.q i) * pinPoly G y i).eval x =
          (1 + x h) * (c0.q i * pinPoly G y i).eval x +
          x h * (c1.q i * pinPoly G y i).eval x := by
      intro i
      simp only [BoolPoly.eval_mul, BoolPoly.eval_add, BoolPoly.eval_one, BoolPoly.eval_var]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rcases f2_eq_zero_or_one (x h) with h0 | h1
    · have h0_eq : (∑ i : Fin N, (c0.q i * pinPoly G y i).eval x) = 1 := by
        have hc := congrArg (BoolPoly.eval x) c0.hSum
        rw [BoolPoly.eval_sum, BoolPoly.eval_one] at hc
        rw [← hc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [BoolPoly.eval_mul, BoolPoly.eval_mul, eval_pinPoly, eval_pinPoly,
          QuadPrinter.eval_subst G h 0 x h0]
      rw [h0, h0_eq]
      simp
    · have h1_eq : (∑ i : Fin N, (c1.q i * pinPoly G y i).eval x) = 1 := by
        have hc := congrArg (BoolPoly.eval x) c1.hSum
        rw [BoolPoly.eval_sum, BoolPoly.eval_one] at hc
        refine (Finset.sum_congr rfl fun i _ => ?_).trans hc
        rw [BoolPoly.eval_mul, BoolPoly.eval_mul, eval_pinPoly, eval_pinPoly,
          QuadPrinter.eval_subst G h 1 x h1]
      rw [h1, h1_eq, f2_add_self]
      simp

/-- **General Tree-to-Syzygy Collapse (`splitBranchSyzygyTree_to_syzygyDegDCert`):**
Every depth-`d` hybrid `SplitBranchSyzygyTree D G y` collapses into a single **zero-split**
`SyzygyDegDCert (D + d) G y`! (In particular, Sketch 14 Exp 4's depth-1 `SplitBranch + SyzygyDeg3`
lies inside `SyzygyDeg4`, and depth-2 lies inside `SyzygyDeg5`.) -/
def splitBranchSyzygyTree_to_syzygyDegDCert {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    (t : SplitBranchSyzygyTree D G y) → SyzygyDegDCert (D + t.depth) G y
  | .leaf cert => cert
  | .branch h l r =>
    let dMax := D + max l.depth r.depth
    let cl : SyzygyDegDCert dMax (G.subst h 0) y :=
      (splitBranchSyzygyTree_to_syzygyDegDCert l).mono (by
        have := le_max_left l.depth r.depth; dsimp [dMax]; omega)
    let cr : SyzygyDegDCert dMax (G.subst h 1) y :=
      (splitBranchSyzygyTree_to_syzygyDegDCert r).mono (by
        have := le_max_right l.depth r.depth; dsimp [dMax]; omega)
    (glueSyzygyBranch h cl cr).mono (by simp [dMax, SplitBranchSyzygyTree.depth])

/-- Embed any `SplitBranchTree G y` into `SplitBranchSyzygyTree 2 G y` with
identical depth and leaves. -/
def splitBranchToSyzygyTree {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchTree G y → SplitBranchSyzygyTree 2 G y
  | .leaf cert => .leaf (beamNullToSyzygyDeg2 cert)
  | .branch h l r => .branch h (splitBranchToSyzygyTree l) (splitBranchToSyzygyTree r)

theorem splitBranchToSyzygyTree_depth {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    ∀ t : SplitBranchTree G y, (splitBranchToSyzygyTree t).depth = t.depth
  | .leaf _ => rfl
  | .branch _ l r => by
    simp [splitBranchToSyzygyTree, SplitBranchSyzygyTree.depth, SplitBranchTree.depth,
      splitBranchToSyzygyTree_depth l, splitBranchToSyzygyTree_depth r]

/-- Every depth-`d` `SplitBranchTree G y` compiles directly into a single
zero-split `SyzygyDegDCert (d + 2) G y`. -/
def splitBranchTree_to_syzygyDegDCert {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (t : SplitBranchTree G y) : SyzygyDegDCert (t.depth + 2) G y :=
  (splitBranchSyzygyTree_to_syzygyDegDCert (splitBranchToSyzygyTree t)).mono
    (by rw [splitBranchToSyzygyTree_depth t]; omega)

theorem DualLinear.eval_eq_univ_sum {m : ℕ} (E : DualLinear m) (p : BoolPoly m) :
    E.eval p = ∑ S : Finset (Fin m), p.coeff S * E.evalMon S := by
  unfold DualLinear.eval
  rw [← Finset.sum_subset (Finset.subset_univ p.supp)]
  · refine Finset.sum_congr rfl fun S hS => by simp [BoolPoly.coeff, hS]
  · intro S _ hS; simp [BoolPoly.coeff, hS]

@[simp] theorem DualLinear.eval_zero {m : ℕ} (E : DualLinear m) : E.eval 0 = 0 := by
  simp [DualLinear.eval]

@[simp] theorem DualLinear.eval_one {m : ℕ} (E : DualLinear m) : E.eval 1 = E.evalMon ∅ := by
  simp [DualLinear.eval]

@[simp] theorem DualLinear.eval_add {m : ℕ} (E : DualLinear m) (p q : BoolPoly m) :
    E.eval (p + q) = E.eval p + E.eval q := by
  rw [eval_eq_univ_sum, eval_eq_univ_sum, eval_eq_univ_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by rw [BoolPoly.coeff_add, add_mul]

@[simp] theorem DualLinear.eval_sum {m : ℕ} {ι : Type*} (E : DualLinear m) (s : Finset ι)
    (f : ι → BoolPoly m) :
    E.eval (∑ i ∈ s, f i) = ∑ i ∈ s, E.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- **Universal Dual Pseudo-Expectation Obstruction (`syzygyDegD_impossible_of_pseudoExp`):**
If there exists a `ZMod 2`-linear functional `E : DualLinear m` satisfying `E.evalMon ∅ = 1` and
annihilating EVERY Macaulay shift `monomial S * pinPoly G y i` with `S.card + 2 ≤ D`, then:
1. `IsEmpty (SyzygyDegDCert D G y)` (NO degree-`D` Boolean-ring syzygy exists!);
2. Every `SplitBranchTree G y` requires depth `D < t.depth + 2` (i.e. `D - 1 ≤ depth`);
3. Every hybrid `SplitBranchSyzygyTree D₀ G y` requires `D < D₀ + t.depth`! -/
theorem syzygyDegD_impossible_of_pseudoExp {D m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (E : DualLinear m)
    (hOne : E.evalMon ∅ = 1)
    (hAnn : ∀ (i : Fin N) (S : Finset (Fin m)), S.card + 2 ≤ D →
      E.eval (BoolPoly.monomial S * pinPoly G y i) = 0) :
    IsEmpty (SyzygyDegDCert D G y) ∧
    (∀ t : SplitBranchTree G y, D < t.depth + 2) ∧
    (∀ (D₀ : ℕ) (t : SplitBranchSyzygyTree D₀ G y), D < D₀ + t.depth) := by
  have hEmpty : IsEmpty (SyzygyDegDCert D G y) := by
    refine ⟨fun cert => ?_⟩
    have hE1 : E.eval (∑ i : Fin N, cert.q i * pinPoly G y i) = 1 := by
      rw [cert.hSum, DualLinear.eval_one, hOne]
    have hE0 : E.eval (∑ i : Fin N, cert.q i * pinPoly G y i) = 0 := by
      rw [DualLinear.eval_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [BoolPoly.eq_sum_monomial (cert.q i), Finset.sum_mul, DualLinear.eval_sum]
      refine Finset.sum_eq_zero fun S hS => ?_
      exact hAnn i S (le_trans (Nat.add_le_add_right (BoolPoly.card_le_deg hS) 2) (cert.hDeg i))
    exact absurd (hE0.symm.trans hE1) (by decide)
  refine ⟨hEmpty, ?_, ?_⟩
  · intro t
    by_contra hle
    have hD : t.depth + 2 ≤ D := by omega
    exact hEmpty.false ((splitBranchTree_to_syzygyDegDCert t).mono hD)
  · intro D₀ t
    by_contra hle
    have hD : D₀ + t.depth ≤ D := by omega
    exact hEmpty.false ((splitBranchSyzygyTree_to_syzygyDegDCert t).mono hD)

namespace Reg3Graph

end Reg3Graph

end AlgebraicRigidityIPS.BooleanPolynomials
