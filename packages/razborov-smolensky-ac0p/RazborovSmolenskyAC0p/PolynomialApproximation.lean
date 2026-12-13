module

public import RazborovSmolenskyAC0p.CircuitModels

@[expose] public section

namespace RazborovSmolenskyAC0p

open scoped BigOperators

/-! ## Section 2: Explicit 4-Element Field `GF4` (`𝔽_4 = 𝔽_2[ω] / (ω² + ω + 1)`) -/

/-- Explicit 4-element finite field `𝔽_4 = {0, 1, ω, ω²}` of characteristic `2`. -/
inductive GF4 : Type
  | zero
  | one
  | omega
  | omega2
  deriving DecidableEq, Repr

namespace GF4

def add : GF4 → GF4 → GF4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | omega, omega => zero
  | omega2, omega2 => zero
  | one, omega => omega2
  | omega, one => omega2
  | one, omega2 => omega
  | omega2, one => omega
  | omega, omega2 => one
  | omega2, omega => one

def mul : GF4 → GF4 → GF4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omega2
  | omega2, omega2 => omega
  | omega, omega2 => one
  | omega2, omega => one

def inv : GF4 → GF4
  | zero => zero
  | one => one
  | omega => omega2
  | omega2 => omega

instance : Zero GF4 := ⟨GF4.zero⟩
instance : One GF4 := ⟨GF4.one⟩
instance : Add GF4 := ⟨GF4.add⟩
instance : Neg GF4 := ⟨id⟩
instance : Sub GF4 := ⟨GF4.add⟩
instance : Mul GF4 := ⟨GF4.mul⟩
instance : Inv GF4 := ⟨GF4.inv⟩

instance : Fintype GF4 where
  elems := {zero, one, omega, omega2}
  complete := by intro x; cases x <;> simp

theorem card_eq_four : Fintype.card GF4 = 4 := by decide

instance : Field GF4 where
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  nsmul := nsmulRec
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zsmul := zsmulRec
  neg_add_cancel := by intro a; cases a <;> rfl
  sub_eq_add_neg := by intro a b; cases a <;> cases b <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  mul_inv_cancel := by intro a ha; cases a <;> first | exact absurd rfl ha | rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem two_eq_zero : (2 : GF4) = 0 := by rfl

instance : CharP GF4 2 := by
  refine ⟨fun n => ?_⟩
  have hcast : ∀ k : ℕ, (k : GF4) = if k % 2 = 0 then 0 else 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ih]
      by_cases h : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (k + 1) % 2 = 0 := by omega
        simp only [h, ↓reduceIte, h1]
        rfl
  rw [hcast n, Nat.dvd_iff_mod_eq_zero]
  by_cases h : n % 2 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    decide

theorem omega_sq : omega ^ 2 = omega2 := by
  rw [sq]; rfl

theorem omega_cube : omega ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega_sq]; rfl

theorem omega_poly : omega ^ 2 + omega + 1 = 0 := by
  rw [omega_sq]; rfl

theorem omega_ne_one : omega ≠ (1 : GF4) := by decide
theorem omega_ne_zero : omega ≠ (0 : GF4) := by decide
theorem one_ne_zero' : (1 : GF4) ≠ 0 := by decide

theorem cube_eq_one {z : GF4} (hz : z ≠ 0) : z ^ 3 = 1 := by
  cases z with
  | zero => exact absurd rfl hz
  | one => rfl
  | omega => exact omega_cube
  | omega2 => rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; rfl

theorem indicator_eq {u : GF4} (hu : u ≠ 0) :
    1 + u + u ^ 2 = if u = 1 then 1 else 0 := by
  cases u with
  | zero => exact absurd rfl hu
  | one => rw [sq]; rfl
  | omega => rw [sq]; rfl
  | omega2 => rw [sq]; rfl

/-- Canonical ring embedding `ZMod 2 →+* GF4`. -/
def zmod2ToGF4 : ZMod 2 →+* GF4 where
  toFun := fun a => if a = 0 then 0 else 1
  map_one' := by
    have h : (1 : ZMod 2) ≠ 0 := by decide
    simp [h]
  map_mul' := by intro a b; fin_cases a <;> fin_cases b <;> decide
  map_zero' := by simp
  map_add' := by intro a b; fin_cases a <;> fin_cases b <;> decide

theorem zmod2ToGF4_injective : Function.Injective zmod2ToGF4 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

/-- Mapping `Fin 3 → GF4` onto the 3rd roots of unity `{1, ω, ω²}`. -/
def root3 : Fin 3 → GF4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => omega
  | ⟨2, _⟩ => omega2

theorem root3_ne_zero (a : Fin 3) : root3 a ≠ 0 := by
  fin_cases a <;> decide

theorem root3_cube (a : Fin 3) : (root3 a) ^ 3 = 1 :=
  cube_eq_one (root3_ne_zero a)

theorem root3_eq_omega_pow (a : Fin 3) : root3 a = omega ^ a.val := by
  fin_cases a
  · rfl
  · simp [root3]
  · simp [root3, omega_sq]

theorem root3_injective : Function.Injective root3 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

end GF4

/-! ## Section 3: Exact Finite-Seed Probabilistic Polynomial Approximation (Zero `MeasureTheory`) -/

/-- Canonical embedding `Bool → ZMod p` (`false ↦ 0, true ↦ 1`). -/
def boolToZMod (p : ℕ) (b : Bool) : ZMod p :=
  if b then 1 else 0

@[simp] theorem boolToZMod_false (p : ℕ) : boolToZMod p false = 0 := rfl
@[simp] theorem boolToZMod_true (p : ℕ) : boolToZMod p true = 1 := rfl

theorem boolToZMod_not (p : ℕ) (b : Bool) :
    boolToZMod p (!b) = 1 - boolToZMod p b := by
  cases b <;> simp [boolToZMod]

theorem boolToZMod_injective (p : ℕ) [Fact p.Prime] : Function.Injective (boolToZMod p) := by
  intro a b h
  cases a <;> cases b <;> simp only [boolToZMod, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · exact absurd h.symm one_ne_zero
  · exact absurd h one_ne_zero

theorem list_map_boolToZMod_sum (p : ℕ) (bs : List Bool) :
    (bs.map (boolToZMod p)).sum = ((bs.count true : ℕ) : ZMod p) := by
  induction bs with
  | nil => simp
  | cons b tl ih =>
    cases b <;> simp [ih, add_comm]

/-! ### `MvPolynomial` Degree Helpers -/

theorem totalDegree_sub_le {σ R : Type*} [CommRing R] (a b : MvPolynomial σ R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  calc
    (a + -b).totalDegree ≤ max a.totalDegree (-b).totalDegree := MvPolynomial.totalDegree_add a (-b)
    _ = max a.totalDegree b.totalDegree := by simp

theorem totalDegree_one_sub_le {σ R : Type*} [CommRing R] (a : MvPolynomial σ R) :
    (1 - a).totalDegree ≤ a.totalDegree := by
  calc
    (1 - a).totalDegree ≤ max (1 : MvPolynomial σ R).totalDegree a.totalDegree :=
      totalDegree_sub_le 1 a
    _ = a.totalDegree := by simp [MvPolynomial.totalDegree_one]

theorem totalDegree_list_sum_le {σ R : Type*} [CommSemiring R]
    (ps : List (MvPolynomial σ R)) {D : ℕ} (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    ps.sum.totalDegree ≤ D := by
  induction ps with
  | nil => simp
  | cons q tl ih =>
    simp only [List.sum_cons]
    exact (MvPolynomial.totalDegree_add q tl.sum).trans
      (max_le (h q (by simp)) (ih (fun r hr => h r (by simp [hr]))))

theorem totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree ≤ P.totalDegree := by
  simp only [MvPolynomial.totalDegree]
  refine Finset.sup_mono ?_
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact hm (by rw [h0, map_zero])

theorem totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (K : ℕ) (hf : ∀ i, (f i).totalDegree ≤ K)
    (P : MvPolynomial σ R) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ K * P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.bind₁_monomial]
  have h1 : (MvPolynomial.C (P.coeff s) * s.prod (fun i k => (f i) ^ k)).totalDegree ≤
      (MvPolynomial.C (P.coeff s)).totalDegree +
        (s.prod (fun i k => (f i) ^ k)).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (s.prod (fun i k => (f i) ^ k)).totalDegree ≤
      ∑ i ∈ s.support, ((f i) ^ (s i)).totalDegree :=
    MvPolynomial.totalDegree_finsetProd s.support (fun i => (f i) ^ (s i))
  have h3 : ∑ i ∈ s.support, ((f i) ^ (s i)).totalDegree ≤ ∑ i ∈ s.support, K * s i := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc
      ((f i) ^ (s i)).totalDegree ≤ s i * (f i).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ s i * K := Nat.mul_le_mul_left _ (hf i)
      _ = K * s i := Nat.mul_comm _ _
  have h4 : ∑ i ∈ s.support, K * s i = K * (s.sum (fun _ k => k)) := by
    rw [← Finset.mul_sum, Finsupp.sum]
  have h5 : s.sum (fun _ k => k) ≤ P.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun m : σ →₀ ℕ => m.sum (fun _ e => e)) hs
  calc
    (MvPolynomial.C (P.coeff s) * s.prod (fun i k => (f i) ^ k)).totalDegree
      ≤ 0 + ∑ i ∈ s.support, K * s i := by
        rw [MvPolynomial.totalDegree_C] at h1
        exact h1.trans (Nat.add_le_add_left (h2.trans h3) 0)
    _ = K * (s.sum (fun _ k => k)) := by rw [zero_add, h4]
    _ ≤ K * P.totalDegree := Nat.mul_le_mul_left K h5

theorem eval_bind₁ {σ τ R : Type*} [CommSemiring R]
    (g : τ → R) (h : σ → MvPolynomial τ R) (φ : MvPolynomial σ R) :
    (MvPolynomial.bind₁ h φ).eval g = φ.eval (fun i => (h i).eval g) :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id R) g h φ

/-! ### Exact Gate-by-Gate Probabilistic Polynomial Lemmas -/

/-- Exact degree-`(p - 1)` Fermat polynomial for an unbounded fan-in `MOD_p` gate over `ZMod p`. -/
noncomputable def modpGatePoly (p : ℕ) {n : ℕ} (ps : List (MvPolynomial (Fin n) (ZMod p))) :
    MvPolynomial (Fin n) (ZMod p) :=
  ps.sum ^ (p - 1)

theorem modpGatePoly_totalDegree_le (p : ℕ) {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) {D : ℕ}
    (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    (modpGatePoly p ps).totalDegree ≤ (p - 1) * D := by
  calc
    (ps.sum ^ (p - 1)).totalDegree ≤ (p - 1) * ps.sum.totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    _ ≤ (p - 1) * D := Nat.mul_le_mul_left _ (totalDegree_list_sum_le ps h)

theorem modpGatePoly_eval_exact (p : ℕ) [Fact p.Prime] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) (bs : List Bool) (v : Fin n → ZMod p)
    (heval : ps.map (MvPolynomial.eval v) = bs.map (boolToZMod p)) :
    (modpGatePoly p ps).eval v = boolToZMod p (modqBool p bs) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hsum : (ps.sum).eval v = ((bs.count true : ℕ) : ZMod p) := by
    rw [map_list_sum, heval, list_map_boolToZMod_sum]
  simp only [modpGatePoly, map_pow, hsum, modqBool]
  by_cases hdiv : bs.count true % p = 0
  · have hzero : ((bs.count true : ℕ) : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hdiv
    simp only [hdiv, ne_eq, not_true_eq_false, decide_false, boolToZMod_false, hzero]
    exact zero_pow (by omega)
  · have hne : ((bs.count true : ℕ) : ZMod p) ≠ 0 := by
      intro hzero
      rw [ZMod.natCast_eq_zero_iff] at hzero
      exact hdiv (Nat.mod_eq_zero_of_dvd hzero)
    simp only [hdiv, ne_eq, not_false_eq_true, decide_true, boolToZMod_true]
    exact ZMod.pow_card_sub_one_eq_one hne

/-- `ℓ`-seed Razborov–Smolensky randomized polynomial for an unbounded fan-in `OR` gate over `ZMod p`. -/
noncomputable def orGatePoly (p ℓ m : ℕ) {n : ℕ} (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) : MvPolynomial (Fin n) (ZMod p) :=
  1 - ∏ j : Fin ℓ, (1 - (∑ i : Fin m, MvPolynomial.C (r j i) * ps.getD i.val 0) ^ (p - 1))

theorem orGatePoly_totalDegree_le (p ℓ m : ℕ) {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) {D : ℕ}
    (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    (orGatePoly p ℓ m ps r).totalDegree ≤ (p - 1) * ℓ * D := by
  unfold orGatePoly
  refine (totalDegree_one_sub_le _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd (Finset.univ : Finset (Fin ℓ))
    (fun j => 1 - (∑ i : Fin m, MvPolynomial.C (r j i) * ps.getD i.val 0) ^ (p - 1))).trans ?_
  have hterm : ∀ j : Fin ℓ,
      (1 - (∑ i : Fin m, MvPolynomial.C (r j i) * ps.getD i.val 0) ^ (p - 1)).totalDegree ≤
      (p - 1) * D := by
    intro j
    refine (totalDegree_one_sub_le _).trans ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    refine (MvPolynomial.totalDegree_finsetSum (Finset.univ : Finset (Fin m))
      (fun i => MvPolynomial.C (r j i) * ps.getD i.val 0)).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    have hget : (ps.getD i.val 0).totalDegree ≤ D := by
      by_cases hi : i.val < ps.length
      · have hgd : ps.getD i.val 0 = ps[i.val] := by simp [List.getD, hi]
        rw [hgd]
        exact h ps[i.val] (List.getElem_mem hi)
      · have hgd : ps.getD i.val 0 = 0 := by
          simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
        rw [hgd]
        simp
    calc
      (MvPolynomial.C (r j i) * ps.getD i.val 0).totalDegree
        ≤ (MvPolynomial.C (r j i)).totalDegree + (ps.getD i.val 0).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = (ps.getD i.val 0).totalDegree := by simp [MvPolynomial.totalDegree_C]
      _ ≤ D := hget
  refine (Finset.sum_le_sum (fun j _ => hterm j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

/-- Pure finite bijection counting lemma: for any nonzero vector `y : Fin m → ZMod p`,
exact cardinality of `{v | ∑ v_i y_i = 0}` times `p` equals `|Fin m → ZMod p|`. -/
theorem inner_prod_zero_card_mul_eq (p m : ℕ) [Fact p.Prime]
    (y : Fin m → ZMod p) (hy : ∃ i₀ : Fin m, y i₀ ≠ 0) :
    (Finset.univ.filter (fun v : Fin m → ZMod p => ∑ i : Fin m, v i * y i = 0)).card * p =
    Fintype.card (Fin m → ZMod p) := by
  rcases hy with ⟨i₀, hi₀⟩
  let Bad := Finset.univ.filter (fun v : Fin m → ZMod p => ∑ i : Fin m, v i * y i = 0)
  have hsum_upd : ∀ (w : Fin m → ZMod p) (a : ZMod p),
      ∑ i : Fin m, Function.update w i₀ a i * y i =
      (∑ i : Fin m, w i * y i) + (a - w i₀) * y i₀ := by
    intro w a
    have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun i => Function.update w i₀ a i * y i)
      (Finset.mem_univ i₀)
    have h2 := Finset.add_sum_erase (s := Finset.univ) (f := fun i => w i * y i)
      (Finset.mem_univ i₀)
    have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update w i₀ a i * y i =
        ∑ i ∈ Finset.univ.erase i₀, w i * y i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [Function.update_of_ne hne]
    rw [← h1, ← h2, herase, Function.update_self]
    ring
  let e : {v : Fin m → ZMod p // v ∈ Bad} × ZMod p ≃ (Fin m → ZMod p) :=
    { toFun := fun ⟨⟨v, _⟩, c⟩ => Function.update v i₀ (v i₀ + c)
      invFun := fun w =>
        let c := (y i₀)⁻¹ * (∑ i : Fin m, w i * y i)
        let v := Function.update w i₀ (w i₀ - c)
        have hv : v ∈ Bad := by
          simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, v, c]
          rw [hsum_upd]
          have hmul : (w i₀ - (y i₀)⁻¹ * ∑ i, w i * y i - w i₀) * y i₀ =
              -(∑ i, w i * y i) := by
            calc
              (w i₀ - (y i₀)⁻¹ * ∑ i, w i * y i - w i₀) * y i₀
                = -((∑ i, w i * y i) * ((y i₀)⁻¹ * y i₀)) := by ring
              _ = -(∑ i, w i * y i) := by rw [inv_mul_cancel₀ hi₀, mul_one]
          rw [hmul, add_neg_cancel]
        (⟨v, hv⟩, c)
      left_inv := by
        rintro ⟨⟨v, hv⟩, c⟩
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hc : (y i₀)⁻¹ * ∑ i, Function.update v i₀ (v i₀ + c) i * y i = c := by
          rw [hsum_upd, hv, zero_add]
          calc
            (y i₀)⁻¹ * ((v i₀ + c - v i₀) * y i₀) = c * ((y i₀)⁻¹ * y i₀) := by ring
            _ = c := by rw [inv_mul_cancel₀ hi₀, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          funext i
          dsimp only
          rw [hc]
          by_cases h : i = i₀
          · subst h; simp
          · simp [Function.update_of_ne h]
        · exact hc
      right_inv := by
        intro w
        funext i
        dsimp only
        by_cases h : i = i₀
        · subst h; simp
        · simp [Function.update_of_ne h] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hcard
  exact hcard

/-- Exact `OR`-gate finite-seed error bound: for EVERY Boolean vector `bs : List Bool` of length `m`,
the number of seeds `r : Fin ℓ → Fin m → ZMod p` where `orGatePoly` disagrees with
`bs.any id` satisfies `Bad.card * p ^ ℓ ≤ |Seed|`. -/
theorem orGatePoly_error_card_le (p ℓ m : ℕ) [Fact p.Prime] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) (bs : List Bool) (v : Fin n → ZMod p)
    (hm : ps.length = m)
    (heval : ps.map (MvPolynomial.eval v) = bs.map (boolToZMod p)) :
    (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (orGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.any id))).card * p ^ ℓ ≤
    Fintype.card (Fin ℓ → Fin m → ZMod p) := by
  have hp : p.Prime := Fact.out
  have hlen : ps.length = bs.length := by
    have := congrArg List.length heval
    simpa using this
  have hbm : bs.length = m := hlen.symm.trans hm
  have hget : ∀ i : Fin m, (ps.getD i.val 0).eval v = boolToZMod p (bs[i.val]'(hbm.symm ▸ i.isLt)) := by
    intro i
    have hi_ps : i.val < ps.length := hm.symm ▸ i.isLt
    have hi_bs : i.val < bs.length := hbm.symm ▸ i.isLt
    have hgd : ps.getD i.val 0 = ps[i.val] := by simp [List.getD, hi_ps]
    rw [hgd]
    have h := congrArg (fun l => l[i.val]?) heval
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi_ps,
      List.getElem?_eq_getElem hi_bs] at h
    simpa using h
  have heval_or : ∀ r : Fin ℓ → Fin m → ZMod p,
      (orGatePoly p ℓ m ps r).eval v =
      1 - ∏ j : Fin ℓ, (1 - (∑ i : Fin m, r j i * (ps.getD i.val 0).eval v) ^ (p - 1)) := by
    intro r
    simp [orGatePoly, map_sub, map_one, map_prod, map_pow, map_sum, map_mul]
  by_cases hany : bs.any id = true
  · have hex : ∃ i₀ : Fin m, (ps.getD i₀.val 0).eval v ≠ 0 := by
      rw [List.any_eq_true] at hany
      rcases hany with ⟨b, hb, hbtrue⟩
      rw [id_eq] at hbtrue; subst hbtrue
      rcases List.mem_iff_getElem.mp hb with ⟨idx, hidx, hval⟩
      refine ⟨⟨idx, hbm ▸ hidx⟩, ?_⟩
      rw [hget ⟨idx, hbm ▸ hidx⟩]
      simp [hval]
    let y : Fin m → ZMod p := fun i => (ps.getD i.val 0).eval v
    let SingleBad : Finset (Fin m → ZMod p) :=
      Finset.univ.filter (fun w => ∑ i, w i * y i = 0)
    have hfilter_eq : Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        (orGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.any id)) =
        Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p => ∀ j : Fin ℓ, r j ∈ SingleBad) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hany, boolToZMod_true, heval_or,
        SingleBad]
      constructor
      · intro hne j
        by_contra hnz
        have hpow : (∑ i : Fin m, r j i * y i) ^ (p - 1) = 1 :=
          ZMod.pow_card_sub_one_eq_one hnz
        have hprod0 : ∏ k : Fin ℓ, (1 - (∑ i : Fin m, r k i * y i) ^ (p - 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hpow, sub_self])
        exact hne (by rw [hprod0, sub_zero])
      · intro hall heq
        have hprod1 : ∏ k : Fin ℓ, (1 - (∑ i : Fin m, r k i * y i) ^ (p - 1)) = 1 := by
          refine Finset.prod_eq_one (fun k _ => ?_)
          have hk := hall k
          have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
          rw [hk, zero_pow hp1, sub_zero]
        rw [hprod1, sub_self] at heq
        exact one_ne_zero heq.symm
    rw [hfilter_eq]
    let eAll : {r : Fin ℓ → Fin m → ZMod p // ∀ j, r j ∈ SingleBad} ≃
        (Fin ℓ → {w : Fin m → ZMod p // w ∈ SingleBad}) :=
      { toFun := fun ⟨r, hr⟩ j => ⟨r j, hr j⟩
        invFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_all : (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        ∀ j : Fin ℓ, r j ∈ SingleBad)).card = SingleBad.card ^ ℓ := by
      have h1 : (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
          ∀ j : Fin ℓ, r j ∈ SingleBad)).card =
          Fintype.card {r : Fin ℓ → Fin m → ZMod p // ∀ j, r j ∈ SingleBad} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        exact { toFun := fun ⟨r, hr⟩ => ⟨r, (Finset.mem_filter.mp hr).2⟩
                invFun := fun ⟨r, hr⟩ => ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
      rw [h1, Fintype.card_congr eAll, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcard_all, ← mul_pow, inner_prod_zero_card_mul_eq p m y hex]
    simp only [Fintype.card_fun, Fintype.card_fin, le_refl]
  · have hall_false : bs.any id = false := by cases h : bs.any id <;> simp_all
    have hzero : ∀ i : Fin m, (ps.getD i.val 0).eval v = 0 := by
      intro i
      rw [hget i]
      have hbi : bs[i.val]'(hbm.symm ▸ i.isLt) = false := by
        by_contra hne
        have htrue : bs[i.val]'(hbm.symm ▸ i.isLt) = true := by
          cases h : bs[i.val]'(hbm.symm ▸ i.isLt) <;> simp_all
        have : bs.any id = true := List.any_eq_true.mpr ⟨true, htrue ▸ List.getElem_mem _, rfl⟩
        rw [this] at hall_false
        exact Bool.noConfusion hall_false
      simp [hbi]
    have hempty : Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
        (orGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.any id)) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not, hall_false, boolToZMod_false, heval_or]
      have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
      have hprod1 : ∏ j : Fin ℓ, (1 - (∑ i : Fin m, r j i * (ps.getD i.val 0).eval v) ^ (p - 1)) = 1 := by
        refine Finset.prod_eq_one (fun j _ => ?_)
        have hs0 : ∑ i : Fin m, r j i * (ps.getD i.val 0).eval v = 0 :=
          Finset.sum_eq_zero (fun i _ => by rw [hzero i, mul_zero])
        rw [hs0, zero_pow hp1, sub_zero]
      rw [hprod1, sub_self]
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- Dual `ℓ`-seed Razborov–Smolensky randomized polynomial for an unbounded fan-in `AND` gate
via De Morgan (`1 - OR(1 - y)`). -/
noncomputable def andGatePoly (p ℓ m : ℕ) {n : ℕ} (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) : MvPolynomial (Fin n) (ZMod p) :=
  1 - orGatePoly p ℓ m (ps.map (fun q => 1 - q)) r

theorem andGatePoly_totalDegree_le (p ℓ m : ℕ) {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p)))
    (r : Fin ℓ → Fin m → ZMod p) {D : ℕ}
    (h : ∀ q ∈ ps, q.totalDegree ≤ D) :
    (andGatePoly p ℓ m ps r).totalDegree ≤ (p - 1) * ℓ * D := by
  refine (totalDegree_one_sub_le _).trans ?_
  refine orGatePoly_totalDegree_le p ℓ m (ps.map (fun q => 1 - q)) r (fun q hq => ?_)
  rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
  exact (totalDegree_one_sub_le q₀).trans (h q₀ hq₀)

theorem andGatePoly_error_card_le (p ℓ m : ℕ) [Fact p.Prime] {n : ℕ}
    (ps : List (MvPolynomial (Fin n) (ZMod p))) (bs : List Bool) (v : Fin n → ZMod p)
    (hm : ps.length = m)
    (heval : ps.map (MvPolynomial.eval v) = bs.map (boolToZMod p)) :
    (Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (andGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.all id))).card * p ^ ℓ ≤
    Fintype.card (Fin ℓ → Fin m → ZMod p) := by
  have heval_not : (ps.map (fun q => 1 - q)).map (MvPolynomial.eval v) =
      (bs.map (!·)).map (boolToZMod p) := by
    rw [List.map_map, List.map_map]
    have h1 : (ps.map (MvPolynomial.eval v)).map (fun z => 1 - z) =
        (bs.map (boolToZMod p)).map (fun z => 1 - z) := congrArg (List.map (fun z => 1 - z)) heval
    rw [List.map_map, List.map_map] at h1
    convert h1 using 1
    · congr 1; funext q; simp
    · congr 1; funext b; exact boolToZMod_not p b
  have hall_eq : bs.all id = !((bs.map (!·)).any id) := by
    have haux : ∀ l : List Bool, l.all id = !((l.map (!·)).any id) := by
      intro l
      induction l with
      | nil => rfl
      | cons b tl ih =>
        cases b
        · simp
        · simp [ih]
    exact haux bs
  have hfilter : Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (andGatePoly p ℓ m ps r).eval v ≠ boolToZMod p (bs.all id)) =
      Finset.univ.filter (fun r : Fin ℓ → Fin m → ZMod p =>
      (orGatePoly p ℓ m (ps.map (fun q => 1 - q)) r).eval v ≠
        boolToZMod p ((bs.map (!·)).any id)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, andGatePoly, map_sub, map_one,
      hall_eq, boolToZMod_not, ne_eq, sub_right_inj]
  rw [hfilter]
  exact orGatePoly_error_card_le p ℓ m (ps.map (fun q => 1 - q)) (bs.map (!·)) v
    (by simp [hm]) heval_not

/-! ### Recursive Finite Seed Space, Composition, Union Bound & Pigeonhole Averaging -/

mutual
/-- Finite product seed space for an entire `AC0pCircuit p n`. -/
def SeedSpace (p ℓ : ℕ) {n : ℕ} : AC0pCircuit p n → Type
  | .var _ => Unit
  | .const _ => Unit
  | .not c => SeedSpace p ℓ c
  | .or cs => (Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs
  | .and cs => (Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs
  | .modq cs => SeedSpaceList p ℓ cs

def SeedSpaceList (p ℓ : ℕ) {n : ℕ} : List (AC0pCircuit p n) → Type
  | [] => Unit
  | c :: cs => SeedSpace p ℓ c × SeedSpaceList p ℓ cs
end

mutual
@[implicit_reducible]
def seedSpaceFintype (p ℓ : ℕ) [NeZero p] {n : ℕ} : (c : AC0pCircuit p n) → Fintype (SeedSpace p ℓ c)
  | .var _ => inferInstanceAs (Fintype Unit)
  | .const _ => inferInstanceAs (Fintype Unit)
  | .not c => seedSpaceFintype p ℓ c
  | .or cs =>
      letI := seedSpaceListFintype p ℓ cs
      inferInstanceAs (Fintype ((Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs))
  | .and cs =>
      letI := seedSpaceListFintype p ℓ cs
      inferInstanceAs (Fintype ((Fin ℓ → Fin cs.length → ZMod p) × SeedSpaceList p ℓ cs))
  | .modq cs => seedSpaceListFintype p ℓ cs

@[implicit_reducible]
def seedSpaceListFintype (p ℓ : ℕ) [NeZero p] {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → Fintype (SeedSpaceList p ℓ cs)
  | [] => inferInstanceAs (Fintype Unit)
  | c :: cs =>
      letI := seedSpaceFintype p ℓ c
      letI := seedSpaceListFintype p ℓ cs
      inferInstanceAs (Fintype (SeedSpace p ℓ c × SeedSpaceList p ℓ cs))
end

instance instFintypeSeedSpace (p ℓ : ℕ) [NeZero p] {n : ℕ} (c : AC0pCircuit p n) :
    Fintype (SeedSpace p ℓ c) := seedSpaceFintype p ℓ c

instance instFintypeSeedSpaceList (p ℓ : ℕ) [NeZero p] {n : ℕ} (cs : List (AC0pCircuit p n)) :
    Fintype (SeedSpaceList p ℓ cs) := seedSpaceListFintype p ℓ cs

mutual
theorem seedSpaceNonempty (p ℓ : ℕ) {n : ℕ} : (c : AC0pCircuit p n) → Nonempty (SeedSpace p ℓ c)
  | .var _ => ⟨()⟩
  | .const _ => ⟨()⟩
  | .not c => seedSpaceNonempty p ℓ c
  | .or cs =>
      let ⟨ω⟩ := seedSpaceListNonempty p ℓ cs
      ⟨(fun _ _ => 0, ω)⟩
  | .and cs =>
      let ⟨ω⟩ := seedSpaceListNonempty p ℓ cs
      ⟨(fun _ _ => 0, ω)⟩
  | .modq cs => seedSpaceListNonempty p ℓ cs

theorem seedSpaceListNonempty (p ℓ : ℕ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → Nonempty (SeedSpaceList p ℓ cs)
  | [] => ⟨()⟩
  | c :: cs =>
      let ⟨ω₁⟩ := seedSpaceNonempty p ℓ c
      let ⟨ω₂⟩ := seedSpaceListNonempty p ℓ cs
      ⟨(ω₁, ω₂)⟩
end

instance instNonemptySeedSpace (p ℓ : ℕ) {n : ℕ} (c : AC0pCircuit p n) :
    Nonempty (SeedSpace p ℓ c) := seedSpaceNonempty p ℓ c

mutual
/-- Recursive probabilistic polynomial `circuitPoly p ℓ c ω` attached to seed `ω : SeedSpace p ℓ c`. -/
noncomputable def circuitPoly (p ℓ : ℕ) {n : ℕ} :
    (c : AC0pCircuit p n) → SeedSpace p ℓ c → MvPolynomial (Fin n) (ZMod p)
  | .var i, _ => MvPolynomial.X i
  | .const b, _ => MvPolynomial.C (boolToZMod p b)
  | .not c, ω => 1 - circuitPoly p ℓ c ω
  | .or cs, (r, ωs) => orGatePoly p ℓ cs.length (circuitPolyList p ℓ cs ωs) r
  | .and cs, (r, ωs) => andGatePoly p ℓ cs.length (circuitPolyList p ℓ cs ωs) r
  | .modq cs, ωs => modpGatePoly p (circuitPolyList p ℓ cs ωs)

noncomputable def circuitPolyList (p ℓ : ℕ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → SeedSpaceList p ℓ cs → List (MvPolynomial (Fin n) (ZMod p))
  | [], _ => []
  | c :: cs, (ω, ωs) => circuitPoly p ℓ c ω :: circuitPolyList p ℓ cs ωs
end

theorem circuitPolyList_length (p ℓ : ℕ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → (ωs : SeedSpaceList p ℓ cs) →
    (circuitPolyList p ℓ cs ωs).length = cs.length
  | [], _ => rfl
  | c :: cs, (_, ωs) => by
      simp only [circuitPolyList, List.length_cons, circuitPolyList_length p ℓ cs ωs]

mutual
/-- Exact degree bound: EVERY seed yields a polynomial of `totalDegree ≤ ((p - 1) * ℓ) ^ c.depth`. -/
theorem circuitPoly_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ} :
    (c : AC0pCircuit p n) → (ω : SeedSpace p ℓ c) →
    (circuitPoly p ℓ c ω).totalDegree ≤ ((p - 1) * ℓ) ^ c.depth
  | .var i, _ => by
      simp only [circuitPoly, AC0pCircuit.depth_var, pow_zero]
      exact le_of_eq (MvPolynomial.totalDegree_X i)
  | .const b, _ => by
      simp [circuitPoly]
  | .not c, ω => by
      simp only [circuitPoly, AC0pCircuit.depth_not]
      exact (totalDegree_one_sub_le _).trans (circuitPoly_totalDegree_le p ℓ hℓ c ω)
  | .or cs, (r, ωs) => by
      simp only [circuitPoly, AC0pCircuit.depth]
      have hsub := circuitPolyList_totalDegree_le p ℓ hℓ cs ωs
      have hdeg := orGatePoly_totalDegree_le p ℓ cs.length (circuitPolyList p ℓ cs ωs) r hsub
      calc
        _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := hdeg
        _ = ((p - 1) * ℓ) ^ (1 + AC0pCircuit.depthList cs) := by
          rw [add_comm, pow_succ, mul_comm]
  | .and cs, (r, ωs) => by
      simp only [circuitPoly, AC0pCircuit.depth]
      have hsub := circuitPolyList_totalDegree_le p ℓ hℓ cs ωs
      have hdeg := andGatePoly_totalDegree_le p ℓ cs.length (circuitPolyList p ℓ cs ωs) r hsub
      calc
        _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := hdeg
        _ = ((p - 1) * ℓ) ^ (1 + AC0pCircuit.depthList cs) := by
          rw [add_comm, pow_succ, mul_comm]
  | .modq cs, ωs => by
      simp only [circuitPoly, AC0pCircuit.depth]
      have hsub := circuitPolyList_totalDegree_le p ℓ hℓ cs ωs
      have hdeg := modpGatePoly_totalDegree_le p (circuitPolyList p ℓ cs ωs) hsub
      calc
        _ ≤ (p - 1) * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := hdeg
        _ ≤ ((p - 1) * ℓ) * ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs := by
          refine Nat.mul_le_mul_right _ ?_
          exact Nat.le_mul_of_pos_right _ (by omega)
        _ = ((p - 1) * ℓ) ^ (1 + AC0pCircuit.depthList cs) := by
          rw [add_comm, pow_succ, mul_comm]

theorem circuitPolyList_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ} :
    (cs : List (AC0pCircuit p n)) → (ωs : SeedSpaceList p ℓ cs) →
    ∀ q ∈ circuitPolyList p ℓ cs ωs, q.totalDegree ≤ ((p - 1) * ℓ) ^ AC0pCircuit.depthList cs
  | [], _, q, hq => by simp [circuitPolyList] at hq
  | c :: cs, (ω, ωs), q, hq => by
      have hp : p.Prime := Fact.out
      have hbase : 1 ≤ (p - 1) * ℓ := by
        have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
        exact Nat.mul_pos hp1 (by omega)
      simp only [circuitPolyList, List.mem_cons] at hq
      simp only [AC0pCircuit.depthList]
      rcases hq with rfl | htl
      · exact (circuitPoly_totalDegree_le p ℓ hℓ c ω).trans
          (Nat.pow_le_pow_right hbase (le_max_left _ _))
      · exact (circuitPolyList_totalDegree_le p ℓ hℓ cs ωs q htl).trans
          (Nat.pow_le_pow_right hbase (le_max_right _ _))
end

/-- Product-space union-bound helper on finite types (pure `ℕ` cardinality). -/
private theorem card_filter_prod_or_le {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter (fun z : α × β => P z.1 ∨ Q z.2)).card ≤
    (Finset.univ.filter P).card * Fintype.card β + Fintype.card α * (Finset.univ.filter Q).card := by
  classical
  have hsub : Finset.univ.filter (fun z : α × β => P z.1 ∨ Q z.2) ⊆
      (Finset.univ.filter P ×ˢ (Finset.univ : Finset β)) ∪
      ((Finset.univ : Finset α) ×ˢ Finset.univ.filter Q) := by
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    simp [hab]
  calc
    (Finset.univ.filter (fun z : α × β => P z.1 ∨ Q z.2)).card
      ≤ ((Finset.univ.filter P ×ˢ (Finset.univ : Finset β)) ∪
          ((Finset.univ : Finset α) ×ˢ Finset.univ.filter Q)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter P ×ˢ (Finset.univ : Finset β)).card +
          ((Finset.univ : Finset α) ×ˢ Finset.univ.filter Q).card := Finset.card_union_le _ _
    _ = (Finset.univ.filter P).card * Fintype.card β +
          Fintype.card α * (Finset.univ.filter Q).card := by
      simp [Finset.card_product]

mutual
/-- Exact finite-seed pointwise union bound: for EVERY fixed input `x : Fin n → Bool`,
`BadSeeds(x).card * p ^ ℓ ≤ c.size * |SeedSpace p ℓ c|`. -/
theorem circuitPoly_bad_seeds_le (p ℓ : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → Bool) :
    (c : AC0pCircuit p n) →
    (Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
      (circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (c.eval x))).card * p ^ ℓ ≤
    c.size * Fintype.card (SeedSpace p ℓ c)
  | .var i => by
      have hempty : Finset.univ.filter (fun ω : SeedSpace p ℓ (.var i) =>
          (circuitPoly p ℓ (.var i) ω).eval (boolToZMod p ∘ x) ≠
          boolToZMod p ((AC0pCircuit.var (q := p) i).eval x)) = ∅ := by
        ext ω; simp [circuitPoly]
      rw [hempty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  | .const b => by
      have hempty : Finset.univ.filter (fun ω : SeedSpace p ℓ (.const b) =>
          (circuitPoly p ℓ (.const b) ω).eval (boolToZMod p ∘ x) ≠
          boolToZMod p ((AC0pCircuit.const (q := p) (n := n) b).eval x)) = ∅ := by
        ext ω; simp [circuitPoly]
      rw [hempty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  | .not c => by
      change (Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
          (1 - circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (!(c.eval x)))).card * p ^ ℓ ≤
        (c.size + 1) * Fintype.card (SeedSpace p ℓ c)
      have hfilter : Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
          (1 - circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (!(c.eval x))) =
          Finset.univ.filter (fun ω : SeedSpace p ℓ c =>
          (circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (c.eval x)) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub, map_one,
          boolToZMod_not, ne_eq, sub_right_inj]
      rw [hfilter]
      exact (circuitPoly_bad_seeds_le p ℓ x c).trans
        (Nat.mul_le_mul_right _ (Nat.le_succ _))
  | .modq cs => by
      change (Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
          (modpGatePoly p (circuitPolyList p ℓ cs ωs)).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (modqBool p (AC0pCircuit.evalList cs x)))).card * p ^ ℓ ≤
        (1 + AC0pCircuit.sizeList cs) * Fintype.card (SeedSpaceList p ℓ cs)
      have hsub : Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
          (modpGatePoly p (circuitPolyList p ℓ cs ωs)).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (modqBool p (AC0pCircuit.evalList cs x))) ⊆
          Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
          (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
          (AC0pCircuit.evalList cs x).map (boolToZMod p)) := by
        intro ωs hωs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hωs ⊢
        intro heval
        exact hωs (modpGatePoly_eval_exact p (circuitPolyList p ℓ cs ωs)
          (AC0pCircuit.evalList cs x) (boolToZMod p ∘ x) heval)
      calc
        _ ≤ (Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
              (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
              (AC0pCircuit.evalList cs x).map (boolToZMod p))).card * p ^ ℓ :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ AC0pCircuit.sizeList cs * Fintype.card (SeedSpaceList p ℓ cs) :=
            circuitPolyList_bad_seeds_le p ℓ x cs
        _ ≤ (1 + AC0pCircuit.sizeList cs) * Fintype.card (SeedSpaceList p ℓ cs) :=
            Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  | .or cs => by
      let α := Fin ℓ → Fin cs.length → ZMod p
      let β := SeedSpaceList p ℓ cs
      let Bad : α × β → Prop := fun z =>
        (circuitPoly p ℓ (.or cs) z).eval (boolToZMod p ∘ x) ≠
        boolToZMod p ((AC0pCircuit.or cs).eval x)
      let Q : β → Prop := fun ωs =>
        (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
        (AC0pCircuit.evalList cs x).map (boolToZMod p)
      have hcard_fiber : ∀ ωs : β, ¬Q ωs →
          (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤ Fintype.card α := by
        intro ωs hgood
        simp only [Q, not_not] at hgood
        exact orGatePoly_error_card_le p ℓ cs.length (circuitPolyList p ℓ cs ωs)
          (AC0pCircuit.evalList cs x) (boolToZMod p ∘ x)
          (circuitPolyList_length p ℓ cs ωs) hgood
      have hsum : (Finset.univ.filter Bad).card * p ^ ℓ =
          ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.card_eq_sum_ones]
        have hprod : (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ := rfl
        rw [Finset.sum_filter, hprod, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun ωs _ => ?_)
        rw [Finset.card_filter]
      change (Finset.univ.filter Bad).card * p ^ ℓ ≤
        (1 + AC0pCircuit.sizeList cs) * Fintype.card (α × β)
      rw [hsum, Fintype.card_prod]
      have hbound : ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤
          ∑ ωs : β, (Fintype.card α + if Q ωs then Fintype.card α * p ^ ℓ else 0) := by
        refine Finset.sum_le_sum (fun ωs _ => ?_)
        by_cases hq : Q ωs
        · simp only [hq, ↓reduceIte]
          have h1 : (Finset.univ.filter (fun r : α => Bad (r, ωs))).card ≤ Fintype.card α :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_left _ _)
        · simp only [hq, ↓reduceIte, add_zero]
          exact hcard_fiber ωs hq
      refine hbound.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hchild := circuitPolyList_bad_seeds_le p ℓ x cs
      have h2 : (Finset.univ.filter Q).card * (Fintype.card α * p ^ ℓ) =
          Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ) := by ring
      rw [h2]
      calc
        Fintype.card β * Fintype.card α + Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ)
          ≤ Fintype.card β * Fintype.card α +
              Fintype.card α * (AC0pCircuit.sizeList cs * Fintype.card β) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hchild) _
        _ = (1 + AC0pCircuit.sizeList cs) * (Fintype.card α * Fintype.card β) := by ring
  | .and cs => by
      let α := Fin ℓ → Fin cs.length → ZMod p
      let β := SeedSpaceList p ℓ cs
      let Bad : α × β → Prop := fun z =>
        (circuitPoly p ℓ (.and cs) z).eval (boolToZMod p ∘ x) ≠
        boolToZMod p ((AC0pCircuit.and cs).eval x)
      let Q : β → Prop := fun ωs =>
        (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
        (AC0pCircuit.evalList cs x).map (boolToZMod p)
      have hcard_fiber : ∀ ωs : β, ¬Q ωs →
          (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤ Fintype.card α := by
        intro ωs hgood
        simp only [Q, not_not] at hgood
        exact andGatePoly_error_card_le p ℓ cs.length (circuitPolyList p ℓ cs ωs)
          (AC0pCircuit.evalList cs x) (boolToZMod p ∘ x)
          (circuitPolyList_length p ℓ cs ωs) hgood
      have hsum : (Finset.univ.filter Bad).card * p ^ ℓ =
          ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.card_eq_sum_ones]
        have hprod : (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ := rfl
        rw [Finset.sum_filter, hprod, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun ωs _ => ?_)
        rw [Finset.card_filter]
      change (Finset.univ.filter Bad).card * p ^ ℓ ≤
        (1 + AC0pCircuit.sizeList cs) * Fintype.card (α × β)
      rw [hsum, Fintype.card_prod]
      have hbound : ∑ ωs : β, (Finset.univ.filter (fun r : α => Bad (r, ωs))).card * p ^ ℓ ≤
          ∑ ωs : β, (Fintype.card α + if Q ωs then Fintype.card α * p ^ ℓ else 0) := by
        refine Finset.sum_le_sum (fun ωs _ => ?_)
        by_cases hq : Q ωs
        · simp only [hq, ↓reduceIte]
          have h1 : (Finset.univ.filter (fun r : α => Bad (r, ωs))).card ≤ Fintype.card α :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_left _ _)
        · simp only [hq, ↓reduceIte, add_zero]
          exact hcard_fiber ωs hq
      refine hbound.trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hchild := circuitPolyList_bad_seeds_le p ℓ x cs
      have h2 : (Finset.univ.filter Q).card * (Fintype.card α * p ^ ℓ) =
          Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ) := by ring
      rw [h2]
      calc
        Fintype.card β * Fintype.card α + Fintype.card α * ((Finset.univ.filter Q).card * p ^ ℓ)
          ≤ Fintype.card β * Fintype.card α +
              Fintype.card α * (AC0pCircuit.sizeList cs * Fintype.card β) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hchild) _
        _ = (1 + AC0pCircuit.sizeList cs) * (Fintype.card α * Fintype.card β) := by ring

theorem circuitPolyList_bad_seeds_le (p ℓ : ℕ) [Fact p.Prime] {n : ℕ}
    (x : Fin n → Bool) :
    (cs : List (AC0pCircuit p n)) →
    (Finset.univ.filter (fun ωs : SeedSpaceList p ℓ cs =>
      (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
      (AC0pCircuit.evalList cs x).map (boolToZMod p))).card * p ^ ℓ ≤
    AC0pCircuit.sizeList cs * Fintype.card (SeedSpaceList p ℓ cs)
  | [] => by
      change (Finset.univ.filter (fun _ : Unit => ([] : List (ZMod p)) ≠ [])).card * p ^ ℓ ≤
        0 * Fintype.card Unit
      simp
  | c :: cs => by
      let P1 : SeedSpace p ℓ c → Prop := fun ω =>
        (circuitPoly p ℓ c ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (c.eval x)
      let P2 : SeedSpaceList p ℓ cs → Prop := fun ωs =>
        (circuitPolyList p ℓ cs ωs).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
        (AC0pCircuit.evalList cs x).map (boolToZMod p)
      have hsub : Finset.univ.filter (fun z : SeedSpace p ℓ c × SeedSpaceList p ℓ cs =>
          (circuitPolyList p ℓ (c :: cs) z).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
          (AC0pCircuit.evalList (c :: cs) x).map (boolToZMod p)) ⊆
          Finset.univ.filter (fun z : SeedSpace p ℓ c × SeedSpaceList p ℓ cs => P1 z.1 ∨ P2 z.2) := by
        intro ⟨ω, ωs⟩ hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, circuitPolyList,
          AC0pCircuit.evalList, List.map_cons, ne_eq, List.cons.injEq, not_and_or] at hz ⊢
        exact hz
      have hcard := (Finset.card_le_card hsub).trans (card_filter_prod_or_le P1 P2)
      have hc1 := circuitPoly_bad_seeds_le p ℓ x c
      have hc2 := circuitPolyList_bad_seeds_le p ℓ x cs
      change (Finset.univ.filter (fun z : SeedSpace p ℓ c × SeedSpaceList p ℓ cs =>
          (circuitPolyList p ℓ (c :: cs) z).map (MvPolynomial.eval (boolToZMod p ∘ x)) ≠
          (AC0pCircuit.evalList (c :: cs) x).map (boolToZMod p))).card * p ^ ℓ ≤
          (c.size + AC0pCircuit.sizeList cs) *
            Fintype.card (SeedSpace p ℓ c × SeedSpaceList p ℓ cs)
      rw [Fintype.card_prod]
      calc
        _ ≤ ((Finset.univ.filter P1).card * Fintype.card (SeedSpaceList p ℓ cs) +
              Fintype.card (SeedSpace p ℓ c) * (Finset.univ.filter P2).card) * p ^ ℓ :=
            Nat.mul_le_mul_right _ hcard
        _ = ((Finset.univ.filter P1).card * p ^ ℓ) * Fintype.card (SeedSpaceList p ℓ cs) +
              Fintype.card (SeedSpace p ℓ c) * ((Finset.univ.filter P2).card * p ^ ℓ) := by ring
        _ ≤ (c.size * Fintype.card (SeedSpace p ℓ c)) * Fintype.card (SeedSpaceList p ℓ cs) +
              Fintype.card (SeedSpace p ℓ c) *
                (AC0pCircuit.sizeList cs * Fintype.card (SeedSpaceList p ℓ cs)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hc1) (Nat.mul_le_mul_left _ hc2)
        _ = (c.size + AC0pCircuit.sizeList cs) *
              (Fintype.card (SeedSpace p ℓ c) * Fintype.card (SeedSpaceList p ℓ cs)) := by ring
end

/-- Pure finite pigeonhole lemma on a nonempty `Finset`: if `∑ ω ∈ s, f ω ≤ s.card * B`,
there exists `ω ∈ s` with `f ω ≤ B`. -/
theorem exists_le_of_sum_le_card_mul {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) (B : ℕ) (hsum : ∑ ω ∈ s, f ω ≤ s.card * B) :
    ∃ ω ∈ s, f ω ≤ B := by
  by_contra hall
  push Not at hall
  have hgt : s.card * B < ∑ ω ∈ s, f ω := by
    have h1 : s.card * (B + 1) ≤ ∑ ω ∈ s, f ω := by
      calc
        s.card * (B + 1) = ∑ _ω ∈ s, (B + 1) := by simp
        _ ≤ ∑ ω ∈ s, f ω := Finset.sum_le_sum (fun ω hω => hall ω hω)
    have hpos : 0 < s.card := Finset.card_pos.mpr hs
    nlinarith
  omega

/-- **Razborov–Smolensky Fixed Low-Degree Polynomial Approximation on ANY Subset `T`:**
For any prime `p`, `ℓ ≥ 1`, `C : AC0pCircuit p n`, and ANY `T : Finset (Fin n → Bool)`,
there exists a fixed polynomial `P : MvPolynomial (Fin n) (ZMod p)` with:
1. `P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth`, and
2. `|{x ∈ T | P(x) ≠ C(x)}| * p ^ ℓ ≤ C.size * T.card`. -/
theorem exists_low_degree_poly_approx_on_subset (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pCircuit p n) (T : Finset (Fin n → Bool)) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth ∧
      (T.filter (fun x => P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
        C.size * T.card := by
  let Ω := SeedSpace p ℓ C
  have hne : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
  have hdouble :
      ∑ ω : Ω, (T.filter (fun x =>
        (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
      Fintype.card Ω * (C.size * T.card) := by
    have hswap :
        ∑ ω : Ω, (T.filter (fun x =>
          (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card =
        ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
          (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    calc
      ∑ ω : Ω, (T.filter (fun x =>
          (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ
        = (∑ ω : Ω, (T.filter (fun x =>
            (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card) * p ^ ℓ := by
          rw [← Finset.sum_mul]
      _ = ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
            (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ := by
          rw [hswap, Finset.sum_mul]
      _ ≤ ∑ _x ∈ T, C.size * Fintype.card Ω :=
          Finset.sum_le_sum (fun x _ => circuitPoly_bad_seeds_le p ℓ x C)
      _ = Fintype.card Ω * (C.size * T.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  rcases exists_le_of_sum_le_card_mul (Finset.univ : Finset Ω) hne
      (fun ω => (T.filter (fun x =>
        (circuitPoly p ℓ C ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ)
      (C.size * T.card) (by simpa [Finset.card_univ] using hdouble) with ⟨ω₀, _, hω₀⟩
  exact ⟨circuitPoly p ℓ C ω₀, circuitPoly_totalDegree_le p ℓ hℓ C ω₀, hω₀⟩

/-- **Razborov–Smolensky Fixed Low-Degree Polynomial Approximation on `{0, 1}^n`:**
`E.card * p ^ ℓ ≤ C.size * 2 ^ n` with `P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth`. -/
theorem exists_low_degree_poly_approx (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pCircuit p n) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth ∧
      (Finset.univ.filter (fun x : Fin n → Bool =>
        P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
        C.size * 2 ^ n := by
  have h := exists_low_degree_poly_approx_on_subset p ℓ hℓ C (Finset.univ : Finset (Fin n → Bool))
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- Lifting `AC⁰[2]` polynomial approximation from `ZMod 2` to `GF4` on ANY subset `T`
(preserving degree `≤ ℓ ^ C.depth` and exact disagreement count). -/
theorem exists_low_degree_gf4_poly_approx_on_subset (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pCircuit 2 n) (T : Finset (Fin n → Bool)) :
    ∃ P : MvPolynomial (Fin n) GF4,
      P.totalDegree ≤ ℓ ^ C.depth ∧
      (T.filter (fun x =>
        P.eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) ≠
        GF4.zmod2ToGF4 (boolToZMod 2 (C.eval x)))).card * 2 ^ ℓ ≤
        C.size * T.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases exists_low_degree_poly_approx_on_subset 2 ℓ hℓ C T with ⟨P0, hdeg0, herr0⟩
  refine ⟨MvPolynomial.map GF4.zmod2ToGF4 P0, ?_, ?_⟩
  · calc
      (MvPolynomial.map GF4.zmod2ToGF4 P0).totalDegree ≤ P0.totalDegree :=
        totalDegree_map_le _ _
      _ ≤ ((2 - 1) * ℓ) ^ C.depth := hdeg0
      _ = ℓ ^ C.depth := by simp
  · have hmap_eval : ∀ x : Fin n → Bool,
        (MvPolynomial.map GF4.zmod2ToGF4 P0).eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) =
        GF4.zmod2ToGF4 (P0.eval (boolToZMod 2 ∘ x)) := by
      intro x
      have hcomp : (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) =
          GF4.zmod2ToGF4 ∘ (boolToZMod 2 ∘ x) := rfl
      rw [hcomp, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
    have hfeq : T.filter (fun x =>
        (MvPolynomial.map GF4.zmod2ToGF4 P0).eval (fun i => GF4.zmod2ToGF4 (boolToZMod 2 (x i))) ≠
        GF4.zmod2ToGF4 (boolToZMod 2 (C.eval x))) =
        T.filter (fun x => P0.eval (boolToZMod 2 ∘ x) ≠ boolToZMod 2 (C.eval x)) := by
      ext x
      simp only [Finset.mem_filter, hmap_eval, ne_eq, GF4.zmod2ToGF4_injective.eq_iff]
    rw [hfeq]
    exact herr0

/-! ### Full Arbitrary-Fan-Out DAG Probabilistic Polynomial Approximation (`AC0pDAG`) -/

namespace AC0pDAG

/-- Finite seed type for a single gate `g` of an `AC0pDAG p n`. -/
def GateSeed (p ℓ : ℕ) {n k : ℕ} : DAGGate n k → Type
  | .not _ => Unit
  | .or ws => Fin ℓ → Fin ws.length → ZMod p
  | .and ws => Fin ℓ → Fin ws.length → ZMod p
  | .modq _ => Unit

instance instFintypeGateSeed (p ℓ : ℕ) [NeZero p] {n k : ℕ} (g : DAGGate n k) :
    Fintype (GateSeed p ℓ g) := by
  cases g <;> dsimp [GateSeed] <;> infer_instance

instance instNonemptyGateSeed (p ℓ : ℕ) {n k : ℕ} (g : DAGGate n k) :
    Nonempty (GateSeed p ℓ g) := by
  cases g with
  | not _ => exact ⟨()⟩
  | or _ => exact ⟨fun _ _ => 0⟩
  | and _ => exact ⟨fun _ _ => 0⟩
  | modq _ => exact ⟨()⟩

/-- Full product seed space across all `C.numGates` gates of an `AC0pDAG`. -/
abbrev DAGSeedSpace (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n) : Type :=
  (g : Fin C.numGates) → GateSeed p ℓ (C.gates g)

noncomputable def polyWire (p : ℕ) {n k : ℕ} (prevP : Fin k → MvPolynomial (Fin n) (ZMod p)) :
    DAGWire n k → MvPolynomial (Fin n) (ZMod p)
  | .var i => MvPolynomial.X i
  | .const b => MvPolynomial.C (boolToZMod p b)
  | .gate h => prevP h

noncomputable def polyGate (p ℓ : ℕ) {n k : ℕ} (prevP : Fin k → MvPolynomial (Fin n) (ZMod p))
    (g : DAGGate n k) (s : GateSeed p ℓ g) : MvPolynomial (Fin n) (ZMod p) :=
  match g, s with
  | .not w, _ => 1 - polyWire p prevP w
  | .or ws, r => orGatePoly p ℓ ws.length (ws.map (polyWire p prevP)) r
  | .and ws, r => andGatePoly p ℓ ws.length (ws.map (polyWire p prevP)) r
  | .modq ws, _ => modpGatePoly p (ws.map (polyWire p prevP))

noncomputable def polyGateIdx (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    (k : ℕ) → k < C.numGates → MvPolynomial (Fin n) (ZMod p)
  | k, hk =>
    let prevP : Fin k → MvPolynomial (Fin n) (ZMod p) :=
      fun h => polyGateIdx p ℓ C ω h.val (lt_trans h.isLt hk)
    polyGate p ℓ prevP (C.gates ⟨k, hk⟩) (ω ⟨k, hk⟩)
termination_by k _ => k

/-- Output polynomial of an `AC0pDAG` for seed `ω`. -/
noncomputable def dagPoly (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    MvPolynomial (Fin n) (ZMod p) :=
  polyWire p (fun h => C.polyGateIdx p ℓ ω h.val h.isLt) C.output

private theorem le_foldr_max_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b tl ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem polyGate_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n k : ℕ}
    (prevP : Fin k → MvPolynomial (Fin n) (ZMod p)) (prevD : Fin k → ℕ)
    (hprev : ∀ h : Fin k, (prevP h).totalDegree ≤ ((p - 1) * ℓ) ^ (prevD h))
    (g : DAGGate n k) (s : GateSeed p ℓ g) :
    (polyGate p ℓ prevP g s).totalDegree ≤ ((p - 1) * ℓ) ^ (gateDepth prevD g) := by
  have hp : p.Prime := Fact.out
  have hbase : 1 ≤ (p - 1) * ℓ := by
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    exact Nat.mul_pos hp1 (by omega)
  have hwire : ∀ w : DAGWire n k,
      (polyWire p prevP w).totalDegree ≤ ((p - 1) * ℓ) ^ (wireDepth prevD w) := by
    intro w
    cases w with
    | var i =>
      simp only [polyWire, wireDepth, pow_zero]
      exact le_of_eq (MvPolynomial.totalDegree_X i)
    | const b => simp [polyWire, wireDepth]
    | gate h => exact hprev h
  cases g with
  | not w =>
    simp only [polyGate, gateDepth]
    exact (totalDegree_one_sub_le _).trans (hwire w)
  | or ws =>
    simp only [polyGate, gateDepth]
    have hsub : ∀ q ∈ ws.map (polyWire p prevP),
        q.totalDegree ≤ ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
      exact (hwire w).trans (Nat.pow_le_pow_right hbase
        (le_foldr_max_nat (List.mem_map_of_mem hw)))
    calc
      _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        orGatePoly_totalDegree_le p ℓ ws.length _ _ hsub
      _ = ((p - 1) * ℓ) ^ (1 + (ws.map (wireDepth prevD)).foldr max 0) := by
        rw [add_comm, pow_succ, mul_comm]
  | and ws =>
    simp only [polyGate, gateDepth]
    have hsub : ∀ q ∈ ws.map (polyWire p prevP),
        q.totalDegree ≤ ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
      exact (hwire w).trans (Nat.pow_le_pow_right hbase
        (le_foldr_max_nat (List.mem_map_of_mem hw)))
    calc
      _ ≤ (p - 1) * ℓ * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        andGatePoly_totalDegree_le p ℓ ws.length _ _ hsub
      _ = ((p - 1) * ℓ) ^ (1 + (ws.map (wireDepth prevD)).foldr max 0) := by
        rw [add_comm, pow_succ, mul_comm]
  | modq ws =>
    simp only [polyGate, gateDepth]
    have hsub : ∀ q ∈ ws.map (polyWire p prevP),
        q.totalDegree ≤ ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
      exact (hwire w).trans (Nat.pow_le_pow_right hbase
        (le_foldr_max_nat (List.mem_map_of_mem hw)))
    calc
      _ ≤ (p - 1) * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        modpGatePoly_totalDegree_le p _ hsub
      _ ≤ ((p - 1) * ℓ) * ((p - 1) * ℓ) ^ ((ws.map (wireDepth prevD)).foldr max 0) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = ((p - 1) * ℓ) ^ (1 + (ws.map (wireDepth prevD)).foldr max 0) := by
        rw [add_comm, pow_succ, mul_comm]

theorem polyGateIdx_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    ∀ (k : ℕ) (hk : k < C.numGates),
      (C.polyGateIdx p ℓ ω k hk).totalDegree ≤ ((p - 1) * ℓ) ^ (C.depthGateIdx k hk) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [polyGateIdx, depthGateIdx]
    exact polyGate_totalDegree_le p ℓ hℓ
      (fun h : Fin k => C.polyGateIdx p ℓ ω h.val (lt_trans h.isLt hk))
      (fun h : Fin k => C.depthGateIdx h.val (lt_trans h.isLt hk))
      (fun h => ih h.val h.isLt (lt_trans h.isLt hk))
      (C.gates ⟨k, hk⟩) (ω ⟨k, hk⟩)

theorem dagPoly_totalDegree_le (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pDAG p n) (ω : DAGSeedSpace p ℓ C) :
    (C.dagPoly p ℓ ω).totalDegree ≤ ((p - 1) * ℓ) ^ C.depth := by
  cases h : C.output with
  | var i =>
    simp only [dagPoly, depth, h, polyWire, wireDepth, pow_zero]
    exact le_of_eq (MvPolynomial.totalDegree_X i)
  | const b => simp [dagPoly, depth, h, polyWire, wireDepth]
  | gate g =>
    simp only [dagPoly, depth, h, polyWire, wireDepth]
    exact polyGateIdx_totalDegree_le p ℓ hℓ C ω g.val g.isLt

/-- Prefix independence: `polyGateIdx` at index `k` depends only on seeds at indices `≤ k`. -/
theorem polyGateIdx_congr_le (p ℓ : ℕ) {n : ℕ} (C : AC0pDAG p n)
    (ω₁ ω₂ : DAGSeedSpace p ℓ C) :
    ∀ (k : ℕ) (hk : k < C.numGates),
      (∀ (j : Fin C.numGates), j.val ≤ k → ω₁ j = ω₂ j) →
      C.polyGateIdx p ℓ ω₁ k hk = C.polyGateIdx p ℓ ω₂ k hk := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hEq
    rw [polyGateIdx, polyGateIdx]
    have hprev : (fun h : Fin k => C.polyGateIdx p ℓ ω₁ h.val (lt_trans h.isLt hk)) =
        (fun h : Fin k => C.polyGateIdx p ℓ ω₂ h.val (lt_trans h.isLt hk)) := by
      funext h
      exact ih h.val h.isLt (lt_trans h.isLt hk) (fun j hj => hEq j (by omega))
    rw [hprev, hEq ⟨k, hk⟩ (le_refl k)]

/-- Exact per-gate error bound in an arbitrary-fan-out `AC0pDAG`: for every fixed `x` and gate `g`,
the number of seeds `ω` where `g` is the FIRST failing gate is `≤ |Ω| / p ^ ℓ`. -/
theorem dag_first_fail_card_le (p ℓ : ℕ) [Fact p.Prime] {n : ℕ}
    (C : AC0pDAG p n) (x : Fin n → Bool) (g : Fin C.numGates) :
    (Finset.univ.filter (fun ω : DAGSeedSpace p ℓ C =>
      (∀ h : Fin C.numGates, h.val < g.val →
        (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
        boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
      (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
        boolToZMod p (C.evalGateIdx x g.val g.isLt))).card * p ^ ℓ ≤
    Fintype.card (DAGSeedSpace p ℓ C) := by
  let Rest := (j : {j : Fin C.numGates // j ≠ g}) → GateSeed p ℓ (C.gates j.1)
  let eSplit : DAGSeedSpace p ℓ C ≃ GateSeed p ℓ (C.gates g) × Rest :=
    { toFun := fun ω => (ω g, fun j => ω j.1)
      invFun := fun ⟨sg, rest⟩ j =>
        if h : j = g then h ▸ sg else rest ⟨j, h⟩
      left_inv := by
        intro ω; funext j
        by_cases h : j = g
        · subst h; simp
        · simp [h]
      right_inv := by
        rintro ⟨sg, rest⟩
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj] }
  let Pred : DAGSeedSpace p ℓ C → Prop := fun ω =>
    (∀ h : Fin C.numGates, h.val < g.val →
      (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
      boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
    (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
      boolToZMod p (C.evalGateIdx x g.val g.isLt)
  have hcard_eq : (Finset.univ.filter Pred).card =
      ∑ rest : Rest, (Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
        Pred (eSplit.symm (sg, rest)))).card := by
    have h1 : (Finset.univ.filter Pred).card =
        (Finset.univ.filter (fun z : GateSeed p ℓ (C.gates g) × Rest =>
          Pred (eSplit.symm z))).card := by
      refine Finset.card_bij (fun ω _ => eSplit ω) ?_ ?_ ?_
      · intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        simpa using hω
      · intro ω₁ _ ω₂ _ h; exact eSplit.injective h
      · intro z hz
        refine ⟨eSplit.symm z, ?_, eSplit.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz
    rw [h1, Finset.card_eq_sum_ones]
    have hprod : (Finset.univ : Finset (GateSeed p ℓ (C.gates g) × Rest)) =
        Finset.univ ×ˢ Finset.univ := rfl
    rw [Finset.sum_filter, hprod, Finset.sum_product_right]
    refine Finset.sum_congr rfl (fun rest _ => ?_)
    rw [Finset.card_filter]
  rw [hcard_eq, Fintype.card_congr eSplit, Fintype.card_prod, Finset.sum_mul]
  calc
    ∑ rest : Rest, (Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
        Pred (eSplit.symm (sg, rest)))).card * p ^ ℓ
      ≤ ∑ _rest : Rest, Fintype.card (GateSeed p ℓ (C.gates g)) := by
        refine Finset.sum_le_sum (fun rest _ => ?_)
        let ⟨sg₀⟩ := instNonemptyGateSeed p ℓ (C.gates g)
        let ω₀ := eSplit.symm (sg₀, rest)
        by_cases hprev_ok : ∀ h : Fin C.numGates, h.val < g.val →
            (C.polyGateIdx p ℓ ω₀ h.val h.isLt).eval (boolToZMod p ∘ x) =
            boolToZMod p (C.evalGateIdx x h.val h.isLt)
        · have hprev_eq : ∀ (sg : GateSeed p ℓ (C.gates g)) (h : Fin g.val),
              C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) h.val (lt_trans h.isLt g.isLt) =
              C.polyGateIdx p ℓ ω₀ h.val (lt_trans h.isLt g.isLt) := by
            intro sg h
            refine polyGateIdx_congr_le p ℓ C _ _ h.val (lt_trans h.isLt g.isLt) (fun j hj => ?_)
            have hjne : j ≠ g := by intro heq; subst heq; omega
            simp [ω₀, eSplit, hjne]
          let prevP : Fin g.val → MvPolynomial (Fin n) (ZMod p) :=
            fun h => C.polyGateIdx p ℓ ω₀ h.val (lt_trans h.isLt g.isLt)
          let prevB : Fin g.val → Bool :=
            fun h => C.evalGateIdx x h.val (lt_trans h.isLt g.isLt)
          have hwire_eval : ∀ w : DAGWire n g.val,
              (polyWire p prevP w).eval (boolToZMod p ∘ x) =
              boolToZMod p (evalWire prevB x w) := by
            intro w
            cases w with
            | var i => simp [polyWire, evalWire]
            | const b => simp [polyWire, evalWire]
            | gate h =>
              simp only [polyWire, evalWire, prevP, prevB]
              exact hprev_ok ⟨h.val, lt_trans h.isLt g.isLt⟩ h.isLt
          have hstep : ∀ sg : GateSeed p ℓ (C.gates g),
              C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) g.val g.isLt =
              polyGate p ℓ prevP (C.gates g) sg := by
            intro sg
            rw [polyGateIdx]
            have hfun : (fun h : Fin g.val =>
                C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) h.val (lt_trans h.isLt g.isLt)) = prevP := by
              funext h; exact hprev_eq sg h
            have hsg : (eSplit.symm (sg, rest)) g = sg := by simp [eSplit]
            rw [hfun]
            convert congrArg (polyGate p ℓ prevP (C.gates g)) hsg
          have heval_g : C.evalGateIdx x g.val g.isLt = evalGate p prevB x (C.gates g) := by
            rw [evalGateIdx]
          have hsub_sg : Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
              Pred (eSplit.symm (sg, rest))) ⊆
              Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
                (polyGate p ℓ prevP (C.gates g) sg).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (evalGate p prevB x (C.gates g))) := by
            intro sg hsg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsg ⊢
            rw [← hstep sg, ← heval_g]
            exact hsg.2
          refine (Nat.mul_le_mul_right _ (Finset.card_le_card hsub_sg)).trans ?_
          generalize hg : C.gates g = gate
          cases gate with
          | not w =>
            have hempty : Finset.univ.filter (fun sg : GateSeed p ℓ (.not w) =>
                (polyGate p ℓ prevP (.not w) sg).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (evalGate p prevB x (.not w))) = ∅ := by
              ext sg
              simp [polyGate, evalGate, map_sub, map_one, boolToZMod_not, hwire_eval w]
            rw [hempty, Finset.card_empty, zero_mul]
            exact Nat.zero_le _
          | modq ws =>
            have hmap : (ws.map (polyWire p prevP)).map (MvPolynomial.eval (boolToZMod p ∘ x)) =
                (ws.map (evalWire prevB x)).map (boolToZMod p) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left (fun w _ => hwire_eval w)
            have hempty : Finset.univ.filter (fun sg : GateSeed p ℓ (.modq ws) =>
                (polyGate p ℓ prevP (.modq ws) sg).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (evalGate p prevB x (.modq ws))) = ∅ := by
              ext sg
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_not]
              exact modpGatePoly_eval_exact p (ws.map (polyWire p prevP))
                (ws.map (evalWire prevB x)) (boolToZMod p ∘ x) hmap
            rw [hempty, Finset.card_empty, zero_mul]
            exact Nat.zero_le _
          | or ws =>
            have hmap : (ws.map (polyWire p prevP)).map (MvPolynomial.eval (boolToZMod p ∘ x)) =
                (ws.map (evalWire prevB x)).map (boolToZMod p) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left (fun w _ => hwire_eval w)
            have hany : ws.any (evalWire prevB x) = (ws.map (evalWire prevB x)).any id := by
              simp [List.any_map]
            simpa only [GateSeed, polyGate, evalGate, hany] using
              orGatePoly_error_card_le p ℓ ws.length (ws.map (polyWire p prevP))
                (ws.map (evalWire prevB x)) (boolToZMod p ∘ x) (by simp) hmap
          | and ws =>
            have hmap : (ws.map (polyWire p prevP)).map (MvPolynomial.eval (boolToZMod p ∘ x)) =
                (ws.map (evalWire prevB x)).map (boolToZMod p) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left (fun w _ => hwire_eval w)
            have hall : ws.all (evalWire prevB x) = (ws.map (evalWire prevB x)).all id := by
              simp [List.all_map]
            simpa only [GateSeed, polyGate, evalGate, hall] using
              andGatePoly_error_card_le p ℓ ws.length (ws.map (polyWire p prevP))
                (ws.map (evalWire prevB x)) (boolToZMod p ∘ x) (by simp) hmap
        · have hempty : Finset.univ.filter (fun sg : GateSeed p ℓ (C.gates g) =>
              Pred (eSplit.symm (sg, rest))) = ∅ := by
            ext sg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro hP
            apply hprev_ok
            intro h hh
            have heq : C.polyGateIdx p ℓ ω₀ h.val h.isLt =
                C.polyGateIdx p ℓ (eSplit.symm (sg, rest)) h.val h.isLt := by
              refine polyGateIdx_congr_le p ℓ C _ _ h.val h.isLt (fun j hj => ?_)
              have hjne : j ≠ g := by intro heq; subst heq; omega
              simp [ω₀, eSplit, hjne]
            rw [heq]
            exact hP.1 h hh
          rw [hempty, Finset.card_empty, zero_mul]
          exact Nat.zero_le _
    _ = Fintype.card (GateSeed p ℓ (C.gates g)) * Fintype.card Rest := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Razborov–Smolensky Fixed Low-Degree Polynomial Approximation for Arbitrary-Fan-Out DAGs:**
For ANY `C : AC0pDAG p n` and ANY `T : Finset (Fin n → Bool)`, there exists fixed `P` with
`P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth` and `E.card * p ^ ℓ ≤ C.size * T.card`. -/
theorem exists_low_degree_poly_approx_on_subset (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 ≤ ℓ) {n : ℕ}
    (C : AC0pDAG p n) (T : Finset (Fin n → Bool)) :
    ∃ P : MvPolynomial (Fin n) (ZMod p),
      P.totalDegree ≤ ((p - 1) * ℓ) ^ C.depth ∧
      (T.filter (fun x => P.eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
        C.size * T.card := by
  classical
  let Ω := DAGSeedSpace p ℓ C
  have hpoint : ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun ω : Ω =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
      C.size * Fintype.card Ω := by
    intro x
    have hsub : Finset.univ.filter (fun ω : Ω =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x)) ⊆
        Finset.univ.biUnion (fun g : Fin C.numGates =>
          Finset.univ.filter (fun ω : Ω =>
            (∀ h : Fin C.numGates, h.val < g.val →
              (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
              boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
            (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
              boolToZMod p (C.evalGateIdx x g.val g.isLt))) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have hexFail : ∃ k : ℕ, ∃ hk : k < C.numGates,
          (C.polyGateIdx p ℓ ω k hk).eval (boolToZMod p ∘ x) ≠
          boolToZMod p (C.evalGateIdx x k hk) := by
        cases hout : C.output with
        | var i => simp [dagPoly, eval, hout, polyWire, evalWire] at hω
        | const b => simp [dagPoly, eval, hout, polyWire, evalWire] at hω
        | gate g =>
          refine ⟨g.val, g.isLt, ?_⟩
          simpa [dagPoly, eval, hout, polyWire, evalWire] using hω
      let k₀ := Nat.find hexFail
      have hk₀_spec := Nat.find_spec hexFail
      rcases hk₀_spec with ⟨hk₀_lt, hk₀_neq⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨⟨k₀, hk₀_lt⟩, ?_, hk₀_neq⟩
      intro h hh
      by_contra hne
      exact Nat.find_min hexFail hh ⟨h.isLt, hne⟩
    calc
      (Finset.univ.filter (fun ω : Ω =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ
        ≤ (Finset.univ.biUnion (fun g : Fin C.numGates =>
            Finset.univ.filter (fun ω : Ω =>
              (∀ h : Fin C.numGates, h.val < g.val →
                (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
                boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
              (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
                boolToZMod p (C.evalGateIdx x g.val g.isLt)))).card * p ^ ℓ :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ g : Fin C.numGates, (Finset.univ.filter (fun ω : Ω =>
            (∀ h : Fin C.numGates, h.val < g.val →
              (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
              boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
            (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
              boolToZMod p (C.evalGateIdx x g.val g.isLt))).card) * p ^ ℓ :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ g : Fin C.numGates, (Finset.univ.filter (fun ω : Ω =>
            (∀ h : Fin C.numGates, h.val < g.val →
              (C.polyGateIdx p ℓ ω h.val h.isLt).eval (boolToZMod p ∘ x) =
              boolToZMod p (C.evalGateIdx x h.val h.isLt)) ∧
            (C.polyGateIdx p ℓ ω g.val g.isLt).eval (boolToZMod p ∘ x) ≠
              boolToZMod p (C.evalGateIdx x g.val g.isLt))).card * p ^ ℓ :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _g : Fin C.numGates, Fintype.card Ω :=
          Finset.sum_le_sum (fun g _ => C.dag_first_fail_card_le p ℓ x g)
      _ = C.size * Fintype.card Ω := by simp [AC0pDAG.size]
  have hne : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
  have hdouble :
      ∑ ω : Ω, (T.filter (fun x =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ ≤
      Fintype.card Ω * (C.size * T.card) := by
    have hswap :
        ∑ ω : Ω, (T.filter (fun x =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card =
        ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    calc
      ∑ ω : Ω, (T.filter (fun x =>
          (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ
        = (∑ ω : Ω, (T.filter (fun x =>
            (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card) * p ^ ℓ := by
          rw [← Finset.sum_mul]
      _ = ∑ x ∈ T, (Finset.univ.filter (fun ω : Ω =>
            (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ := by
          rw [hswap, Finset.sum_mul]
      _ ≤ ∑ _x ∈ T, C.size * Fintype.card Ω := Finset.sum_le_sum (fun x _ => hpoint x)
      _ = Fintype.card Ω * (C.size * T.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  rcases exists_le_of_sum_le_card_mul (Finset.univ : Finset Ω) hne
      (fun ω => (T.filter (fun x =>
        (C.dagPoly p ℓ ω).eval (boolToZMod p ∘ x) ≠ boolToZMod p (C.eval x))).card * p ^ ℓ)
      (C.size * T.card) (by simpa [Finset.card_univ] using hdouble) with ⟨ω₀, _, hω₀⟩
  exact ⟨C.dagPoly p ℓ ω₀, C.dagPoly_totalDegree_le p ℓ hℓ ω₀, hω₀⟩

end AC0pDAG

end RazborovSmolenskyAC0p
