module

public import P521Sweep.P521Base
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Card

/-!
# Self-Contained Kernel-Verified Goldwasser–Kilian ECPP Primality Verifier

This module proves an unconditional, complete, kernel-only **Goldwasser–Kilian /
Atkin–Morain Elliptic Curve Primality Proving (ECPP)** verifier directly inside Lean's kernel,
strictly within `[propext, Classical.choice, Quot.sound]`:

1. **Elementary Curve Cardinality Bound (`card_shortWeierstrass_le`, zero Hasse needed):**
   For every prime `r` and every nonsingular short Weierstrass curve `y² = x³ + a x + b` over
   `ZMod r`, each abscissa `x ∈ ZMod r` has at most two square roots `y`, yielding
   `Fintype.card W.toAffine.Point ≤ 2 * r + 1`. Consequently, whenever a prime `q` satisfies
   `4 * m < (q - 1)²` (i.e. `q > 2√m + 1`), NO elliptic curve over `ZMod r` for any proper prime
   factor `r ≤ √m` of a composite `m` can possess a point of order `q`.

2. **Denominator-Accumulating Jacobian Arithmetic (`jacDblC`, `jacAddC`, `jacSMulC`):**
   Every branch guard (`Z ≢ 0`, `Y ≢ 0`, `U₁ ≢ U₂`, `S₁ ≢ S₂`) taken modulo `m` multiplies its
   witness into a running product `d mod m`. Checking `Nat.gcd d m = 1` ONCE at the end of scalar
   multiplication guarantees that NO intermediate denominator vanished modulo ANY prime factor
   `r ∣ m`, so the Jacobian representation invariant `JacRep` transfers verbatim to `E(ZMod r)`!

3. **One-Step & Chained ECPP Certificates (`ecpp_step_of_check`, `ecpp_chain_prime`):**
   Given `(m, a, b, px, py, s, q)` with `Q = s • P` coprime-`Z` and `(q - 1) • Q = -Q` (hence
   `q • Q = 0` with `Q ≠ 0`), reduces `Nat.Prime m` to `Nat.Prime q` in milliseconds via `decide`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace P521Sweep

/-! ## 2. Kernel-verified Pocklington primality verifier -/

/-- Structurally recursive binary modular exponentiation `a ^ e mod m` with explicit bit-budget
`fuel` (exact whenever `e < 2 ^ fuel`). -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

/-- `powModFuel fuel a e m = a ^ e % m` whenever `e < 2 ^ fuel`. -/
theorem powModFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with he0 hpar
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2)) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2) % m := by rw [pow_add]
        _ = a ^ e % m := by congr 2; omega
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      calc (((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m * (a % m)) % m
          = (a ^ (e / 2) * a ^ (e / 2) * a) % m := by simp [Nat.mul_mod]
        _ = a ^ (e / 2 + e / 2 + 1) % m := by rw [← pow_add, ← pow_succ]
        _ = a ^ e % m := by congr 2; omega

/-- Cast of `powModFuel fuel a e m` into `ZMod r` when `r ∣ m` and `e < 2 ^ fuel`. -/
theorem powModFuel_cast_zmod {fuel a e m r : ℕ} (he : e < 2 ^ fuel) (hrm : r ∣ m) :
    ((powModFuel fuel a e m : ℕ) : ZMod r) = ((a : ZMod r) ^ e) := by
  rw [powModFuel_eq fuel a e m he]
  have hmod : a ^ e % m % r = a ^ e % r := Nat.mod_mod_of_dvd (a ^ e) hrm
  rw [← ZMod.natCast_mod (a ^ e % m) r, hmod, ZMod.natCast_mod, Nat.cast_pow]

/-- Product of prime powers in a Pocklington certificate list. -/
def factorProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * factorProd rest

theorem factorProd_pos {qs : List (ℕ × ℕ)} (h : ∀ p ∈ qs, 0 < p.1) : 0 < factorProd qs := by
  induction qs with
  | nil => simp [factorProd]
  | cons hd tl ih =>
    simp only [factorProd]
    exact Nat.mul_pos (Nat.pow_pos (h hd (by simp))) (ih (fun p hp => h p (by simp [hp])))

theorem prime_dvd_factorProd {qs : List (ℕ × ℕ)} {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ factorProd qs)
    (hall : ∀ p ∈ qs, p.1.Prime) :
    ∃ e, (q, e) ∈ qs := by
  induction qs with
  | nil =>
    simp only [factorProd] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hq.two_le; omega)
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    simp only [factorProd] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hp : p.Prime := hall (p, e) (by simp)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst heq
      exact ⟨e, by simp⟩
    · rcases ih h2 (fun x hx => hall x (by simp [hx])) with ⟨e', he'⟩
      exact ⟨e', by simp [he']⟩

/-- Pocklington's primality theorem using structurally recursive `powModFuel`. -/
theorem pocklington_prime (fuel m a : ℕ) (qs : List (ℕ × ℕ))
    (hm : 1 < m)
    (hfuel : m - 1 < 2 ^ fuel)
    (hF_dvd : factorProd qs ∣ m - 1)
    (hF_sq : m < factorProd qs * factorProd qs)
    (hprimes : ∀ p ∈ qs, p.1.Prime)
    (hfermat : powModFuel fuel a (m - 1) m = 1)
    (hgcd : ∀ p ∈ qs,
      let v := powModFuel fuel a ((m - 1) / p.1) m
      0 < v ∧ Nat.gcd (v - 1) m = 1) :
    m.Prime := by
  by_contra hnotprime
  let r := m.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ m := Nat.minFac_dvd m
  have hr_sq : r * r ≤ m := by
    have h := Nat.minFac_sq_le_self (by omega) hnotprime
    simpa [r, sq] using h
  have : Fact r.Prime := ⟨hr_prime⟩
  let x : ZMod r := (a : ZMod r)
  have hx_pow : x ^ (m - 1) = 1 := by
    have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := m - 1) (m := m) hfuel hr_dvd
    rw [hfermat] at h1
    simpa [x] using h1.symm
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (by omega : m - 1 ≠ 0)] at hx_pow
    exact zero_ne_one hx_pow
  have hord_dvd_m1 : orderOf x ∣ m - 1 := orderOf_dvd_of_pow_eq_one hx_pow
  have hord_dvd_r1 : orderOf x ∣ r - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  have hord_pos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hord_dvd_m1 (by omega)
  have hF_pos : 0 < factorProd qs := factorProd_pos (fun p hp => (hprimes p hp).pos)
  have hF_dvd_ord : factorProd qs ∣ orderOf x := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro q
    by_cases hqF : (factorProd qs).factorization q = 0
    · simp [hqF]
    · have hq_mem : q ∈ (factorProd qs).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hqF
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_dvd_F : q ∣ factorProd qs := Nat.dvd_of_mem_primeFactors hq_mem
      have hq_dvd_m1 : q ∣ m - 1 := dvd_trans hq_dvd_F hF_dvd
      have hle_m1 : (factorProd qs).factorization q ≤ (m - 1).factorization q :=
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hF_dvd q
      have hord_ge : (m - 1).factorization q ≤ (orderOf x).factorization q := by
        by_contra hlt
        push Not at hlt
        have hdvd_div : orderOf x ∣ (m - 1) / q := by
          have hdiv_ne : (m - 1) / q ≠ 0 := by
            have := Nat.le_of_dvd (by omega) hq_dvd_m1
            exact Nat.ne_of_gt (Nat.div_pos this hq_prime.pos)
          rw [← Nat.factorization_le_iff_dvd (by omega) hdiv_ne]
          intro t
          have ht_le : (orderOf x).factorization t ≤ (m - 1).factorization t :=
            (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hord_dvd_m1 t
          rw [Nat.factorization_div hq_dvd_m1]
          simp only [Finsupp.tsub_apply, hq_prime.factorization]
          by_cases htq : t = q
          · subst htq; simp; omega
          · rw [Finsupp.single_eq_of_ne htq]; simpa using ht_le
        have hx_div : x ^ ((m - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
        obtain ⟨e, hmem⟩ := prime_dvd_factorProd hq_prime hq_dvd_F hprimes
        obtain ⟨hv_pos, hv_gcd⟩ := hgcd (q, e) hmem
        let v := powModFuel fuel a ((m - 1) / q) m
        have hfuel_div : (m - 1) / q < 2 ^ fuel :=
          lt_of_le_of_lt (Nat.div_le_self (m - 1) q) hfuel
        have hv_zmod : ((v : ℕ) : ZMod r) = 1 := by
          have h1 := powModFuel_cast_zmod (fuel := fuel) (a := a) (e := (m - 1) / q)
            (m := m) hfuel_div hr_dvd
          simpa [v, x, hx_div] using h1
        have hr_dvd_vsub : r ∣ v - 1 := by
          have h0 : (((v - 1 : ℕ) : ZMod r)) = 0 := by
            rw [Nat.cast_sub hv_pos, hv_zmod, Nat.cast_one, sub_self]
          exact (ZMod.natCast_eq_zero_iff (v - 1) r).mp h0
        have hr_dvd_one : r ∣ 1 := hv_gcd ▸ Nat.dvd_gcd hr_dvd_vsub hr_dvd
        exact hr_prime.not_dvd_one hr_dvd_one
      exact le_trans hle_m1 hord_ge
  have hF_dvd_r1 : factorProd qs ∣ r - 1 := dvd_trans hF_dvd_ord hord_dvd_r1
  have hr1_pos : 0 < r - 1 := by have := hr_prime.two_le; omega
  have hF_lt_r : factorProd qs < r := by
    have := Nat.le_of_dvd hr1_pos hF_dvd_r1
    omega
  have hsq : factorProd qs * factorProd qs < r * r :=
    Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
  omega

/-- Convenience wrapper for single-prime-factor Pocklington certificates (`q^e > √m`). -/
theorem pocklington_single (fuel m a q e : ℕ)
    (hm : 1 < m)
    (hfuel : m - 1 < 2 ^ fuel)
    (hq : q.Prime)
    (hdvd : q ^ e ∣ m - 1)
    (hsq : m < q ^ e * q ^ e)
    (hfermat : powModFuel fuel a (m - 1) m = 1)
    (hv_pos : 0 < powModFuel fuel a ((m - 1) / q) m)
    (hgcd : Nat.gcd (powModFuel fuel a ((m - 1) / q) m - 1) m = 1) :
    m.Prime := by
  apply pocklington_prime fuel m a [(q, e)] hm hfuel
  · simpa [factorProd] using hdvd
  · simpa [factorProd] using hsq
  · intro p hp; simp at hp; subst hp; exact hq
  · exact hfermat
  · intro p hp; simp at hp; subst hp; exact ⟨hv_pos, hgcd⟩


end P521Sweep

namespace P521Sweep.ECPP

/-! ## Section 1: Elementary Cardinality Bound `#E(𝔽_r) ≤ 2r + 1` -/

/-- Elementary upper bound `#E(𝔽_r) ≤ 2r + 1` for every short Weierstrass curve over `ZMod r`:
every `x ∈ ZMod r` has at most two solutions `y` to `y² = x³ + a x + b`, plus the single point
at infinity `0`. -/
theorem card_shortWeierstrass_le {r : ℕ} [Fact r.Prime]
    (a b : ZMod r) :
    let W : WeierstrassCurve (ZMod r) := ⟨0, 0, 0, a, b⟩
    Fintype.card W.toAffine.Point ≤ 2 * r + 1 := by
  classical
  intro W
  let toX : W.toAffine.Point → Option (ZMod r)
    | .zero => none
    | .some x _ _ => some x
  have hfib : (Finset.univ : Finset W.toAffine.Point).card =
      ∑ o : Option (ZMod r), (Finset.univ.filter (fun P : W.toAffine.Point => toX P = o)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := toX) (s := (Finset.univ : Finset W.toAffine.Point))
      (t := (Finset.univ : Finset (Option (ZMod r))))
      (fun _ _ => Finset.mem_univ _))
  change (Finset.univ : Finset W.toAffine.Point).card ≤ 2 * r + 1
  rw [hfib, Fintype.sum_option]
  have hnone : (Finset.univ.filter (fun P : W.toAffine.Point => toX P = none)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro P₁ h₁ P₂ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    cases P₁ <;> cases P₂ <;> simp [toX] at h₁ h₂ ⊢
  have hsome : ∀ x : ZMod r,
      (Finset.univ.filter (fun P : W.toAffine.Point => toX P = some x)).card ≤ 2 := by
    intro x
    set S := Finset.univ.filter (fun P : W.toAffine.Point => toX P = some x)
    by_cases hne : S.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      have hsub : S ⊆ {P₀} ∪ (S.erase P₀) := by
        intro P hP
        by_cases h : P = P₀
        · subst h; simp
        · simp [h, hP]
      have herase : (S.erase P₀).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro P₁ h₁ P₂ h₂
        simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂ hP₀
        rcases h₁ with ⟨hp1, hQ₁⟩
        rcases h₂ with ⟨hp2, hQ₂⟩
        cases P₀ with
        | zero => simp [toX] at hP₀
        | some x₀ y₀ hns₀ =>
          cases P₁ with
          | zero => simp [toX] at hQ₁
          | some x₁ y₁ hns₁ =>
            cases P₂ with
            | zero => simp [toX] at hQ₂
            | some x₂ y₂ hns₂ =>
              simp only [toX, Option.some.injEq] at hP₀ hQ₁ hQ₂
              subst x₀; subst x₁; subst x₂
              have heq₀ : y₀ ^ 2 = x ^ 3 + a * x + b := by
                have h := hns₀.left
                rw [WeierstrassCurve.Affine.equation_iff] at h
                change y₀ ^ 2 + 0 * x * y₀ + 0 * y₀ = x ^ 3 + 0 * x ^ 2 + a * x + b at h
                linear_combination h
              have heq₁ : y₁ ^ 2 = x ^ 3 + a * x + b := by
                have h := hns₁.left
                rw [WeierstrassCurve.Affine.equation_iff] at h
                change y₁ ^ 2 + 0 * x * y₁ + 0 * y₁ = x ^ 3 + 0 * x ^ 2 + a * x + b at h
                linear_combination h
              have heq₂ : y₂ ^ 2 = x ^ 3 + a * x + b := by
                have h := hns₂.left
                rw [WeierstrassCurve.Affine.equation_iff] at h
                change y₂ ^ 2 + 0 * x * y₂ + 0 * y₂ = x ^ 3 + 0 * x ^ 2 + a * x + b at h
                linear_combination h
              have hy1 : y₁ = y₀ ∨ y₁ = -y₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (heq₁.trans heq₀.symm)
              have hy2 : y₂ = y₀ ∨ y₂ = -y₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (heq₂.trans heq₀.symm)
              have hy1_ne : y₁ ≠ y₀ := by intro h; subst h; exact hp1 rfl
              have hy2_ne : y₂ ≠ y₀ := by intro h; subst h; exact hp2 rfl
              rcases hy1 with h | h1
              · exact absurd h hy1_ne
              · rcases hy2 with h | h2
                · exact absurd h hy2_ne
                · have hy12 : y₁ = y₂ := h1.trans h2.symm
                  subst hy12; rfl
      calc S.card ≤ ({P₀} ∪ S.erase P₀).card := Finset.card_le_card hsub
        _ ≤ ({P₀} : Finset _).card + (S.erase P₀).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by simp; omega
        _ = 2 := by norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hsum : ∑ x : ZMod r, (Finset.univ.filter (fun P : W.toAffine.Point => toX P = some x)).card ≤
      ∑ _x : ZMod r, 2 := Finset.sum_le_sum (fun x _ => hsome x)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm] at hsum
  omega

/-! ## Section 2: Denominator-Accumulating Short-Weierstrass Jacobian Arithmetic -/

/-- Modular subtraction `(x - y) mod m` in `ℕ`. -/
def msub (m x y : ℕ) : ℕ := (x % m + m - y % m) % m

private lemma msub_cast_zmod {m r : ℕ} (hm : 0 < m) (hrm : r ∣ m) (x y : ℕ) :
    ((msub m x y : ℕ) : ZMod r) = (x : ZMod r) - (y : ZMod r) := by
  unfold msub
  have hmod : (x % m + m - y % m) % m % r = (x % m + m - y % m) % r :=
    Nat.mod_mod_of_dvd _ hrm
  rw [← ZMod.natCast_mod _ r, hmod, ZMod.natCast_mod]
  have hym : y % m ≤ m := le_of_lt (Nat.mod_lt y hm)
  have hle : y % m ≤ x % m + m := le_trans hym (Nat.le_add_left m (x % m))
  rw [Nat.cast_sub hle, Nat.cast_add]
  have hx : ((x % m : ℕ) : ZMod r) = (x : ZMod r) := by
    rw [← ZMod.natCast_mod (x % m) r, Nat.mod_mod_of_dvd x hrm, ZMod.natCast_mod]
  have hy : ((y % m : ℕ) : ZMod r) = (y : ZMod r) := by
    rw [← ZMod.natCast_mod (y % m) r, Nat.mod_mod_of_dvd y hrm, ZMod.natCast_mod]
  have hm0 : (m : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff m r).mpr hrm
  rw [hx, hy, hm0, add_zero]

private lemma mod_cast_zmod {m r : ℕ} (hrm : r ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod r) = (x : ZMod r) := by
  rw [← ZMod.natCast_mod (x % m) r, Nat.mod_mod_of_dvd x hrm, ZMod.natCast_mod]

private lemma dvd_mul_mod_left {r m a b : ℕ} (hrm : r ∣ m) (ha : r ∣ a) :
    r ∣ (a * b) % m :=
  (Nat.dvd_mod_iff hrm).mpr (dvd_mul_of_dvd_left ha b)

private lemma dvd_mul_mod_right {r m a b : ℕ} (hrm : r ∣ m) (hb : r ∣ b) :
    r ∣ (a * b) % m :=
  (Nat.dvd_mod_iff hrm).mpr (dvd_mul_of_dvd_right hb a)

/-- General short-Weierstrass Jacobian doubling `y² = x³ + a x + b (mod m)` carrying denominator
product `d mod m`. -/
def jacDblC (m a : ℕ) (st : (ℕ × ℕ × ℕ) × ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let ((X, Y, Z), d) := st
  if Z % m = 0 ∨ Y % m = 0 then ((1, 1, 0), d)
  else
    let d' := (((d * Z) % m) * Y) % m
    let Y2 := (Y * Y) % m
    let Z2 := (Z * Z) % m
    let Z4 := (Z2 * Z2) % m
    let S := (4 * X * Y2) % m
    let M := (3 * ((X * X) % m) + a * Z4) % m
    let X3 := msub m (M * M) (2 * S)
    let Y3 := msub m (M * msub m S X3) (8 * Y2 * Y2)
    let Z3 := (2 * Y * Z) % m
    ((X3, Y3, Z3), d')

/-- General short-Weierstrass Jacobian addition `y² = x³ + a x + b (mod m)` carrying denominator
product `d mod m`. -/
def jacAddC (m a : ℕ) (st1 st2 : (ℕ × ℕ × ℕ) × ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  let ((X1, Y1, Z1), d1) := st1
  let ((X2, Y2, Z2), d2) := st2
  let d := (d1 * d2) % m
  if Z1 % m = 0 then ((X2, Y2, Z2), d)
  else if Z2 % m = 0 then ((X1, Y1, Z1), (d * Z1) % m)
  else
    let d0 := (((d * Z1) % m) * Z2) % m
    let Z1_2 := (Z1 * Z1) % m
    let Z2_2 := (Z2 * Z2) % m
    let U1 := (X1 * Z2_2) % m
    let U2 := (X2 * Z1_2) % m
    let S1 := (((Y1 * Z2_2) % m) * Z2) % m
    let S2 := (((Y2 * Z1_2) % m) * Z1) % m
    if U1 = U2 then
      if S1 = S2 then jacDblC m a ((X1, Y1, Z1), d0)
      else ((1, 1, 0), (d0 * msub m S2 S1) % m)
    else
      let H := msub m U2 U1
      let R := msub m S2 S1
      let d' := (d0 * H) % m
      let H2 := (H * H) % m
      let H3 := (H2 * H) % m
      let U1H2 := (U1 * H2) % m
      let X3 := msub m (msub m (R * R) H3) (2 * U1H2)
      let Y3 := msub m (R * msub m U1H2 X3) (S1 * H3)
      let Z3 := (((H * Z1) % m) * Z2) % m
      ((X3, Y3, Z3), d')

/-- Structurally recursive binary double-and-add checked Jacobian scalar multiplication. -/
def jacSMulCFuel (m a : ℕ) :
    ℕ → ℕ → ((ℕ × ℕ × ℕ) × ℕ) → ((ℕ × ℕ × ℕ) × ℕ) → ((ℕ × ℕ × ℕ) × ℕ)
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, cur =>
    if k = 0 then acc
    else
      let acc' := if k % 2 = 1 then jacAddC m a acc cur else acc
      let cur' := jacDblC m a cur
      jacSMulCFuel m a fuel (k / 2) acc' cur'

/-- Compute `k • P` in checked Jacobian coordinates modulo `m`. -/
def jacSMulC (m a fuel k : ℕ) (P : ℕ × ℕ × ℕ) : (ℕ × ℕ × ℕ) × ℕ :=
  jacSMulCFuel m a fuel k ((1, 1, 0), 1) (P, 1)

/-! ## Section 3: Soundness of Checked Jacobian Arithmetic Modulo Every Prime Factor `r ∣ m` -/

/-- Short-Weierstrass Jacobian coordinate representation over `ZMod r`. -/
def JacRep {r : ℕ} [Fact r.Prime] (W : WeierstrassCurve (ZMod r))
    (J : ℕ × ℕ × ℕ) (P : W.toAffine.Point) : Prop :=
  ((J.2.2 : ZMod r) = 0 ∧ P = 0) ∨
  ∃ (x y : ZMod r) (h : W.toAffine.Nonsingular x y),
    (J.2.2 : ZMod r) ≠ 0 ∧ P = .some x y h ∧
    (J.1 : ZMod r) = x * (J.2.2 : ZMod r) ^ 2 ∧
    (J.2.1 : ZMod r) = y * (J.2.2 : ZMod r) ^ 3

/-- Checked Jacobian representation invariant: either `r` divides the accumulated denominator `st.2`
(caught by `Nat.gcd d m = 1` at the end), or `st.1` is an exact Jacobian lift of `P ∈ E(ZMod r)`. -/
def CheckedJacRep {r : ℕ} [Fact r.Prime] (W : WeierstrassCurve (ZMod r))
    (st : (ℕ × ℕ × ℕ) × ℕ) (P : W.toAffine.Point) : Prop :=
  (r ∣ st.2) ∨ JacRep W st.1 P

private lemma shortW_negY {r : ℕ} [Fact r.Prime] (a b x y : ZMod r) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod r)).toAffine.negY x y = -y := by
  change -y - 0 * x - 0 = -y; ring

private lemma shortW_addX {r : ℕ} [Fact r.Prime] (a b x₁ x₂ ℓ : ZMod r) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod r)).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  change ℓ ^ 2 + 0 * ℓ - 0 - x₁ - x₂ = ℓ ^ 2 - x₁ - x₂; ring

private lemma shortW_addY {r : ℕ} [Fact r.Prime] (a b x₁ x₂ y₁ ℓ : ZMod r) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod r)).toAffine.addY x₁ x₂ y₁ ℓ =
      -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, shortW_negY, shortW_addX]

private lemma zmod_ne_zero_of_not_dvd {r x : ℕ} (h : ¬ r ∣ x) : (x : ZMod r) ≠ 0 := by
  intro h0
  exact h ((ZMod.natCast_eq_zero_iff x r).mp h0)

private lemma zmod_eq_zero_of_mod_eq_zero {m r x : ℕ} (hrm : r ∣ m) (h : x % m = 0) :
    (x : ZMod r) = 0 :=
  (ZMod.natCast_eq_zero_iff x r).mpr (dvd_trans hrm (Nat.dvd_of_mod_eq_zero h))

private lemma jacDblC_dvd_of_dvd {m r a : ℕ} (hrm : r ∣ m) (J : ℕ × ℕ × ℕ) {d : ℕ}
    (hd : r ∣ d) : r ∣ (jacDblC m a (J, d)).2 := by
  rcases J with ⟨X, Y, Z⟩
  unfold jacDblC
  dsimp only
  split_ifs
  · exact hd
  · exact dvd_mul_mod_left hrm (dvd_mul_mod_left hrm hd)

private lemma checkedJacRep_dbl {m r a b : ℕ} [Fact r.Prime]
    (hm : 0 < m) (hrm : r ∣ m) (h2 : (2 : ZMod r) ≠ 0)
    {st : (ℕ × ℕ × ℕ) × ℕ}
    {P : (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)).toAffine.Point}
    (h : CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)) st P) :
    CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r))
      (jacDblC m a st) (P + P) := by
  let W : WeierstrassCurve (ZMod r) := ⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩
  rcases st with ⟨⟨X, Y, Z⟩, d⟩
  unfold jacDblC
  dsimp only
  split_ifs with hZY
  · rcases h with hd | hrep
    · exact Or.inl hd
    · right
      rcases hZY with hZ0 | hY0
      · have hZr : (Z : ZMod r) = 0 := zmod_eq_zero_of_mod_eq_zero hrm hZ0
        rcases hrep with ⟨_, rfl⟩ | ⟨_, _, _, hZne, _, _, _⟩
        · left; exact ⟨by simp, by simp⟩
        · exact absurd hZr hZne
      · have hYr : (Y : ZMod r) = 0 := zmod_eq_zero_of_mod_eq_zero hrm hY0
        rcases hrep with ⟨_, rfl⟩ | ⟨x, y, hns, hZne, rfl, _, hY⟩
        · left; exact ⟨by simp, by simp⟩
        · have hy0 : y = 0 := by
            rw [hYr] at hY
            rcases mul_eq_zero.mp hY.symm with hy | hz
            · exact hy
            · exact absurd hz (pow_ne_zero 3 hZne)
          left
          refine ⟨by simp, ?_⟩
          apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
          rw [shortW_negY, hy0, neg_zero]
  · set d' := (((d * Z) % m) * Y) % m
    by_cases hrd' : r ∣ d'
    · exact Or.inl hrd'
    · have hrd : ¬ r ∣ d := fun hd =>
        hrd' (dvd_mul_mod_left hrm (dvd_mul_mod_left hrm hd))
      have hrZ : ¬ r ∣ Z := fun hZ =>
        hrd' (dvd_mul_mod_left hrm (dvd_mul_mod_right hrm hZ))
      have hrY : ¬ r ∣ Y := fun hY =>
        hrd' (dvd_mul_mod_right hrm hY)
      have hrep := h.resolve_left hrd
      have hZne : (Z : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrZ
      have hYne : (Y : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrY
      rcases hrep with ⟨hZ0, _⟩ | ⟨x, y, hns, _, rfl, hX, hY⟩
      · exact absurd hZ0 hZne
      · have hyne : y ≠ 0 := by
          intro hy0; rw [hy0, zero_mul] at hY; exact hYne hY
        have hyneg : y ≠ W.toAffine.negY x y := by
          rw [shortW_negY]
          intro heq
          have h2y : (2 : ZMod r) * y = 0 := by linear_combination heq
          rcases mul_eq_zero.mp h2y with h20 | hy0
          · exact h2 h20
          · exact hyne hy0
        have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns) (h₂ := hns)
        rw [hadd]
        have hsl : W.toAffine.slope x x y y = (3 * x ^ 2 + (a : ZMod r)) / (2 * y) := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, shortW_negY]
          change (3 * x ^ 2 + 2 * 0 * x + (a : ZMod r) - 0 * y) / (y - -y) = _
          ring
        set Y2 := (Y * Y) % m
        set Z2 := (Z * Z) % m
        set Z4 := (Z2 * Z2) % m
        set S := (4 * X * Y2) % m
        set M := (3 * ((X * X) % m) + a * Z4) % m
        set X3 := msub m (M * M) (2 * S)
        have hY2c : (Y2 : ZMod r) = y ^ 2 * (Z : ZMod r) ^ 6 := by
          simp only [Y2, mod_cast_zmod hrm, Nat.cast_mul, hY]; ring
        have hZ2c : (Z2 : ZMod r) = (Z : ZMod r) ^ 2 := by
          simp only [Z2, mod_cast_zmod hrm, Nat.cast_mul]; ring
        have hZ4c : (Z4 : ZMod r) = (Z : ZMod r) ^ 4 := by
          simp only [Z4, mod_cast_zmod hrm, Nat.cast_mul, hZ2c]; ring
        have hSc : (S : ZMod r) = 4 * x * y ^ 2 * (Z : ZMod r) ^ 8 := by
          simp only [S, mod_cast_zmod hrm, Nat.cast_mul, Nat.cast_ofNat, hX, hY2c]; ring
        have hMc : (M : ZMod r) = (3 * x ^ 2 + (a : ZMod r)) * (Z : ZMod r) ^ 4 := by
          simp only [M, mod_cast_zmod hrm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hX, hZ4c]
          ring
        have hX3c : (X3 : ZMod r) =
            ((3 * x ^ 2 + (a : ZMod r)) ^ 2 - 8 * x * y ^ 2) * (Z : ZMod r) ^ 8 := by
          simp only [X3, msub_cast_zmod hm hrm, Nat.cast_mul, Nat.cast_ofNat, hMc, hSc]; ring
        right; right
        refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
        · simp only [mod_cast_zmod hrm, Nat.cast_mul, Nat.cast_ofNat]
          exact mul_ne_zero (mul_ne_zero h2 hYne) hZne
        · rw [shortW_addX, hsl]
          simp only [mod_cast_zmod hrm, Nat.cast_mul, Nat.cast_ofNat, hX3c, hY]
          field_simp [h2, hyne, hZne]
          ring
        · rw [shortW_addY, hsl]
          simp only [msub_cast_zmod hm hrm, mod_cast_zmod hrm, Nat.cast_mul, Nat.cast_ofNat,
            hMc, hSc, hX3c, hY2c, hY]
          field_simp [h2, hyne, hZne]
          ring

private lemma checkedJacRep_add {m r a b : ℕ} [Fact r.Prime]
    (hm : 0 < m) (hrm : r ∣ m) (h2 : (2 : ZMod r) ≠ 0)
    {st1 st2 : (ℕ × ℕ × ℕ) × ℕ}
    {P1 P2 : (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)).toAffine.Point}
    (h1 : CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)) st1 P1)
    (h2r : CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)) st2 P2) :
    CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r))
      (jacAddC m a st1 st2) (P1 + P2) := by
  set W : WeierstrassCurve (ZMod r) := ⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩
  rcases st1 with ⟨⟨X1, Y1, Z1⟩, d1⟩
  rcases st2 with ⟨⟨X2, Y2, Z2⟩, d2⟩
  unfold jacAddC
  dsimp only
  set d := (d1 * d2) % m
  split_ifs with hZ1 hZ2 hU hS
  · by_cases hrd : r ∣ d
    · exact Or.inl hrd
    · have hrd1 : ¬ r ∣ d1 := fun hd1 => hrd (dvd_mul_mod_left hrm hd1)
      have hrd2 : ¬ r ∣ d2 := fun hd2 => hrd (dvd_mul_mod_right hrm hd2)
      have hrep1 := h1.resolve_left hrd1
      have hrep2 := h2r.resolve_left hrd2
      have hZ1r : (Z1 : ZMod r) = 0 := zmod_eq_zero_of_mod_eq_zero hrm hZ1
      rcases hrep1 with ⟨_, rfl⟩ | ⟨_, _, _, hZ1ne, _, _, _⟩
      · rw [zero_add]; exact Or.inr hrep2
      · exact absurd hZ1r hZ1ne
  · set d' := (d * Z1) % m
    by_cases hrd' : r ∣ d'
    · exact Or.inl hrd'
    · have hrd : ¬ r ∣ d := fun hd => hrd' (dvd_mul_mod_left hrm hd)
      have hrd1 : ¬ r ∣ d1 := fun hd1 => hrd (dvd_mul_mod_left hrm hd1)
      have hrd2 : ¬ r ∣ d2 := fun hd2 => hrd (dvd_mul_mod_right hrm hd2)
      have hrep1 := h1.resolve_left hrd1
      have hrep2 := h2r.resolve_left hrd2
      have hZ2r : (Z2 : ZMod r) = 0 := zmod_eq_zero_of_mod_eq_zero hrm hZ2
      rcases hrep2 with ⟨_, rfl⟩ | ⟨_, _, _, hZ2ne, _, _, _⟩
      · rw [add_zero]; exact Or.inr hrep1
      · exact absurd hZ2r hZ2ne
  · set d0 := (((d * Z1) % m) * Z2) % m
    by_cases hrd0 : r ∣ d0
    · exact Or.inl (jacDblC_dvd_of_dvd hrm (X1, Y1, Z1) hrd0)
    · have hrd : ¬ r ∣ d := fun hd => hrd0 (dvd_mul_mod_left hrm (dvd_mul_mod_left hrm hd))
      have hrd1 : ¬ r ∣ d1 := fun hd1 => hrd (dvd_mul_mod_left hrm hd1)
      have hrd2 : ¬ r ∣ d2 := fun hd2 => hrd (dvd_mul_mod_right hrm hd2)
      have hrZ1 : ¬ r ∣ Z1 := fun hZ => hrd0 (dvd_mul_mod_left hrm (dvd_mul_mod_right hrm hZ))
      have hrZ2 : ¬ r ∣ Z2 := fun hZ => hrd0 (dvd_mul_mod_right hrm hZ)
      have hrep1 := h1.resolve_left hrd1
      have hrep2 := h2r.resolve_left hrd2
      have hZ1ne : (Z1 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrZ1
      have hZ2ne : (Z2 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrZ2
      rcases hrep1 with ⟨h0, _⟩ | ⟨x1, y1, hns1, _, rfl, hX1, hY1⟩
      · exact absurd h0 hZ1ne
      · rcases hrep2 with ⟨h0, _⟩ | ⟨x2, y2, hns2, _, rfl, hX2, hY2⟩
        · exact absurd h0 hZ2ne
        · have hUeq : (x1 : ZMod r) * ((Z1 : ZMod r) * (Z2 : ZMod r)) ^ 2 =
              x2 * ((Z1 : ZMod r) * (Z2 : ZMod r)) ^ 2 := by
            have hcast := congrArg (fun k : ℕ => (k : ZMod r)) hU
            simp only [mod_cast_zmod hrm, Nat.cast_mul, hX1, hX2] at hcast
            linear_combination hcast
          have hx12 : x1 = x2 :=
            mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hZ1ne hZ2ne)) hUeq
          have hSeq : y1 * ((Z1 : ZMod r) * (Z2 : ZMod r)) ^ 3 =
              y2 * ((Z1 : ZMod r) * (Z2 : ZMod r)) ^ 3 := by
            have hcast := congrArg (fun k : ℕ => (k : ZMod r)) hS
            simp only [mod_cast_zmod hrm, Nat.cast_mul, hY1, hY2] at hcast
            linear_combination hcast
          have hy12 : y1 = y2 :=
            mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero hZ1ne hZ2ne)) hSeq
          subst hx12; subst hy12
          apply checkedJacRep_dbl hm hrm h2
          exact Or.inr (Or.inr ⟨x1, y1, hns1, hZ1ne, rfl, hX1, hY1⟩)
  · set d0 := (((d * Z1) % m) * Z2) % m
    set Z1_2 := (Z1 * Z1) % m
    set Z2_2 := (Z2 * Z2) % m
    set S1 := (((Y1 * Z2_2) % m) * Z2) % m
    set S2 := (((Y2 * Z1_2) % m) * Z1) % m
    set d' := (d0 * msub m S2 S1) % m
    by_cases hrd' : r ∣ d'
    · exact Or.inl hrd'
    · have hrd0 : ¬ r ∣ d0 := fun hd0 => hrd' (dvd_mul_mod_left hrm hd0)
      have hrS : ¬ r ∣ msub m S2 S1 := fun h => hrd' (dvd_mul_mod_right hrm h)
      have hrd : ¬ r ∣ d := fun hd => hrd0 (dvd_mul_mod_left hrm (dvd_mul_mod_left hrm hd))
      have hrd1 : ¬ r ∣ d1 := fun hd1 => hrd (dvd_mul_mod_left hrm hd1)
      have hrd2 : ¬ r ∣ d2 := fun hd2 => hrd (dvd_mul_mod_right hrm hd2)
      have hrZ1 : ¬ r ∣ Z1 := fun hZ => hrd0 (dvd_mul_mod_left hrm (dvd_mul_mod_right hrm hZ))
      have hrZ2 : ¬ r ∣ Z2 := fun hZ => hrd0 (dvd_mul_mod_right hrm hZ)
      have hrep1 := h1.resolve_left hrd1
      have hrep2 := h2r.resolve_left hrd2
      have hZ1ne : (Z1 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrZ1
      have hZ2ne : (Z2 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrZ2
      rcases hrep1 with ⟨h0, _⟩ | ⟨x1, y1, hns1, _, rfl, hX1, hY1⟩
      · exact absurd h0 hZ1ne
      · rcases hrep2 with ⟨h0, _⟩ | ⟨x2, y2, hns2, _, rfl, hX2, hY2⟩
        · exact absurd h0 hZ2ne
        · have hUeq : x1 * ((Z1 : ZMod r) * (Z2 : ZMod r)) ^ 2 =
              x2 * ((Z1 : ZMod r) * (Z2 : ZMod r)) ^ 2 := by
            have hcast := congrArg (fun k : ℕ => (k : ZMod r)) hU
            simp only [Z1_2, Z2_2, mod_cast_zmod hrm, Nat.cast_mul, hX1, hX2] at hcast
            linear_combination hcast
          have hx12 : x1 = x2 :=
            mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hZ1ne hZ2ne)) hUeq
          have hy_ne : y1 ≠ y2 := by
            intro hy
            have hsub0 : ((msub m S2 S1 : ℕ) : ZMod r) = 0 := by
              rw [msub_cast_zmod hm hrm]
              simp only [S1, S2, Z1_2, Z2_2, mod_cast_zmod hrm, Nat.cast_mul, hY1, hY2, hy]
              ring
            exact zmod_ne_zero_of_not_dvd hrS hsub0
          subst hx12
          have heq1 : y1 ^ 2 = x1 ^ 3 + (a : ZMod r) * x1 + (b : ZMod r) := by
            have h := hns1.left
            rw [WeierstrassCurve.Affine.equation_iff] at h
            change y1 ^ 2 + 0 * x1 * y1 + 0 * y1 =
              x1 ^ 3 + 0 * x1 ^ 2 + (a : ZMod r) * x1 + (b : ZMod r) at h
            linear_combination h
          have heq2 : y2 ^ 2 = x1 ^ 3 + (a : ZMod r) * x1 + (b : ZMod r) := by
            have h := hns2.left
            rw [WeierstrassCurve.Affine.equation_iff] at h
            change y2 ^ 2 + 0 * x1 * y2 + 0 * y2 =
              x1 ^ 3 + 0 * x1 ^ 2 + (a : ZMod r) * x1 + (b : ZMod r) at h
            linear_combination h
          have hy_neg : y1 = -y2 := by
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq1.trans heq2.symm) with h | h
            · exact absurd h hy_ne
            · exact h
          right; left
          refine ⟨by simp, ?_⟩
          apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
          rw [shortW_negY, hy_neg]
  · set d0 := (((d * Z1) % m) * Z2) % m
    set Z1_2 := (Z1 * Z1) % m
    set Z2_2 := (Z2 * Z2) % m
    set U1 := (X1 * Z2_2) % m
    set U2 := (X2 * Z1_2) % m
    set S1 := (((Y1 * Z2_2) % m) * Z2) % m
    set S2 := (((Y2 * Z1_2) % m) * Z1) % m
    set H := msub m U2 U1
    set R := msub m S2 S1
    set d' := (d0 * H) % m
    by_cases hrd' : r ∣ d'
    · exact Or.inl hrd'
    · have hrd0 : ¬ r ∣ d0 := fun hd0 => hrd' (dvd_mul_mod_left hrm hd0)
      have hrH : ¬ r ∣ H := fun hH => hrd' (dvd_mul_mod_right hrm hH)
      have hrd : ¬ r ∣ d := fun hd => hrd0 (dvd_mul_mod_left hrm (dvd_mul_mod_left hrm hd))
      have hrd1 : ¬ r ∣ d1 := fun hd1 => hrd (dvd_mul_mod_left hrm hd1)
      have hrd2 : ¬ r ∣ d2 := fun hd2 => hrd (dvd_mul_mod_right hrm hd2)
      have hrZ1 : ¬ r ∣ Z1 := fun hZ => hrd0 (dvd_mul_mod_left hrm (dvd_mul_mod_right hrm hZ))
      have hrZ2 : ¬ r ∣ Z2 := fun hZ => hrd0 (dvd_mul_mod_right hrm hZ)
      have hrep1 := h1.resolve_left hrd1
      have hrep2 := h2r.resolve_left hrd2
      have hZ1ne : (Z1 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrZ1
      have hZ2ne : (Z2 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrZ2
      have hHne : (H : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hrH
      rcases hrep1 with ⟨h0, _⟩ | ⟨x1, y1, hns1, _, rfl, hX1, hY1⟩
      · exact absurd h0 hZ1ne
      · rcases hrep2 with ⟨h0, _⟩ | ⟨x2, y2, hns2, _, rfl, hX2, hY2⟩
        · exact absurd h0 hZ2ne
        · have hU1c : (U1 : ZMod r) = x1 * (Z1 : ZMod r) ^ 2 * (Z2 : ZMod r) ^ 2 := by
            simp only [U1, Z2_2, mod_cast_zmod hrm, Nat.cast_mul, hX1]; ring
          have hU2c : (U2 : ZMod r) = x2 * (Z1 : ZMod r) ^ 2 * (Z2 : ZMod r) ^ 2 := by
            simp only [U2, Z1_2, mod_cast_zmod hrm, Nat.cast_mul, hX2]; ring
          have hS1c : (S1 : ZMod r) = y1 * (Z1 : ZMod r) ^ 3 * (Z2 : ZMod r) ^ 3 := by
            simp only [S1, Z2_2, mod_cast_zmod hrm, Nat.cast_mul, hY1]; ring
          have hS2c : (S2 : ZMod r) = y2 * (Z1 : ZMod r) ^ 3 * (Z2 : ZMod r) ^ 3 := by
            simp only [S2, Z1_2, mod_cast_zmod hrm, Nat.cast_mul, hY2]; ring
          have hHc : (H : ZMod r) = (x2 - x1) * (Z1 : ZMod r) ^ 2 * (Z2 : ZMod r) ^ 2 := by
            simp only [H, msub_cast_zmod hm hrm, hU1c, hU2c]; ring
          have hRc : (R : ZMod r) = (y2 - y1) * (Z1 : ZMod r) ^ 3 * (Z2 : ZMod r) ^ 3 := by
            simp only [R, msub_cast_zmod hm hrm, hS1c, hS2c]; ring
          have hx_ne : x1 ≠ x2 := by
            intro hx
            have h0 : (H : ZMod r) = 0 := by rw [hHc, hx, sub_self, zero_mul, zero_mul]
            exact hHne h0
          have hadd := WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne (h₁ := hns1) (h₂ := hns2)
          rw [hadd]
          have hsl : W.toAffine.slope x1 x2 y1 y2 = (y2 - y1) / (x2 - x1) := by
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
            have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx_ne
            have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
            field_simp [h12, h21]; ring
          set H2 := (H * H) % m
          set H3 := (H2 * H) % m
          set U1H2 := (U1 * H2) % m
          set X3 := msub m (msub m (R * R) H3) (2 * U1H2)
          have hH2c : (H2 : ZMod r) = (H : ZMod r) ^ 2 := by
            simp only [H2, mod_cast_zmod hrm, Nat.cast_mul]; ring
          have hH3c : (H3 : ZMod r) = (H : ZMod r) ^ 3 := by
            simp only [H3, mod_cast_zmod hrm, Nat.cast_mul, hH2c]; ring
          have hU1H2c : (U1H2 : ZMod r) = (U1 : ZMod r) * (H : ZMod r) ^ 2 := by
            simp only [U1H2, mod_cast_zmod hrm, Nat.cast_mul, hH2c]
          have hX3c : (X3 : ZMod r) =
              (R : ZMod r) ^ 2 - (H : ZMod r) ^ 3 - 2 * (U1 : ZMod r) * (H : ZMod r) ^ 2 := by
            simp only [X3, msub_cast_zmod hm hrm, Nat.cast_mul, Nat.cast_ofNat, hH3c, hU1H2c]; ring
          have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx_ne.symm
          right; right
          refine ⟨_, _, _, ?_, rfl, ?_, ?_⟩
          · simp only [mod_cast_zmod hrm, Nat.cast_mul]
            exact mul_ne_zero (mul_ne_zero hHne hZ1ne) hZ2ne
          · rw [shortW_addX, hsl]
            simp only [mod_cast_zmod hrm, Nat.cast_mul, hX3c, hHc, hRc, hU1c]
            field_simp [h21, hZ1ne, hZ2ne]
            ring
          · rw [shortW_addY, hsl]
            simp only [msub_cast_zmod hm hrm, mod_cast_zmod hrm, Nat.cast_mul, hX3c, hH3c,
              hU1H2c, hHc, hRc, hU1c, hS1c]
            field_simp [h21, hZ1ne, hZ2ne]
            ring

private lemma checkedJacRep_smulFuel {m r a b : ℕ} [Fact r.Prime]
    (hm : 0 < m) (hrm : r ∣ m) (h2 : (2 : ZMod r) ≠ 0) :
    ∀ (fuel k : ℕ) (acc cur : (ℕ × ℕ × ℕ) × ℕ)
      (Pacc Pcur : (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)).toAffine.Point),
      k < 2 ^ fuel →
      CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)) acc Pacc →
      CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r)) cur Pcur →
      CheckedJacRep (⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩ : WeierstrassCurve (ZMod r))
        (jacSMulCFuel m a fuel k acc cur) (Pacc + k • Pcur) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k acc cur Pacc Pcur hk hacc _
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simpa [jacSMulCFuel] using hacc
  | succ fuel ih =>
    intro k acc cur Pacc Pcur hk hacc hcur
    unfold jacSMulCFuel
    split_ifs with hk0 hodd
    · subst hk0; simpa using hacc
    · have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hcur' := checkedJacRep_dbl hm hrm h2 hcur
      have hacc' := checkedJacRep_add hm hrm h2 hacc hcur
      have hres := ih (k / 2) _ _ (Pacc + Pcur) (Pcur + Pcur) hlt hacc' hcur'
      have hpt : Pacc + Pcur + (k / 2) • (Pcur + Pcur) = Pacc + k • Pcur := by
        rw [← two_nsmul, smul_smul, add_assoc, ← succ_nsmul']
        congr 2; omega
      rwa [hpt] at hres
    · have hlt : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
      have hcur' := checkedJacRep_dbl hm hrm h2 hcur
      have hres := ih (k / 2) _ _ Pacc (Pcur + Pcur) hlt hacc hcur'
      have hpt : Pacc + (k / 2) • (Pcur + Pcur) = Pacc + k • Pcur := by
        rw [← two_nsmul, smul_smul]
        congr 2; omega
      rwa [hpt] at hres

/-! ## Section 4: Goldwasser–Kilian ECPP Step & Chained Certificate Theorems -/

/-- Decidable single-step Goldwasser–Kilian ECPP verification check for `(m, a, b, px, py, s, q)`. -/
def ecppStepCheck (m a b px py s q fuel_s fuel_q : ℕ) : Bool :=
  decide (1 < m) &&
  decide (Nat.gcd m 6 = 1) &&
  decide (Nat.gcd ((4 * (a % m) ^ 3 + 27 * (b % m) ^ 2) % m) m = 1) &&
  decide (1 < q) &&
  decide (4 * m < (q - 1) ^ 2) &&
  decide ((py * py) % m = (px ^ 3 + a * px + b) % m) &&
  decide (s < 2 ^ fuel_s) &&
  decide (q - 1 < 2 ^ fuel_q) &&
  let (Q, d1) := jacSMulC m a fuel_s s (px % m, py % m, 1)
  decide (Nat.gcd d1 m = 1) &&
  decide (Nat.gcd Q.2.2 m = 1) &&
  let (R, d2) := jacSMulC m a fuel_q (q - 1) Q
  decide (Nat.gcd d2 m = 1) &&
  decide (Nat.gcd R.2.2 m = 1) &&
  decide ((R.1 * ((Q.2.2 * Q.2.2) % m)) % m = (Q.1 * ((R.2.2 * R.2.2) % m)) % m) &&
  decide ((R.2.1 * ((((Q.2.2 * Q.2.2) % m) * Q.2.2) % m) +
           Q.2.1 * ((((R.2.2 * R.2.2) % m) * R.2.2) % m)) % m = 0)

/-- **Unconditional Single-Step Goldwasser–Kilian ECPP Primality Theorem (`ecpp_step_of_check`):**
If `ecppStepCheck m a b px py s q fuel_s fuel_q = true` and `q.Prime`, then `m.Prime`. -/
theorem ecpp_step_of_check (m a b px py s q fuel_s fuel_q : ℕ)
    (hcheck : ecppStepCheck m a b px py s q fuel_s fuel_q = true)
    (hq : q.Prime) :
    m.Prime := by
  unfold ecppStepCheck at hcheck
  set res1 := jacSMulC m a fuel_s s (px % m, py % m, 1)
  set Q := res1.1
  set d1 := res1.2
  set res2 := jacSMulC m a fuel_q (q - 1) Q
  set R := res2.1
  set d2 := res2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hgcd6⟩, hgcdΔ⟩, hq1⟩, hqbound⟩, honcurve⟩, hs_fuel⟩, hq_fuel⟩, hrest1⟩ := hcheck
  obtain ⟨⟨hd1, hQz⟩, hrest2⟩ := hrest1
  obtain ⟨⟨⟨hd2, hRz⟩, hRx⟩, hRy⟩ := hrest2
  by_contra hnotprime
  let r := m.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ m := Nat.minFac_dvd m
  have hr_sq : r * r ≤ m := by
    have h := Nat.minFac_sq_le_self (by omega) hnotprime
    simpa [r, sq] using h
  have : Fact r.Prime := ⟨hr_prime⟩
  have hnot_dvd_of_gcd : ∀ x : ℕ, Nat.gcd x m = 1 → ¬ r ∣ x := by
    intro x hgx hrx
    have hr1 : r ∣ 1 := hgx ▸ Nat.dvd_gcd hrx hr_dvd
    exact hr_prime.not_dvd_one hr1
  have hr_not2 : ¬ r ∣ 2 := by
    intro hr2
    have hr6 : r ∣ 6 := dvd_trans hr2 (by decide)
    have hr1 : r ∣ 1 := hgcd6 ▸ Nat.dvd_gcd hr_dvd hr6
    exact hr_prime.not_dvd_one hr1
  have h2ne : (2 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd hr_not2
  set W : WeierstrassCurve (ZMod r) := ⟨0, 0, 0, (a : ZMod r), (b : ZMod r)⟩
  have hΔ_ne : W.Δ ≠ 0 := by
    have hΔeq : W.Δ = -((16 : ZMod r) * (4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2)) := by
      simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔeq]
    have h16 : (16 : ZMod r) ≠ 0 := by
      have : (16 : ZMod r) = (2 : ZMod r) ^ 4 := by norm_num
      rw [this]; exact pow_ne_zero 4 h2ne
    have h4a27b : (4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2) ≠ 0 := by
      have hcast : (((4 * (a % m) ^ 3 + 27 * (b % m) ^ 2) % m : ℕ) : ZMod r) =
          4 * (a : ZMod r) ^ 3 + 27 * (b : ZMod r) ^ 2 := by
        simp only [mod_cast_zmod hr_dvd, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← hcast]
      exact zmod_ne_zero_of_not_dvd (hnot_dvd_of_gcd _ hgcdΔ)
    exact neg_ne_zero.mpr (mul_ne_zero h16 h4a27b)
  have hP_eq : W.toAffine.Equation (px : ZMod r) (py : ZMod r) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (py : ZMod r) ^ 2 + 0 * (px : ZMod r) * (py : ZMod r) + 0 * (py : ZMod r) =
      (px : ZMod r) ^ 3 + 0 * (px : ZMod r) ^ 2 + (a : ZMod r) * (px : ZMod r) + (b : ZMod r)
    have hcast := congrArg (fun k : ℕ => (k : ZMod r)) honcurve
    simp only [mod_cast_zmod hr_dvd, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hcast
    linear_combination hcast
  have hP_ns : W.toAffine.Nonsingular (px : ZMod r) (py : ZMod r) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ_ne).mp hP_eq
  let P : W.toAffine.Point := .some (px : ZMod r) (py : ZMod r) hP_ns
  have hP_rep : CheckedJacRep W ((px % m, py % m, 1), 1) P := by
    right; right
    refine ⟨(px : ZMod r), (py : ZMod r), hP_ns, by simp, rfl, ?_, ?_⟩
    · simp [mod_cast_zmod hr_dvd]
    · simp [mod_cast_zmod hr_dvd]
  have h0_rep : CheckedJacRep W ((1, 1, 0), 1) (0 : W.toAffine.Point) := by
    right; left; exact ⟨by simp, rfl⟩
  have hQ_checked : CheckedJacRep W res1 (s • P) := by
    have h := checkedJacRep_smulFuel (a := a) (b := b) (by omega) hr_dvd h2ne
      fuel_s s ((1, 1, 0), 1) ((px % m, py % m, 1), 1) 0 P hs_fuel h0_rep hP_rep
    simpa [res1, jacSMulC] using h
  have hQ_rep : JacRep W Q (s • P) := hQ_checked.resolve_left (hnot_dvd_of_gcd d1 hd1)
  have hQz_ne : (Q.2.2 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd (hnot_dvd_of_gcd Q.2.2 hQz)
  rcases hQ_rep with ⟨h0, _⟩ | ⟨xq, yq, hq_ns, _, hQ_pt, hQx_eq, hQy_eq⟩
  · exact absurd h0 hQz_ne
  · set Qpt : W.toAffine.Point := s • P
    have hQ_ne : Qpt ≠ 0 := by
      rw [hQ_pt]; exact WeierstrassCurve.Affine.Point.some_ne_zero hq_ns
    have hQ_init : CheckedJacRep W (Q, 1) Qpt :=
      Or.inr (Or.inr ⟨xq, yq, hq_ns, hQz_ne, hQ_pt, hQx_eq, hQy_eq⟩)
    have hR_checked : CheckedJacRep W res2 ((q - 1) • Qpt) := by
      have h := checkedJacRep_smulFuel (a := a) (b := b) (by omega) hr_dvd h2ne
        fuel_q (q - 1) ((1, 1, 0), 1) (Q, 1) 0 Qpt hq_fuel h0_rep hQ_init
      simpa [res2, jacSMulC] using h
    have hR_rep : JacRep W R ((q - 1) • Qpt) := hR_checked.resolve_left (hnot_dvd_of_gcd d2 hd2)
    have hRz_ne : (R.2.2 : ZMod r) ≠ 0 := zmod_ne_zero_of_not_dvd (hnot_dvd_of_gcd R.2.2 hRz)
    rcases hR_rep with ⟨h0, _⟩ | ⟨xr, yr, hr_ns, _, hR_pt, hRx_eq, hRy_eq⟩
    · exact absurd h0 hRz_ne
    · have hxr_eq : xr = xq := by
        change (R.1 * ((Q.2.2 * Q.2.2) % m)) % m = (Q.1 * ((R.2.2 * R.2.2) % m)) % m at hRx
        have hcast := congrArg (fun k : ℕ => (k : ZMod r)) hRx
        simp only [mod_cast_zmod hr_dvd, Nat.cast_mul, hRx_eq, hQx_eq] at hcast
        have hmul : xr * ((R.2.2 : ZMod r) * (Q.2.2 : ZMod r)) ^ 2 =
            xq * ((R.2.2 : ZMod r) * (Q.2.2 : ZMod r)) ^ 2 := by linear_combination hcast
        exact mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hRz_ne hQz_ne)) hmul
      have hyr_eq : yr = -yq := by
        change (R.2.1 * ((((Q.2.2 * Q.2.2) % m) * Q.2.2) % m) +
          Q.2.1 * ((((R.2.2 * R.2.2) % m) * R.2.2) % m)) % m = 0 at hRy
        have hcast := congrArg (fun k : ℕ => (k : ZMod r)) hRy
        simp only [mod_cast_zmod hr_dvd, Nat.cast_add, Nat.cast_mul, Nat.cast_zero,
          hRy_eq, hQy_eq] at hcast
        have hmul : (yr + yq) * ((R.2.2 : ZMod r) * (Q.2.2 : ZMod r)) ^ 3 = 0 := by
          linear_combination hcast
        have hsum : yr + yq = 0 :=
          (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 3 (mul_ne_zero hRz_ne hQz_ne))
        exact eq_neg_of_add_eq_zero_left hsum
      have hqQ : q • Qpt = 0 := by
        have hsplit : q • Qpt = (q - 1) • Qpt + Qpt := by
          rw [← succ_nsmul, show q - 1 + 1 = q by omega]
        rw [hsplit, hR_pt, hQ_pt]
        apply WeierstrassCurve.Affine.Point.add_of_Y_eq hxr_eq
        rw [shortW_negY, hyr_eq]
      have : Fact q.Prime := ⟨hq⟩
      have hord : addOrderOf Qpt = q := addOrderOf_eq_prime hqQ hQ_ne
      have hdvd_card : q ∣ Fintype.card W.toAffine.Point := by
        rw [← hord]
        exact addOrderOf_dvd_card (x := Qpt)
      have hcard_pos : 0 < Fintype.card W.toAffine.Point := Fintype.card_pos_iff.mpr ⟨0⟩
      have hq_le_card : q ≤ Fintype.card W.toAffine.Point := Nat.le_of_dvd hcard_pos hdvd_card
      have hcard_le : Fintype.card W.toAffine.Point ≤ 2 * r + 1 :=
        card_shortWeierstrass_le (a : ZMod r) (b : ZMod r)
      have hq_le : q ≤ 2 * r + 1 := le_trans hq_le_card hcard_le
      have hsq_le : (q - 1) ^ 2 ≤ (2 * r) ^ 2 := by
        have : q - 1 ≤ 2 * r := by omega
        exact Nat.pow_le_pow_left this 2
      have h4r : (2 * r) ^ 2 = 4 * (r * r) := by ring
      have h4m : (q - 1) ^ 2 ≤ 4 * m := by
        calc (q - 1) ^ 2 ≤ (2 * r) ^ 2 := hsq_le
          _ = 4 * (r * r) := h4r
          _ ≤ 4 * m := Nat.mul_le_mul_left 4 hr_sq
      omega

/-- A single Goldwasser–Kilian ECPP certificate link reducing primality of `m` to primality of `q`. -/
structure ECPPStep where
  m : ℕ
  a : ℕ
  b : ℕ
  px : ℕ
  py : ℕ
  s : ℕ
  q : ℕ
  fuel_s : ℕ
  fuel_q : ℕ

/-- Decidable verification of a linked ECPP chain from `target` down to `base`. -/
def ecppChainCheck (base : ℕ) : List ECPPStep → ℕ → Bool
  | [], target => decide (target = base)
  | st :: rest, target =>
    decide (target = st.m) &&
    ecppStepCheck st.m st.a st.b st.px st.py st.s st.q st.fuel_s st.fuel_q &&
    ecppChainCheck base rest st.q

/-- **Chained Goldwasser–Kilian ECPP Primality Theorem (`ecpp_chain_prime`):**
If `base` is prime and `ecppChainCheck base chain target = true`, then `target` is prime. -/
theorem ecpp_chain_prime (base target : ℕ) (chain : List ECPPStep)
    (hbase : base.Prime)
    (hcheck : ecppChainCheck base chain target = true) :
    target.Prime := by
  induction chain generalizing target with
  | nil =>
    simp only [ecppChainCheck, decide_eq_true_eq] at hcheck
    rwa [hcheck]
  | cons st rest ih =>
    simp only [ecppChainCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨htarget, hstep⟩, hrest⟩
    subst htarget
    exact ecpp_step_of_check st.m st.a st.b st.px st.py st.s st.q st.fuel_s st.fuel_q
      hstep (ih st.q hrest)

end P521Sweep.ECPP
