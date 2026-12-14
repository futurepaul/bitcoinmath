module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Challenge Interface for `bitcoin-block-squaring-deg2-deg3`

Standalone pure-Mathlib4 statement interface containing:
1. Complete, sorry-free curve field-prime setup (`secp256k1_p_prime` via Pocklington,
   `p521_p_prime` via Lucas–Lehmer) and all shared mathematical definitions (`MCAffine`,
   `MCGate`, `MCProgram`, `MCCircuit`, `walshRieszSum`, `fejerKernel`, `trapKernel`,
   `shiftedWeierstrassPoly`, `GloballyShiftSmooth`, `HasBoolDegLe`, `iterBlockBound`,
   `ComputedByIntThresholdOfPolyDeg`, `ComputedByMajOfPolyDeg`, `mcCircuitHelperCount`,
   `affSubspace`, `isValidSecpXMod`, `isValidSecpXStrict`, `isValidP521XMod`,
   `isValidP521XStrict`).
2. All 60 headline theorems stated with `sorry` stubs only (zero `sorry` in definitions
   or model certificates, and zero proof-witness leaks).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

namespace BlockSquaring

open scoped BigOperators Polynomial

/-! ## 1. Pure-Kernel Pocklington Primality Verifier -/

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

/-! ## 2. Bitcoin `secp256k1` Field Prime & Kernel-Verified Pocklington Proof -/

/-- Exact 256-bit field prime `p = 2^256 - 2^32 - 977` of Bitcoin's `secp256k1`. -/
def secp256k1_p : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

private theorem secp256k1_prime_41201 : Nat.Prime 41201 := by
  apply pocklington_prime 16 41201 3 [(2, 4), (5, 2)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem secp256k1_prime_96557 : Nat.Prime 96557 := by
  apply pocklington_prime 18 96557 2 [(2, 2), (101, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem secp256k1_prime_q2 : Nat.Prime 255515944373312847190720520512484175977 := by
  apply pocklington_prime 132 255515944373312847190720520512484175977 3
    [(2, 3), (7, 2), (11, 1), (1627, 1), (2657, 1), (4423, 1), (41201, 1), (96557, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact secp256k1_prime_41201
    · exact secp256k1_prime_96557
  · decide
  · intro x hx; simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem secp256k1_prime_q1 :
    Nat.Prime 205115282021455665897114700593932402728804164701536103180137503955397371 := by
  apply pocklington_single 240
    205115282021455665897114700593932402728804164701536103180137503955397371 2
    255515944373312847190720520512484175977 1
    (by decide) (by decide) secp256k1_prime_q2
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Kernel-verified Pocklington primality of Bitcoin's `secp256k1` field modulus `p`. -/
theorem secp256k1_p_prime : Nat.Prime secp256k1_p := by
  apply pocklington_single 256 secp256k1_p 2
    205115282021455665897114700593932402728804164701536103180137503955397371 1
    (by decide) (by decide) secp256k1_prime_q1
    (by decide) (by decide) (by decide) (by decide) (by decide)

instance instFactSecp256k1PPrime : Fact secp256k1_p.Prime := ⟨secp256k1_p_prime⟩

/-! ## 3. `NIST P-521` Mersenne Field Prime & Curve Parameter `p521_b` -/

/-- Exact `NIST P-521` (`secp521r1`) Mersenne prime field modulus `p = 2^521 - 1`. -/
def p521_p : ℕ := 2 ^ 521 - 1

/-- Exact `NIST P-521` short Weierstrass coefficient `b` (FIPS 186-4 / SEC 2). -/
def p521_b : ℕ :=
  0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00

/-- Kernel-verified Lucas–Lehmer primality of `NIST P-521`'s Mersenne field prime `2^521 - 1`. -/
theorem p521_p_prime : Nat.Prime p521_p := by
  change Nat.Prime (mersenne 521)
  exact lucas_lehmer_sufficiency 521 (by norm_num) (by norm_num)

instance instFactP521PPrime : Fact p521_p.Prime := ⟨p521_p_prime⟩

/-! ## 1. `𝔽₂` Helpers & Straight-Line `AND/XOR/1` Multiplicative-Complexity Circuits -/

/-- Canonical embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Canonical inverse `ZMod 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def z2ToBool (a : ZMod 2) : Bool :=
  a == 1

/-- An `𝔽₂`-affine linear form `const ⊕ ⨁_i (mask i ∧ v i)` over `k` Boolean wires. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

/-- Evaluation of an `𝔽₂`-affine linear form on `k` Boolean wire values. -/
def MCAffine.eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (L.mask i && v i)) L.const

/-- One `AND` gate multiplying two arbitrary `𝔽₂`-affine combinations of the `k` existing wires. -/
structure MCGate (k : ℕ) : Type where
  left : MCAffine k
  right : MCAffine k

/-- A straight-line program of `g` `AND` gates over `n` primary Boolean inputs. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | nil : MCProgram n 0
  | snoc {k : ℕ} (prev : MCProgram n k) (gate : MCGate (n + k)) : MCProgram n (k + 1)

/-- Evaluation of all `n + k` wires (primary inputs followed by gate outputs) of an `MCProgram`. -/
def MCProgram.evalWires {n : ℕ} : {k : ℕ} → MCProgram n k → (Fin n → Bool) → Fin (n + k) → Bool
  | 0, .nil, x => fun i => x (Fin.cast (Nat.add_zero n) i)
  | _ + 1, .snoc prev gate, x =>
      let w := prev.evalWires x
      let out := gate.left.eval w && gate.right.eval w
      Fin.snoc (α := fun _ => Bool) w out

/-- An unrestricted non-bilinear `AND/XOR/1` circuit with `mcSize` `AND` gates and `m` outputs. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  prog : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

/-- Evaluation of an `MCCircuit` on an `n`-bit input. -/
def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.prog.evalWires x)

/-- Exact functional computation predicate for an `MCCircuit`. -/
def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-! ## 2. Discrete Fourier Kernel & Walsh–Riesz Sums -/

/-- Complex unit-circle additive character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Real `±1` sign `(-1)^z` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k| / R) e(k φ)`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    ((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel:
`T_{A, B, c}(φ) = e(c φ) · (A K_A(φ) - B K_B(φ)) / (A - B)`. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

/-! ## 3. Shifted Short-Weierstrass Cubics & Global Shift-Smoothness -/

/-- Shifted short-Weierstrass cubic `(X + s)³ + a (X + s) + b` as a polynomial over `ZMod p`. -/
noncomputable def shiftedWeierstrassPoly {p : ℕ} (a b s : ZMod p) : (ZMod p)[X] :=
  (Polynomial.X + Polynomial.C s) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C s) + Polynomial.C b

/-- A short Weierstrass cubic `X³ + a X + b` over `ZMod p` is **globally shift-smooth** if over
every field extension `K` of `ZMod p`, `H` has no repeated roots and `H(X)` and `H(X + c)` share
no common roots for every `c ≠ 0` in `ZMod p`. -/
def GloballyShiftSmooth {p : ℕ} [Fact p.Prime] (a b : ZMod p) : Prop :=
  ∀ (K : Type) [Field K] [CharP K p],
    let φ : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
    (∀ c : ZMod p, c ≠ 0 → ∀ x : K,
      ¬ (x ^ 3 + φ a * x + φ b = 0 ∧ (x + φ c) ^ 3 + φ a * (x + φ c) + φ b = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + φ a * x + φ b = 0 ∧ 3 * x ^ 2 + φ a = 0))

/-! ## 4. Boolean Polynomial Degree, Block-Squaring Bound, & Circuit Models -/

/-- Exact Boolean polynomial degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via
iterated discrete derivatives (`HasBoolDegLe 0` = constant, `HasBoolDegLe 1` = affine, etc.). -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Recursive correlation upper bound produced by `rs.length` nested block-squaring steps with
block widths `rs : List ℕ` above a base affine error `base`. -/
noncomputable def iterBlockBound (base : ℝ) : List ℕ → ℝ
  | [] => base
  | r :: rest => Real.sqrt (((2 ^ r : ℕ) : ℝ)⁻¹ + iterBlockBound base rest)

/-- Sign map `Bool → {1, -1} ⊂ ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Boolean quadratic-residue indicator via `quadraticChar`. -/
noncomputable def isQRBool {p : ℕ} [Fact p.Prime] (u : ZMod p) : Bool :=
  if quadraticChar (ZMod p) u = 1 then true else false

/-- A `±1`-valued target `target : (Fin m → Bool) → ℝ` is computed by a weight-`≤ W` integer
linear threshold gate over degree-`≤ d` `GF(2)` polynomials (`THR_W ∘ Poly_d`).
Requires strictly positive signed margin (ties excluded); any constant bias represented by a
degree-`0` constant polynomial counts toward `W`. -/
def ComputedByIntThresholdOfPolyDeg {m : ℕ} (d W : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (s : ℕ) (w : Fin s → ℤ) (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∑ i : Fin s, (w i).natAbs) ≤ W ∧
    ∀ x : Fin m → Bool, 0 < target x * ∑ i : Fin s, (w i : ℝ) * z2SignR (polys i x)

/-- A `±1`-valued target is computed by an unweighted majority gate of fan-in `s` over
degree-`≤ d` `GF(2)` polynomials (`MAJ_s ∘ Poly_d`; negations are absorbed into `+ 1`, strictly
positive signed margin with ties excluded, any degree-`0` bias counted in fan-in `s`). -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    ∀ x : Fin m → Bool, 0 < target x * ∑ i : Fin s, z2SignR (polys i x)

/-- `true` iff wire index `w` is read by the left or right affine input of at least one AND gate
in `P : MCProgram m g`. Because gate `k` only accesses wires `< m + k`, gate `j`'s output wire
`m + j` is read iff some strictly later AND gate `k > j` consumes it (i.e., gate `j` is a
non-terminal "helper" AND gate rather than a terminal AND gate). -/
def mcWireReadByGate {m : ℕ} : {g : ℕ} → MCProgram m g → ℕ → Bool
  | 0, .nil, _ => false
  | k + 1, .snoc prev gate, w =>
      mcWireReadByGate prev w ||
      if h : w < m + k then
        gate.left.mask ⟨w, h⟩ || gate.right.mask ⟨w, h⟩
      else false

/-- Number of non-terminal ("helper") AND gates in `P : MCProgram m g` — i.e., AND gates whose
output wire feeds into at least one later AND gate. Terminal AND gates (feeding only into the
final XOR output) contribute `0` to this count and may be arbitrarily numerous. -/
def mcProgramHelperCount {m g : ℕ} (P : MCProgram m g) : ℕ :=
  (Finset.univ.filter fun j : Fin g => mcWireReadByGate P (m + j.val) = true).card

/-- Number of non-terminal ("helper") AND gates in an arbitrary-depth `MCCircuit`. -/
def mcCircuitHelperCount {m r : ℕ} (C : MCCircuit m r) : ℕ :=
  mcProgramHelperCount C.prog

/-- Affine subspace of `{0,1}^m` cut out by a list of `𝔽₂`-affine linear equations `⟨a, x⟩ + b = 0`. -/
def affSubspace {m : ℕ} (eqs : List ((Fin m → Bool) × ZMod 2)) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun x => ∀ e ∈ eqs, bitInner e.1 x + e.2 = 0

/-! ## 5. Literal Bitcoin `secp256k1` & `NIST P-521` Validity Predicates -/

/-- Literal Bitcoin `secp256k1` `x`-coordinate validity predicate on `m`-bit inputs (mod `secp256k1_p`):
`true` iff `∃ y : ZMod secp256k1_p, y² = x³ + 7`. For `m = 255`, every `bitDecode x < 2^255 < p`
is automatically canonical. -/
noncomputable def isValidSecpXMod (m : ℕ) (x : Fin m → Bool) : Bool :=
  isQRBool ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p))

/-- Literal full-width 256-bit Bitcoin `secp256k1` `x`-coordinate validity predicate:
`true` iff `bitDecode x < secp256k1_p` AND `∃ y : ZMod secp256k1_p, y² = x³ + 7`. -/
noncomputable def isValidSecpXStrict (x : Fin 256 → Bool) : Bool :=
  decide (bitDecode x < secp256k1_p) && isValidSecpXMod 256 x

/-- Literal `NIST P-521` `x`-coordinate validity predicate on `m`-bit inputs (mod `p521_p`):
`true` iff `∃ y : ZMod p521_p, y² = x³ - 3x + p521_b`. For `m = 520`, every `bitDecode x < 2^520 < p521_p`
is automatically canonical. -/
noncomputable def isValidP521XMod (m : ℕ) (x : Fin m → Bool) : Bool :=
  isQRBool ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
    (p521_b : ZMod p521_p))

/-- Literal full-width 521-bit `NIST P-521` `x`-coordinate validity predicate:
`true` iff `bitDecode x < p521_p` AND `∃ y : ZMod p521_p, y² = x³ - 3x + p521_b`. -/
noncomputable def isValidP521XStrict (x : Fin 521 → Bool) : Bool :=
  decide (bitDecode x < p521_p) && isValidP521XMod 521 x

/-! ## 6. Headline Challenge Theorems (60 Theorems) -/

/-- Exact finite-grid reproduction of `walshRieszSum` by the shifted trapezoidal kernel `trapKernel`. -/
theorem trapKernel_reproduces_walshRieszSum
    {m A M : ℕ} (hm : 1 ≤ m) (hBA : 2 ^ (m - 1) < A) (hAlias : A + 2 ^ (m - 1) ≤ M) (hM : 0 < M)
    (a : Fin m → Bool) (θ : ℝ) :
    walshRieszSum a θ =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M, walshRieszSum a ((t.val : ℝ) / (M : ℝ)) *
          trapKernel A (2 ^ (m - 1)) (2 ^ (m - 1)) (θ - (t.val : ℝ) / (M : ℝ)) := by
  sorry

/-- Sub-prime prime-modulus `L¹` bound `(A + B) / (A - B)` for `trapKernel` whenever `A ≤ p`. -/
theorem trapKernel_prime_L1_subprime_le
    {p A B c : ℕ} (hp : 0 < p) (hB : 0 < B) (hBA : B < A) (hAp : A ≤ p) (φ : ℝ) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      ((A : ℝ) + (B : ℝ)) / ((A - B : ℕ) : ℝ) := by
  sorry

/-- Dyadic-grid Walsh–Riesz `L¹` bound `(9/7) * (53/40)^m` for all `q ≥ 1`. -/
theorem walshRiesz_dyadic_L1_le_1term {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ m := by
  sorry

/-- Sharper dyadic-grid Walsh–Riesz `L¹` bound `(263/200) * (1323/1000)^m` for all `q ≥ 1`. -/
theorem walshRiesz_dyadic_L1_le_2term {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ m := by
  sorry

/-- Sub-prime prime-modulus Walsh–Riesz `L¹` bound with base `53/40` whenever `2^{k + s - 1} ≤ p`. -/
theorem prime_walshRiesz_L1_subprime_1term
    {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hAp : 2 ^ (k + s - 1) ≤ p) (a : Fin k → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ k) := by
  sorry

/-- Sub-prime prime-modulus Walsh–Riesz `L¹` bound with base `1323/1000` whenever `2^{k + s - 1} ≤ p`. -/
theorem prime_walshRiesz_L1_subprime_2term
    {k s p : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hAp : 2 ^ (k + s - 1) ≤ p) (a : Fin k → Bool) :
    ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((2 ^ s : ℕ) : ℝ) + 1) / (((2 ^ s : ℕ) : ℝ) - 1) * ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ k) := by
  sorry

/-- Universal 2-shift non-squareness of `H(X) * H(X + c)` for every prime `p ≥ 5`, every `(a, b)`, and every `c ≠ 0`. -/
theorem weierstrass_cubic_shift_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (a b : ZMod p) {c : ZMod p} (hc : c ≠ 0) :
    let f₁ := shiftedWeierstrassPoly a b 0
    let f₂ := shiftedWeierstrassPoly a b c
    (f₁ * f₂).Monic ∧ (f₁ * f₂).natDegree = 6 ∧ ¬ IsSquare (f₁ * f₂) := by
  sorry

/-- Nonvanishing of the `NIST P-521` shift-resultant factor `(c³ - 9 c)² - 27(4 - b₅₂₁²)` for all `c : ZMod p521_p`. -/
theorem p521_shift_resultant_no_roots (c : ZMod p521_p) :
    (c ^ 3 - 9 * c) ^ 2 ≠ 27 * (4 - (p521_b : ZMod p521_p) ^ 2) := by
  sorry

/-- Nonvanishing of the `NIST P-521` curve cubic `x³ - 3 x + b₅₂₁` for all `x : ZMod p521_p`. -/
theorem p521_cubic_ne_zero (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  sorry

/-- Global 2-shift smoothness of `NIST P-521` over every field `K` of characteristic `p521_p`. -/
theorem p521_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K p521_p]
    {c : ZMod p521_p} (hc : c ≠ 0) :
    let φ : ZMod p521_p →+* K := ZMod.castHom (dvd_refl p521_p) K
    let cK : K := φ c
    let bK : K := φ (p521_b : ZMod p521_p)
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ (x + cK) ^ 3 + (-3 : K) * (x + cK) + bK = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (-3 : K) * x + bK = 0 ∧ 3 * x ^ 2 + (-3 : K) = 0)) := by
  sorry

/-- `GloballyShiftSmooth` predicate for `NIST P-521`. -/
theorem p521_globallyShiftSmooth :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) := by
  sorry

/-- Nonvanishing of the Bitcoin `secp256k1` shift-resultant factor `c⁶ + 27 · 7²` for all `c : ZMod secp256k1_p`. -/
theorem secp256k1_shift_resultant_no_roots (c : ZMod secp256k1_p) :
    c ^ 6 + 27 * (7 : ZMod secp256k1_p) ^ 2 ≠ 0 := by
  sorry

/-- Nonvanishing of the Bitcoin `secp256k1` curve cubic `x³ + 7` for all `x : ZMod secp256k1_p`. -/
theorem secp256k1_cubic_ne_zero (x : ZMod secp256k1_p) :
    x ^ 3 + (7 : ZMod secp256k1_p) ≠ 0 := by
  sorry

/-- Global 2-shift smoothness of Bitcoin `secp256k1` over every field `K` of characteristic `secp256k1_p`. -/
theorem secp256k1_2shift_globally_smooth
    {K : Type*} [Field K] [CharP K secp256k1_p]
    {c : ZMod secp256k1_p} (hc : c ≠ 0) :
    let φ : ZMod secp256k1_p →+* K := ZMod.castHom (dvd_refl secp256k1_p) K
    let cK : K := φ c
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ (x + cK) ^ 3 + (0 : K) * (x + cK) + (7 : K) = 0)) ∧
    (∀ x : K, ¬ (x ^ 3 + (0 : K) * x + (7 : K) = 0 ∧ 3 * x ^ 2 + (0 : K) = 0)) := by
  sorry

/-- `GloballyShiftSmooth` predicate for Bitcoin `secp256k1`. -/
theorem secp256k1_globallyShiftSmooth :
    GloballyShiftSmooth (p := secp256k1_p) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p) := by
  sorry

/-- Arbitrary-cardinality shifted-cubic product non-squareness for any globally shift-smooth cubic and nonempty `S : Finset (ZMod p)`. -/
theorem shifted_cubic_finset_prod_not_isSquare {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hsmooth : GloballyShiftSmooth a b)
    {S : Finset (ZMod p)} (hS : S.Nonempty) :
    let P : (ZMod p)[X] := ∏ s ∈ S, shiftedWeierstrassPoly a b s
    P.Monic ∧ P.natDegree = 3 * S.card ∧ ¬ IsSquare P := by
  sorry

/-- Universal degree-`≤ 2` Boolean polynomial correlation bound for any prime `p ≥ 5` and short Weierstrass cubic. -/
theorem deg2_block_squaring_corr_le
    {p k r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hrp : 2 ^ r ≤ p)
    (a_c b_c : ZMod p)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + r) → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    (((2 ^ (k + r) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + r) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r : ℕ) : ℝ)⁻¹ + 6 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  sorry

/-- General constant-degree-`d` iterated block-squaring correlation bound on any globally shift-smooth cubic. -/
theorem deg_d_block_squaring_corr_le
    {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound) :
    ∀ (rs : List ℕ) (R : ℕ) (S : Finset ℕ),
      S.Nonempty → (∀ s ∈ S, s < 2 ^ R) → 2 ^ (R + rs.sum) ≤ p →
      ∀ (q : (Fin (k + rs.sum) → Bool) → ZMod 2), HasBoolDegLe (rs.length + 1) q →
        ((2 ^ (k + rs.sum) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin (k + rs.sum) → Bool,
            (∏ s ∈ S, (quadraticChar (ZMod p)
              ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
                a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
            z2SignR (q x)| ≤
          iterBlockBound
            (((3 * S.card * 2 ^ rs.length : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹)
            rs := by
  sorry

/-- Explicit degree-`≤ 3` two-level block-squaring correlation bound on any globally shift-smooth cubic. -/
theorem deg3_block_squaring_corr_le
    {p k r₁ r₂ : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hrp : 2 ^ (r₁ + r₂) ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + (r₁ + r₂)) → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    (((2 ^ (k + (r₁ + r₂)) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + (r₁ + r₂)) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
        Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹) := by
  sorry

/-- Correlation-to-weight lower bound for `THR_W ∘ Poly_d`. -/
theorem intThreshold_polyDeg_nat_ge {m d W N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByIntThresholdOfPolyDeg d W target) :
    N + 1 ≤ W := by
  sorry

/-- Correlation-to-fan-in lower bound for `MAJ_s ∘ Poly_d`. -/
theorem majOfPolyDeg_nat_ge {m d s N : ℕ} {target : (Fin m → Bool) → ℝ}
    (htarget : ∀ x, target x = 1 ∨ target x = -1)
    (hN : 0 < N)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe d q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, target x * z2SignR (q x)| < (N : ℝ)⁻¹)
    (hcomp : ComputedByMajOfPolyDeg d s target) :
    N + 1 ≤ s := by
  sorry

/-- Structural collapse of any `MCCircuit m 1` onto a codimension-`≤ h` affine subspace where it agrees with a degree-`≤ 2` polynomial. -/
theorem mcCircuit_helper_collapse_deg2 {m : ℕ} (C : MCCircuit m 1) :
    ∃ (eqs : List ((Fin m → Bool) × ZMod 2)) (q : (Fin m → Bool) → ZMod 2),
      eqs.length ≤ mcCircuitHelperCount C ∧
      2 ^ eqs.length * (affSubspace eqs).card = 2 ^ m ∧
      HasBoolDegLe 2 q ∧
      ∀ x ∈ affSubspace eqs, boolSign (C.eval x 0) = z2SignR (q x) := by
  sorry

/-- Degree-`≤ 2` non-correlation implies helper-AND gate lower bound `h ≥ h₀ + 1` even with unlimited free terminal AND gates. -/
theorem helperGateCount_nat_ge_of_deg2_corr {m h₀ : ℕ} (F : (Fin m → Bool) → Bool)
    (hcorr : ∀ q : (Fin m → Bool) → ZMod 2, HasBoolDegLe 2 q →
      ((2 ^ m : ℕ) : ℝ)⁻¹ * |∑ x : Fin m → Bool, boolSign (F x) * z2SignR (q x)| <
        ((2 ^ h₀ : ℕ) : ℝ)⁻¹)
    (C : MCCircuit m 1) (hC : C.computes fun x _ => F x) :
    h₀ + 1 ≤ mcCircuitHelperCount C := by
  sorry

/-- Exact square characterization of `isValidSecpXMod`. -/
theorem isValidSecpXMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidSecpXMod m x = true ↔
      IsSquare ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p)) := by
  sorry

/-- Exact canonical-range and square characterization of `isValidSecpXStrict`. -/
theorem isValidSecpXStrict_eq_true_iff (x : Fin 256 → Bool) :
    isValidSecpXStrict x = true ↔
      bitDecode x < secp256k1_p ∧
      IsSquare ((bitDecode x : ZMod secp256k1_p) ^ 3 + (7 : ZMod secp256k1_p)) := by
  sorry

/-- Exact square characterization of `isValidP521XMod`. -/
theorem isValidP521XMod_eq_true_iff (m : ℕ) (x : Fin m → Bool) :
    isValidP521XMod m x = true ↔
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) := by
  sorry

/-- Exact canonical-range and square characterization of `isValidP521XStrict`. -/
theorem isValidP521XStrict_eq_true_iff (x : Fin 521 → Bool) :
    isValidP521XStrict x = true ↔
      bitDecode x < p521_p ∧
      IsSquare ((bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p)) := by
  sorry

/-- Bitcoin `secp256k1` (`m = 255`): every degree-`≤ 2` polynomial has correlation `< 1/61`. -/
theorem secp256k1_deg2_corr_1term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (61 : ℝ)⁻¹ := by
  sorry

/-- Bitcoin `secp256k1` (`m = 255`): every degree-`≤ 2` polynomial has correlation `< 1/68`. -/
theorem secp256k1_deg2_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (68 : ℝ)⁻¹ := by
  sorry

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): every degree-`≤ 2` polynomial has correlation `< 1/78`. -/
theorem secp256k1_deg2_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (78 : ℝ)⁻¹ := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 2` polynomial has correlation `< 1/13642`. -/
theorem p521_deg2_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (13642 : ℝ)⁻¹ := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 2` polynomial has correlation `< 1/17329`. -/
theorem p521_deg2_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (17329 : ℝ)⁻¹ := by
  sorry

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): every degree-`≤ 2` polynomial has correlation `< 1/19928`. -/
theorem p521_deg2_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (19928 : ℝ)⁻¹ := by
  sorry

/-- Bitcoin `secp256k1` (`m = 255`): every degree-`≤ 3` polynomial has correlation `< 1/4`. -/
theorem secp256k1_deg3_corr_2term_255
    (q : (Fin 255 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 255 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 255 → Bool, boolSign (isValidSecpXMod 255 x) * z2SignR (q x)| < (4 : ℝ)⁻¹ := by
  sorry

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): every degree-`≤ 3` polynomial has correlation `< 1/4`. -/
theorem secp256k1_deg3_corr_2term_256_strict
    (q : (Fin 256 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 256 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 256 → Bool, boolSign (isValidSecpXStrict x) * z2SignR (q x)| < (4 : ℝ)⁻¹ := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 3` polynomial has correlation `< 1/40`. -/
theorem p521_deg3_corr_1term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (40 : ℝ)⁻¹ := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): every degree-`≤ 3` polynomial has correlation `< 1/44`. -/
theorem p521_deg3_corr_2term_520
    (q : (Fin 520 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 520 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 520 → Bool, boolSign (isValidP521XMod 520 x) * z2SignR (q x)| < (44 : ℝ)⁻¹ := by
  sorry

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): every degree-`≤ 3` polynomial has correlation `< 1/47`. -/
theorem p521_deg3_corr_2term_521_strict
    (q : (Fin 521 → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    ((2 ^ 521 : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin 521 → Bool, boolSign (isValidP521XStrict x) * z2SignR (q x)| < (47 : ℝ)⁻¹ := by
  sorry

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₂` requires `W ≥ 62`. -/
theorem secp256k1_255_thr_poly2_ge_62 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    62 ≤ W := by
  sorry

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₂` requires `W ≥ 69`. -/
theorem secp256k1_255_thr_poly2_ge_69 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ W := by
  sorry

/-- Literal Bitcoin `secp256k1` (`m = 255`): `MAJ_s ∘ Poly₂` requires `s ≥ 69`. -/
theorem secp256k1_255_maj_poly2_ge_69 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXMod 255 x)) :
    69 ≤ s := by
  sorry

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₂` requires `W ≥ 79`. -/
theorem secp256k1_256_strict_thr_poly2_ge_79 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ W := by
  sorry

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `MAJ_s ∘ Poly₂` requires `s ≥ 79`. -/
theorem secp256k1_256_strict_maj_poly2_ge_79 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidSecpXStrict x)) :
    79 ≤ s := by
  sorry

/-- Literal Bitcoin `secp256k1` (`m = 255`): `mcCircuitHelperCount ≥ 6` even with unlimited free terminal AND gates. -/
theorem secp256k1_255_helper_ands_ge_6 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    6 ≤ mcCircuitHelperCount C := by
  sorry

/-- Literal Bitcoin `secp256k1` (`m = 255`): `mcCircuitHelperCount ≥ 7` even with unlimited free terminal AND gates. -/
theorem secp256k1_255_helper_ands_ge_7 (C : MCCircuit 255 1)
    (hC : C.computes fun x _ => isValidSecpXMod 255 x) :
    7 ≤ mcCircuitHelperCount C := by
  sorry

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `mcCircuitHelperCount ≥ 7` even with unlimited free terminal AND gates. -/
theorem secp256k1_256_strict_helper_ands_ge_7 (C : MCCircuit 256 1)
    (hC : C.computes fun x _ => isValidSecpXStrict x) :
    7 ≤ mcCircuitHelperCount C := by
  sorry

/-- Literal Bitcoin `secp256k1` (`m = 255`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 5`. -/
theorem secp256k1_255_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXMod 255 x)) :
    5 ≤ W := by
  sorry

/-- Literal full-width 256-bit Bitcoin `secp256k1` (`isValidSecpXStrict`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 5`. -/
theorem secp256k1_256_strict_thr_poly3_ge_5 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidSecpXStrict x)) :
    5 ≤ W := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₂` requires `W ≥ 13,643`. -/
theorem p521_520_thr_poly2_ge_13643 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    13643 ≤ W := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₂` requires `W ≥ 17,330`. -/
theorem p521_520_thr_poly2_ge_17330 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ W := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): `MAJ_s ∘ Poly₂` requires `s ≥ 17,330`. -/
theorem p521_520_maj_poly2_ge_17330 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XMod 520 x)) :
    17330 ≤ s := by
  sorry

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₂` requires `W ≥ 19,929`. -/
theorem p521_521_strict_thr_poly2_ge_19929 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 2 W fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ W := by
  sorry

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `MAJ_s ∘ Poly₂` requires `s ≥ 19,929`. -/
theorem p521_521_strict_maj_poly2_ge_19929 {s : ℕ}
    (h : ComputedByMajOfPolyDeg 2 s fun x => boolSign (isValidP521XStrict x)) :
    19929 ≤ s := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): `mcCircuitHelperCount ≥ 14` even with unlimited free terminal AND gates. -/
theorem p521_520_helper_ands_ge_14 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    14 ≤ mcCircuitHelperCount C := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): `mcCircuitHelperCount ≥ 15` even with unlimited free terminal AND gates. -/
theorem p521_520_helper_ands_ge_15 (C : MCCircuit 520 1)
    (hC : C.computes fun x _ => isValidP521XMod 520 x) :
    15 ≤ mcCircuitHelperCount C := by
  sorry

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `mcCircuitHelperCount ≥ 15` even with unlimited free terminal AND gates. -/
theorem p521_521_strict_helper_ands_ge_15 (C : MCCircuit 521 1)
    (hC : C.computes fun x _ => isValidP521XStrict x) :
    15 ≤ mcCircuitHelperCount C := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 41`. -/
theorem p521_520_thr_poly3_ge_41 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    41 ≤ W := by
  sorry

/-- Literal `NIST P-521` (`m = 520`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 45`. -/
theorem p521_520_thr_poly3_ge_45 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XMod 520 x)) :
    45 ≤ W := by
  sorry

/-- Literal full-width 521-bit `NIST P-521` (`isValidP521XStrict`): `THR_W ∘ Poly₃` (hence `MAJ ∘ Poly₃`) requires `≥ 48`. -/
theorem p521_521_strict_thr_poly3_ge_48 {W : ℕ}
    (h : ComputedByIntThresholdOfPolyDeg 3 W fun x => boolSign (isValidP521XStrict x)) :
    48 ≤ W := by
  sorry

/-- Master capstone bundling `NIST P-521` and `secp256k1` `GloballyShiftSmooth` and zero-2-torsion theorems together with the strongest `THR_W ∘ Poly₂`, `THR_W ∘ Poly₃`, and `mcCircuitHelperCount` floors on both `m = 255/256` strict and `m = 520/521` strict. -/
theorem track34_master_capstone :
    GloballyShiftSmooth (p := p521_p) (-3 : ZMod p521_p) (p521_b : ZMod p521_p) ∧
    (∀ x : ZMod p521_p, x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0) ∧
    GloballyShiftSmooth (p := secp256k1_p) (0 : ZMod secp256k1_p) (7 : ZMod secp256k1_p) ∧
    (∀ x : ZMod secp256k1_p, x ^ 3 + (7 : ZMod secp256k1_p) ≠ 0) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXMod 255 x)) → 69 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidSecpXStrict x)) → 79 ≤ W) ∧
     (∀ C : MCCircuit 255 1, (C.computes fun x _ => isValidSecpXMod 255 x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 256 1, (C.computes fun x _ => isValidSecpXStrict x) → 7 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXMod 255 x)) → 5 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidSecpXStrict x)) → 5 ≤ W)) ∧
    ((∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XMod 520 x)) → 17330 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 2 W (fun x => boolSign (isValidP521XStrict x)) → 19929 ≤ W) ∧
     (∀ C : MCCircuit 520 1, (C.computes fun x _ => isValidP521XMod 520 x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ C : MCCircuit 521 1, (C.computes fun x _ => isValidP521XStrict x) → 15 ≤ mcCircuitHelperCount C) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XMod 520 x)) → 45 ≤ W) ∧
     (∀ W, ComputedByIntThresholdOfPolyDeg 3 W (fun x => boolSign (isValidP521XStrict x)) → 48 ≤ W)) := by
  sorry

end BlockSquaring
