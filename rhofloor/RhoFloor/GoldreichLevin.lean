module

public import RhoFloor.Secp256k1
public import RhoFloor.CircuitDefs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

/-!
# Exact Walsh–Hadamard Analysis & Goldreich–Levin Hard-Core Bit List Decoding on `secp256k1`

This module formalizes the exact finite Walsh–Hadamard transform, Parseval's identity,
Goldreich–Levin heavy-Fourier list decoding, and the constructive pairwise-independent
subspace sampling reduction in pure exact integer/natural arithmetic (`ℤ` / `ℕ`), directly over
`Cslib`'s `BoolCircuit (513 + 256) 1` and Bitcoin's `secp256k1` prime-order subgroup.

## What this establishes (collapsing 256-bit ECDLP down to a single hard-core bit)

1. **Binary Inner Product & Walsh–Hadamard Characters (`innerProdMod2`, `walshChar`):**
   * Exact bilinearity (`innerProdMod2_xor_left`, `innerProdMod2_xor_right`,
     `walshChar_mul_left`, `walshChar_mul_right`) and exact character orthogonality
     (`sum_walshChar`, `walshChar_orthogonality`).
2. **Exact Integer Walsh–Hadamard Transform, Plancherel, Parseval, and Inversion:**
   * `walsh_plancherel`, `walsh_parseval`, `walsh_inversion`, and the Boolean-predictor
     identity `walsh_parseval_bool`:
     `∑ x : Fin m → Bool, (walshCoeff (fun r => boolSign (g r)) x) ^ 2 = 2 ^ (2 * m)`.
   * Exact agreement-count correlation (`walshCoeff_boolSign_eq`):
     `walshCoeff (fun r => boolSign (g r)) x = 2 * |{r | g r = ⟨x, r⟩}| - 2 ^ m`.
3. **Sharp Goldreich–Levin Heavy-Fourier List Decoding (`heavyFourierList`):**
   * `goldreich_levin_heavy_list_card`: for every Boolean predictor `g : (Fin m → Bool) → Bool`
     and threshold `ε = epsNum / epsDen`,
     `4 * epsNum ^ 2 * (heavyFourierList g epsNum epsDen).card ≤ epsDen ^ 2`
     (i.e. `|L| ≤ 1 / (4ε²)`; sharp even at `ε = 1/2`, giving `|L| ≤ 1`).
   * `mem_heavyFourierList_of_adv` and `mem_heavyFourierList_of_one_sided_adv`: every vector `x`
     whose inner product `⟨x, r⟩` is predicted with advantage `≥ ε` lies in `heavyFourierList`.
4. **Instantiation on Bitcoin's `secp256k1` (`BoolCircuit (513 + 256) 1`):**
   * `secp256k1_goldreich_levin_list_decode` & `secp256k1_goldreich_levin_one_sided_adv`:
     any De Morgan circuit `D : BoolCircuit (513 + 256) 1` predicting the Goldreich–Levin
     hard-core bit `⟨encodeNat 256 x.val, r⟩` from `(x • G, r)` with advantage `≥ epsNum / epsDen`
     yields a candidate list `L` (depending only on `D` and the public key `Q = x • G`) of size
     `4 * epsNum ^ 2 * L.card ≤ epsDen ^ 2` containing `encodeNat 256 x.val`.
   * `secp256k1_goldreich_levin_unique_recovery`: filtering `L` by the public-key verification
     predicate `decodeNat z < n ∧ (decodeNat z : ZMod n) • G = Q` yields the exact singleton
     `{encodeNat 256 x.val}`, uniquely recovering the 256-bit Bitcoin private key `x`.
5. **Constructive Sampling Core (Pairwise-Independent Chebyshev & GL Subspace Extraction):**
   * Exact integer variance identity (`pairwise_indep_variance_eq`) and Chebyshev deviation
     bound (`pairwise_indep_chebyshev`) for any pairwise-independent uniform sample family.
   * Exact proof that the `2 ^ k - 1` nonempty XOR combinations `r_S(v) = ⊕_{a ∈ S} v_a`
     of `k` uniform random seed vectors are marginally uniform (`subspaceVec_uniformMarginal`)
     and pairwise independent (`subspaceVec_pairwiseIndepUniform`).
   * Constructive bit-by-bit Goldreich–Levin extraction (`glBitEstimator`,
     `gl_subspace_full_recovery_chebyshev`, `secp256k1_gl_subspace_recovery`) showing that
     `2 ^ k - 1 = O(m / ε²)` subspace samples and `2 ^ k` inner-product guesses recover the
     entire 256-bit `secp256k1` private key with probability `≥ 1/2` over the random seed.
-/

@[expose] public section

namespace RhoFloor.GoldreichLevin

open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs

/-! ## 1. Binary Inner Product & Walsh–Hadamard Characters over `Fin m → Bool` -/

/-- Coordinatewise XOR of two `m`-bit vectors. -/
def vecXor {m : ℕ} (x y : Fin m → Bool) : Fin m → Bool :=
  fun i => xor (x i) (y i)

/-- Standard `i`-th basis vector in `Fin m → Bool`. -/
def basisVec {m : ℕ} (i : Fin m) : Fin m → Bool :=
  fun j => decide (j = i)

/-- Map `false ↦ 1`, `true ↦ -1` in `ℤ`. -/
def boolSign (b : Bool) : ℤ :=
  if b then -1 else 1

/-- Binary inner product `⟨x, r⟩ mod 2` over `Fin m → Bool`. -/
def innerProdMod2 {m : ℕ} (x r : Fin m → Bool) : Bool :=
  ((Finset.univ.filter fun i : Fin m => x i && r i).card % 2 == 1)

/-- Walsh–Hadamard character `χ_x(r) = (-1)^{⟨x, r⟩}` in `ℤ`. -/
def walshChar {m : ℕ} (x r : Fin m → Bool) : ℤ :=
  if innerProdMod2 x r then -1 else 1

theorem boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by
  cases b <;> decide

theorem boolSign_mul (a b : Bool) : boolSign a * boolSign b = boolSign (xor a b) := by
  cases a <;> cases b <;> decide

theorem boolSign_injective : Function.Injective boolSign := by
  intro a b h
  cases a <;> cases b <;> simp [boolSign] at h ⊢

theorem boolSign_mul_eq_ite (a b : Bool) :
    boolSign a * boolSign b = if a = b then (1 : ℤ) else -1 := by
  cases a <;> cases b <;> decide

theorem vecXor_comm {m : ℕ} (x y : Fin m → Bool) : vecXor x y = vecXor y x := by
  funext i; simp [vecXor, Bool.xor_comm]

theorem vecXor_assoc {m : ℕ} (x y z : Fin m → Bool) :
    vecXor (vecXor x y) z = vecXor x (vecXor y z) := by
  funext i; simp [vecXor]

theorem vecXor_self {m : ℕ} (x : Fin m → Bool) : vecXor x x = fun _ => false := by
  funext i; simp [vecXor]

theorem vecXor_zero_left {m : ℕ} (x : Fin m → Bool) : vecXor (fun _ => false) x = x := by
  funext i; simp [vecXor]

theorem vecXor_zero_right {m : ℕ} (x : Fin m → Bool) : vecXor x (fun _ => false) = x := by
  funext i; simp [vecXor]

theorem vecXor_involutive_right {m : ℕ} (c : Fin m → Bool) :
    Function.Involutive (fun x : Fin m → Bool => vecXor x c) := by
  intro x
  funext i
  simp only [vecXor]
  cases x i <;> cases c i <;> rfl

theorem vecXor_eq_zero_iff {m : ℕ} (x y : Fin m → Bool) :
    (fun i => xor (x i) (y i)) = (fun _ => false) ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
  · rintro rfl
    funext i
    simp

private theorem neg_one_pow_eq_ite_mod_two (k : ℕ) :
    (-1 : ℤ) ^ k = if (k % 2 == 1) then -1 else 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hsucc : (k + 1) % 2 = 1 := by omega
      simp [h0, hsucc]
    · have hsucc : (k + 1) % 2 = 0 := by omega
      simp [h1, hsucc]

theorem walshChar_eq_boolSign {m : ℕ} (x r : Fin m → Bool) :
    walshChar x r = boolSign (innerProdMod2 x r) := rfl

/-- Product representation `χ_x(r) = ∏ i, (-1)^{x_i ∧ r_i}`. -/
theorem walshChar_eq_prod {m : ℕ} (x r : Fin m → Bool) :
    walshChar x r = ∏ i : Fin m, if x i && r i then (-1 : ℤ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    neg_one_pow_eq_ite_mod_two]
  rfl

theorem walshChar_comm {m : ℕ} (x r : Fin m → Bool) :
    walshChar x r = walshChar r x := by
  rw [walshChar_eq_prod, walshChar_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

theorem innerProdMod2_comm {m : ℕ} (x r : Fin m → Bool) :
    innerProdMod2 x r = innerProdMod2 r x :=
  boolSign_injective (walshChar_comm x r)

theorem walshChar_zero_left {m : ℕ} (r : Fin m → Bool) :
    walshChar (fun _ => false) r = 1 := by
  rw [walshChar_eq_prod]
  simp

theorem walshChar_zero_right {m : ℕ} (x : Fin m → Bool) :
    walshChar x (fun _ => false) = 1 := by
  rw [walshChar_comm, walshChar_zero_left]

theorem walshChar_sq {m : ℕ} (x r : Fin m → Bool) : (walshChar x r) ^ 2 = 1 :=
  boolSign_sq (innerProdMod2 x r)

/-- Multiplicativity of Walsh–Hadamard characters in the first argument. -/
theorem walshChar_mul_left {m : ℕ} (x y r : Fin m → Bool) :
    walshChar x r * walshChar y r = walshChar (fun i => xor (x i) (y i)) r := by
  rw [walshChar_eq_prod, walshChar_eq_prod, walshChar_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> cases r i <;> decide

/-- Multiplicativity of Walsh–Hadamard characters in the second argument. -/
theorem walshChar_mul_right {m : ℕ} (x r s : Fin m → Bool) :
    walshChar x r * walshChar x s = walshChar x (fun i => xor (r i) (s i)) := by
  rw [walshChar_comm x r, walshChar_comm x s, walshChar_mul_left, walshChar_comm]

/-- Linearity of `innerProdMod2` in the first argument. -/
theorem innerProdMod2_xor_left {m : ℕ} (x y r : Fin m → Bool) :
    innerProdMod2 (fun i => xor (x i) (y i)) r = xor (innerProdMod2 x r) (innerProdMod2 y r) := by
  apply boolSign_injective
  rw [← boolSign_mul, ← walshChar_eq_boolSign, ← walshChar_eq_boolSign, ← walshChar_eq_boolSign]
  exact (walshChar_mul_left x y r).symm

/-- Linearity of `innerProdMod2` in the second argument. -/
theorem innerProdMod2_xor_right {m : ℕ} (x r s : Fin m → Bool) :
    innerProdMod2 x (fun i => xor (r i) (s i)) = xor (innerProdMod2 x r) (innerProdMod2 x s) := by
  rw [innerProdMod2_comm, innerProdMod2_xor_left, innerProdMod2_comm r x, innerProdMod2_comm s x]

theorem walshChar_basisVec {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    walshChar x (basisVec i) = boolSign (x i) := by
  rw [walshChar_eq_prod]
  have hprod : (∏ j : Fin m, if x j && basisVec i j then (-1 : ℤ) else 1) =
      if x i && basisVec i i then (-1 : ℤ) else 1 := by
    refine Finset.prod_eq_single i ?_ (fun hi => absurd (Finset.mem_univ i) hi)
    intro j _ hji
    simp [basisVec, hji]
  rw [hprod]
  simp [basisVec, boolSign]

theorem innerProdMod2_basisVec {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    innerProdMod2 x (basisVec i) = x i :=
  boolSign_injective (walshChar_basisVec x i)

/-- Character sum over `Fin m → Bool`: equals `2^m` at `0` and `0` everywhere else. -/
theorem sum_walshChar {m : ℕ} (x : Fin m → Bool) :
    ∑ r : Fin m → Bool, walshChar x r = if x = (fun _ => false) then (2 : ℤ) ^ m else 0 := by
  split_ifs with hx
  · subst hx
    simp only [walshChar_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · have hex : ∃ i : Fin m, x i = true := by
      by_contra hno
      push Not at hno
      apply hx
      funext i
      cases hxi : x i
      · rfl
      · exact absurd hxi (hno i)
    obtain ⟨i, hi⟩ := hex
    set S : ℤ := ∑ r : Fin m → Bool, walshChar x r
    have hshift : S = ∑ r : Fin m → Bool, walshChar x (vecXor r (basisVec i)) := by
      refine (Equiv.sum_comp (vecXor_involutive_right (basisVec i)).toPerm
        (fun r => walshChar x r)).symm
    have hneg : S = -S := by
      calc S = ∑ r : Fin m → Bool, walshChar x (vecXor r (basisVec i)) := hshift
        _ = ∑ r : Fin m → Bool, walshChar x r * walshChar x (basisVec i) := by
            refine Finset.sum_congr rfl fun r _ => (walshChar_mul_right x r (basisVec i)).symm
        _ = ∑ r : Fin m → Bool, walshChar x r * (-1 : ℤ) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [walshChar_basisVec, hi]; rfl
        _ = -(∑ r : Fin m → Bool, walshChar x r) := by
            simp [Finset.sum_neg_distrib]
    omega

/-- Orthogonality of Walsh–Hadamard characters over the second argument. -/
theorem walshChar_orthogonality {m : ℕ} (x y : Fin m → Bool) :
    ∑ r : Fin m → Bool, walshChar x r * walshChar y r = if x = y then (2 : ℤ) ^ m else 0 := by
  have hrew : (∑ r : Fin m → Bool, walshChar x r * walshChar y r) =
      ∑ r : Fin m → Bool, walshChar (fun i => xor (x i) (y i)) r :=
    Finset.sum_congr rfl fun r _ => walshChar_mul_left x y r
  rw [hrew, sum_walshChar]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hnz : (fun i => xor (x i) (y i)) ≠ (fun _ => false) := fun h =>
      hxy ((vecXor_eq_zero_iff x y).mp h)
    simp [hxy, hnz]

/-- Character sum over the first argument. -/
theorem sum_walshChar_left {m : ℕ} (r : Fin m → Bool) :
    ∑ x : Fin m → Bool, walshChar x r = if r = (fun _ => false) then (2 : ℤ) ^ m else 0 := by
  have hrew : (∑ x : Fin m → Bool, walshChar x r) = ∑ x : Fin m → Bool, walshChar r x :=
    Finset.sum_congr rfl fun x _ => walshChar_comm x r
  rw [hrew, sum_walshChar]

/-- Orthogonality of Walsh–Hadamard characters over the first argument. -/
theorem walshChar_orthogonality_left {m : ℕ} (r s : Fin m → Bool) :
    ∑ x : Fin m → Bool, walshChar x r * walshChar x s = if r = s then (2 : ℤ) ^ m else 0 := by
  have hrew : (∑ x : Fin m → Bool, walshChar x r * walshChar x s) =
      ∑ x : Fin m → Bool, walshChar r x * walshChar s x :=
    Finset.sum_congr rfl fun x _ => by rw [walshChar_comm x r, walshChar_comm x s]
  rw [hrew, walshChar_orthogonality]

/-! ## 2. Exact Integer Walsh–Hadamard Transform, Plancherel, Parseval, and Inversion -/

/-- Unnormalized integer Walsh–Hadamard coefficient `f̂(x) = ∑_r f(r) · (-1)^{⟨x, r⟩}`. -/
def walshCoeff {m : ℕ} (f : (Fin m → Bool) → ℤ) (x : Fin m → Bool) : ℤ :=
  ∑ r : Fin m → Bool, f r * walshChar x r

/-- Exact integer Plancherel identity for the Walsh–Hadamard transform. -/
theorem walsh_plancherel {m : ℕ} (f h : (Fin m → Bool) → ℤ) :
    ∑ x : Fin m → Bool, walshCoeff f x * walshCoeff h x =
      (2 : ℤ) ^ m * ∑ r : Fin m → Bool, f r * h r := by
  unfold walshCoeff
  calc ∑ x : Fin m → Bool, (∑ r : Fin m → Bool, f r * walshChar x r) *
          (∑ s : Fin m → Bool, h s * walshChar x s)
      = ∑ x : Fin m → Bool, ∑ r : Fin m → Bool, ∑ s : Fin m → Bool,
          (f r * h s) * (walshChar x r * walshChar x s) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ r : Fin m → Bool, ∑ x : Fin m → Bool, ∑ s : Fin m → Bool,
          (f r * h s) * (walshChar x r * walshChar x s) := Finset.sum_comm
    _ = ∑ r : Fin m → Bool, ∑ s : Fin m → Bool, ∑ x : Fin m → Bool,
          (f r * h s) * (walshChar x r * walshChar x s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r : Fin m → Bool, ∑ s : Fin m → Bool,
          (f r * h s) * (∑ x : Fin m → Bool, walshChar x r * walshChar x s) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ r : Fin m → Bool, ∑ s : Fin m → Bool,
          (f r * h s) * (if r = s then (2 : ℤ) ^ m else 0) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            rw [walshChar_orthogonality_left]
    _ = ∑ r : Fin m → Bool, (f r * h r) * (2 : ℤ) ^ m := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [Finset.sum_ite_eq]
    _ = (2 : ℤ) ^ m * ∑ r : Fin m → Bool, f r * h r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring

/-- **Exact Integer Parseval's Identity:** `∑_x f̂(x)² = 2^m · ∑_r f(r)²`. -/
theorem walsh_parseval {m : ℕ} (f : (Fin m → Bool) → ℤ) :
    ∑ x : Fin m → Bool, (walshCoeff f x) ^ 2 =
      (2 : ℤ) ^ m * ∑ r : Fin m → Bool, (f r) ^ 2 := by
  have h := walsh_plancherel f f
  simpa only [sq] using h

/-- **Exact Walsh–Hadamard Inversion Theorem:** `∑_x f̂(x) · χ_x(r) = 2^m · f(r)`. -/
theorem walsh_inversion {m : ℕ} (f : (Fin m → Bool) → ℤ) (r : Fin m → Bool) :
    ∑ x : Fin m → Bool, walshCoeff f x * walshChar x r = (2 : ℤ) ^ m * f r := by
  unfold walshCoeff
  calc ∑ x : Fin m → Bool, (∑ s : Fin m → Bool, f s * walshChar x s) * walshChar x r
      = ∑ x : Fin m → Bool, ∑ s : Fin m → Bool, f s * (walshChar x s * walshChar x r) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : Fin m → Bool, ∑ x : Fin m → Bool, f s * (walshChar x s * walshChar x r) :=
          Finset.sum_comm
    _ = ∑ s : Fin m → Bool, f s * (∑ x : Fin m → Bool, walshChar x s * walshChar x r) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    _ = ∑ s : Fin m → Bool, f s * (if s = r then (2 : ℤ) ^ m else 0) :=
          Finset.sum_congr rfl fun s _ => by rw [walshChar_orthogonality_left]
    _ = f r * (2 : ℤ) ^ m := by simp [Finset.sum_ite_eq']
    _ = (2 : ℤ) ^ m * f r := mul_comm _ _

/-- **Boolean Parseval's Identity:** for any Boolean predictor `g : (Fin m → Bool) → Bool`,
`∑_x (walshCoeff (boolSign ∘ g) x)² = 2^(2m)`. -/
theorem walsh_parseval_bool {m : ℕ} (g : (Fin m → Bool) → Bool) :
    ∑ x : Fin m → Bool, (walshCoeff (fun r => boolSign (g r)) x) ^ 2 = (2 : ℤ) ^ (2 * m) := by
  rw [walsh_parseval]
  have hsum : (∑ r : Fin m → Bool, (boolSign (g r)) ^ 2) = (2 : ℤ) ^ m := by
    simp only [boolSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsum, ← pow_add, two_mul]

/-- Natural-number form of Boolean Parseval's identity. -/
theorem walsh_parseval_bool_nat {m : ℕ} (g : (Fin m → Bool) → Bool) :
    ∑ x : Fin m → Bool, (walshCoeff (fun r => boolSign (g r)) x).natAbs ^ 2 = 2 ^ (2 * m) := by
  have hz := walsh_parseval_bool g
  have hcast :
      ((∑ x : Fin m → Bool, (walshCoeff (fun r => boolSign (g r)) x).natAbs ^ 2 : ℕ) : ℤ) =
        ((2 ^ (2 * m) : ℕ) : ℤ) := by
    push_cast
    simpa only [sq_abs] using hz
  exact Int.ofNat.inj hcast

/-- **Exact Correlation Identity:** the Walsh–Hadamard coefficient of `boolSign ∘ g` at `x`
equals `2 · |{r | g r = ⟨x, r⟩}| - 2^m`. -/
theorem walshCoeff_boolSign_eq {m : ℕ} (g : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    walshCoeff (fun r => boolSign (g r)) x =
      2 * ((Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card : ℤ) -
        (2 : ℤ) ^ m := by
  unfold walshCoeff
  have hterm : ∀ r : Fin m → Bool,
      boolSign (g r) * walshChar x r =
        (if g r = innerProdMod2 x r then (2 : ℤ) else 0) - 1 := by
    intro r
    rw [walshChar_eq_boolSign, boolSign_mul_eq_ite]
    split_ifs <;> norm_num
  calc ∑ r : Fin m → Bool, boolSign (g r) * walshChar x r
      = ∑ r : Fin m → Bool, ((if g r = innerProdMod2 x r then (2 : ℤ) else 0) - 1) :=
          Finset.sum_congr rfl fun r _ => hterm r
    _ = (∑ r : Fin m → Bool, if g r = innerProdMod2 x r then (2 : ℤ) else 0) -
          ∑ _r : Fin m → Bool, (1 : ℤ) := Finset.sum_sub_distrib _ _
    _ = 2 * ((Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card : ℤ) -
          (2 : ℤ) ^ m := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-! ## 3. Exact Goldreich–Levin Heavy-Fourier List Decoding -/

/-- The list of all `m`-bit vectors whose Walsh–Hadamard coefficient with `boolSign ∘ g` has
magnitude at least `2 · (epsNum / epsDen) · 2^m` (i.e. prediction advantage `≥ epsNum / epsDen`). -/
def heavyFourierList {m : ℕ} (g : (Fin m → Bool) → Bool) (epsNum epsDen : ℕ) :
    Finset (Fin m → Bool) :=
  Finset.univ.filter fun x =>
    2 * epsNum * 2 ^ m ≤ epsDen * Int.natAbs (walshCoeff (fun r => boolSign (g r)) x)

/-- Defining equation of `heavyFourierList` as a filtered `Finset.univ`. -/
theorem heavyFourierList_eq_filter {m : ℕ} (g : (Fin m → Bool) → Bool) (epsNum epsDen : ℕ) :
    heavyFourierList g epsNum epsDen =
      Finset.univ.filter fun x =>
        2 * epsNum * 2 ^ m ≤ epsDen * Int.natAbs (walshCoeff (fun r => boolSign (g r)) x) := rfl

attribute [irreducible] heavyFourierList

/-- **Sharp Goldreich–Levin Heavy-Fourier List-Size Bound:**
For any Boolean predictor `g : (Fin m → Bool) → Bool` and advantage threshold `epsNum / epsDen`,
`4 · epsNum² · |heavyFourierList g epsNum epsDen| ≤ epsDen²`
(equivalently `|L| ≤ 1 / (4ε²)` when `ε > 0`; sharp at `ε = 1/2` giving `|L| ≤ 1`, and at
`ε = 1/4` on 2-bit bent functions giving `|L| = 4`). -/
theorem goldreich_levin_heavy_list_card {m : ℕ} (g : (Fin m → Bool) → Bool)
    (epsNum epsDen : ℕ) :
    4 * epsNum ^ 2 * (heavyFourierList g epsNum epsDen).card ≤ epsDen ^ 2 := by
  have hterm : ∀ x ∈ heavyFourierList g epsNum epsDen,
      4 * epsNum ^ 2 * 2 ^ (2 * m) ≤
        epsDen ^ 2 * (walshCoeff (fun r => boolSign (g r)) x).natAbs ^ 2 := by
    intro x hx
    rw [heavyFourierList_eq_filter] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hsq : (2 * epsNum * 2 ^ m) ^ 2 ≤
        (epsDen * Int.natAbs (walshCoeff (fun r => boolSign (g r)) x)) ^ 2 :=
      Nat.pow_le_pow_left hx 2
    have hpow : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have hlhs : (2 * epsNum * 2 ^ m) ^ 2 = 4 * epsNum ^ 2 * 2 ^ (2 * m) := by
      calc (2 * epsNum * 2 ^ m) ^ 2
          = 4 * epsNum ^ 2 * (2 ^ m) ^ 2 := by ring
        _ = 4 * epsNum ^ 2 * 2 ^ (2 * m) := by rw [hpow]
    have hrhs : (epsDen * Int.natAbs (walshCoeff (fun r => boolSign (g r)) x)) ^ 2 =
        epsDen ^ 2 * (walshCoeff (fun r => boolSign (g r)) x).natAbs ^ 2 := by ring
    omega
  have hsum :
      (heavyFourierList g epsNum epsDen).card * (4 * epsNum ^ 2 * 2 ^ (2 * m)) ≤
        epsDen ^ 2 * 2 ^ (2 * m) := by
    calc (heavyFourierList g epsNum epsDen).card * (4 * epsNum ^ 2 * 2 ^ (2 * m))
        = ∑ _x ∈ heavyFourierList g epsNum epsDen, 4 * epsNum ^ 2 * 2 ^ (2 * m) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ heavyFourierList g epsNum epsDen,
            epsDen ^ 2 * (walshCoeff (fun r => boolSign (g r)) x).natAbs ^ 2 :=
            Finset.sum_le_sum hterm
      _ = epsDen ^ 2 * ∑ x ∈ heavyFourierList g epsNum epsDen,
            (walshCoeff (fun r => boolSign (g r)) x).natAbs ^ 2 :=
            (Finset.mul_sum ..).symm
      _ ≤ epsDen ^ 2 * ∑ x : Fin m → Bool,
            (walshCoeff (fun r => boolSign (g r)) x).natAbs ^ 2 :=
            Nat.mul_le_mul_left _ (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ = epsDen ^ 2 * 2 ^ (2 * m) := by rw [walsh_parseval_bool_nat]
  have hmul :
      (4 * epsNum ^ 2 * (heavyFourierList g epsNum epsDen).card) * 2 ^ (2 * m) ≤
        epsDen ^ 2 * 2 ^ (2 * m) := by
    have hcomm :
        (4 * epsNum ^ 2 * (heavyFourierList g epsNum epsDen).card) * 2 ^ (2 * m) =
          (heavyFourierList g epsNum epsDen).card * (4 * epsNum ^ 2 * 2 ^ (2 * m)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 2))

/-- Explicit division-form list-size upper bound `|L| ≤ epsDen² / (4 · epsNum²)` for `epsNum > 0`. -/
theorem goldreich_levin_heavy_list_card_le_div {m : ℕ} (g : (Fin m → Bool) → Bool)
    (epsNum epsDen : ℕ) (hε : 0 < epsNum) :
    (heavyFourierList g epsNum epsDen).card ≤ epsDen ^ 2 / (4 * epsNum ^ 2) := by
  have hpos : 0 < 4 * epsNum ^ 2 := by positivity
  exact (Nat.le_div_iff_mul_le hpos).mpr
    (by simpa [mul_comm] using goldreich_levin_heavy_list_card g epsNum epsDen)

/-- Sharpness at `ε = 1/2`: any predictor with `100%` accuracy (or `0%` accuracy) has at most
**1** matching linear function in `heavyFourierList g 1 2`. -/
theorem goldreich_levin_exact_predictor_unique {m : ℕ} (g : (Fin m → Bool) → Bool) :
    (heavyFourierList g 1 2).card ≤ 1 := by
  have h := goldreich_levin_heavy_list_card g 1 2
  omega

/-- Sharpness of the constant `4` in `goldreich_levin_heavy_list_card`: on `m = 2` bits, the
bent function `g(r₀, r₁) = r₀ ∧ r₁` has `|walshCoeff| = 2` at all `4` vectors, achieving
`(heavyFourierList g 1 4).card = 4` (`4 · 1² · 4 = 4²` with exact equality). -/
theorem goldreich_levin_bound_sharp_bent2 :
    (heavyFourierList (fun r : Fin 2 → Bool => r 0 && r 1) 1 4).card = 4 := by
  have hmem : ∀ x : Fin 2 → Bool,
      x ∈ heavyFourierList (fun r : Fin 2 → Bool => r 0 && r 1) 1 4 := by
    intro x
    rw [heavyFourierList_eq_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcoeff : ∀ (b₀ b₁ : Bool),
        (walshCoeff (fun r : Fin 2 → Bool => boolSign (r 0 && r 1))
          (fun i => if i = 0 then b₀ else b₁)).natAbs = 2 := by
      decide
    have hx : x = fun i : Fin 2 => if i = 0 then x 0 else x 1 := by
      funext i
      fin_cases i <;> rfl
    rw [hx, hcoeff (x 0) (x 1)]
    norm_num
  have huniv : heavyFourierList (fun r : Fin 2 → Bool => r 0 && r 1) 1 4 = Finset.univ := by
    ext x
    simp [hmem x]
  rw [huniv, Finset.card_univ]
  decide

/-- Exact characterization of membership in `heavyFourierList` via agreement counts. -/
theorem mem_heavyFourierList_iff {m : ℕ} (g : (Fin m → Bool) → Bool)
    (epsNum epsDen : ℕ) (x : Fin m → Bool) :
    x ∈ heavyFourierList g epsNum epsDen ↔
      2 * epsNum * 2 ^ m ≤
        epsDen * Int.natAbs
          (2 * ((Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card : ℤ) -
            (2 : ℤ) ^ m) := by
  rw [heavyFourierList_eq_filter]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, walshCoeff_boolSign_eq]

/-- Any vector `x` whose inner product `⟨x, r⟩` has two-sided prediction advantage
`|Pr[g(r) = ⟨x, r⟩] - 1/2| ≥ epsNum / epsDen` belongs to `heavyFourierList g epsNum epsDen`. -/
theorem mem_heavyFourierList_of_adv {m : ℕ} (g : (Fin m → Bool) → Bool)
    (epsNum epsDen : ℕ) (x : Fin m → Bool)
    (hadv : 2 * epsNum * 2 ^ m ≤
      epsDen * Int.natAbs
        (2 * ((Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card : ℤ) -
          (2 : ℤ) ^ m)) :
    x ∈ heavyFourierList g epsNum epsDen :=
  (mem_heavyFourierList_iff g epsNum epsDen x).mpr hadv

/-- One-sided positive advantage `Pr[g(r) = ⟨x, r⟩] ≥ 1/2 + epsNum / epsDen` (written without
division as `(epsDen + 2 * epsNum) * 2 ^ m ≤ 2 * epsDen * count`) implies membership in
`heavyFourierList g epsNum epsDen`. -/
theorem mem_heavyFourierList_of_one_sided_adv {m : ℕ} (g : (Fin m → Bool) → Bool)
    (epsNum epsDen : ℕ) (x : Fin m → Bool)
    (hadv : (epsDen + 2 * epsNum) * 2 ^ m ≤
      2 * epsDen * (Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card) :
    x ∈ heavyFourierList g epsNum epsDen := by
  apply mem_heavyFourierList_of_adv
  set c : ℕ := (Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card
  by_cases hden : epsDen = 0
  · subst hden
    have hzero : 2 * epsNum * 2 ^ m = 0 := by simpa using hadv
    rw [hzero]
    exact Nat.zero_le _
  · have hden_pos : 0 < epsDen := Nat.pos_of_ne_zero hden
    have hc_ge : 2 ^ m ≤ 2 * c := by
      have h1 : epsDen * 2 ^ m ≤ 2 * epsDen * c :=
        le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right epsDen (2 * epsNum))) hadv
      have h2 : epsDen * 2 ^ m ≤ epsDen * (2 * c) :=
        le_trans h1 (le_of_eq (by ring))
      exact Nat.le_of_mul_le_mul_left h2 hden_pos
    have hnonneg : (0 : ℤ) ≤ 2 * (c : ℤ) - (2 : ℤ) ^ m := by
      have : ((2 ^ m : ℕ) : ℤ) ≤ ((2 * c : ℕ) : ℤ) := Int.ofNat_le.mpr hc_ge
      push_cast at this
      linarith
    have hadv_z : ((epsDen + 2 * epsNum) * 2 ^ m : ℤ) ≤ (2 * epsDen * c : ℤ) := by
      exact_mod_cast hadv
    have hgoal_z : ((2 * epsNum * 2 ^ m : ℕ) : ℤ) ≤
        ((epsDen * Int.natAbs (2 * (c : ℤ) - (2 : ℤ) ^ m) : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg hnonneg]
      nlinarith
    exact Int.ofNat_le.mp hgoal_z

/-! ## 4. Instantiation on Bitcoin's `secp256k1` & `Cslib` `BoolCircuit (513 + 256) 1` -/

/-- Round-trip identity: `encodeNat w (decodeNat bits) = bits`. -/
theorem encodeNat_decodeNat {w : ℕ} (bits : Fin w → Bool) :
    encodeNat w (decodeNat bits) = bits := by
  funext k
  have hbit : ∀ (n : ℕ) (v : Fin n → Bool) (j : Fin n), (decodeNat v).testBit j.val = v j := by
    intro n
    induction n with
    | zero => intro _ j; exact Fin.elim0 j
    | succ r ih =>
      intro v j
      have hsplit : decodeNat v =
          (if v 0 then 1 else 0) + 2 * decodeNat (fun i : Fin r => v i.succ) := by
        unfold decodeNat
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      refine Fin.cases ?_ ?_ j
      · rw [hsplit]
        cases hv0 : v 0 <;> simp
      · intro i
        rw [Fin.val_succ, Nat.testBit_succ, hsplit]
        cases hv0 : v 0 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [Nat.mul_div_cancel_left _ (by decide)]
          exact ih (fun t => v t.succ) i
        | true =>
          simp only [↓reduceIte]
          have hdiv : (1 + 2 * decodeNat (fun t : Fin r => v t.succ)) / 2 =
              decodeNat (fun t : Fin r => v t.succ) := by omega
          rw [hdiv]
          exact ih (fun t => v t.succ) i
  exact hbit w bits k

/-- The Boolean predictor `(Fin 256 → Bool) → Bool` obtained by fixing the public-key input
of a circuit `D : BoolCircuit (513 + 256) 1` to `Q : Secp256k1.Subgroup`. -/
def secpHardCorePredictor (D : BoolCircuit (513 + 256) 1) (Q : Secp256k1.Subgroup) :
    (Fin 256 → Bool) → Bool :=
  fun r => evalBool D (Fin.append (encodeSecpPoint Q) r) 0

/-- The public-key-only Goldreich–Levin heavy-Fourier candidate list for `D` at `Q`. -/
abbrev secpHeavyList (D : BoolCircuit (513 + 256) 1) (Q : Secp256k1.Subgroup)
    (epsNum epsDen : ℕ) : Finset (Fin 256 → Bool) :=
  heavyFourierList (secpHardCorePredictor D Q) epsNum epsDen

/-- Public-key verification filter on `secp256k1`: keeps only candidate 256-bit strings `z`
decoding to a canonical scalar `< n` whose scalar multiple of `G` matches `Q`. -/
noncomputable def secpVerifyFilter (Q : Secp256k1.Subgroup) (L : Finset (Fin 256 → Bool)) :
    Finset (Fin 256 → Bool) :=
  open Classical in
  L.filter fun z =>
    decodeNat z < Secp256k1.n ∧ (decodeNat z : ZMod Secp256k1.n) • Secp256k1.gen = Q

/-- **Explicit `secp256k1` Goldreich–Levin List Decoding:**
The candidate list `secpHeavyList D (x • gen) epsNum epsDen` (which depends only on `D` and the
public key `Q = x • gen`, not on `x`) has size at most `epsDen² / (4 · epsNum²)` and contains
`encodeNat 256 x.val` whenever `D` predicts `⟨encodeNat 256 x.val, r⟩` with two-sided
advantage `≥ epsNum / epsDen`. -/
theorem secp256k1_goldreich_levin_explicit_list
    (D : BoolCircuit (513 + 256) 1) (x : ZMod Secp256k1.n) (epsNum epsDen : ℕ)
    (hadv : 2 * epsNum * 2 ^ 256 ≤
      epsDen * Int.natAbs
        (2 * ((Finset.univ.filter fun r : Fin 256 → Bool =>
          evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
            innerProdMod2 (encodeNat 256 x.val) r).card : ℤ) - (2 : ℤ) ^ 256)) :
    4 * epsNum ^ 2 * (secpHeavyList D (x • Secp256k1.gen) epsNum epsDen).card ≤ epsDen ^ 2 ∧
      encodeNat 256 x.val ∈ secpHeavyList D (x • Secp256k1.gen) epsNum epsDen := by
  refine ⟨goldreich_levin_heavy_list_card _ epsNum epsDen, ?_⟩
  have hadv' : 2 * epsNum * 2 ^ 256 ≤
      epsDen * Int.natAbs
        (2 * ((Finset.univ.filter fun r : Fin 256 → Bool =>
          secpHardCorePredictor D (x • Secp256k1.gen) r =
            innerProdMod2 (encodeNat 256 x.val) r).card : ℤ) - (2 : ℤ) ^ 256) := by
    have hfilt : (Finset.univ.filter fun r : Fin 256 → Bool =>
          secpHardCorePredictor D (x • Secp256k1.gen) r =
            innerProdMod2 (encodeNat 256 x.val) r) =
        (Finset.univ.filter fun r : Fin 256 → Bool =>
          evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
            innerProdMod2 (encodeNat 256 x.val) r) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [hfilt]
    exact hadv
  exact mem_heavyFourierList_of_adv (secpHardCorePredictor D (x • Secp256k1.gen))
    epsNum epsDen (encodeNat 256 x.val) hadv'

/-- **Goldreich–Levin List Decoding on Bitcoin's `secp256k1`:**
For any single-output De Morgan circuit `D : BoolCircuit (513 + 256) 1`, any Bitcoin private
key `x : ZMod Secp256k1.n`, and any advantage parameters `epsNum, epsDen`, if `D(x • G, r)`
predicts the hard-core bit `⟨encodeNat 256 x.val, r⟩` with advantage `≥ epsNum / epsDen`,
then there exists a candidate list `L` with `4 * epsNum² * L.card ≤ epsDen²` containing
`encodeNat 256 x.val`. -/
theorem secp256k1_goldreich_levin_list_decode
    (D : BoolCircuit (513 + 256) 1) (x : ZMod Secp256k1.n) (epsNum epsDen : ℕ)
    (hadv : 2 * epsNum * 2 ^ 256 ≤
      epsDen * Int.natAbs
        (2 * ((Finset.univ.filter fun r : Fin 256 → Bool =>
          evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
            innerProdMod2 (encodeNat 256 x.val) r).card : ℤ) - (2 : ℤ) ^ 256)) :
    ∃ L : Finset (Fin 256 → Bool),
      4 * epsNum ^ 2 * L.card ≤ epsDen ^ 2 ∧ encodeNat 256 x.val ∈ L :=
  ⟨secpHeavyList D (x • Secp256k1.gen) epsNum epsDen,
    secp256k1_goldreich_levin_explicit_list D x epsNum epsDen hadv⟩

/-- **Unique Private-Key Recovery on `secp256k1`:**
Filtering any candidate list `L` containing `encodeNat 256 x.val` by the public-key verification
predicate `decodeNat z < n ∧ (decodeNat z : ZMod n) • gen = x • gen` produces the **exact
singleton `{encodeNat 256 x.val}`**, uniquely recovering the 256-bit Bitcoin private key `x`. -/
theorem secp256k1_goldreich_levin_unique_recovery
    (L : Finset (Fin 256 → Bool)) (x : ZMod Secp256k1.n)
    (hmem : encodeNat 256 x.val ∈ L) :
    secpVerifyFilter (x • Secp256k1.gen) L = {encodeNat 256 x.val} := by
  classical
  unfold secpVerifyFilter
  ext z
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hz_lt, hz_eq⟩
    have hcast : (decodeNat z : ZMod Secp256k1.n) = x :=
      Secp256k1.smul_gen_bijective.1 hz_eq
    have hval : decodeNat z = x.val := by
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hz_lt] at hv
    calc z = encodeNat 256 (decodeNat z) := (encodeNat_decodeNat z).symm
      _ = encodeNat 256 x.val := by rw [hval]
  · rintro rfl
    have hx_lt_n : x.val < Secp256k1.n := ZMod.val_lt x
    have hx_lt_256 : x.val < 2 ^ 256 := lt_trans hx_lt_n Secp256k1.n_bit_bounds.2
    have hdec : decodeNat (encodeNat 256 x.val) = x.val :=
      decodeNat_encodeNat 256 x.val hx_lt_256
    refine ⟨hmem, by rwa [hdec], ?_⟩
    rw [hdec, ZMod.natCast_zmod_val]

/-- **One-Sided Advantage Goldreich–Levin Reduction on Bitcoin's `secp256k1`:**
If `D : BoolCircuit (513 + 256) 1` satisfies
`Pr_r[D(x • G, r) = ⟨encodeNat 256 x.val, r⟩] ≥ 1/2 + epsNum / epsDen`
(written without division as `(epsDen + 2 * epsNum) * 2 ^ 255 ≤ epsDen * count`),
then `L := secpHeavyList D (x • gen) epsNum epsDen` satisfies:
1. `4 * epsNum ^ 2 * L.card ≤ epsDen ^ 2`,
2. `encodeNat 256 x.val ∈ L`, and
3. `secpVerifyFilter (x • gen) L = {encodeNat 256 x.val}`. -/
theorem secp256k1_goldreich_levin_one_sided_adv
    (D : BoolCircuit (513 + 256) 1) (x : ZMod Secp256k1.n) (epsNum epsDen : ℕ)
    (hadv : (epsDen + 2 * epsNum) * 2 ^ 255 ≤
      epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
        evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
          innerProdMod2 (encodeNat 256 x.val) r).card) :
    4 * epsNum ^ 2 * (secpHeavyList D (x • Secp256k1.gen) epsNum epsDen).card ≤ epsDen ^ 2 ∧
      encodeNat 256 x.val ∈ secpHeavyList D (x • Secp256k1.gen) epsNum epsDen ∧
      secpVerifyFilter (x • Secp256k1.gen)
        (secpHeavyList D (x • Secp256k1.gen) epsNum epsDen) = {encodeNat 256 x.val} := by
  have hadv256 : (epsDen + 2 * epsNum) * 2 ^ 256 ≤
      2 * epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
        secpHardCorePredictor D (x • Secp256k1.gen) r =
          innerProdMod2 (encodeNat 256 x.val) r).card := by
    have hfilt : (Finset.univ.filter fun r : Fin 256 → Bool =>
          secpHardCorePredictor D (x • Secp256k1.gen) r =
            innerProdMod2 (encodeNat 256 x.val) r) =
        (Finset.univ.filter fun r : Fin 256 → Bool =>
          evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
            innerProdMod2 (encodeNat 256 x.val) r) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [hfilt]
    have hpow : (2 : ℕ) ^ 256 = 2 * 2 ^ 255 := by norm_num
    rw [hpow]
    calc (epsDen + 2 * epsNum) * (2 * 2 ^ 255)
        = 2 * ((epsDen + 2 * epsNum) * 2 ^ 255) := by ring
      _ ≤ 2 * (epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
            evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
              innerProdMod2 (encodeNat 256 x.val) r).card) := Nat.mul_le_mul_left 2 hadv
      _ = 2 * epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
            evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
              innerProdMod2 (encodeNat 256 x.val) r).card := by ring
  have hmem : encodeNat 256 x.val ∈ secpHeavyList D (x • Secp256k1.gen) epsNum epsDen :=
    mem_heavyFourierList_of_one_sided_adv (secpHardCorePredictor D (x • Secp256k1.gen))
      epsNum epsDen (encodeNat 256 x.val) hadv256
  exact ⟨goldreich_levin_heavy_list_card _ epsNum epsDen, hmem,
    secp256k1_goldreich_levin_unique_recovery _ x hmem⟩

/-! ## 5. Constructive Sampling Core: Pairwise-Independent Chebyshev & GL Subspace Extraction -/

/-- A family of finite random variables `R : ι → Ω → α` has uniform marginals if every fiber
`{ω | R i ω = a}` has size `|Ω| / |α|` (in exact integer form `|α| · |fiber| = |Ω|`). -/
def IsUniformMarginal {ι Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (R : ι → Ω → α) : Prop :=
  ∀ (i : ι) (a : α),
    Fintype.card α * (Finset.univ.filter fun ω : Ω => R i ω = a).card = Fintype.card Ω

/-- A family `R : ι → Ω → α` is pairwise independent and uniform if for every `i ≠ j` and every
pair `(a, b) : α × α`, the joint fiber `{ω | R i ω = a ∧ R j ω = b}` satisfies
`|α|² · |fiber| = |Ω|`. -/
def IsPairwiseIndepUniform {ι Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (R : ι → Ω → α) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ (a b : α),
    Fintype.card α ^ 2 *
      (Finset.univ.filter fun ω : Ω => R i ω = a ∧ R j ω = b).card = Fintype.card Ω

/-- Exact integer expectation identity for a uniform marginal variable. -/
theorem sum_eval_of_uniformMarginal {ι Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {R : ι → Ω → α} (hunif : IsUniformMarginal R) (i : ι) (h : α → ℤ) :
    (Fintype.card α : ℤ) * ∑ ω : Ω, h (R i ω) = (Fintype.card Ω : ℤ) * ∑ a : α, h a := by
  have hfiber : ∑ ω : Ω, h (R i ω) =
      ∑ a : α, ((Finset.univ.filter fun ω : Ω => R i ω = a).card : ℤ) * h a := by
    calc ∑ ω : Ω, h (R i ω)
        = ∑ a : α, ∑ ω ∈ Finset.univ.filter (fun ω : Ω => R i ω = a), h (R i ω) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ a : α, ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => R i ω = a), h a := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ω hω => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
            rw [hω]
      _ = ∑ a : α, ((Finset.univ.filter fun ω : Ω => R i ω = a).card : ℤ) * h a := by
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hu : (Fintype.card α : ℤ) * ((Finset.univ.filter fun ω : Ω => R i ω = a).card : ℤ) =
      (Fintype.card Ω : ℤ) := by
    exact_mod_cast hunif i a
  calc (Fintype.card α : ℤ) * (((Finset.univ.filter fun ω : Ω => R i ω = a).card : ℤ) * h a)
      = ((Fintype.card α : ℤ) * ((Finset.univ.filter fun ω : Ω => R i ω = a).card : ℤ)) * h a :=
          by ring
    _ = (Fintype.card Ω : ℤ) * h a := by rw [hu]

/-- Exact integer product-expectation identity for two distinct indices of a pairwise-independent
uniform family. -/
theorem sum_mul_eval_of_pairwiseIndep {ι Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    {R : ι → Ω → α} (hpair : IsPairwiseIndepUniform R) {i j : ι} (hij : i ≠ j)
    (h₁ h₂ : α → ℤ) :
    (Fintype.card α : ℤ) ^ 2 * ∑ ω : Ω, h₁ (R i ω) * h₂ (R j ω) =
      (Fintype.card Ω : ℤ) * (∑ a : α, h₁ a) * (∑ b : α, h₂ b) := by
  have hfiber : ∑ ω : Ω, h₁ (R i ω) * h₂ (R j ω) =
      ∑ p : α × α,
        ((Finset.univ.filter fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2).card : ℤ) *
          (h₁ p.1 * h₂ p.2) := by
    calc ∑ ω : Ω, h₁ (R i ω) * h₂ (R j ω)
        = ∑ p : α × α,
            ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (R i ω, R j ω) = p),
              h₁ (R i ω) * h₂ (R j ω) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ p : α × α,
            ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2),
              h₁ p.1 * h₂ p.2 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            have hf : (Finset.univ.filter fun ω : Ω => (R i ω, R j ω) = p) =
                Finset.univ.filter (fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2) := by
              ext ω; simp [Prod.ext_iff]
            rw [hf]
            refine Finset.sum_congr rfl fun ω hω => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
            rw [hω.1, hω.2]
      _ = ∑ p : α × α,
            ((Finset.univ.filter fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2).card : ℤ) *
              (h₁ p.1 * h₂ p.2) := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber, Finset.mul_sum]
  have hstep :
      (∑ p : α × α, (Fintype.card α : ℤ) ^ 2 *
        (((Finset.univ.filter fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2).card : ℤ) *
          (h₁ p.1 * h₂ p.2))) =
      ∑ p : α × α, (Fintype.card Ω : ℤ) * (h₁ p.1 * h₂ p.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hp : (Fintype.card α : ℤ) ^ 2 *
        ((Finset.univ.filter fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2).card : ℤ) =
        (Fintype.card Ω : ℤ) := by
      exact_mod_cast hpair i j hij p.1 p.2
    calc (Fintype.card α : ℤ) ^ 2 *
          (((Finset.univ.filter fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2).card : ℤ) *
            (h₁ p.1 * h₂ p.2))
        = ((Fintype.card α : ℤ) ^ 2 *
            ((Finset.univ.filter fun ω : Ω => R i ω = p.1 ∧ R j ω = p.2).card : ℤ)) *
            (h₁ p.1 * h₂ p.2) := by ring
      _ = (Fintype.card Ω : ℤ) * (h₁ p.1 * h₂ p.2) := by rw [hp]
  rw [hstep, ← Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  exact (Finset.mul_sum ..).symm

/-- **Vanishing of Cross-Terms:** for any centered function `∑_a h(a) = 0` and distinct indices
`i ≠ j` of a pairwise-independent uniform family, `∑_ω h(R_i(ω)) · h(R_j(ω)) = 0`. -/
theorem cross_term_zero_of_pairwiseIndep {ι Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Nonempty α] {R : ι → Ω → α} (hpair : IsPairwiseIndepUniform R) {i j : ι} (hij : i ≠ j)
    (h : α → ℤ) (hzero : ∑ a : α, h a = 0) :
    ∑ ω : Ω, h (R i ω) * h (R j ω) = 0 := by
  have hm := sum_mul_eval_of_pairwiseIndep hpair hij h h
  rw [hzero, mul_zero] at hm
  have hcard_ne : ((Fintype.card α : ℤ) ^ 2) ≠ 0 := by
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    positivity
  exact (mul_eq_zero.mp hm).resolve_left hcard_ne

/-- **Exact Pairwise-Independent Variance Identity (pure `ℤ`):**
Because all off-diagonal cross-terms vanish identically under pairwise independence, the total
squared deviation of the empirical sum `∑_i f(R_i(ω))` from `|ι| · E[f]` equals `|ι|` times the
single-sample variance:
`|α| · ∑_ω (|α| ∑_i f(R_i(ω)) - |ι| ∑_a f(a))² = |ι| · |Ω| · ∑_a (|α| f(a) - ∑_b f(b))²`. -/
theorem pairwise_indep_variance_eq {ι Ω α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Fintype α] [DecidableEq α] [Nonempty α]
    {R : ι → Ω → α} (hunif : IsUniformMarginal R) (hpair : IsPairwiseIndepUniform R)
    (f : α → ℤ) :
    (Fintype.card α : ℤ) *
      ∑ ω : Ω, ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
        (Fintype.card ι : ℤ) * (∑ a : α, f a)) ^ 2 =
    (Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) *
      ∑ a : α, ((Fintype.card α : ℤ) * f a - ∑ b : α, f b) ^ 2 := by
  let S : ℤ := ∑ a : α, f a
  let f₀ : α → ℤ := fun a => (Fintype.card α : ℤ) * f a - S
  have hf₀_zero : ∑ a : α, f₀ a = 0 := by
    simp only [f₀, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, S]
    ring
  have hdev : ∀ ω : Ω,
      (Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) - (Fintype.card ι : ℤ) * S =
        ∑ i : ι, f₀ (R i ω) := by
    intro ω
    simp only [f₀, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hsq : ∑ ω : Ω, (∑ i : ι, f₀ (R i ω)) ^ 2 =
      ∑ i : ι, ∑ ω : Ω, (f₀ (R i ω)) ^ 2 := by
    calc ∑ ω : Ω, (∑ i : ι, f₀ (R i ω)) ^ 2
        = ∑ ω : Ω, ∑ i : ι, ∑ j : ι, f₀ (R i ω) * f₀ (R j ω) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      _ = ∑ i : ι, ∑ ω : Ω, ∑ j : ι, f₀ (R i ω) * f₀ (R j ω) := Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, ∑ ω : Ω, f₀ (R i ω) * f₀ (R j ω) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι, if j = i then ∑ ω : Ω, (f₀ (R i ω)) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hji
            · subst hji
              refine Finset.sum_congr rfl fun ω _ => (sq _).symm
            · exact cross_term_zero_of_pairwiseIndep hpair (Ne.symm hji) f₀ hf₀_zero
      _ = ∑ i : ι, ∑ ω : Ω, (f₀ (R i ω)) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by simp [Finset.sum_ite_eq']
  calc (Fintype.card α : ℤ) *
        ∑ ω : Ω, ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
          (Fintype.card ι : ℤ) * S) ^ 2
      = (Fintype.card α : ℤ) * ∑ ω : Ω, (∑ i : ι, f₀ (R i ω)) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun ω _ => by rw [hdev ω]
    _ = (Fintype.card α : ℤ) * ∑ i : ι, ∑ ω : Ω, (f₀ (R i ω)) ^ 2 := by rw [hsq]
    _ = ∑ i : ι, (Fintype.card α : ℤ) * ∑ ω : Ω, (f₀ (R i ω)) ^ 2 := Finset.mul_sum ..
    _ = ∑ _i : ι, (Fintype.card Ω : ℤ) * ∑ a : α, (f₀ a) ^ 2 :=
          Finset.sum_congr rfl fun i _ =>
            sum_eval_of_uniformMarginal hunif i (fun a => (f₀ a) ^ 2)
    _ = (Fintype.card ι : ℤ) * ((Fintype.card Ω : ℤ) * ∑ a : α, (f₀ a) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) * ∑ a : α, (f₀ a) ^ 2 := by ring

/-- Variance bound for any bounded function `f : α → ℤ` with `(f a)² ≤ 1`. -/
theorem pairwise_indep_variance_le_of_sq_le_one {ι Ω α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [Fintype α] [DecidableEq α] [Nonempty α]
    {R : ι → Ω → α} (hunif : IsUniformMarginal R) (hpair : IsPairwiseIndepUniform R)
    (f : α → ℤ) (hf : ∀ a : α, (f a) ^ 2 ≤ 1) :
    ∑ ω : Ω, ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
        (Fintype.card ι : ℤ) * (∑ a : α, f a)) ^ 2 ≤
      (Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) * (Fintype.card α : ℤ) ^ 2 := by
  have hvar := pairwise_indep_variance_eq hunif hpair f
  let S : ℤ := ∑ a : α, f a
  have hsingle : ∑ a : α, ((Fintype.card α : ℤ) * f a - S) ^ 2 ≤ (Fintype.card α : ℤ) ^ 3 := by
    have hexpand : ∑ a : α, ((Fintype.card α : ℤ) * f a - S) ^ 2 =
        (Fintype.card α : ℤ) ^ 2 * (∑ a : α, (f a) ^ 2) - (Fintype.card α : ℤ) * S ^ 2 := by
      have hterm : ∀ a : α, ((Fintype.card α : ℤ) * f a - S) ^ 2 =
          (Fintype.card α : ℤ) ^ 2 * (f a) ^ 2 - 2 * (Fintype.card α : ℤ) * S * f a + S ^ 2 :=
        fun a => by ring
      calc ∑ a : α, ((Fintype.card α : ℤ) * f a - S) ^ 2
          = ∑ a : α, ((Fintype.card α : ℤ) ^ 2 * (f a) ^ 2 -
              2 * (Fintype.card α : ℤ) * S * f a + S ^ 2) :=
              Finset.sum_congr rfl fun a _ => hterm a
        _ = (∑ a : α, (Fintype.card α : ℤ) ^ 2 * (f a) ^ 2) -
              (∑ a : α, 2 * (Fintype.card α : ℤ) * S * f a) +
              (∑ _a : α, S ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (Fintype.card α : ℤ) ^ 2 * (∑ a : α, (f a) ^ 2) -
              2 * (Fintype.card α : ℤ) * S * S + (Fintype.card α : ℤ) * S ^ 2 := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]
        _ = (Fintype.card α : ℤ) ^ 2 * (∑ a : α, (f a) ^ 2) - (Fintype.card α : ℤ) * S ^ 2 := by
              ring
    have hsum_le : ∑ a : α, (f a) ^ 2 ≤ (Fintype.card α : ℤ) := by
      calc ∑ a : α, (f a) ^ 2 ≤ ∑ _a : α, (1 : ℤ) := Finset.sum_le_sum fun a _ => hf a
        _ = (Fintype.card α : ℤ) := by simp
    have hsq_nonneg : (0 : ℤ) ≤ (Fintype.card α : ℤ) * S ^ 2 := by positivity
    have hmul_le : (Fintype.card α : ℤ) ^ 2 * (∑ a : α, (f a) ^ 2) ≤ (Fintype.card α : ℤ) ^ 3 := by
      calc (Fintype.card α : ℤ) ^ 2 * (∑ a : α, (f a) ^ 2)
          ≤ (Fintype.card α : ℤ) ^ 2 * (Fintype.card α : ℤ) :=
            mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
        _ = (Fintype.card α : ℤ) ^ 3 := by ring
    linarith
  have hα_pos : (0 : ℤ) < (Fintype.card α : ℤ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hmul :
      (Fintype.card α : ℤ) *
        ∑ ω : Ω, ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
          (Fintype.card ι : ℤ) * S) ^ 2 ≤
      (Fintype.card α : ℤ) *
        ((Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) * (Fintype.card α : ℤ) ^ 2) := by
    rw [hvar]
    have hcoef_nonneg : (0 : ℤ) ≤ (Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) := by positivity
    calc (Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) *
            ∑ a : α, ((Fintype.card α : ℤ) * f a - S) ^ 2
        ≤ (Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) * (Fintype.card α : ℤ) ^ 3 :=
          mul_le_mul_of_nonneg_left hsingle hcoef_nonneg
      _ = (Fintype.card α : ℤ) *
            ((Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) * (Fintype.card α : ℤ) ^ 2) := by ring
  exact le_of_mul_le_mul_left hmul hα_pos

/-- **Exact Pairwise-Independent Chebyshev Inequality:**
For any pairwise-independent uniform family `R : ι → Ω → α` (`|ι| > 0`, `|α| > 0`) and any
bounded function `f : α → ℤ` with `(f a)² ≤ 1`, the number of samples `ω : Ω` whose empirical
average deviates from `E[f]` by at least `epsNum / epsDen` satisfies
`epsNum² · |ι| · |Bad| ≤ epsDen² · |Ω|` (i.e. `Pr[|avg - E[f]| ≥ ε] ≤ 1 / (|ι| · ε²)`). -/
theorem pairwise_indep_chebyshev {ι Ω α : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype Ω] [Fintype α] [DecidableEq α] [Nonempty α]
    {R : ι → Ω → α} (hunif : IsUniformMarginal R) (hpair : IsPairwiseIndepUniform R)
    (f : α → ℤ) (hf : ∀ a : α, (f a) ^ 2 ≤ 1) (epsNum epsDen : ℕ) :
    epsNum ^ 2 * Fintype.card ι *
      (Finset.univ.filter fun ω : Ω =>
        epsNum * Fintype.card ι * Fintype.card α ≤
          epsDen * Int.natAbs ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
            (Fintype.card ι : ℤ) * (∑ a : α, f a))).card ≤
      epsDen ^ 2 * Fintype.card Ω := by
  let bad : Finset Ω := Finset.univ.filter fun ω : Ω =>
    epsNum * Fintype.card ι * Fintype.card α ≤
      epsDen * Int.natAbs ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
        (Fintype.card ι : ℤ) * (∑ a : α, f a))
  have hterm : ∀ ω ∈ bad,
      ((epsNum * Fintype.card ι * Fintype.card α : ℕ) : ℤ) ^ 2 ≤
        (epsDen : ℤ) ^ 2 * ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
          (Fintype.card ι : ℤ) * (∑ a : α, f a)) ^ 2 := by
    intro ω hω
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have hsq : ((epsNum * Fintype.card ι * Fintype.card α : ℕ) : ℤ) ^ 2 ≤
        ((epsDen * Int.natAbs ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
          (Fintype.card ι : ℤ) * (∑ a : α, f a)) : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left hω 2
    simpa only [Nat.cast_mul, mul_pow, Int.natAbs_sq] using hsq
  have hsum :
      (bad.card : ℤ) * ((epsNum * Fintype.card ι * Fintype.card α : ℕ) : ℤ) ^ 2 ≤
        (epsDen : ℤ) ^ 2 *
          ((Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) * (Fintype.card α : ℤ) ^ 2) := by
    calc (bad.card : ℤ) * ((epsNum * Fintype.card ι * Fintype.card α : ℕ) : ℤ) ^ 2
        = ∑ _ω ∈ bad, ((epsNum * Fintype.card ι * Fintype.card α : ℕ) : ℤ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ bad, (epsDen : ℤ) ^ 2 *
            ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
              (Fintype.card ι : ℤ) * (∑ a : α, f a)) ^ 2 :=
            Finset.sum_le_sum hterm
      _ = (epsDen : ℤ) ^ 2 * ∑ ω ∈ bad,
            ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
              (Fintype.card ι : ℤ) * (∑ a : α, f a)) ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ (epsDen : ℤ) ^ 2 * ∑ ω : Ω,
            ((Fintype.card α : ℤ) * (∑ i : ι, f (R i ω)) -
              (Fintype.card ι : ℤ) * (∑ a : α, f a)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ (epsDen : ℤ) ^ 2 *
            ((Fintype.card ι : ℤ) * (Fintype.card Ω : ℤ) * (Fintype.card α : ℤ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (pairwise_indep_variance_le_of_sq_le_one hunif hpair f hf) (sq_nonneg _)
  have hpos_z : (0 : ℤ) < (Fintype.card ι : ℤ) * (Fintype.card α : ℤ) ^ 2 := by
    have h1 : 0 < Fintype.card ι := Fintype.card_pos
    have h2 : 0 < Fintype.card α := Fintype.card_pos
    positivity
  have hmul_z :
      ((epsNum ^ 2 * Fintype.card ι * bad.card : ℕ) : ℤ) *
        ((Fintype.card ι : ℤ) * (Fintype.card α : ℤ) ^ 2) ≤
      ((epsDen ^ 2 * Fintype.card Ω : ℕ) : ℤ) *
        ((Fintype.card ι : ℤ) * (Fintype.card α : ℤ) ^ 2) := by
    push_cast at hsum ⊢
    linarith
  exact Int.ofNat_le.mp (le_of_mul_le_mul_right hmul_z hpos_z)

/-! ### Goldreich–Levin Linear Subspace Sample Family `{⊕_{a ∈ S} v_a}_{S ≠ ∅}` -/

/-- The index type of all `2^k - 1` nonempty subsets of `Fin k`. -/
abbrev NonemptySubset (k : ℕ) : Type :=
  { S : Finset (Fin k) // S.Nonempty }

theorem card_nonemptySubset (k : ℕ) :
    Fintype.card (NonemptySubset k) = 2 ^ k - 1 := by
  have heq : Fintype.card (NonemptySubset k) =
      (Finset.univ.filter fun S : Finset (Fin k) => S.Nonempty).card :=
    Fintype.card_subtype (fun S : Finset (Fin k) => S.Nonempty)
  rw [heq]
  have hfilter : (Finset.univ.filter fun S : Finset (Fin k) => S.Nonempty) =
      (Finset.univ : Finset (Finset (Fin k))).erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- XOR combination `r_S(v) = ⊕_{a ∈ S} v_a` of a `k`-vector seed `v : Fin k → (Fin m → Bool)`
indexed by a subset `S : Finset (Fin k)`. -/
def subspaceVec {k m : ℕ} (v : Fin k → (Fin m → Bool)) (S : Finset (Fin k)) :
    Fin m → Bool :=
  fun j => ((S.filter fun a => v a j).card % 2 == 1)

theorem subspaceVec_empty {k m : ℕ} (v : Fin k → (Fin m → Bool)) :
    subspaceVec v ∅ = fun _ => false := by
  funext j; simp [subspaceVec]

theorem subspaceVec_insert {k m : ℕ} (v : Fin k → (Fin m → Bool))
    {a : Fin k} {S : Finset (Fin k)} (ha : a ∉ S) :
    subspaceVec v (insert a S) = vecXor (v a) (subspaceVec v S) := by
  funext j
  unfold subspaceVec vecXor
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha]), h]
    rcases Nat.mod_two_eq_zero_or_one (S.filter fun b => v b j).card with h0 | h1
    · have h1' : ((S.filter fun b => v b j).card + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : ((S.filter fun b => v b j).card + 1) % 2 = 0 := by omega
      simp [h1, h0']
  · have hfalse : v a j = false := Bool.eq_false_iff.mpr h
    rw [hfalse, Bool.false_xor]

/-- Exact linearity of Walsh–Hadamard characters on subspace vectors:
`χ_x(⊕_{a ∈ S} v_a) = ∏_{a ∈ S} χ_x(v_a)`. -/
theorem walshChar_subspaceVec {k m : ℕ} (x : Fin m → Bool)
    (v : Fin k → (Fin m → Bool)) (S : Finset (Fin k)) :
    walshChar x (subspaceVec v S) = ∏ a ∈ S, walshChar x (v a) := by
  induction S using Finset.induction_on with
  | empty => simp [subspaceVec_empty, walshChar_zero_right]
  | insert a S ha ih =>
    rw [subspaceVec_insert v ha, Finset.prod_insert ha, ← ih]
    exact (walshChar_mul_right x (v a) (subspaceVec v S)).symm

private theorem subspaceVec_shift_coord {k m : ℕ} (v : Fin k → (Fin m → Bool))
    (S : Finset (Fin k)) (a : Fin k) (δ : Fin m → Bool) :
    subspaceVec (Function.update v a (vecXor (v a) δ)) S =
      if a ∈ S then vecXor (subspaceVec v S) δ else subspaceVec v S := by
  split_ifs with ha
  · have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
    have hnot : a ∉ S.erase a := Finset.notMem_erase a S
    have hrest : subspaceVec (Function.update v a (vecXor (v a) δ)) (S.erase a) =
        subspaceVec v (S.erase a) := by
      funext j
      unfold subspaceVec
      have hfilt : ((S.erase a).filter fun b => Function.update v a (vecXor (v a) δ) b j) =
          (S.erase a).filter fun b => v b j := by
        refine Finset.filter_congr fun b hb => ?_
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        simp [Function.update_of_ne hba]
      rw [hfilt]
    rw [hS, subspaceVec_insert _ hnot, subspaceVec_insert _ hnot, Function.update_self, hrest]
    funext j
    simp only [vecXor]
    cases v a j <;> cases δ j <;> cases subspaceVec v (S.erase a) j <;> rfl
  · funext j
    unfold subspaceVec
    have hfilt : (S.filter fun b => Function.update v a (vecXor (v a) δ) b j) =
        S.filter fun b => v b j := by
      refine Finset.filter_congr fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      simp [Function.update_of_ne hba]
    rw [hfilt]

/-- Every nonempty XOR combination `r_S(v) = ⊕_{a ∈ S} v_a` is marginally uniform over
`v : Fin k → (Fin m → Bool)`. -/
theorem subspaceVec_uniformMarginal (k m : ℕ) :
    IsUniformMarginal (fun (S : NonemptySubset k) (v : Fin k → (Fin m → Bool)) =>
      subspaceVec v S.1) := by
  intro ⟨S, a, ha⟩ u
  have hfiber_eq : ∀ w : Fin m → Bool,
      (Finset.univ.filter fun v : Fin k → (Fin m → Bool) => subspaceVec v S = w).card =
        (Finset.univ.filter fun v : Fin k → (Fin m → Bool) => subspaceVec v S = u).card := by
    intro w
    let δ : Fin m → Bool := vecXor w u
    let Φ : (Fin k → (Fin m → Bool)) → (Fin k → (Fin m → Bool)) :=
      fun v => Function.update v a (vecXor (v a) δ)
    have hΦ_inv : Function.Involutive Φ := by
      intro v
      funext b
      by_cases hba : b = a
      · subst hba
        simp only [Φ, Function.update_self]
        exact vecXor_involutive_right δ (v b)
      · simp [Φ, Function.update_of_ne hba]
    have hΦ_sub : ∀ v, subspaceVec (Φ v) S = vecXor (subspaceVec v S) δ := fun v => by
      simp [Φ, subspaceVec_shift_coord, ha]
    refine Finset.card_bij (fun v _ => Φ v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hΦ_sub, hv]
      funext j
      simp only [vecXor, δ]
      cases w j <;> cases u j <;> rfl
    · intro v₁ _ v₂ _ h
      exact hΦ_inv.injective h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨Φ v, ?_, hΦ_inv v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hΦ_sub, hv]
      funext j
      simp only [vecXor, δ]
      cases w j <;> cases u j <;> rfl
  have htotal : Fintype.card (Fin k → (Fin m → Bool)) =
      ∑ w : Fin m → Bool,
        (Finset.univ.filter fun v : Fin k → (Fin m → Bool) => subspaceVec v S = w).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun v : Fin k → (Fin m → Bool) => subspaceVec v S)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
  rw [htotal]
  calc Fintype.card (Fin m → Bool) *
        (Finset.univ.filter fun v : Fin k → (Fin m → Bool) => subspaceVec v S = u).card
      = ∑ _w : Fin m → Bool,
          (Finset.univ.filter fun v : Fin k → (Fin m → Bool) => subspaceVec v S = u).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ∑ w : Fin m → Bool,
          (Finset.univ.filter fun v : Fin k → (Fin m → Bool) => subspaceVec v S = w).card :=
          Finset.sum_congr rfl fun w _ => (hfiber_eq w).symm

/-- **Exact Pairwise Independence of the Goldreich–Levin Subspace Family:**
For any two distinct nonempty subsets `S ≠ T` of `Fin k`, the pair
`(r_S(v), r_T(v)) = (⊕_{a ∈ S} v_a, ⊕_{b ∈ T} v_b)` is exactly uniformly distributed over
`(Fin m → Bool) × (Fin m → Bool)` as `v` varies uniformly over `Fin k → (Fin m → Bool)`. -/
theorem subspaceVec_pairwiseIndepUniform (k m : ℕ) :
    IsPairwiseIndepUniform (fun (S : NonemptySubset k) (v : Fin k → (Fin m → Bool)) =>
      subspaceVec v S.1) := by
  have hasym : ∀ (S T : Finset (Fin k)),
      (∃ a, a ∈ S ∧ a ∉ T) → T.Nonempty →
      ∀ (u w : Fin m → Bool),
        Fintype.card (Fin m → Bool) ^ 2 *
          (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
            subspaceVec v S = u ∧ subspaceVec v T = w).card =
          Fintype.card (Fin k → (Fin m → Bool)) := by
    intro S T ⟨a, haS, haT⟩ ⟨b, hbT⟩ u w
    have hab : a ≠ b := fun h => haT (h ▸ hbT)
    have hfiber_eq : ∀ p : (Fin m → Bool) × (Fin m → Bool),
        (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
          subspaceVec v S = p.1 ∧ subspaceVec v T = p.2).card =
        (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
          subspaceVec v S = u ∧ subspaceVec v T = w).card := by
      intro ⟨u', w'⟩
      let δw : Fin m → Bool := vecXor w' w
      let δu : Fin m → Bool := vecXor u' u
      let δa : Fin m → Bool := if b ∈ S then vecXor δu δw else δu
      let Φ : (Fin k → (Fin m → Bool)) → (Fin k → (Fin m → Bool)) :=
        fun v =>
          let v₁ := Function.update v b (vecXor (v b) δw)
          Function.update v₁ a (vecXor (v₁ a) δa)
      have hΦ_inv : Function.Involutive Φ := by
        intro v
        funext c
        by_cases hca : c = a
        · subst hca
          simp only [Φ, Function.update_self, Function.update_of_ne hab]
          exact vecXor_involutive_right δa (v c)
        · by_cases hcb : c = b
          · subst hcb
            simp only [Φ, Function.update_of_ne (Ne.symm hab), Function.update_self]
            exact vecXor_involutive_right δw (v c)
          · simp [Φ, Function.update_of_ne hca, Function.update_of_ne hcb]
      have hΦ_T : ∀ v, subspaceVec (Φ v) T = vecXor (subspaceVec v T) δw := by
        intro v
        dsimp only [Φ]
        rw [subspaceVec_shift_coord]
        simp only [haT, ↓reduceIte]
        rw [subspaceVec_shift_coord]
        simp only [hbT, ↓reduceIte]
      have hΦ_S : ∀ v, subspaceVec (Φ v) S = vecXor (subspaceVec v S) δu := by
        intro v
        dsimp only [Φ]
        rw [subspaceVec_shift_coord]
        simp only [haS, ↓reduceIte]
        rw [subspaceVec_shift_coord]
        by_cases hbS : b ∈ S
        · simp only [hbS, ↓reduceIte, δa]
          funext j
          simp only [vecXor, δu, δw]
          cases subspaceVec v S j <;> cases u' j <;> cases u j <;> cases w' j <;> cases w j <;> rfl
        · simp only [hbS, ↓reduceIte, δa]
      refine Finset.card_bij (fun v _ => Φ v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [hΦ_S, hΦ_T, hv.1, hv.2]
        constructor
        · funext j; simp only [vecXor, δu]; cases u' j <;> cases u j <;> rfl
        · funext j; simp only [vecXor, δw]; cases w' j <;> cases w j <;> rfl
      · intro v₁ _ v₂ _ h
        exact hΦ_inv.injective h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨Φ v, ?_, hΦ_inv v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hΦ_S, hΦ_T, hv.1, hv.2]
        constructor
        · funext j; simp only [vecXor, δu]; cases u' j <;> cases u j <;> rfl
        · funext j; simp only [vecXor, δw]; cases w' j <;> cases w j <;> rfl
    have htotal : Fintype.card (Fin k → (Fin m → Bool)) =
        ∑ p : (Fin m → Bool) × (Fin m → Bool),
          (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
            subspaceVec v S = p.1 ∧ subspaceVec v T = p.2).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := fun v : Fin k → (Fin m → Bool) => (subspaceVec v S, subspaceVec v T))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hf : (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
            (subspaceVec v S, subspaceVec v T) = p) =
          (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
            subspaceVec v S = p.1 ∧ subspaceVec v T = p.2) := by
        ext v; simp [Prod.ext_iff]
      rw [hf]
    rw [htotal]
    calc Fintype.card (Fin m → Bool) ^ 2 *
          (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
            subspaceVec v S = u ∧ subspaceVec v T = w).card
        = Fintype.card ((Fin m → Bool) × (Fin m → Bool)) *
            (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
              subspaceVec v S = u ∧ subspaceVec v T = w).card := by
            rw [Fintype.card_prod, sq]
      _ = ∑ _p : (Fin m → Bool) × (Fin m → Bool),
            (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
              subspaceVec v S = u ∧ subspaceVec v T = w).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ p : (Fin m → Bool) × (Fin m → Bool),
            (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
              subspaceVec v S = p.1 ∧ subspaceVec v T = p.2).card :=
            Finset.sum_congr rfl fun p _ => (hfiber_eq p).symm
  intro ⟨S, hS⟩ ⟨T, hT⟩ hne u w
  have hST : S ≠ T := fun h => hne (Subtype.ext h)
  by_cases hdiff : ∃ a, a ∈ S ∧ a ∉ T
  · exact hasym S T hdiff hT u w
  · have hsub : S ⊆ T := by
      intro a ha
      by_contra hna
      exact hdiff ⟨a, ha, hna⟩
    have hdiff' : ∃ b, b ∈ T ∧ b ∉ S := by
      by_contra hno
      push Not at hno
      exact hST (Finset.Subset.antisymm hsub (fun b hb => hno b hb))
    have hsym := hasym T S hdiff' hS w u
    have hfilt : (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
        subspaceVec v S = u ∧ subspaceVec v T = w) =
      (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
        subspaceVec v T = w ∧ subspaceVec v S = u) := by
      ext v; simp [and_comm]
    rw [hfilt]
    exact hsym

/-! ### Constructive Goldreich–Levin Bit-by-Bit Subspace Extractor -/

/-- Exact shifted-correlation identity: probing `g` at `r ⊕ e_j` multiplies the Walsh–Hadamard
coefficient at `x` by `boolSign (x j) = (-1)^{x_j}`. -/
theorem sum_shifted_predictor_eq_bit_walshCoeff {m : ℕ} (g : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) (j : Fin m) :
    ∑ r : Fin m → Bool, boolSign (g (vecXor r (basisVec j))) * walshChar x r =
      boolSign (x j) * walshCoeff (fun r => boolSign (g r)) x := by
  have hshift :
      (∑ r : Fin m → Bool, boolSign (g (vecXor r (basisVec j))) * walshChar x r) =
        ∑ r : Fin m → Bool, boolSign (g r) * walshChar x (vecXor r (basisVec j)) := by
    have h1 := Equiv.sum_comp (vecXor_involutive_right (basisVec j)).toPerm
      (fun r => boolSign (g r) * walshChar x (vecXor r (basisVec j)))
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    change boolSign (g (vecXor r (basisVec j))) * walshChar x r =
      boolSign (g (vecXor r (basisVec j))) * walshChar x (vecXor (vecXor r (basisVec j)) (basisVec j))
    have hinv : vecXor (vecXor r (basisVec j)) (basisVec j) = r :=
      vecXor_involutive_right (basisVec j) r
    rw [hinv]
  rw [hshift]
  unfold walshCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold vecXor
  rw [← walshChar_mul_right, walshChar_basisVec]
  ring

/-- The constructive Goldreich–Levin majority-vote estimator for bit `j : Fin m`, given
a `k`-vector seed `v : Fin k → (Fin m → Bool)` and inner-product guess `σ : Fin k → Bool`
(for `σ a = ⟨x, v a⟩`). Uses `2^k - 1` predictor queries on `r_S(v) ⊕ e_j`. -/
def glBitEstimator {k m : ℕ} (g : (Fin m → Bool) → Bool)
    (v : Fin k → (Fin m → Bool)) (σ : Fin k → Bool) (j : Fin m) : Bool :=
  decide ((∑ S : NonemptySubset k,
    boolSign (g (vecXor (subspaceVec v S.1) (basisVec j))) *
      ∏ a ∈ S.1, boolSign (σ a)) < 0)

/-- **Constructive Goldreich–Levin Single-Bit Recovery via Pairwise-Independent Chebyshev:**
For any `k ≥ 1`, any predictor `g` with one-sided advantage `≥ epsNum / epsDen` (`0 < epsNum`,
`0 < epsDen`), and any bit index `j : Fin m`, the number of seeds `v : Fin k → (Fin m → Bool)`
on which `glBitEstimator` (given the true `k`-bit guess `σ a = ⟨x, v a⟩`) errs on bit `x j`
satisfies `4 · epsNum² · (2^k - 1) · |Bad_j| ≤ epsDen² · |Ω|`. -/
theorem gl_subspace_bit_recovery_chebyshev {k m : ℕ} (hk : 1 ≤ k)
    (g : (Fin m → Bool) → Bool) (x : Fin m → Bool)
    (epsNum epsDen : ℕ) (hden : 0 < epsDen)
    (hadv : (epsDen + 2 * epsNum) * 2 ^ m ≤
      2 * epsDen * (Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card)
    (j : Fin m) :
    4 * epsNum ^ 2 * (2 ^ k - 1) *
      (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
        glBitEstimator g v (fun a => innerProdMod2 x (v a)) j ≠ x j).card ≤
      epsDen ^ 2 * Fintype.card (Fin k → (Fin m → Bool)) := by
  have : Nonempty (NonemptySubset k) :=
    ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _⟩⟩
  let f : (Fin m → Bool) → ℤ := fun r =>
    boolSign (g (vecXor r (basisVec j))) * walshChar x r
  have hf_sq : ∀ r : Fin m → Bool, (f r) ^ 2 ≤ 1 := by
    intro r
    have h1 : (f r) ^ 2 = 1 := by
      simp only [f, mul_pow, boolSign_sq, walshChar_sq, mul_one]
    omega
  have hsum_f : ∑ r : Fin m → Bool, f r =
      boolSign (x j) * walshCoeff (fun r => boolSign (g r)) x :=
    sum_shifted_predictor_eq_bit_walshCoeff g x j
  have hwalsh_ge : (2 * epsNum * 2 ^ m : ℤ) ≤
      (epsDen : ℤ) * walshCoeff (fun r => boolSign (g r)) x := by
    rw [walshCoeff_boolSign_eq]
    have hadv_z : ((epsDen + 2 * epsNum) * 2 ^ m : ℤ) ≤
        2 * (epsDen : ℤ) *
          ((Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card : ℤ) := by
      exact_mod_cast hadv
    linarith
  have hcheb := pairwise_indep_chebyshev
    (subspaceVec_uniformMarginal k m) (subspaceVec_pairwiseIndepUniform k m)
    f hf_sq (2 * epsNum) epsDen
  have hcard_idx : Fintype.card (NonemptySubset k) = 2 ^ k - 1 := card_nonemptySubset k
  have hcard_dom : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hsubset :
      (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
        glBitEstimator g v (fun a => innerProdMod2 x (v a)) j ≠ x j) ⊆
      (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
        2 * epsNum * Fintype.card (NonemptySubset k) * Fintype.card (Fin m → Bool) ≤
          epsDen * Int.natAbs ((Fintype.card (Fin m → Bool) : ℤ) *
            (∑ S : NonemptySubset k, f (subspaceVec v S.1)) -
            (Fintype.card (NonemptySubset k) : ℤ) * (∑ r : Fin m → Bool, f r))) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    let E : ℤ := ∑ S : NonemptySubset k, f (subspaceVec v S.1)
    have hE_eq : (∑ S : NonemptySubset k,
        boolSign (g (vecXor (subspaceVec v S.1) (basisVec j))) *
          ∏ a ∈ S.1, boolSign (innerProdMod2 x (v a))) = E := by
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [f, ← walshChar_eq_boolSign, ← walshChar_subspaceVec]
    have hgl_eq : glBitEstimator g v (fun a => innerProdMod2 x (v a)) j = decide (E < 0) := by
      unfold glBitEstimator
      rw [hE_eq]
    rw [hgl_eq] at hv
    set t : ℕ := Fintype.card (NonemptySubset k)
    set N : ℕ := Fintype.card (Fin m → Bool)
    have hN : (N : ℤ) = (2 : ℤ) ^ m := by exact_mod_cast hcard_dom
    have hden_pos_z : (0 : ℤ) < (epsDen : ℤ) := by exact_mod_cast hden
    have hwalsh_nonneg : (0 : ℤ) ≤ walshCoeff (fun r => boolSign (g r)) x := by
      have hnonneg0 : (0 : ℤ) ≤ 2 * (epsNum : ℤ) * (2 : ℤ) ^ m := by positivity
      exact nonneg_of_mul_nonneg_right (le_trans hnonneg0 hwalsh_ge) hden_pos_z
    have hgoal_z : ((2 * epsNum * t * N : ℕ) : ℤ) ≤
        (epsDen : ℤ) * (Int.natAbs ((N : ℤ) * E - (t : ℤ) * (∑ r : Fin m → Bool, f r)) : ℤ) := by
      rw [hsum_f]
      cases hxj : x j with
      | false =>
        rw [hxj] at hv
        have hE_neg : E < 0 := by
          by_contra hge
          simp [hge] at hv
        have hsign : boolSign false = 1 := rfl
        rw [hsign, one_mul]
        have hdiff_neg : (N : ℤ) * E - (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x ≤ 0 := by
          have h1 : (N : ℤ) * E ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (le_of_lt hE_neg)
          have h2 : (0 : ℤ) ≤ (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x :=
            mul_nonneg (Nat.cast_nonneg t) hwalsh_nonneg
          linarith
        have habs : (Int.natAbs ((N : ℤ) * E -
            (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x) : ℤ) =
            (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x - (N : ℤ) * E := by
          rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith)]
          ring
        rw [habs]
        have hNE_le : (epsDen : ℤ) * ((N : ℤ) * E) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg epsDen)
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) (le_of_lt hE_neg))
        have ht_ge : (t : ℤ) * (2 * (epsNum : ℤ) * (2 : ℤ) ^ m) ≤
            (t : ℤ) * ((epsDen : ℤ) * walshCoeff (fun r => boolSign (g r)) x) :=
          mul_le_mul_of_nonneg_left hwalsh_ge (Nat.cast_nonneg t)
        push_cast
        rw [hN] at hNE_le ⊢
        nlinarith
      | true =>
        rw [hxj] at hv
        have hE_nonneg : 0 ≤ E := by
          by_contra hlt
          push Not at hlt
          simp [hlt] at hv
        have hsign : boolSign true = -1 := rfl
        rw [hsign, neg_one_mul, mul_neg, sub_neg_eq_add]
        have hdiff_nonneg : 0 ≤ (N : ℤ) * E + (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x := by
          have h1 : 0 ≤ (N : ℤ) * E := mul_nonneg (Nat.cast_nonneg N) hE_nonneg
          have h2 : 0 ≤ (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x :=
            mul_nonneg (Nat.cast_nonneg t) hwalsh_nonneg
          linarith
        have habs : (Int.natAbs ((N : ℤ) * E +
            (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x) : ℤ) =
            (N : ℤ) * E + (t : ℤ) * walshCoeff (fun r => boolSign (g r)) x :=
          Int.natAbs_of_nonneg hdiff_nonneg
        rw [habs]
        have hNE_ge : 0 ≤ (epsDen : ℤ) * ((N : ℤ) * E) :=
          mul_nonneg (Nat.cast_nonneg epsDen) (mul_nonneg (Nat.cast_nonneg N) hE_nonneg)
        have ht_ge : (t : ℤ) * (2 * (epsNum : ℤ) * (2 : ℤ) ^ m) ≤
            (t : ℤ) * ((epsDen : ℤ) * walshCoeff (fun r => boolSign (g r)) x) :=
          mul_le_mul_of_nonneg_left hwalsh_ge (Nat.cast_nonneg t)
        push_cast
        rw [hN] at hNE_ge ⊢
        nlinarith
    exact Int.ofNat_le.mp (by simpa only [Nat.cast_mul] using hgoal_z)
  have hle := Finset.card_le_card hsubset
  rw [← hcard_idx]
  have h4 : 4 * epsNum ^ 2 = (2 * epsNum) ^ 2 := by ring
  rw [h4]
  exact le_trans (Nat.mul_le_mul_left _ hle) hcheb

/-- **Constructive Full-Vector Goldreich–Levin Extraction via Union Bound over `Fin m`:**
For `k ≥ 1`, using `2^k - 1` pairwise-independent subspace queries per bit and guessing the `k`
bits `σ a = ⟨x, v a⟩`, the number of seeds `v : Fin k → (Fin m → Bool)` where the bit-by-bit
Goldreich–Levin extractor fails to reconstruct the entire `m`-bit vector `x` satisfies
`4 · epsNum² · (2^k - 1) · |BadSeeds| ≤ m · epsDen² · |Ω|`.
Hence `2^k - 1 ≥ m / (2ε²)` (`O(m / ε²)` samples) suffices for `≥ 1/2` success probability! -/
theorem gl_subspace_full_recovery_chebyshev {k m : ℕ} (hk : 1 ≤ k)
    (g : (Fin m → Bool) → Bool) (x : Fin m → Bool)
    (epsNum epsDen : ℕ) (hden : 0 < epsDen)
    (hadv : (epsDen + 2 * epsNum) * 2 ^ m ≤
      2 * epsDen * (Finset.univ.filter fun r : Fin m → Bool => g r = innerProdMod2 x r).card) :
    4 * epsNum ^ 2 * (2 ^ k - 1) *
      (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
        (fun j => glBitEstimator g v (fun a => innerProdMod2 x (v a)) j) ≠ x).card ≤
      m * epsDen ^ 2 * Fintype.card (Fin k → (Fin m → Bool)) := by
  let badAt : Fin m → Finset (Fin k → (Fin m → Bool)) := fun j =>
    Finset.univ.filter fun v => glBitEstimator g v (fun a => innerProdMod2 x (v a)) j ≠ x j
  have hsub : (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
      (fun j => glBitEstimator g v (fun a => innerProdMod2 x (v a)) j) ≠ x) ⊆
      Finset.univ.biUnion badAt := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hex : ∃ j : Fin m, glBitEstimator g v (fun a => innerProdMod2 x (v a)) j ≠ x j := by
      by_contra hno
      push Not at hno
      exact hv (funext hno)
    obtain ⟨j, hj⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [badAt, hj]⟩
  calc 4 * epsNum ^ 2 * (2 ^ k - 1) *
        (Finset.univ.filter fun v : Fin k → (Fin m → Bool) =>
          (fun j => glBitEstimator g v (fun a => innerProdMod2 x (v a)) j) ≠ x).card
      ≤ 4 * epsNum ^ 2 * (2 ^ k - 1) * (Finset.univ.biUnion badAt).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
    _ ≤ 4 * epsNum ^ 2 * (2 ^ k - 1) * ∑ j : Fin m, (badAt j).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ j : Fin m, 4 * epsNum ^ 2 * (2 ^ k - 1) * (badAt j).card := Finset.mul_sum ..
    _ ≤ ∑ _j : Fin m, epsDen ^ 2 * Fintype.card (Fin k → (Fin m → Bool)) :=
        Finset.sum_le_sum fun j _ =>
          gl_subspace_bit_recovery_chebyshev hk g x epsNum epsDen hden hadv j
    _ = m * epsDen ^ 2 * Fintype.card (Fin k → (Fin m → Bool)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- **Constructive Goldreich–Levin Subspace Key Extraction on Bitcoin's `secp256k1`:**
Given any single-output De Morgan circuit `D : BoolCircuit (513 + 256) 1` predicting
`⟨encodeNat 256 x.val, r⟩` from `(x • G, r)` with one-sided advantage `≥ epsNum / epsDen`
(`0 < epsDen`), and any subspace dimension `k ≥ 1` with `512 · epsDen² ≤ 4 · epsNum² · (2^k - 1)`
(i.e. `2^k - 1 ≥ 128 / ε²` samples per bit), at least **1/2 of all random `k`-vector seeds**
`v : Fin k → (Fin 256 → Bool)` yield a guess `σ : Fin k → Bool` whose bit-by-bit Goldreich–Levin
reconstruction recovers the exact 256-bit Bitcoin private key `encodeNat 256 x.val`. -/
theorem secp256k1_gl_subspace_recovery
    (D : BoolCircuit (513 + 256) 1) (x : ZMod Secp256k1.n)
    (k epsNum epsDen : ℕ) (hk : 1 ≤ k) (hden : 0 < epsDen)
    (hadv : (epsDen + 2 * epsNum) * 2 ^ 255 ≤
      epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
        evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
          innerProdMod2 (encodeNat 256 x.val) r).card)
    (hsamples : 2 * 256 * epsDen ^ 2 ≤ 4 * epsNum ^ 2 * (2 ^ k - 1)) :
    Fintype.card (Fin k → (Fin 256 → Bool)) ≤
      2 * (Finset.univ.filter fun v : Fin k → (Fin 256 → Bool) =>
        ∃ σ : Fin k → Bool,
          (fun j => glBitEstimator (secpHardCorePredictor D (x • Secp256k1.gen)) v σ j) =
            encodeNat 256 x.val).card := by
  let g := secpHardCorePredictor D (x • Secp256k1.gen)
  let xBits := encodeNat 256 x.val
  have hadv256 : (epsDen + 2 * epsNum) * 2 ^ 256 ≤
      2 * epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
        g r = innerProdMod2 xBits r).card := by
    have hfilt : (Finset.univ.filter fun r : Fin 256 → Bool => g r = innerProdMod2 xBits r) =
        (Finset.univ.filter fun r : Fin 256 → Bool =>
          evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
            innerProdMod2 (encodeNat 256 x.val) r) := by
      ext r; rfl
    rw [hfilt]
    have hpow : (2 : ℕ) ^ 256 = 2 * 2 ^ 255 := by norm_num
    rw [hpow]
    calc (epsDen + 2 * epsNum) * (2 * 2 ^ 255)
        = 2 * ((epsDen + 2 * epsNum) * 2 ^ 255) := by ring
      _ ≤ 2 * (epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
            evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
              innerProdMod2 (encodeNat 256 x.val) r).card) := Nat.mul_le_mul_left 2 hadv
      _ = 2 * epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
            evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
              innerProdMod2 (encodeNat 256 x.val) r).card := by ring
  have hbad := gl_subspace_full_recovery_chebyshev hk g xBits epsNum epsDen hden hadv256
  let bad : Finset (Fin k → (Fin 256 → Bool)) :=
    Finset.univ.filter fun v =>
      (fun j => glBitEstimator g v (fun a => innerProdMod2 xBits (v a)) j) ≠ xBits
  let good : Finset (Fin k → (Fin 256 → Bool)) :=
    Finset.univ.filter fun v =>
      ∃ σ : Fin k → Bool, (fun j => glBitEstimator g v σ j) = xBits
  have h2bad : 2 * bad.card ≤ Fintype.card (Fin k → (Fin 256 → Bool)) := by
    have hpos : 0 < 256 * epsDen ^ 2 := by positivity
    have hmul : 2 * (256 * epsDen ^ 2) * bad.card ≤
        (256 * epsDen ^ 2) * Fintype.card (Fin k → (Fin 256 → Bool)) := by
      calc 2 * (256 * epsDen ^ 2) * bad.card
          = (2 * 256 * epsDen ^ 2) * bad.card := by ring
        _ ≤ (4 * epsNum ^ 2 * (2 ^ k - 1)) * bad.card := Nat.mul_le_mul_right _ hsamples
        _ ≤ 256 * epsDen ^ 2 * Fintype.card (Fin k → (Fin 256 → Bool)) := hbad
    have hmul' : (256 * epsDen ^ 2) * (2 * bad.card) ≤
        (256 * epsDen ^ 2) * Fintype.card (Fin k → (Fin 256 → Bool)) := by
      have : (256 * epsDen ^ 2) * (2 * bad.card) = 2 * (256 * epsDen ^ 2) * bad.card := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul' hpos
  have hcover : (Finset.univ : Finset (Fin k → (Fin 256 → Bool))) ⊆ good ∪ bad := by
    intro v _
    by_cases hv : (fun j => glBitEstimator g v (fun a => innerProdMod2 xBits (v a)) j) = xBits
    · exact Finset.mem_union_left _ (by simp [good]; exact ⟨fun a => innerProdMod2 xBits (v a), hv⟩)
    · exact Finset.mem_union_right _ (by simp [bad, hv])
  have hcard_cover : Fintype.card (Fin k → (Fin 256 → Bool)) ≤ good.card + bad.card := by
    calc Fintype.card (Fin k → (Fin 256 → Bool))
        = (Finset.univ : Finset (Fin k → (Fin 256 → Bool))).card := Finset.card_univ.symm
      _ ≤ (good ∪ bad).card := Finset.card_le_card hcover
      _ ≤ good.card + bad.card := Finset.card_union_le good bad
  change Fintype.card (Fin k → (Fin 256 → Bool)) ≤ 2 * good.card
  omega

/-- Constructive Goldreich–Levin candidate list generated from a `k`-vector seed `v` by
enumerating all `2^k` inner-product guesses `σ : Fin k → Bool` and running `glBitEstimator`
across all 256 bit positions. Depends only on `D`, `Q`, and `v`. -/
def glSubspaceCandidates {k : ℕ} (D : BoolCircuit (513 + 256) 1) (Q : Secp256k1.Subgroup)
    (v : Fin k → (Fin 256 → Bool)) : Finset (Fin 256 → Bool) :=
  Finset.univ.image fun σ : Fin k → Bool =>
    fun j : Fin 256 => glBitEstimator (secpHardCorePredictor D Q) v σ j

theorem card_glSubspaceCandidates_le {k : ℕ} (D : BoolCircuit (513 + 256) 1)
    (Q : Secp256k1.Subgroup) (v : Fin k → (Fin 256 → Bool)) :
    (glSubspaceCandidates D Q v).card ≤ 2 ^ k := by
  calc (glSubspaceCandidates D Q v).card
      ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_image_le
    _ = 2 ^ k := by simp [Fintype.card_bool, Fintype.card_fin]

/-- **End-to-End Constructive Goldreich–Levin Key Recovery on `secp256k1`:**
Under the same hypotheses as `secp256k1_gl_subspace_recovery`, for at least `1/2` of all
random seeds `v : Fin k → (Fin 256 → Bool)`, filtering the `≤ 2^k`-element constructive
candidate list `glSubspaceCandidates D (x • gen) v` by `secpVerifyFilter (x • gen)` yields
the exact singleton `{encodeNat 256 x.val}`. -/
theorem secp256k1_gl_subspace_unique_recovery
    (D : BoolCircuit (513 + 256) 1) (x : ZMod Secp256k1.n)
    (k epsNum epsDen : ℕ) (hk : 1 ≤ k) (hden : 0 < epsDen)
    (hadv : (epsDen + 2 * epsNum) * 2 ^ 255 ≤
      epsDen * (Finset.univ.filter fun r : Fin 256 → Bool =>
        evalBool D (Fin.append (encodeSecpPoint (x • Secp256k1.gen)) r) 0 =
          innerProdMod2 (encodeNat 256 x.val) r).card)
    (hsamples : 2 * 256 * epsDen ^ 2 ≤ 4 * epsNum ^ 2 * (2 ^ k - 1)) :
    Fintype.card (Fin k → (Fin 256 → Bool)) ≤
      2 * (Finset.univ.filter fun v : Fin k → (Fin 256 → Bool) =>
        secpVerifyFilter (x • Secp256k1.gen)
          (glSubspaceCandidates D (x • Secp256k1.gen) v) = {encodeNat 256 x.val}).card := by
  classical
  have hrec := secp256k1_gl_subspace_recovery D x k epsNum epsDen hk hden hadv hsamples
  have hsub :
      (Finset.univ.filter fun v : Fin k → (Fin 256 → Bool) =>
        ∃ σ : Fin k → Bool,
          (fun j => glBitEstimator (secpHardCorePredictor D (x • Secp256k1.gen)) v σ j) =
            encodeNat 256 x.val) ⊆
      (Finset.univ.filter fun v : Fin k → (Fin 256 → Bool) =>
        secpVerifyFilter (x • Secp256k1.gen)
          (glSubspaceCandidates D (x • Secp256k1.gen) v) = {encodeNat 256 x.val}) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨σ, hσ⟩ := hv
    have hmem : encodeNat 256 x.val ∈ glSubspaceCandidates D (x • Secp256k1.gen) v := by
      unfold glSubspaceCandidates
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩
    exact secp256k1_goldreich_levin_unique_recovery _ x hmem
  exact le_trans hrec (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))

end RhoFloor.GoldreichLevin
