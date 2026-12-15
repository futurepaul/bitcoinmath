module

public import RhoFloor.Frontier.Track74Dickson
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open scoped BigOperators
variable {n M : ℕ}

def dot (a x : Cube n) := ∑ i, a i * x i

theorem dot_add (a x y : Cube n) : dot a (x+y) = dot a x + dot a y := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_comm (a x : Cube n) : dot a x = dot x a := by simp [dot, mul_comm]

def chi (a x : Cube n) := sign (dot a x)
def hat (g : Cube n → ℝ) (a : Cube n) := 𝔼 x, g x * chi a x

theorem chi_add (a x y : Cube n) : chi a (x+y) = chi a x * chi a y := by
  rw [chi, dot_add, sign_add]; rfl

@[simp] theorem chi_zero (x : Cube n) : chi 0 x = 1 := by simp [chi, dot]

theorem shift_mean (g : Cube n → ℝ) (a : Cube n) : (𝔼 x, g (x+a)) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem chi_orthogonal {a : Cube n} (ha : a ≠ 0) : (𝔼 x, chi a x) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change a i ≠ 0 at hi
  have he : chi a (Pi.single i 1) = -1 := by
    simp [chi,dot,Pi.single_apply, mul_ite,sign,hi]
  have h := shift_mean (chi a) (Pi.single i 1)
  simp only [chi_add, he, ← expect_mul] at h
  linarith

theorem chi_kernel (x y : Cube n) :
    ∑ a, chi a x * chi a y = if x = y then (Fintype.card (Cube n) : ℝ) else 0 := by
  split
  next h => subst y; simp [← sq, chi]
  next h =>
    have hne : x+y ≠ 0 := fun e => h (by rw [← undo x y, e, zero_add])
    simp_rw [← chi_add, chi, dot_comm _ (x+y)]
    rw [← Fintype.card_mul_expect, show (𝔼 a, sign (dot (x+y) a)) = 0 from chi_orthogonal hne,
      mul_zero]

theorem inversion (g : Cube n → ℝ) (x : Cube n) :
    ∑ a, hat g a * chi a x = g x := by
  simp_rw [hat, expect_mul, mul_assoc, ← expect_sum_comm, ← mul_sum, chi_kernel]
  rw [expect_eq_sum_div_card]
  simp [mul_ite]

theorem parseval (g : Cube n → ℝ) : ∑ a, hat g a ^ 2 = 𝔼 x, g x ^ 2 := by
  calc
    _ = ∑ a, 𝔼 x, g x * (hat g a * chi a x) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sq]
      conv_lhs => rhs; unfold hat
      rw [mul_expect]
      exact expect_congr rfl fun _ _ => by ring
    _ = _ := by simp_rw [← expect_sum_comm, ← mul_sum, inversion, sq]

theorem spectral_norm (G : Cube M → F) :
    ∑ a, |hat (sign ∘ G) a| ≤ Real.sqrt (2^M) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube M))
    (fun a => |hat (sign ∘ G) a|) (fun _ => (1:ℝ))
  simp only [mul_one, sq_abs, parseval, Function.comp_apply, sign_sq,
    Fintype.expect_const, one_pow, sum_const, card_univ, cube_size, nsmul_eq_mul,
    one_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact (Real.le_sqrt_of_sq_le h)

def parity (P : Fin M → Cube n → F) (a : Cube M) (x : Cube n) := dot a (fun i => P i x)

theorem parity_degree {P : Fin M → Cube n → F} {d : ℕ} (hp : ∀ i, Deg d (P i)) (a : Cube M) :
    Deg d (parity P a) := by
  apply Deg.sum univ (fun i x => a i * P i x)
  intro i _
  simpa only [zero_add] using (Deg.const (V := Cube n) (a i) 0).mul (hp i)

def composite (G : Cube M → F) (P : Fin M → Cube n → F) (x : Cube n) :=
  G (fun i => P i x)

theorem expansion (G : Cube M → F) (P : Fin M → Cube n → F) (x : Cube n) :
    sign (composite G P x) = ∑ a, hat (sign ∘ G) a * sign (parity P a x) :=
  (inversion (sign ∘ G) (fun i => P i x)).symm

/-- A full character-indexed Dickson trace, even for an arbitrary top gate. -/
theorem walsh_dickson (G : Cube M → F) (P : Fin M → Cube n → F)
    (hp : ∀ i, Layer (Cube n) 1 (P i)) :
    ∃ (m : Cube M → ℕ) (c : Cube M → ℝ),
      (∀ a, Normal (parity P a) univ (m a) (c a)) ∧ Fintype.card (Cube M) = 2^M ∧
      (sat univ (composite G P) : ℝ) =
        (2^n - ∑ a, hat (sign ∘ G) a * (2^n * c a / 2^(m a))) / 2 := by
  have h (a : Cube M) := normal_exists (V := univ) (by intro _ _ _ _ _ _; simp)
    (parity_degree (fun i => (hp i).degree) a)
  choose m c hc using h
  refine ⟨m,c,hc,cube_size _,?_⟩
  have he (a) : (∑ x, sign (parity P a x)) = 2^n * c a / 2^(m a) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [bias] using (hc a).formula.2.2
  rw [exact_sat,bias,card_univ,cube_size,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [expansion]
  rw [sum_comm]
  simp_rw [← mul_sum, he]

end RhoFloor.Track74
