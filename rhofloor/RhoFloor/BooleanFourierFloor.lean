module

public import RhoFloor.MAJ3SpectralPush
import all RhoFloor.MAJ3SpectralPush
import all RhoFloor.PTFSensitivityFloor
import all RhoFloor.PTFFloor

/-! # Hypercontractivity and linearity testing on the Boolean cube

The XOR characters use the Goldreich–Levin convention, so the sign at the
identity is positive. The older real Walsh basis differs by a degree sign.
-/
@[expose] public section
noncomputable section
namespace RhoFloor.BooleanFourierFloor

open PTFSensitivityFloor
open scoped BigOperators

variable {n : ℕ}

def expCube (f : Cube n → ℝ) : ℝ := (∑ x, f x) / 2 ^ n

def mask (S : Finset (Fin n)) : Cube n := fun i => decide (i ∈ S)

def linearFn (S : Finset (Fin n)) (x : Cube n) : Bool :=
  GoldreichLevin.innerProdMod2 (mask S) x

def boolToSign (f : Cube n → Bool) (x : Cube n) : ℝ := GoldreichLevin.boolSign (f x)

def chi (S : Finset (Fin n)) (x : Cube n) : ℝ := GoldreichLevin.walshChar (mask S) x

def fourierCoeff (f : Cube n → ℝ) (S : Finset (Fin n)) := expCube fun x => f x * chi S x

def synthesis (a : Finset (Fin n) → ℝ) (x : Cube n) := ∑ S, a S * chi S x

def noiseOp (ρ : ℝ) (f : Cube n → ℝ) := synthesis fun S => ρ ^ S.card * fourierCoeff f S

private theorem chi_bridge (S : Finset (Fin n)) (x : Cube n) :
    chi S x = (-1 : ℝ)^S.card * realWalsh S x := by
  have hs : MAJ3SpectralPush.supportFinset (mask S) = S := by
    ext i; simp [MAJ3SpectralPush.supportFinset, mask]
  simpa [chi, hs] using MAJ3SpectralPush.walshChar_cast_eq_realWalsh (mask S) x

theorem fourierCoeff_eq_signed_real (f : Cube n → ℝ) (S : Finset (Fin n)) :
    fourierCoeff f S = (-1 : ℝ)^S.card * PTFSensitivityFloor.fourierCoeff f S := by
  simp only [fourierCoeff, expCube, chi_bridge, PTFSensitivityFloor.fourierCoeff]
  simp_rw [mul_left_comm (f _) ((-1 : ℝ)^S.card), ← Finset.mul_sum]
  ring

private theorem sign_sq (k : ℕ) : ((-1 : ℝ)^k)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

/-- For |ρ| ≤ 1 the kernel flips each bit independently with probability (1−ρ)/2.
The polynomial identity also holds outside the probability range. -/
theorem noiseOp_eq_kernel (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    noiseOp ρ f x = ∑ y, noiseKernel n ((1-ρ)/2) x y * f y := by
  simp only [noiseOp, synthesis, fourierCoeff, expCube, noiseKernel_eq_fourier,
    show 1 - 2 * ((1-ρ)/2) = ρ by ring]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun S _ => ?_
  rw [chi_bridge, chi_bridge]
  linear_combination (ρ ^ S.card * f y * realWalsh S y * realWalsh S x / 2^n) * sign_sq S.card

theorem fourier_inversion (f : Cube n → ℝ) (x : Cube n) : synthesis (fourierCoeff f) x = f x := by
  simpa [noiseOp, MAJ3SpectralPush.noiseKernel_zero', ite_mul] using noiseOp_eq_kernel 1 f x

private theorem mask_inj : Function.Injective (@mask n) := by
  intro S T h; ext i; simpa [mask] using congrFun h i

private theorem orthogonal (S T : Finset (Fin n)) :
    (∑ x, chi S x * chi T x) = if S = T then (2 : ℝ)^n else 0 := by
  have h := GoldreichLevin.walshChar_orthogonality (mask S) (mask T)
  simp only [mask_inj.eq_iff] at h
  unfold chi
  split_ifs at * <;> exact_mod_cast h

theorem fourierCoeff_synthesis (a : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (synthesis a) T = a T := by
  simp only [fourierCoeff, expCube, synthesis, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, orthogonal]
  simp [mul_ite]

private theorem pairing (f : Cube n → ℝ) (a : Finset (Fin n) → ℝ) :
    expCube (fun x => f x * synthesis a x) = ∑ S, a S * fourierCoeff f S := by
  simp only [expCube, synthesis, fourierCoeff, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp_rw [mul_left_comm (f _), ← Finset.mul_sum]; ring

theorem parseval (f : Cube n → ℝ) : expCube (fun x => f x ^ 2) = ∑ S, fourierCoeff f S ^ 2 := by
  simpa [fourier_inversion, sq] using pairing f (fourierCoeff f)

def snoc (x : Cube n) (b : Bool) : Cube (n+1) := Fin.snoc x b

private theorem sum_slices (f : Cube (n+1) → ℝ) :
    (∑ x, f x) = ∑ x : Cube n, (f (snoc x false) + f (snoc x true)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  simp [Fin.snocEquiv_apply, Finset.sum_add_distrib, snoc, add_comm]

private theorem kernel_snoc (η : ℝ) (x y : Cube n) (b c : Bool) :
    noiseKernel (n+1) η (snoc x b) (snoc y c) =
      noiseKernel n η x y * (if b ≠ c then η else 1-η) := by
  simp [noiseKernel_eq_prod, Fin.prod_univ_castSucc, snoc]

def sliceMean (f : Cube (n+1) → ℝ) (x : Cube n) := (f (snoc x false) + f (snoc x true))/2
def sliceDiff (f : Cube (n+1) → ℝ) (x : Cube n) := (f (snoc x false) - f (snoc x true))/2

theorem noiseOp_snoc (ρ : ℝ) (f : Cube (n+1) → ℝ) (x : Cube n) (b : Bool) :
    noiseOp ρ f (Fin.snoc x b) = noiseOp ρ (sliceMean f) x +
      ρ * (if b then -1 else 1) * noiseOp ρ (sliceDiff f) x := by
  change noiseOp ρ f (snoc x b) = _
  simp_rw [noiseOp_eq_kernel]
  rw [sum_slices, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases b <;> simp [kernel_snoc, sliceMean, sliceDiff] <;> ring

theorem two_point_hypercontractivity (a b ρ : ℝ) (h : ρ^2 ≤ 1/3) :
    ((a+ρ*b)^4 + (a-ρ*b)^4)/2 ≤ (a^2+b^2)^2 := by
  have h' : ρ^4 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1/3+ρ^2 by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (a*b)),
    mul_nonneg (sub_nonneg.mpr h') (sq_nonneg (b^2))]

private theorem cs (f g : Cube n → ℝ) :
    (expCube fun x => f x * g x)^2 ≤ (expCube fun x => f x^2) * (expCube fun x => g x^2) := by
  simp only [expCube, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)

private theorem mean_slices (f : Cube (n+1) → ℝ) :
    expCube f = expCube (fun x => (f (snoc x false) + f (snoc x true))/2) := by
  unfold expCube; rw [sum_slices, ← Finset.sum_div, pow_succ]; ring

private theorem mean_nonneg {f : Cube n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ expCube f :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

private theorem mean_mono {f g : Cube n → ℝ} (h : ∀ x, f x ≤ g x) : expCube f ≤ expCube g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

private theorem mean_add (f g : Cube n → ℝ) :
    expCube (fun x => f x + g x) = expCube f + expCube g := by simp [expCube, Finset.sum_add_distrib, add_div]

private theorem mean_two (f : Cube n → ℝ) : expCube (fun x => 2 * f x) = 2 * expCube f := by
  simp [expCube, ← Finset.mul_sum, mul_div_assoc]

theorem bonami_beckner_2_4 (ρ : ℝ) (hρ : ρ^2 ≤ 1/3) (f : Cube n → ℝ) :
    expCube (fun x => (noiseOp ρ f x)^4) ≤ (expCube fun x => f x^2)^2 := by
  induction n with
  | zero => simp [expCube, noiseOp_eq_kernel, noiseKernel_eq_prod]; ring_nf; rfl
  | succ n ih =>
    let a := noiseOp ρ (sliceMean f)
    let b := noiseOp ρ (sliceDiff f)
    let A := expCube fun x => sliceMean f x ^ 2
    let B := expCube fun x => sliceDiff f x ^ 2
    have ha : expCube (fun x => a x ^ 4) ≤ A^2 := ih _
    have hb : expCube (fun x => b x ^ 4) ≤ B^2 := ih _
    have hab := cs (fun x => a x^2) (fun x => b x^2)
    simp only [← pow_mul] at hab
    have hp := mul_le_mul ha hb (mean_nonneg fun _ => by positivity) (sq_nonneg _)
    have hAB : 0 ≤ A*B := mul_nonneg (mean_nonneg fun _ => by positivity) (mean_nonneg fun _ => by positivity)
    have hc : (expCube fun x => a x^2*b x^2) ≤ A*B := by nlinarith
    have he : expCube (fun x => f x ^ 2) = A+B := by
      rw [mean_slices, ← mean_add]; congr 1; funext x; dsimp [sliceMean, sliceDiff]; ring
    rw [he, mean_slices]
    calc
      _ ≤ expCube (fun x => a x^4 + b x^4 + 2*(a x^2*b x^2)) := by
        apply mean_mono; intro x
        simp only [snoc, noiseOp_snoc, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg,
          ← sub_eq_add_neg, neg_mul]
        convert two_point_hypercontractivity (a x) (b x) ρ hρ using 1; ring
      _ ≤ _ := by rw [mean_add, mean_add, mean_two]; linarith [sq_nonneg (A-B)]

theorem bonami_degree_l4_le (d : ℕ) (f : Cube n → ℝ)
    (hd : ∀ S, d < S.card → fourierCoeff f S = 0) :
    expCube (fun x => f x^4) ≤ 9^d * (expCube fun x => f x^2)^2 := by
  let r := Real.sqrt 3
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
  let g := synthesis fun S => r^S.card * fourierCoeff f S
  have recover : noiseOp r⁻¹ g = f := by
    funext x
    unfold noiseOp
    simp only [g, fourierCoeff_synthesis, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne',
      one_pow, one_mul, fourier_inversion]
  have h := bonami_beckner_2_4 r⁻¹ (by rw [inv_pow, hr2]; norm_num) g
  rw [recover] at h
  have he : (expCube fun x => g x^2) ≤ 3^d * expCube (fun x => f x^2) := by
    rw [parseval, parseval, Finset.mul_sum]
    apply Finset.sum_le_sum; intro S _
    simp only [g, fourierCoeff_synthesis, mul_pow]
    rw [← pow_mul, Nat.mul_comm S.card, pow_mul, hr2]
    by_cases hs : S.card ≤ d
    · gcongr; norm_num
    · simp [hd S (lt_of_not_ge hs)]
  apply h.trans
  calc
    _ ≤ (3^d * expCube (fun x => f x^2))^2 :=
      pow_le_pow_left₀ (mean_nonneg fun _ => sq_nonneg _) he _
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul]; norm_num

private theorem ternary_holder (g F : Cube n → ℝ) (hg : ∀ x, g x ^ 3 = g x) :
    (expCube fun x => g x * F x)^4 ≤ (expCube fun x => g x^2)^3 * expCube (fun x => F x^4) := by
  have hg4 (x) : g x ^ 4 = g x^2 := by linear_combination g x * hg x
  have h := cs g (fun x => g x^2 * F x)
  have h' := cs (fun x => g x^2) (fun x => F x^2)
  simp only [show ∀ x, g x * (g x^2 * F x) = g x * F x from fun x => by
    linear_combination F x * hg x, mul_pow, ← pow_mul, show 2*2=4 by decide, hg4] at h h'
  have hs := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [mul_pow] at hs
  calc
    _ = ((expCube fun x => g x * F x)^2)^2 := by ring
    _ ≤ _ := hs
    _ ≤ _ := by
      calc
        _ ≤ (expCube fun x => g x^2)^2 * ((expCube fun x => g x^2) * expCube (fun x => F x^4)) :=
          mul_le_mul_of_nonneg_left h' (sq_nonneg _)
        _ = _ := by ring

theorem hypercontractive_l43_dual (ρ : ℝ) (hρ : ρ^2 ≤ 1/3)
    (g h : Cube n → ℝ) (hg : ∀ x, g x^3 = g x) :
    (expCube fun x => g x * noiseOp ρ h x)^4 ≤
      (expCube fun x => g x^2)^3 * (expCube fun x => h x^2)^2 :=
  (ternary_holder g _ hg).trans (mul_le_mul_of_nonneg_left (bonami_beckner_2_4 ρ hρ h)
    (pow_nonneg (mean_nonneg fun _ => sq_nonneg _) _))

theorem hypercontractive_indicator_energy (ρ : ℝ) (hρ : ρ^2 ≤ 1/3)
    (g : Cube n → ℝ) (hg : ∀ x, g x^3 = g x) :
    (∑ S, ρ^S.card * fourierCoeff g S^2)^4 ≤ (expCube fun x => g x^2)^5 := by
  have h := hypercontractive_l43_dual ρ hρ g g hg
  simp only [noiseOp, pairing, mul_assoc, ← sq] at h
  convert h using 1; ring

def blrAcceptProb (f : Cube n → Bool) : ℝ :=
  expCube fun x => expCube fun y =>
    if xor (f x) (f y) = f (GoldreichLevin.vecXor x y) then 1 else 0

private theorem mean_const (c : ℝ) : expCube (n := n) (fun _ => c) = c := by
  simp [expCube, Cube, Fintype.card_pi]

private theorem mean_scale (c : ℝ) (f : Cube n → ℝ) :
    expCube (fun x => c * f x) = c * expCube f := by simp [expCube, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_sum {ι : Type*} [Fintype ι] (f : ι → Cube n → ℝ) :
    expCube (fun x => ∑ i, f i x) = ∑ i, expCube (f i) := by
  unfold expCube; rw [Finset.sum_comm, Finset.sum_div]

private theorem chi_xor (S : Finset (Fin n)) (x y : Cube n) :
    chi S (GoldreichLevin.vecXor x y) = chi S x * chi S y := by
  unfold chi GoldreichLevin.vecXor
  exact_mod_cast (GoldreichLevin.walshChar_mul_right (mask S) x y).symm

private theorem triple (f : Cube n → ℝ) :
    (expCube fun x => expCube fun y => f x * f y * f (GoldreichLevin.vecXor x y)) =
      ∑ S, fourierCoeff f S^3 := by
  have e (x y : Cube n) : f x * f y * f (GoldreichLevin.vecXor x y) =
      ∑ S, (fourierCoeff f S * (f x * chi S x)) * (f y * chi S y) := by
    conv_lhs => arg 2; rw [← fourier_inversion f]
    simp only [synthesis, Finset.mul_sum, chi_xor]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have fold (S) : (expCube fun x => f x * chi S x) = fourierCoeff f S := rfl
  simp_rw [e, mean_sum, mean_scale, fold]
  apply Finset.sum_congr rfl; intro S _
  simp_rw [show ∀ x, fourierCoeff f S * (f x * chi S x) * fourierCoeff f S =
      fourierCoeff f S^2 * (f x * chi S x) from fun _ => by ring, mean_scale, fold]
  ring

theorem blr_exact_fourier_formula (f : Cube n → Bool) :
    blrAcceptProb f = 1/2 + (1/2) * ∑ S, fourierCoeff (boolToSign f) S ^ 3 := by
  have e (a b c : Bool) : (if xor a b = c then (1 : ℝ) else 0) =
      1/2 + (1/2) * ((GoldreichLevin.boolSign a : ℝ) * GoldreichLevin.boolSign b * GoldreichLevin.boolSign c) := by
    cases a <;> cases b <;> cases c <;> norm_num [GoldreichLevin.boolSign]
  simp only [blrAcceptProb, e, mean_add, mean_scale, mean_const]
  rw [← triple]; rfl

private theorem bool_parseval (f : Cube n → Bool) : ∑ S, fourierCoeff (boolToSign f) S ^ 2 = 1 := by
  rw [← parseval]
  have h x : boolToSign f x^2 = 1 := by unfold boolToSign; exact_mod_cast GoldreichLevin.boolSign_sq (f x)
  simp only [h, mean_const]

theorem blr_max_fourier_ge (f : Cube n → Bool) :
    ∃ S, 2 * blrAcceptProb f - 1 ≤ fourierCoeff (boolToSign f) S := by
  obtain ⟨S, _, hm⟩ := Finset.exists_max_image Finset.univ (fourierCoeff (boolToSign f)) Finset.univ_nonempty
  refine ⟨S, ?_⟩
  have h : (∑ T, fourierCoeff (boolToSign f) T ^ 3) ≤
      ∑ T, fourierCoeff (boolToSign f) S * fourierCoeff (boolToSign f) T^2 := by
    apply Finset.sum_le_sum; intro T hT
    nlinarith [mul_le_mul_of_nonneg_right (hm T hT) (sq_nonneg (fourierCoeff (boolToSign f) T))]
  rw [← Finset.mul_sum, bool_parseval] at h
  rw [blr_exact_fourier_formula]; linarith

def linearDistance (f : Cube n → Bool) (S : Finset (Fin n)) :=
  expCube fun x => if f x = linearFn S x then 0 else 1

theorem fourierCoeff_eq_one_sub_twice_distance (f : Cube n → Bool) (S : Finset (Fin n)) :
    fourierCoeff (boolToSign f) S = 1 - 2 * linearDistance f S := by
  have e (x) : boolToSign f x * chi S x = 1 + (-2)*(if f x = linearFn S x then 0 else 1) := by
    change (GoldreichLevin.boolSign (f x) : ℝ) * GoldreichLevin.boolSign (linearFn S x) = _
    cases f x <;> cases linearFn S x <;> norm_num [GoldreichLevin.boolSign]
  simp only [fourierCoeff, e, mean_add, mean_const, mean_scale, linearDistance]; ring

theorem blr_soundness_linear_distance (f : Cube n → Bool) {ε : ℝ} (h : 1-ε ≤ blrAcceptProb f) :
    ∃ S, linearDistance f S ≤ ε := by
  obtain ⟨S, hs⟩ := blr_max_fourier_ge f
  rw [fourierCoeff_eq_one_sub_twice_distance] at hs
  exact ⟨S, by linarith⟩

theorem blr_gives_heavy_walsh_coeff (f : Cube n → Bool) {γ : ℝ} (h : 1/2+γ ≤ blrAcceptProb f) :
    ∃ a, 2*γ*2^n ≤ (GoldreichLevin.walshCoeff (fun r => GoldreichLevin.boolSign (f r)) a : ℝ) := by
  obtain ⟨S, hs⟩ := blr_max_fourier_ge f
  refine ⟨mask S, ?_⟩
  have he : (GoldreichLevin.walshCoeff (fun r => GoldreichLevin.boolSign (f r)) (mask S) : ℝ) =
      fourierCoeff (boolToSign f) S * 2^n := by
    simp [GoldreichLevin.walshCoeff, fourierCoeff, expCube, boolToSign, chi]
  rw [he]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def derivCube (i : Fin n) (f : Cube n → Bool) (x : Cube n) :=
  (boolToSign f (flip i x) - boolToSign f x)/2

private theorem value_cases (f : Cube n → Bool) (x) : boolToSign f x = 1 ∨ boolToSign f x = -1 := by
  unfold boolToSign; cases f x <;> norm_num [GoldreichLevin.boolSign]

theorem derivCube_ternary (i : Fin n) (f : Cube n → Bool) (x) :
    derivCube i f x ^ 3 = derivCube i f x := by
  unfold derivCube
  rcases value_cases f x with h|h <;> rcases value_cases f (flip i x) with h'|h' <;> norm_num [h,h']

theorem fourierCoeff_derivCube (i : Fin n) (f : Cube n → Bool) (S : Finset (Fin n)) :
    fourierCoeff (derivCube i f) S = if i ∈ S then -fourierCoeff (boolToSign f) S else 0 := by
  have lin : PTFSensitivityFloor.fourierCoeff (derivCube i f) S =
      (PTFSensitivityFloor.fourierCoeff (fun x => boolToSign f (flip i x)) S -
       PTFSensitivityFloor.fourierCoeff (boolToSign f) S)/2 := by
    unfold PTFSensitivityFloor.fourierCoeff derivCube
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [fourierCoeff_eq_signed_real, lin, MAJ3SpectralPush.fourierCoeff_flip, fourierCoeff_eq_signed_real]
  split_ifs <;> ring

theorem derivCube_energy (i : Fin n) (f : Cube n → Bool) :
    expCube (fun x => derivCube i f x^2) = influence (boolToSign f) i := by
  rw [parseval, MAJ3SpectralPush.influence_eq_fourier (value_cases f)]
  apply Finset.sum_congr rfl; intro S _
  rw [fourierCoeff_derivCube, fourierCoeff_eq_signed_real]; split_ifs <;> simp [mul_pow, sign_sq]

def weight (f : Cube n → Bool) (S : Finset (Fin n)) := fourierCoeff (boolToSign f) S ^ 2

def boolVar (f : Cube n → Bool) := ∑ S : Finset (Fin n), if S.Nonempty then weight f S else 0

def lowWeight (t : ℕ) (f : Cube n → Bool) :=
  ∑ S : Finset (Fin n), if S.Nonempty ∧ S.card ≤ t then weight f S else 0

private theorem inf_nn (f : Cube n → Bool) (i) : 0 ≤ influence (boolToSign f) i := by
  rw [← derivCube_energy]; exact mean_nonneg fun _ => sq_nonneg _

private theorem total_weight (f : Cube n → Bool) :
    averageSensitivity (boolToSign f) = ∑ S, (S.card : ℝ) * weight f S := by
  rw [MAJ3SpectralPush.averageSensitivity_eq_fourier (value_cases f)]
  simp [weight, fourierCoeff_eq_signed_real, mul_pow, sign_sq]

private theorem restricted_low_bound (t : ℕ) (f : Cube n → Bool) (J : Finset (Fin n)) {u : ℝ} (hu : 0 ≤ u)
    (hm : ∀ i ∈ J, influence (boolToSign f) i ≤ u^4) :
    (∑ S : Finset (Fin n), if (∃ i ∈ J, i ∈ S) ∧ S.card ≤ t then weight f S else 0) ≤
      3^t * u * ∑ i ∈ J, influence (boolToSign f) i := by
  let w (i : Fin n) (S : Finset (Fin n)) :=
    if i ∈ S ∧ S.card ≤ t then weight f S else 0
  have hi (i : Fin n) (hiJ : i ∈ J) : (∑ S, w i S) ≤ 3^t * u * influence (boolToSign f) i := by
    let E := ∑ S : Finset (Fin n), (1/3 : ℝ)^S.card * fourierCoeff (derivCube i f) S^2
    let I := influence (boolToSign f) i
    have he : E^4 ≤ I^5 := by
      simpa [E, I, derivCube_energy] using hypercontractive_indicator_energy (1/3) (by norm_num)
        (derivCube i f) (derivCube_ternary i f)
    have hI : 0 ≤ I := inf_nn f i
    have hEu : E ≤ u*I := by
      apply le_of_not_gt; intro hh
      have := pow_lt_pow_left₀ hh (mul_nonneg hu hI) (by decide : 4 ≠ 0)
      rw [mul_pow] at this
      nlinarith only [he, this, mul_le_mul_of_nonneg_right (hm i hiJ) (pow_nonneg hI 4)]
    calc
      _ ≤ 3^t * E := by
        unfold E; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro S _
        by_cases h : i ∈ S ∧ S.card ≤ t
        · simp only [w, ite_eq_left h, fourierCoeff_derivCube, ite_eq_left h.1, neg_sq, weight,
            one_div, inv_pow, ← mul_assoc]
          apply le_mul_of_one_le_left (sq_nonneg _)
          rw [← div_eq_mul_inv, one_le_div₀ (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) h.2
        · simp only [w, ite_eq_right h]; positivity
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hEu (show 0 ≤ (3:ℝ)^t by positivity)
  calc
    _ ≤ ∑ S : Finset (Fin n), ∑ i ∈ J, w i S := by
      apply Finset.sum_le_sum; intro S _
      by_cases h : (∃ i ∈ J, i ∈ S) ∧ S.card ≤ t
      · obtain ⟨i, hiJ, hiS⟩ := h.1
        rw [ite_eq_left h]
        calc
          weight f S = w i S := (ite_eq_left (And.intro hiS h.2)).symm
          _ ≤ _ := Finset.single_le_sum (f := fun j => w j S)
            (fun j _ => by simp [w, weight]; positivity) hiJ
      · rw [ite_eq_right h]; exact Finset.sum_nonneg fun i _ => by simp [w, weight]; positivity
    _ = ∑ i ∈ J, ∑ S, w i S := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hiJ => hi i hiJ

private theorem low_bound (t : ℕ) (f : Cube n → Bool) {u : ℝ} (hu : 0 ≤ u)
    (hm : ∀ i, influence (boolToSign f) i ≤ u^4) :
    lowWeight t f ≤ 3^t * u * averageSensitivity (boolToSign f) := by
  have he (S : Finset (Fin n)) : (∃ i ∈ (Finset.univ : Finset (Fin n)), i ∈ S) ↔ S.Nonempty := by
    simp [Finset.Nonempty]
  simpa only [he, lowWeight, averageSensitivity_eq_sum_influence] using
    restricted_low_bound t f Finset.univ hu (fun i _ => hm i)

theorem kkl_fourier_level_bound (t : ℕ) (f : Cube n → Bool) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, influence (boolToSign f) i ≤ M) :
    lowWeight t f ^ 4 ≤ 3^(4*t) * M * averageSensitivity (boolToSign f)^4 := by
  let u := Real.sqrt (Real.sqrt M)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have he : u^4 = M := by
    rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hM]
  have h := low_bound t f hu (he ▸ hm)
  have hn : 0 ≤ lowWeight t f := Finset.sum_nonneg fun S _ => by split <;> simp [weight, sq_nonneg]
  simpa [mul_pow, ← pow_mul, Nat.mul_comm t 4, he] using pow_le_pow_left₀ hn h 4

private theorem var_le_low_add (f : Cube n → Bool) {t : ℕ} (ht : 0 < t) :
    boolVar f ≤ lowWeight t f + averageSensitivity (boolToSign f) / t := by
  rw [boolVar, lowWeight, total_weight, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro S _
  have hw : 0 ≤ weight f S := sq_nonneg _
  split_ifs with h h'
  all_goals try first | positivity | (simp_all; positivity)
  have hs : (t : ℝ) ≤ S.card := by exact_mod_cast (show t ≤ S.card by grind)
  rw [zero_add, le_div_iff₀ (by exact_mod_cast ht)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hs hw

private theorem var_bounds (f : Cube n → Bool) : 0 ≤ boolVar f ∧ boolVar f ≤ 1 ∧
    boolVar f ≤ averageSensitivity (boolToSign f) := by
  refine ⟨Finset.sum_nonneg fun S _ => by split <;> simp [weight, sq_nonneg], ?_, ?_⟩
  · rw [← bool_parseval f]; apply Finset.sum_le_sum; intro S _; split <;> simp [weight, sq_nonneg]
  · rw [total_weight]; apply Finset.sum_le_sum; intro S _; split
    · apply le_mul_of_one_le_left (sq_nonneg _); exact_mod_cast Finset.card_pos.mpr ‹S.Nonempty›
    · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- In the positive-variance case, choosing t = ⌈2 I / Var⌉ puts at least half
the variance on degrees ≤ t. Applying the level bound and taking logs gives KKL. -/
theorem kkl_total_influence_or_large_coord (f : Cube n → Bool) {M : ℝ} (hM : 0 < M)
    (hm : ∀ i, influence (boolToSign f) i ≤ M) :
    boolVar f * Real.log (1/M) ≤ 32 * averageSensitivity (boolToSign f) := by
  let V := boolVar f
  let I := averageSensitivity (boolToSign f)
  change V * _ ≤ 32 * I
  obtain ⟨hv0, _, hvI⟩ := var_bounds f
  change 0 ≤ V at hv0
  change V ≤ I at hvI
  rcases hv0.eq_or_lt with hz|hv
  · rw [← hz, zero_mul]; linarith
  let r := I/V
  have hr : 1 ≤ r := (one_le_div₀ hv).mpr hvI
  have hrV : r*V = I := div_mul_cancel₀ _ hv.ne'
  let t := ⌈2*r⌉₊
  have ht : 2*r ≤ (t : ℝ) := Nat.le_ceil _
  have ht' : (t : ℝ) < 2*r+1 := Nat.ceil_lt_add_one (by linarith)
  have ht0 : 0 < t := by exact_mod_cast (show (0 : ℝ) < t by linarith)
  let u := Real.sqrt (Real.sqrt M)
  have hu : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 hM)
  have hu4 : u^4 = M := by
    rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hM.le]
  have hlo := low_bound t f hu.le (hu4 ▸ hm)
  have htail := var_le_low_add f ht0
  change V ≤ lowWeight t f + I / t at htail
  change lowWeight t f ≤ 3^t*u*I at hlo
  have half : I/(t:ℝ) ≤ V/2 := (div_le_iff₀ (by exact_mod_cast ht0)).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right ht hv.le])
  have h1 : 1 ≤ (3:ℝ)^t * u * (2*r) := by
    apply le_of_mul_le_mul_right _ hv
    nlinarith only [htail, half, hlo, congrArg (fun z => 3^t*u*z) hrV]
  have hlog := Real.log_nonneg h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hu.ne',
    Real.log_pow] at hlog
  have hlogu : Real.log M = 4 * Real.log u := by rw [← hu4, Real.log_pow]; norm_num
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 2*r by linarith)
  rw [one_div, Real.log_inv]
  have haux : -Real.log M ≤ 32*r := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg t)]
  nlinarith [mul_le_mul_of_nonneg_right haux hv.le]

theorem kkl_max_influence_lower (hn : 2 ≤ n) (f : Cube n → Bool) :
    ∃ i, (1/64 : ℝ) * boolVar f * (Real.log n / n) ≤ influence (boolToSign f) i := by
  have nn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast nn
  have : Nonempty (Fin n) := ⟨⟨0, nn⟩⟩
  obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ (influence (boolToSign f)) Finset.univ_nonempty
  let M := influence (boolToSign f) i
  have hm' (j) : influence (boolToSign f) j ≤ M := hm j (Finset.mem_univ j)
  have hs : averageSensitivity (boolToSign f) ≤ n*M := by
    rw [averageSensitivity_eq_sum_influence]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hm' j)
  obtain ⟨hv,hv1,hvI⟩ := var_bounds f
  have hm0 : 0 ≤ M := inf_nn f i
  refine ⟨i, ?_⟩
  change _ ≤ M
  rw [← mul_div_assoc, div_le_iff₀ hn']
  rcases hm0.eq_or_lt with hz|hp
  · rw [← hz, mul_zero] at hs
    have he : boolVar f = 0 := by linarith
    simp [he, ← hz]
  let s := Real.sqrt n
  have hsp : 0 < s := Real.sqrt_pos.2 hn'
  have hs2 : s^2 = n := Real.sq_sqrt hn'.le
  have hlogs : Real.log n = 2 * Real.log s := by rw [← hs2, Real.log_pow]; norm_num
  by_cases h : s*M ≤ 1
  · have hlog : Real.log s ≤ Real.log (1/M) := Real.log_le_log hsp ((le_div_iff₀ hp).mpr h)
    have hk := kkl_total_influence_or_large_coord f hp hm'
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log n ≤ 2*Real.log (1/M) by linarith) hv]
  · have hln := Real.log_le_sub_one_of_pos hsp
    have hV := mul_le_mul_of_nonneg_right hv1 (Real.log_natCast_nonneg n)
    nlinarith only [hV, hln, hlogs, mul_lt_mul_of_pos_left (lt_of_not_ge h) hsp,
      congrArg (fun a => a*M) hs2, hsp]

theorem fourier_degree_tail (f : Cube n → Bool) {t : ℕ} (ht : 0 < t) :
    boolVar f - lowWeight t f ≤ averageSensitivity (boolToSign f) / t := by
  linarith [var_le_low_add f ht]

theorem secp256k1_isValidSecpX_kkl_max_influence :
    ∃ i, (1/64 : ℝ) * boolVar MAJ3SpectralPush.isValidSecpXBool * (Real.log 256 / 256) ≤
      influence (boolToSign MAJ3SpectralPush.isValidSecpXBool) i :=
  kkl_max_influence_lower (by decide : 2 ≤ 256) _

theorem influence_sign_conventions (f : Cube n → Bool) (i) :
    influence (boolToSign f) i = influence (boolSign ∘ f) i := by
  unfold influence sensitiveVertices
  congr 3
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  unfold boolToSign
  cases f x <;> cases f (flip i x) <;> norm_num [GoldreichLevin.boolSign, boolSign]

theorem secp256k1_sign_bit_kkl_and_variance (f : Cube 257 → Bool)
    (hf : ∀ k ∈ Finset.Icc 1 (Secp256k1.n-1), f (AC0Floor.encodeCompressedSecp k) = decide (k%2=1)) :
    (499999 : ℝ)/1000000 < influence (boolToSign f) ⟨256, by decide⟩ ∧
    ∃ i, (1/64 : ℝ) * boolVar f * (Real.log 257 / 257) ≤ influence (boolToSign f) i := by
  exact ⟨(influence_sign_conventions f _).symm ▸ secp256k1_sign_bit_influence_gt f hf,
    kkl_max_influence_lower (by decide : 2 ≤ 257) f⟩

private theorem linearFn_xor (S : Finset (Fin n)) (x y : Cube n) :
    linearFn S (GoldreichLevin.vecXor x y) = xor (linearFn S x) (linearFn S y) :=
  GoldreichLevin.innerProdMod2_xor_right _ _ _

private theorem distance_card (f : Cube n → Bool) (S : Finset (Fin n)) :
    linearDistance f S = ((Finset.univ.filter fun x => f x ≠ linearFn S x).card : ℝ) / 2^n := by
  simp only [linearDistance, expCube, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  congr 1; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp_all

private theorem count_witnesses {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (P : α → Prop) [DecidablePred P] (e : Fin k → α) (hi : Function.Injective e)
    (he : ∀ i, P (e i)) : k ≤ (Finset.univ.filter P).card := by
  have sub : Finset.univ.image e ⊆ Finset.univ.filter P := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he i⟩
  simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card sub

set_option maxRecDepth 4096 in
open CircuitDefs MAJ3SpectralPush in
/-- A parity has constant derivative along bit zero. For either derivative value,
five disjoint concrete edges have the opposite derivative for curve membership. -/
private theorem validX_distance (S : Finset (Fin 256)) :
    5 / (2:ℝ)^256 ≤ linearDistance isValidSecpXBool S := by
  classical
  let d := linearFn S (encodeNat 256 1)
  let base (b : Bool) : Fin 5 → ℕ := if b then ![2,10,12,18,28] else ![0,4,6,8,14]
  have cert : ∀ b i, let z := base b i
      z < 30 ∧ z ^^^ 1 = z+1 ∧ z%2=0 ∧
      xor (isValidSecpXNat z) (isValidSecpXNat (z+1)) ≠ b := by decide +kernel
  have inj : ∀ b, Function.Injective (base b) := by
    intro b i j; revert b i j; decide +kernel
  have bad (i : Fin 5) : ∃ z, (z=base d i ∨ z=base d i+1) ∧
      isValidSecpXBool (encodeNat 256 z) ≠ linearFn S (encodeNat 256 z) := by
    let z := base d i
    obtain ⟨hz,hxor,_,hbad⟩ := cert d i
    change z < 30 at hz
    have henc : encodeNat 256 (z+1) = GoldreichLevin.vecXor (encodeNat 256 z) (encodeNat 256 1) := by
      rw [← hxor]; funext j; exact Nat.testBit_xor ..
    by_contra! h
    have h0 := h z (Or.inl rfl)
    have h1 := h (z+1) (Or.inr rfl)
    unfold isValidSecpXBool at h0 h1
    rw [decodeNat_encodeNat _ _ (by omega)] at h0 h1
    rw [henc, linearFn_xor] at h1
    apply hbad
    change xor (isValidSecpXNat z) (isValidSecpXNat (z+1)) = d
    rw [h0, h1]; simp [d]
  choose z hz he using bad
  let enc (i) := encodeNat 256 (z i)
  have hlt (i) : z i < 2^256 := by
    have hh := (cert d i).1; rcases hz i with h|h <;> omega
  have henc : Function.Injective enc := by
    intro i j h
    have hh := congrArg decodeNat h
    simp only [enc, decodeNat_encodeNat _ _ (hlt _)] at hh
    apply inj d
    have hi := (cert d i).2.2.1
    have hj := (cert d j).2.2.1
    rcases hz i with h|h <;> rcases hz j with h'|h' <;> omega
  have hc := count_witnesses (fun x => isValidSecpXBool x ≠ linearFn S x) enc henc he
  rw [distance_card]; gcongr; exact_mod_cast hc

theorem secp256k1_isValidSecpX_blr_bound :
    blrAcceptProb MAJ3SpectralPush.isValidSecpXBool ≤ 1 - 5/(2:ℝ)^256 := by
  obtain ⟨S,h⟩ := blr_soundness_linear_distance MAJ3SpectralPush.isValidSecpXBool
    (ε := 1 - blrAcceptProb _) (by linarith)
  linarith [validX_distance S]

theorem secp256k1_isValidSecpX_blr_strictly_lt_one : blrAcceptProb MAJ3SpectralPush.isValidSecpXBool < 1 :=
  secp256k1_isValidSecpX_blr_bound.trans_lt (by norm_num)

theorem secp256k1_isValidSecpX_not_linear (S : Finset (Fin 256)) :
    MAJ3SpectralPush.isValidSecpXBool ≠ linearFn S := by
  intro h
  have hd := validX_distance S
  rw [h] at hd; norm_num [linearDistance, mean_const] at hd

private theorem blr_lt_one_of_nonlinear (f : Cube n → Bool) (h : ∀ S, f ≠ linearFn S) :
    blrAcceptProb f < 1 := by
  by_contra! hh
  obtain ⟨S,hS⟩ := blr_soundness_linear_distance f (ε := 0) (by simpa using hh)
  rw [distance_card, div_le_iff₀ (by positivity), zero_mul] at hS
  have hn : (Finset.univ.filter fun x => f x ≠ linearFn S x).card = 0 := by exact_mod_cast le_antisymm hS (by positivity)
  apply h S; funext x
  by_contra hne
  have hx : x ∈ Finset.univ.filter (fun y => f y ≠ linearFn S y) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
  rw [Finset.card_eq_zero.mp hn] at hx
  exact Finset.notMem_empty _ hx

open AC0Floor PTFFloor
private theorem even_y_label (S : Finset (Fin 257))
    (h : ∀ k ∈ Finset.Icc 1 (Secp256k1.n-1), linearFn S (encodeCompressedSecp k) = decide (k%2=1))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (Secp256k1.n-1)) :
    linearFn S (snoc (compressedXBits k) false) = !(signFlipLabel k) := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hk
  have hkn : k < Secp256k1.n := by omega
  have hneg := h (Secp256k1.n-k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hpos := h k hk
  rw [PTFFloor.encodeCompressedSecp_eq_snoc] at hpos hneg
  rw [compressedXBits_neg h1 hkn, compressedSignBit_neg h1 hkn, secp256k1_lsb_negation_flip h1 hkn] at hneg
  cases hb : compressedSignBit k <;> simp_all [signFlipLabel, snoc]

/-- The final bit of a packed row is its affine constant. Evaluate the parity
on the low bits at even public-key y-parity, then add the affine constant. -/
private def rowParity (S : Finset (Fin 257)) (r : ℕ) : Bool :=
  xor (linearFn S (snoc (CircuitDefs.encodeNat 256 r) false)) (r.testBit 256)

private theorem rowParity_xor (S : Finset (Fin 257)) (r v : ℕ) :
    rowParity S (r ^^^ v) = xor (rowParity S r) (rowParity S v) := by
  have hx : snoc (CircuitDefs.encodeNat 256 (r ^^^ v)) false =
      GoldreichLevin.vecXor (snoc (CircuitDefs.encodeNat 256 r) false)
        (snoc (CircuitDefs.encodeNat 256 v) false) := by
    funext j; cases j using Fin.lastCases with
    | last => rfl
    | cast i => simp only [snoc, GoldreichLevin.vecXor, Fin.snoc_castSucc, CircuitDefs.encodeNat, Nat.testBit_xor]
  simp only [rowParity, hx, linearFn_xor, Nat.testBit_xor, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

open MAJ3SpectralPush in
private theorem rowParity_selected (S : Finset (Fin 257)) (xs : List ℕ)
    (h : ∀ r ∈ xs, rowParity S r = false) (m acc : ℕ) :
    rowParity S (xorMaskList m xs acc) = rowParity S acc := by
  induction xs generalizing m acc with
  | nil => rfl
  | cons x xs ih =>
    rw [xorMaskList]
    rw [ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    split <;> simp [rowParity_xor, h x (List.mem_cons_self ..)]

open MAJ3SpectralPush in
/-- The certified negative-label rows span the last affine basis vector over GF(2).
An exact parity would vanish on all these augmented rows but flip on that vector. -/
theorem secp256k1_lsb_no_linear_on_valid_points (S : Finset (Fin 257)) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n-1), linearFn S (encodeCompressedSecp k) = decide (k%2=1) := by
  intro h
  have hvalid := checkB3Stream_sound false chain176 1 negBasis257 (by decide)
    (by rw [chain176_length]) chain176_spec negBasis257_valid
  have rows (r) (hr : r ∈ negRows257) : rowParity S r = false := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨k,hk,hl,hbits⟩ := hvalid e he
    have hx : CircuitDefs.encodeNat 256 (e.2.2 ||| 2^256) = compressedXBits k := by
      funext j; rw [hbits]; simp only [CircuitDefs.encodeNat, Nat.testBit_or, Nat.testBit_two_pow,
        decide_eq_false (show 256 ≠ j.val by omega), Bool.or_false]
    unfold rowParity
    change CircuitDefs.encodeNat 256 (Nat.lor e.2.2 (2^256)) = _ at hx
    rw [hx, even_y_label S h hk, hl]
    change xor (!false) ((e.2.2 ||| 2^256).testBit 256) = false
    rw [Nat.testBit_or, Nat.testBit_two_pow]; simp
  obtain ⟨m,hm⟩ := checkGF2InvAux_sound negRows257 negInvB257 0
    (by simpa using negGF2_ok) 256 (by rw [negInvB257_len]; decide)
  have he := rowParity_selected S negRows257 rows m 0
  rw [hm] at he
  have hz : CircuitDefs.encodeNat 256 (2^256) = CircuitDefs.encodeNat 256 0 := by
    funext i; simp only [CircuitDefs.encodeNat, Nat.testBit_two_pow, Nat.zero_testBit, decide_eq_false (show 256 ≠ i.val by omega)]
  change rowParity S (2^256) = rowParity S 0 at he
  simp only [rowParity, hz, Nat.testBit_two_pow, decide_true, Nat.zero_testBit, Bool.xor_true, Bool.xor_false] at he
  exact (Bool.not_eq_self _).mp he

theorem secp256k1_lsb_blr_nonlinearity (f : Cube 257 → Bool)
    (h : ∀ k ∈ Finset.Icc 1 (Secp256k1.n-1), f (encodeCompressedSecp k) = decide (k%2=1)) :
    blrAcceptProb f < 1 := by
  apply blr_lt_one_of_nonlinear; intro S he
  exact secp256k1_lsb_no_linear_on_valid_points S (he ▸ h)

/-- Squared form of the small-set energy bound, with exponent 3/2 after taking roots. -/
theorem hypercontractive_indicator_energy_sq (ρ : ℝ) (hρ : ρ^2 ≤ 1/3)
    (g : Cube n → ℝ) (hg : ∀ x, g x^3 = g x) :
    (∑ S, ρ^(2*S.card) * fourierCoeff g S^2)^2 ≤ (expCube fun x => g x^2)^3 := by
  let h := noiseOp ρ g
  let E := expCube fun x => h x^2
  let δ := expCube fun x => g x^2
  have he : E = ∑ S, ρ^(2*S.card) * fourierCoeff g S^2 := by
    simp only [E, parseval, h, noiseOp, fourierCoeff_synthesis, mul_pow, ← pow_mul, Nat.mul_comm 2]
  have he' : (expCube fun x => g x * noiseOp ρ h x) = E := by
    rw [he]; simp only [noiseOp, pairing, h, fourierCoeff_synthesis, two_mul, pow_add]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hh := hypercontractive_l43_dual ρ hρ g h hg
  rw [he'] at hh
  have hh' : E^4 ≤ δ^3 * E^2 := hh
  rw [← he]; change E^2 ≤ δ^3
  by_cases hz : E=0
  · simp [hz, δ, pow_nonneg (mean_nonneg fun x => sq_nonneg (g x)) 3]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  nlinarith only [hh']

/-- Bonami's fourth moment bound for the real polynomial score of any PTF. -/
theorem polynomial_score_l4_le {d : ℕ} (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    expCube (fun x => polynomialValue p x ^ 4) ≤ 9^d * (expCube fun x => polynomialValue p x^2)^2 := by
  apply bonami_degree_l4_le; intro S hs
  have h := sum_mul_eq_zero_of_fourier_separated (polynomialValue_mem_fourierSpace hd)
    (walshChar_mem_fourierSpaceFrom (le_refl S.card)) hs
  have he : (∑ x : Cube n, polynomialValue p x * realWalsh S x) = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, realWalsh, Complex.ofReal_prod,
      PTFSensitivityFloor.walshChar, Complex.ofReal_zero] using h
  simp [fourierCoeff_eq_signed_real, PTFSensitivityFloor.fourierCoeff, he]

/-- Uniform fourth-moment tail for a real score on compressed Bitcoin keys. -/
theorem secp256k1_ptf_score_tail (p : MvPolynomial (Fin 257) ℝ) (a : ℝ) (ha : 0 ≤ a) :
    a^4 * expCube (fun x => if a ≤ |polynomialValue p x| then 1 else 0) ≤
      9^p.totalDegree * (expCube fun x => polynomialValue p x^2)^2 := by
  apply le_trans _ (polynomial_score_l4_le p le_rfl)
  rw [← mean_scale]; apply mean_mono; intro x
  split_ifs with hx
  · simpa only [mul_one, (show Even 4 from ⟨2,rfl⟩).pow_abs] using pow_le_pow_left₀ ha hx 4
  · rw [mul_zero]; positivity

theorem secp256k1_tc0_noise_tail (C : RangeAvoidance.TC0Circuit 257 2) (ρ a : ℝ)
    (hρ : ρ^2 ≤ 1/3) (ha : 0 ≤ a) :
    a^4 * expCube (fun x => if a ≤ |noiseOp ρ (boolToSign C.eval) x| then 1 else 0) ≤ 1 := by
  have h := bonami_beckner_2_4 ρ hρ (boolToSign C.eval)
  rw [parseval, bool_parseval, one_pow] at h
  apply le_trans _ h
  rw [← mean_scale]; apply mean_mono; intro x
  split_ifs with hx
  · simpa only [mul_one, (show Even 4 from ⟨2,rfl⟩).pow_abs] using pow_le_pow_left₀ ha hx 4
  · rw [mul_zero]; positivity

def trueDensity (f : Cube n → Bool) := expCube (fun x => if f x then 1 else 0)

theorem boolVar_eq_four_mul_density (f : Cube n → Bool) :
    boolVar f = 4 * trueDensity f * (1-trueDensity f) := by
  have hmean : fourierCoeff (boolToSign f) ∅ = 1 - 2 * trueDensity f := by
    have he (x : Cube n) : boolToSign f x * chi ∅ x = 1 + (-2)*(if f x then 1 else 0) := by
      rw [chi_bridge]; cases h : f x <;> norm_num [realWalsh, boolToSign, h, GoldreichLevin.boolSign]
    simp only [fourierCoeff, he, mean_add, mean_const, mean_scale, trueDensity]; ring
  have hsplit : boolVar f + weight f ∅ = 1 := by
    rw [← bool_parseval f]
    have hz : weight f ∅ = ∑ S : Finset (Fin n), if S=∅ then weight f S else 0 := by simp
    rw [boolVar, hz, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _
    by_cases he : S=∅ <;> simp [he, Finset.nonempty_iff_ne_empty, weight]
  unfold weight at hsplit
  rw [hmean] at hsplit; nlinarith

theorem balanced_kkl {f : Cube n → Bool} (hn : 2 ≤ n) (hf : trueDensity f = 1/2) :
    ∃ i, Real.log n / (64 * n) ≤ influence (boolToSign f) i := by
  obtain ⟨i,hi⟩ := kkl_max_influence_lower hn f
  rw [boolVar_eq_four_mul_density, hf] at hi
  exact ⟨i, by convert hi using 1; ring⟩

/-- Retaining coordinates of influence greater than u⁴ leaves at most
(3ᵗ u + 1/t) I Fourier mass outside their generated subcube. -/
theorem friedgut_fourier_concentration (t : ℕ) (ht : 0 < t) (f : Cube n → Bool)
    {u : ℝ} (hu : 0 < u) :
    ∃ H : Finset (Fin n), H.card * u^4 ≤ averageSensitivity (boolToSign f) ∧
      (∑ S : Finset (Fin n), if S ⊆ H then 0 else weight f S) ≤
        3^t * u * averageSensitivity (boolToSign f) + averageSensitivity (boolToSign f)/t := by
  let H := Finset.univ.filter fun i => u^4 < influence (boolToSign f) i
  let J := Finset.univ.filter fun i => influence (boolToSign f) i ≤ u^4
  have partialI (K : Finset (Fin n)) : (∑ i ∈ K, influence (boolToSign f) i) ≤
      averageSensitivity (boolToSign f) := by
    rw [averageSensitivity_eq_sum_influence]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => inf_nn f i
  refine ⟨H, ?_, ?_⟩
  · apply le_trans _ (partialI H)
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
      (fun i (hi : i ∈ H) => (Finset.mem_filter.mp hi).2.le)
  have h := restricted_low_bound t f J hu.le (fun i hi => (Finset.mem_filter.mp hi).2)
  apply le_trans _ (add_le_add (h.trans (mul_le_mul_of_nonneg_left (partialI J) (by positivity))) (le_refl _))
  rw [total_weight, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro S _
  have hw : 0 ≤ weight f S := sq_nonneg _
  have hp : 0 ≤ S.card * weight f S / (t:ℝ) := by positivity
  by_cases hs : S ⊆ H
  · rw [ite_eq_left hs]; split <;> linarith
  rw [ite_eq_right hs]
  obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hs
  have hiJ : i ∈ J := by simpa [H,J] using hn
  by_cases hd : S.card ≤ t
  · rw [ite_eq_left ⟨⟨i,hiJ,hi⟩,hd⟩]; linarith
  · rw [ite_eq_right (fun hc => hd hc.2), zero_add, le_div_iff₀ (by exact_mod_cast ht)]
    have hle : (t : ℝ) ≤ S.card := by exact_mod_cast (lt_of_not_ge hd).le
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hle hw

theorem hypercontractive_small_set_energy (ρ : ℝ) (hρ : ρ^2 ≤ 1/3)
    (g : Cube n → ℝ) (hg : ∀ x, g x^3 = g x) :
    (∑ S, ρ^(2*S.card) * fourierCoeff g S^2) ≤ (expCube fun x => g x^2) ^ (3/2 : ℝ) := by
  have h := hypercontractive_indicator_energy_sq ρ hρ g hg
  have hδ : 0 ≤ expCube (fun x => g x^2) := mean_nonneg fun _ => sq_nonneg _
  have hroot := (Real.le_sqrt_of_sq_le h)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hδ] at hroot
  convert hroot using 1; norm_num

theorem blrAcceptProb_eq_pair_count (f : Cube n → Bool) :
    blrAcceptProb f = (1/(4:ℝ)^n) * ∑ x, ∑ y,
      if xor (f x) (f y) = f (GoldreichLevin.vecXor x y) then 1 else 0 := by
  simp only [blrAcceptProb, expCube, ← Finset.sum_div, div_div,
    ← mul_pow, show (2:ℝ)*2 = 4 by norm_num]; ring

theorem influence_le_boolVar (f : Cube n → Bool) (i : Fin n) :
    influence (boolToSign f) i ≤ boolVar f := by
  rw [← derivCube_energy, parseval, boolVar]
  apply Finset.sum_le_sum; intro S _
  rw [fourierCoeff_derivCube]
  by_cases hi : i ∈ S
  · simp [hi, show S.Nonempty from ⟨i,hi⟩, weight]
  · simp [hi]; split <;> simp [weight, sq_nonneg]

theorem secp256k1_lsb_variance_lower (f : Cube 257 → Bool)
    (hf : ∀ k ∈ Finset.Icc 1 (Secp256k1.n-1), f (encodeCompressedSecp k) = decide (k%2=1)) :
    (499999 : ℝ)/1000000 < boolVar f :=
  (secp256k1_sign_bit_kkl_and_variance f hf).1.trans_le (influence_le_boolVar f _)

/-- The gate-count spectral tail and the fourth-moment noise tail hold for the
same approximating circuit, independently of the target labels. -/
theorem secp256k1_tc0_spectral_bounds (C : RangeAvoidance.TC0Circuit 257 2)
    {t : ℕ} (ht : 1 ≤ t) (ρ a : ℝ) (hρ : ρ^2 ≤ 1/3) (ha : 0 ≤ a) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 257) => t ≤ S.card),
      (PTFSensitivityFloor.fourierCoeff (boolSign ∘ C.eval) S)^2) ≤
      32 * (MAJ3SpectralPush.tc0Depth2HiddenWidth C : ℝ) / Real.sqrt t ∧
    a^4 * expCube (fun x => if a ≤ |noiseOp ρ (boolToSign C.eval) x| then 1 else 0) ≤ 1 :=
  ⟨MAJ3SpectralPush.tc0_depth2_high_degree_fourier_weight_le ht C,
    secp256k1_tc0_noise_tail C ρ a hρ ha⟩

end RhoFloor.BooleanFourierFloor
