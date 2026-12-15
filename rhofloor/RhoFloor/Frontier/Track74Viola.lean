module

public import RhoFloor.Frontier.Track74Smoothing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open scoped BigOperators

variable {n d M : ℕ} {S T : Type} [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
  {X : S → Cube n} {Y : T → Cube n} {δ ε : ℝ}

/-- Cauchy-Schwarz, two applications of the difference bound, and centering. -/
theorem viola_square (hb : Biased X δ) (hy : Fools Y d ε) {p : Cube n → F}
    (hp : Deg (d+1) p) :
    ((𝔼 t, 𝔼 s, sign (p (Y t + X s))) - 𝔼 x, sign (p x))^2 ≤ δ^2 + 3*ε := by
  let g := sign ∘ p
  let f := smooth X g
  have cs : (𝔼 t, f (Y t))^2 ≤ 𝔼 t, f (Y t) * f (Y t) := by
    simpa [sq] using expect_mul_sq_le_sq_mul_sq univ (fun t => f (Y t)) (fun _ => (1:ℝ))
  have v : (𝔼 y, f y * f y) ≤ (𝔼 x, g x)^2 + δ^2 := by
    simpa only [sq] using hb.variance g (fun _ => sign_sq _)
  have a := (abs_le.mp (hy.pair X X hp)).2
  have b := (abs_le.mp (hy.pair X id hp)).1
  simp_rw [uniform_smooth, ← expect_mul, smooth_mean] at b
  change ((𝔼 t, f (Y t)) - 𝔼 x, g x)^2 ≤ _
  change (𝔼 t, f (Y t) * f (Y t)) - (𝔼 y, f y * f y) ≤ ε at a
  change -ε ≤ (𝔼 t, f (Y t)) * (𝔼 x, g x) - (𝔼 x, g x) * (𝔼 x, g x) at b
  linarith

omit [Nonempty S] [Nonempty T] in
theorem product_mean (f : S × T → ℝ) :
    (𝔼 u, f u) = 𝔼 s, 𝔼 t, f (s,t) := by
  simp_rw [expect_eq_sum_div_card,card_univ,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type, div_eq_mul_inv, ← sum_mul]
  rw [mul_inv_rev, ← mul_assoc]

omit [Fintype S] [Nonempty S] in
def copies (X : S → Cube n) (D : ℕ) (s : Fin D → S) := ∑ i, X (s i)

omit [Nonempty S] in
theorem copies_succ (X : S → Cube n) (d : ℕ) (g : Cube n → ℝ) :
    (𝔼 s, g (copies X (d+1) s)) = 𝔼 t, 𝔼 s, g (copies X d t + X s) := by
  rw [expect_comm (univ : Finset (Fin d → S)), ← product_mean (fun z : S × (Fin d → S) =>
    g (copies X d z.2 + X z.1))]
  symm
  apply Fintype.expect_equiv (Fin.consEquiv (n := d) (fun _ => S))
  rintro ⟨s,t⟩
  change g (copies X d t + X s) = g (copies X (d+1) (Fin.cons s t))
  simp [copies,Fin.sum_univ_succ,add_comm]

def rootError (δ : ℝ) (d : ℕ) := δ ^ (1 / (2:ℝ)^d)

theorem root_step (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (d : ℕ) :
    δ^2 + 3 * (4 * rootError δ d) ≤ (4 * rootError δ (d+1))^2 := by
  have he : rootError δ (d+1)^2 = rootError δ d := by
    unfold rootError
    rw [← Real.rpow_two, ← Real.rpow_mul h0, pow_succ]
    congr 1; field_simp
  have hl : δ^2 ≤ rootError δ d := by
    rw [← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_ge_of_imp h0 h1
    · rw [div_le_iff₀ (by positivity)]
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)]
    · intro _ h; norm_num at h
  rw [mul_pow, he]
  nlinarith

/-- D = d+1 independent draws. This also covers zero bias. -/
theorem viola (hb : Biased X δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (d : ℕ) :
    Fools (copies X (d+1)) (d+1) (4 * rootError δ d) := by
  induction d with
  | zero =>
    intro p hp
    rw [copies_succ X 0 (fun x => sign (p x))]
    simp only [copies, univ_eq_empty, sum_empty, zero_add, Fintype.expect_const]
    have h := hb.base h0 p hp
    simp only [rootError,pow_zero,div_one,Real.rpow_one]
    linarith
  | succ d ih =>
    intro p hp
    rw [copies_succ X (d+1) (fun x => sign (p x))]
    apply (sq_le_sq₀ (abs_nonneg _) (by unfold rootError; positivity)).mp
    rw [sq_abs]
    exact (viola_square hb ih hp).trans (root_step h0 h1 d)

def acceptance {A : Type} [Fintype A] (Y : A → Cube n) (f : Cube n → F) :=
  (1 - 𝔼 a, sign (f (Y a))) / 2

omit [Nonempty T] in
theorem walsh_error (hy : Fools Y d ε) (he : 0 ≤ ε)
    (G : Cube M → F) (P : Fin M → Cube n → F) (hp : ∀ i, Deg d (P i)) :
    |acceptance Y (composite G P) - acceptance id (composite G P)| ≤
      Real.sqrt (2^M) * ε / 2 := by
  let f := composite G P
  have hz : |(𝔼 t, sign (f (Y t))) - 𝔼 x, sign (f x)| ≤ Real.sqrt (2^M) * ε := by
    simp_rw [f, expansion, expect_sum_comm, ← mul_expect, ← sum_sub_distrib, ← mul_sub]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (spectral_norm G) he)
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy _ (parity_degree hp a)) (abs_nonneg _)
  change |(1 - 𝔼 t, sign (f (Y t))) / 2 - (1 - 𝔼 x, sign (f x)) / 2| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hz).2], by linarith [(abs_le.mp hz).1]⟩

theorem viola_capp (hb : Biased X δ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (G : Cube M → F) (P : Fin M → Cube n → F) (hp : ∀ i, Layer (Cube n) d (P i)) :
    |acceptance (copies X (2^d)) (composite G P) - acceptance id (composite G P)| ≤
      Real.sqrt (2^M) * (4 * rootError δ (2^d-1)) / 2 := by
  have h := viola hb h0 h1 (2^d-1)
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))] at h
  exact walsh_error h (by unfold rootError; positivity) G P (fun i => (hp i).degree)

end RhoFloor.Track74
