module

public import RhoFloor.Frontier.Track74Walsh

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

open scoped BigOperators

variable {n d : ℕ} {S T R : Type} [Fintype S] [Fintype T] [Fintype R]
  {X : S → Cube n} {Y : T → Cube n} {δ ε : ℝ}

def Fools (X : S → Cube n) (d : ℕ) (ε : ℝ) :=
  ∀ p : Cube n → F, Deg d p → |(𝔼 s, sign (p (X s))) - 𝔼 x, sign (p x)| ≤ ε

/-- Only additive tests are required. A nonzero additive test has uniform mean zero. -/
def Biased (X : S → Cube n) (δ : ℝ) :=
  ∀ p : Cube n → F, (∀ x y, p (x+y) = p x + p y) → p ≠ 0 →
    |𝔼 s, sign (p (X s))| ≤ δ

theorem Biased.base [Nonempty S] (hb : Biased X δ) (hδ : 0 ≤ δ) : Fools X 1 δ := by
  intro p hp
  let l := fun x => p x + p 0
  have hl : ∀ x y, l (x+y) = l x + l y := by
    intro x y
    have he := hp y x 0
    simp only [diff,zero_add] at he
    unfold l
    rw [add_add_add_comm,twice,add_zero]
    exact add_right_cancel (b := p x) (by
      rw [add_right_comm, he, cancel, add_comm (p x) (p y), cancel])
  by_cases h : l = 0
  · have e (x) : p x = p 0 := add_right_cancel ((congrFun h x).trans (twice (p 0)).symm)
    simpa [e] using hδ
  obtain ⟨u,hu⟩ := Function.ne_iff.mp h
  have hu' : l u = 1 := (bit _).resolve_left hu
  have hz := shift_mean (fun x => sign (l x)) u
  simp only [hl, hu', sign_add, sign_one, ← expect_mul] at hz
  have h0 : (𝔼 x, sign (l x)) = 0 := by linarith
  have hh := hb l hl h
  simp only [l,sign_add, ← expect_mul] at hh h0
  rcases bit (p 0) with h1|h1 <;> simp [h1] at hh h0 <;> simpa [h0] using hh

def smooth (X : S → Cube n) (g : Cube n → ℝ) (y : Cube n) := 𝔼 s, g (y + X s)

theorem smooth_hat (X : S → Cube n) (g : Cube n → ℝ) (a : Cube n) :
    hat (smooth X g) a = hat g a * 𝔼 s, chi a (X s) := by
  unfold hat smooth
  rw [mul_expect]
  simp_rw [expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun s _ => ?_
  apply Fintype.expect_equiv (Equiv.addRight (X s))
  intro x
  change _ = g (x + X s) * chi a (x + X s) * chi a (X s)
  rw [chi_add, mul_assoc, mul_assoc, ← sq, show chi a (X s) ^ 2 = 1 from sign_sq _, mul_one]

theorem Biased.variance [Nonempty S] (hb : Biased X δ) (g : Cube n → ℝ)
    (hg : ∀ x, g x ^ 2 = 1) :
    (𝔼 y, smooth X g y ^ 2) ≤ (𝔼 x, g x)^2 + δ^2 := by
  rw [← parseval]
  calc
    _ ≤ ∑ a, ((if a = 0 then (𝔼 x, g x)^2 else 0) + hat g a ^ 2 * δ^2) := by
      refine sum_le_sum fun a _ => ?_
      rw [smooth_hat, mul_pow]
      split
      next h =>
        subst a
        simp only [chi_zero, Fintype.expect_const, one_pow, mul_one, hat]
        exact le_add_of_nonneg_right (by positivity)
      next h =>
        have hn : dot a ≠ 0 := by
          intro he
          have := chi_orthogonal h
          simp [chi,he] at this
        have hz := hb (dot a) (dot_add a) hn
        rw [zero_add]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hz.trans (le_abs_self _))) (sq_nonneg _)
    _ = _ := by simp [← sum_mul, sum_add_distrib, parseval, hg]

theorem mean_pair (X : S → Cube n) (Z : R → Cube n) (Y : T → Cube n) (p : Cube n → F) :
    (𝔼 t, smooth X (sign ∘ p) (Y t) * smooth Z (sign ∘ p) (Y t)) =
      𝔼 s, 𝔼 r, 𝔼 t, sign (p (Y t + X s) + p (Y t + Z r)) := by
  simp_rw [smooth,Fintype.expect_mul_expect, Function.comp_apply, ← sign_add]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm ..

theorem diff_degree {p : Cube n → F} (hp : Deg (d+1) p) (x z : Cube n) :
    Deg d (fun y => p (y+x) + p (y+z)) := by
  convert (hp (x+z)).shift z using 1
  funext y; rw [diff,add_comm x z, ← add_assoc,undo]

theorem abs_mean {f : S → ℝ} [Nonempty S] (h : ∀ s, |f s| ≤ ε) : |𝔼 s, f s| ≤ ε :=
  (abs_expect_le ..).trans (expect_le univ_nonempty fun s _ => h s)

theorem Fools.pair [Nonempty S] [Nonempty R] (hy : Fools Y d ε)
    (X : S → Cube n) (Z : R → Cube n) {p : Cube n → F} (hp : Deg (d+1) p) :
    |(𝔼 t, smooth X (sign ∘ p) (Y t) * smooth Z (sign ∘ p) (Y t)) -
      𝔼 y, smooth X (sign ∘ p) y * smooth Z (sign ∘ p) y| ≤ ε := by
  have he := mean_pair X Z id p
  simp only [id_eq] at he
  rw [mean_pair, he]
  rw [← expect_sub_distrib]
  apply abs_mean
  intro s
  rw [← expect_sub_distrib]
  apply abs_mean
  intro r
  exact hy (fun y => p (y+X s)+p (y+Z r)) (diff_degree hp (X s) (Z r))

theorem smooth_mean (X : S → Cube n) [Nonempty S] (g : Cube n → ℝ) :
    (𝔼 x, smooth X g x) = 𝔼 x, g x := by
  unfold smooth
  rw [expect_comm]
  simp_rw [shift_mean, Fintype.expect_const]

theorem uniform_smooth (g : Cube n → ℝ) (x : Cube n) : smooth id g x = 𝔼 y, g y := by
  simpa only [smooth,id_eq, add_comm x] using shift_mean g x

end RhoFloor.Track74
