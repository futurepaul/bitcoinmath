module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import RhoFloor.Frontier.Track113Laws

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Finset Real
open scoped Classical

def average (p : ℝ) (f : List Bool → ℝ) (n : ℕ) :=
  Nat.rec (motive := fun _ => (List Bool → ℝ) → ℝ) (fun g => g [])
    (fun _ r g => (1-p)*r (fun x => g (false::x)) + p*r (fun x => g (true::x))) n f

theorem average_step (p : ℝ) (f : List Bool → ℝ) (n : ℕ) :
    average p f (n+1) = (1-p)*average p (fun xs => f (false::xs)) n +
      p*average p (fun xs => f (true::xs)) n := rfl

-- Uniform cube average, eliminated bit by bit. The two readers may change
-- with the coordinate and with the product under consideration.
def cubeMean (n : ℕ) (f : List Bool → ℝ) := average (1/2) f n

theorem mean_add (n : ℕ) (f g : List Bool → ℝ) :
    cubeMean n (fun x => f x + g x) = cubeMean n f + cubeMean n g := by
  unfold cubeMean
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [average_step,average_step,average_step,ih,ih]
    ring

theorem mean_scale (n : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    cubeMean n (fun x => c*f x) = c*cubeMean n f := by
  unfold cubeMean
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [average_step,average_step,ih,ih]; ring

theorem mean_step (n : ℕ) (f : List Bool → ℝ) :
    cubeMean (n+1) f = cubeMean n (fun x => (1/2)*(f (false::x) + f (true::x))) := by
  rw [mean_scale,mean_add]
  unfold cubeMean
  rw [average_step]
  ring

theorem mean_le (n : ℕ) (f g : List Bool → ℝ)
    (h : ∀ x, f x ≤ g x) : cubeMean n f ≤ cubeMean n g := by
  unfold cubeMean
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [average_step,average_step]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ fun _ => h _) (by norm_num))
      (mul_le_mul_of_nonneg_left (ih _ _ fun _ => h _) (by norm_num))

def rms (a b : ℝ) := √((1/2)*(a^2+b^2))

private theorem cauchy_bit (a b c d : ℝ) :
    1/2*(a*c+b*d) ≤ rms a b * rms c d := by
  unfold rms
  rw [← sqrt_mul (by positivity)]
  apply le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a*d-b*c)]

variable {I : Type} [Fintype I]

theorem two_readers (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (i j : I) (ne : i ≠ j)
    (fixed : ∀ k, k ≠ i → k ≠ j → a k = b k) :
    1/2*((∏ k, a k)+(∏ k, b k)) ≤ ∏ k, rms (a k) (b k) := by
  let s := (univ.erase i).erase j
  have expand (f : I → ℝ) : (∏ k, f k) = f i*f j*∏ k ∈ s, f k := by
    rw [← mul_prod_erase _ f (mem_univ i),
      ← mul_prod_erase (univ.erase i) f (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),mul_assoc]
  have same (k) (hk : k ∈ s) : a k = b k :=
    fixed k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  have h : (∏ k ∈ s, rms (a k) (b k)) = ∏ k ∈ s, a k := by
    refine prod_congr rfl fun k hk => ?_
    rw [← same k hk,rms,show (1/2:ℝ)*(a k^2+a k^2) = a k^2 by ring,sqrt_sq (ha k)]
  rw [expand a,expand b,expand (fun k => rms (a k) (b k)),h,← prod_congr rfl same,
    ← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cauchy_bit ..) (prod_nonneg fun k _ => ha k)

def ReadsTwice (n : ℕ) (f : I → List Bool → ℝ) :=
  ∀ l < n, ∃ i j, i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → ∀ x : List Bool,
    f k (x.set l false) = f k (x.set l true)

theorem read_twice (n : ℕ) (f : I → List Bool → ℝ)
    (pos : ∀ i x, 0 ≤ f i x) (reads : ReadsTwice n f) :
    cubeMean n (fun x => ∏ i, f i x) ≤ ∏ i, √(cubeMean n (fun x => f i x^2)) := by
  induction n generalizing f with
  | zero =>
    change (∏ i, f i []) ≤ ∏ i, √(f i []^2)
    exact le_of_eq (prod_congr rfl fun i _ => (sqrt_sq (pos i [])).symm)
  | succ n ih =>
    let g := fun i x => rms (f i (false::x)) (f i (true::x))
    have read : ReadsTwice n g := by
      intro l hl
      obtain ⟨i,j,ne,h⟩ := reads (l+1) (by omega)
      refine ⟨i,j,ne,fun k u v x => ?_⟩
      unfold g
      exact congrArg₂ rms (h k u v (false::x)) (h k u v (true::x))
    obtain ⟨i,j,ne,h⟩ := reads 0 (by omega)
    rw [mean_step]
    calc
      _ ≤ cubeMean n (fun x => ∏ k, g k x) := mean_le _ _ _ fun x =>
        two_readers _ _ (fun k => pos k (false::x)) i j ne
          (fun k u v => h k u v (false::x))
      _ ≤ _ := (ih g (fun _ _ => sqrt_nonneg _) read).trans_eq (by
        refine prod_congr rfl fun k _ => ?_
        rw [mean_step n (fun x => f k x^2)]
        congr 2
        funext x
        exact sq_sqrt (by positivity))

theorem split_fidelity (m h : ℕ) (f : I → List Bool → ℝ)
    (pos : ∀ i x, 0 ≤ f i x) (reads : ReadsTwice m f)
    (d : I → ℕ) (incidences : ∑ i, d i = m+h)
    (localMass : ∀ i, cubeMean m (fun x => f i x^2) ≤ 1/2^d i) :
    √(2^m) * cubeMean m (fun x => ∏ i, f i x) ≤ √(1/2^h) := by
  have h1 := (read_twice m f pos reads).trans (prod_le_prod₀
    (fun _ _ => sqrt_nonneg _) (fun i _ => sqrt_le_sqrt (localMass i)))
  apply (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg (2^m))).trans_eq
  rw [← sqrt_prod _ (fun _ _ => by positivity),← sqrt_mul (by positivity),
    prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum,incidences,pow_add]
  congr 1
  field_simp

end RhoFloor.Track113
