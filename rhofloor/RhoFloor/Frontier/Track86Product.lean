module

public import RhoFloor.Frontier.Track86Gram
public import RhoFloor.Frontier.Track81Gram

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

open Track81

variable {A I Ω : Type} [DecidableEq A] [Fintype A]

def mass (p : A → ℚ) (x : Cube A) := ∏ i, if x i then p i else 1-p i

theorem factor (p : A → ℚ) (f : A → Bool → ℚ) :
    (∑ x : Cube A, mass p x * ∏ i, f i (x i)) =
      ∏ i, ((1-p i)*f i false + p i*f i true) := by
  let g (i : A) (b : Bool) := (if b then p i else 1-p i) * f i b
  simp only [mass,← prod_mul_distrib]
  change (∑ x : A → Bool, ∏ i, g i (x i)) = _
  rw [← Fintype.prod_sum g]
  apply prod_congr rfl
  intro i _
  simp [g,add_comm]

def independent (p : A → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : Law (Cube A) where
  e f := ∑ x, mass p x * f x
  const c := by
    have h := factor p (fun _ _ => 1)
    simp at h
    rw [← Finset.sum_mul,h,one_mul]
  add f g := by simp only [mul_add,sum_add_distrib]
  mul c f := by simp only [mul_left_comm (mass _ _) c, Finset.mul_sum]
  mono h := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun i _ => by
    split
    · exact (hp i).1
    exact sub_nonneg.mpr (hp i).2)

def center (p : A → ℚ) (i : A) (b : Bool) := sign b - (1-2*p i)

def chaos (p : A → ℚ) (s : Finset A) (x : Cube A) := ∏ i ∈ s, center p i (x i)

theorem chaos_pair (p : A → ℚ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s t : Finset A) :
    (independent p hp).e (fun x => chaos p s x * chaos p t x) =
      if s = t then ∏ i ∈ s, 4*p i*(1-p i) else 0 := by
  let f (s : Finset A) (i : A) (b : Bool) := if i ∈ s then center p i b else 1
  have e (x : Cube A) (s : Finset A) : chaos p s x = ∏ i, f s i (x i) := by
    simp [f,chaos]
  have he : (independent p hp).e (fun x => chaos p s x * chaos p t x) =
      ∏ i, ((1-p i)*(f s i false*f t i false)+p i*(f s i true*f t i true)) := by
    simp only [independent,e,← prod_mul_distrib]
    exact factor p (fun i b => f s i b * f t i b)
  rw [he]
  split
  · rename_i h; subst t
    rw [← show univ.filter (fun i => i ∈ s) = s by ext; simp,prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp [f,h,center,sign]; ring
  rename_i h
  obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! k; exact h (Finset.ext k)
  apply prod_eq_zero (mem_univ i)
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht,f,center,sign] at hi ⊢ <;> ring

variable [Fintype I] [DecidableEq I]

theorem moment_ldl (d : Law Ω) (l : I → Vec I) (v : Vec I) (b z : Ω → Vec I)
    (ho : ∀ i j, d.e (fun x => b x i * b x j) = if i = j then v i else 0)
    (he : ∀ x i, z x i = l i ⬝ᵥ b x) (i j : I) :
    d.e (fun x => z x i * z x j) = ldl l v i j := by
  have e (x : Ω) : z x i * z x j =
      ∑ a, ∑ c, l i a*l j c*(b x a*b x c) := by
    rw [he,he,dotProduct,dotProduct,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    ring
  simp_rw [e]
  rw [d.sum univ (fun a x => ∑ c, l i a*l j c*(b x a*b x c)),ldl_entry,dotProduct]
  apply sum_congr rfl
  intro a _
  rw [d.sum univ (fun c x => l i a*l j c*(b x a*b x c))]
  simp only [d.mul,ho,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte,mulVec_diagonal]
  ring
