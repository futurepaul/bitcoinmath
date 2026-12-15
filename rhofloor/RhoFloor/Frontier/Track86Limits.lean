module

public import RhoFloor.Frontier.Track86Atlas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.List.Sort

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

open Track73.Atlas

/-- Genuine one-dimensional extremal instance with B = E = q and S = 1. -/
theorem scalar_schur (q c : ℚ) (hq : 0 < q) (hc : 0 ≤ c) (hm : 0 < 1+c*q-q) :
    ((1/(1+c*q-q) + 1/(1+c*q+q))/2 ≤ 1 ↔ (1-c^2)*q ≤ c) := by
  have hp : 0 < 1+c*q+q := by positivity
  field_simp
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ hq
    linarith only [h]
  intro h
  linarith only [mul_le_mul_of_nonneg_right h hq.le]

/-- For constant leverage the sharp two-endpoint threshold is four. -/
theorem constant_ceiling {a u c : ℝ} (ha : 0 < a) (hu : 0 < u) (hc : 0 < c)
    (h1 : (u+c)*(a/2 + 1/(2*a)) ≤ 1) (h3 : (u+c)*(a/2 + 9/(2*a)) ≤ 3) :
    4 ≤ (1-c^2)/(u*c) := by
  field_simp at h1 h3
  have h : (u+c)*(a^2+3) ≤ 3*a := by linarith only [h1,h3]
  have he : 4*(u+c)^2 ≤ 3 := by
    linarith only [mul_le_mul_of_nonneg_left h (add_nonneg hu.le hc.le),
      sq_nonneg (2*a*(u+c)-3)]
  rw [le_div_iff₀ (by positivity)]
  linarith only [he,sq_nonneg (3*c-2*(u+c))]

theorem constant_equality :
    let a := Real.sqrt 3
    let u := a/6
    let c := a/3
    0 < a ∧ 0 < u ∧ 0 < c ∧ c < 1 ∧
    (u+c)*(a/2 + 1/(2*a)) = 1 ∧ (u+c)*(a/2 + 9/(2*a)) = 3 ∧
    (1-c^2)/(u*c) = 4 := by
  intro a u c
  have hp : 0 < a := by unfold a; positivity
  have hs : a^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold u c
  refine ⟨hp,by positivity,by positivity,by nlinarith,?_,?_,?_⟩ <;>
    field_simp <;> nlinarith

/-- Sorting any trace budget from smallest to largest satisfies every greedy cap. -/
theorem greedy_tail (q : ℚ) (s : List ℚ) (h : ∀ a ∈ s, q ≤ a) :
    q ≤ (q+s.sum)/((s.length:ℚ)+1) := by
  rw [le_div_iff₀ (by positivity)]
  have ht : (s.map (fun _ => q)).sum ≤ s.sum := by
    simpa using
      (List.sum_le_sum (f := fun _ => q) (g := fun a => a) h)
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul] at ht
  linarith

def bentPoly : Poly (Fin 4) :=
  [(1,none,none),(1,none,some 2),(1,none,some 3),
   (1,some 0,none),(1,some 0,some 2),(1,some 0,some 3),
   (1,some 1,none),(1,some 1,some 2),(1,some 1,some 3)]

theorem bent_threshold : PTF 9 (table 0x7888) :=
  ⟨bentPoly,by decide +kernel,by decide +kernel⟩

theorem entry_denominator :
    (1:ℚ)/9 = (-1/3)*(-1/3) ∧ ¬∃ k : ℤ, (1:ℚ)/9 = k/12 := by
  refine ⟨by norm_num,?_⟩
  rintro ⟨k,h⟩
  have he : (3:ℚ)*k = 4 := by linarith
  have : 3*k = (4:ℤ) := by exact_mod_cast he
  omega

/-- Remaining scalar budget, with an exact decrement at every step. -/
def GreedyCap : ℚ → List ℚ → Prop
  | P, [] => 0 ≤ P
  | P, q::s => 0 ≤ q ∧ q ≤ P/((s.length:ℚ)+1) ∧ GreedyCap (P-q) s

theorem sorted_cap (P : ℚ) (s : List ℚ) (hn : ∀ q ∈ s, 0 ≤ q) (hb : s.sum ≤ P)
    (hs : s.Pairwise (· ≤ ·)) : GreedyCap P s := by
  induction s generalizing P with
  | nil => simpa [GreedyCap] using hb
  | cons q s ih =>
    rw [List.sum_cons] at hb
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hs
    exact ⟨hn q (by simp),(greedy_tail q s hh).trans (div_le_div_of_nonneg_right hb (by positivity)),
      ih (P-q) (fun r hr => hn r (by simp [hr])) (by linarith) ht⟩

/-- The two scalar relaxations have exactly the same permutation-invariant costs. -/
theorem greedy_cost (P : ℚ) (g : ℚ → ℚ) (s : List ℚ) :
    ((∀ q ∈ s, 0 ≤ q) ∧ s.sum ≤ P) ↔
      ∃ t : List ℚ, t.Perm s ∧ GreedyCap P t ∧ (t.map g).sum = (s.map g).sum := by
  constructor
  · rintro ⟨hn,hb⟩
    have h := List.mergeSort_perm s (fun a b => decide (a ≤ b))
    exact ⟨_,h,sorted_cap P _ (fun q hq => hn q (h.mem_iff.mp hq)) (h.sum_eq.trans_le hb)
      (List.pairwise_mergeSort' (· ≤ ·) s),(h.map g).sum_eq⟩
  rintro ⟨t,h,ht,_⟩
  suffices ∀ (l : List ℚ) (A : ℚ), GreedyCap A l → (∀ q ∈ l, 0 ≤ q) ∧ l.sum ≤ A by
    obtain ⟨ha,hb⟩ := this t P ht
    exact ⟨fun q hq => ha q (h.mem_iff.mpr hq),h.sum_eq.symm.trans_le hb⟩
  intro l
  induction l with
  | nil => simp [GreedyCap]
  | cons a l ih =>
    intro A hA
    obtain ⟨ha,_,hr⟩ := hA
    obtain ⟨hn,hb⟩ := ih _ hr
    exact ⟨by simpa using And.intro ha hn,by rw [List.sum_cons]; linarith⟩
