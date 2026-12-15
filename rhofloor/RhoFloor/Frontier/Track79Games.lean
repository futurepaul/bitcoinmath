module

public import RhoFloor.Frontier.Track70Sharp

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Games

def chsh (a b : Bit → Bit) :=
  (univ.filter fun p : Bit × Bit => a p.1 + b p.2 = p.1*p.2).card

theorem chsh_local : (∀ a b, chsh a b ≤ 3) ∧ chsh 0 0 = 3 := by
  constructor
  · intro a b
    by_contra! h
    have eq := eq_of_subset_of_card_le (filter_subset (fun p : Bit × Bit =>
      a p.1 + b p.2 = p.1*p.2) univ) (by exact h : 4 ≤ chsh a b)
    have win (x y : Bit) : a x+b y = x*y :=
      (mem_filter.mp (eq.symm ▸ mem_univ (x,y) : (x,y) ∈ univ.filter fun p =>
        a p.1 + b p.2 = p.1*p.2)).2
    have hc := congrArg₂ (· + ·) (win 0 0) (win 1 1)
    rw [add_add_add_comm,add_comm (b 0),← add_add_add_comm,win,win] at hc
    simp at hc
  · decide

theorem chsh_signal : (∀ x y : Bit, (0:Bit) + id x*y = x*y) ∧
    (fun p : Bit × Bit => p.1*p.2) ∉ RM (Bit × Bit) 1 := by
  refine ⟨by simp,fun h => ?_⟩
  have := affine_step h (1,0) (0,1)
  simp at this

abbrev Grid := Fin 3 → Fin 3 → Bit

def score (a b : Grid) := (univ.filter fun p : Fin 3 × Fin 3 => a p.1 p.2 = b p.1 p.2).card
def rowOK (a : Grid) := ∀ i, ∑ j, a i j = 0
def colOK (b : Grid) := ∀ j, ∑ i, b i j = if j = 2 then 1 else 0
def mark (i : Fin 3) : Bit := if i = 2 then 1 else 0
def reply (m : Bit) (i j : Fin 3) : Bit := ![m*mark j,0,(1+m)*mark j] i

theorem square_local :
    (∀ a b, rowOK a → colOK b → score a b ≤ 8) ∧
    rowOK 0 ∧ colOK (reply 0) ∧ score 0 (reply 0) = 8 := by
  refine ⟨?_,fun _ => by simp,?_,by decide⟩
  · intro a b ha hb
    by_contra! h
    have eq := eq_of_subset_of_card_le (filter_subset (fun p : Fin 3 × Fin 3 =>
      a p.1 p.2 = b p.1 p.2) univ) (by exact h : 9 ≤ score a b)
    have e : a = b := by
      funext i j
      exact (mem_filter.mp (show (i,j) ∈ univ.filter (fun p => a p.1 p.2 = b p.1 p.2)
        by rw [eq]; exact mem_univ _)).2
    subst b
    have hsum := sum_comm (s := univ) (t := univ) (f := a)
    simp [ha _,hb _] at hsum
  · intro j; fin_cases j <;> decide

theorem square_signal :
    rowOK 0 ∧ (∀ m, colOK (reply m)) ∧ ∀ i j, reply (mark i) i j = 0 := by
  refine ⟨fun _ => by simp,?_,?_⟩
  · intro m j; rcases bit_cases m with rfl|rfl <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

section SOS
variable {A : Type} [Ring A] [Algebra ℝ A]

def beta (x y u v : A) := x*(u+v) + y*(u-v)
def r : ℝ := Real.sqrt 2 / 2

private theorem expansion (x u : A) (hx : x*x = 1) (hu : u*x = x*u) :
    (x - r • u)^2 = 1 - (2*r) • (x*u) + (r*r) • (u*u) := by
  simp only [sq,mul_sub,sub_mul,hx,mul_smul_comm,smul_mul_assoc,hu]
  module

theorem tsirelson_sos (x y u v : A) (hx : x*x = 1) (hy : y*y = 1)
    (hu : u*u = 1) (hv : v*v = 1) (h0 : (u+v)*x = x*(u+v)) (h1 : (u-v)*y = y*(u-v)) :
    (2*Real.sqrt 2) • (1:A) - beta x y u v =
      r • ((x - r • (u+v))^2 + (y - r • (u-v))^2) := by
  rw [expansion x _ hx h0,expansion y _ hy h1]
  have h : (u+v)*(u+v)+(u-v)*(u-v) = (4:ℝ) • (1:A) := by
    simp only [mul_add,add_mul,mul_sub,sub_mul,hu,hv]
    module
  have h2 : r*r = 1/2 := by unfold r; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [add_add_add_comm,← smul_add,h,h2,smul_smul]
  unfold beta
  simp only [smul_add,smul_sub,smul_smul,show r*(2*r) = 1 by linarith,one_smul]
  unfold r
  module

theorem tsirelson_bound (x y u v : A) (hx : x*x = 1) (hy : y*y = 1)
    (hu : u*u = 1) (hv : v*v = 1) (h0 : (u+v)*x = x*(u+v)) (h1 : (u-v)*y = y*(u-v))
    (E : A →ₗ[ℝ] ℝ) (he : E 1 = 1)
    (hp : 0 ≤ E ((x - r • (u+v))^2)) (hq : 0 ≤ E ((y - r • (u-v))^2)) :
    E (beta x y u v) ≤ 2*Real.sqrt 2 := by
  have h := congrArg E (tsirelson_sos x y u v hx hy hu hv h0 h1)
  simp only [map_sub,map_add,map_smul,smul_eq_mul,he,mul_one] at h
  exact sub_nonneg.mp (h.symm ▸ mul_nonneg (by unfold r; positivity) (add_nonneg hp hq))

end SOS
end Games

end
end RhoFloor.Track79
