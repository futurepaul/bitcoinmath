module
public import RhoFloor.Frontier.Track119Scores

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

abbrev Grid (G I J : Type) := G × I × J
variable {G I J : Type}

def additive (v : Grid G I J → ℚ) :=
  ∃ f : G → I → ℚ, ∃ g : G → J → ℚ, ∀ s i j, v (s,i,j) = f s i+g s j

def corner (M : Grid G I J → Grid G I J → ℚ) (a : I → I) (b : J → J)
    (y : Grid G I J) :=
  M (y.1,a y.2.1,y.2.2) y + M (y.1,y.2.1,b y.2.2) y - M (y.1,a y.2.1,b y.2.2) y

def point {X : Type} (p x : X) : ℚ := if x = p then 1 else 0

def rect (s : G) (i a : I) (j b : J) (x : Grid G I J) :=
  point (s,i,j) x+point (s,a,b) x-point (s,a,j) x-point (s,i,b) x

theorem rect_unit (s : G) (i a : I) (j b : J) (x : Grid G I J) :
    rect s i a j b x = 0 ∨ rect s i a j b x = 1 ∨ rect s i a j b x = -1 := by
  obtain ⟨t,k,l⟩ := x
  by_cases st : t = s <;> by_cases ki : k = i <;> by_cases ka : k = a <;>
    by_cases lj : l = j <;> by_cases lb : l = b <;>
    norm_num [rect,point,st,ki,ka,lj,lb] at * <;> grind

variable [Fintype G] [Fintype I] [Fintype J]

theorem alternating (v : Grid G I J → ℚ) (s : G) (i a : I) (j b : J) :
    inner v (rect s i a j b) = v (s,i,j)+v (s,a,b)-v (s,a,j)-v (s,i,b) := by
  have one (p) : ∑ x, v x*point p x = v p := by simp [point]
  simp only [inner,rect,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,one]

theorem invisible (s : G) (i a : I) (j b : J) (v : Grid G I J → ℚ) (h : additive v) :
    inner v (rect s i a j b) = 0 := by
  obtain ⟨f,g,e⟩ := h
  rw [alternating,e,e,e,e]
  ring

theorem global_criterion (c : ℚ) (L : Grid G I J → ℚ) (M : Grid G I J → Grid G I J → ℚ)
    (sym : symmetric M) (a : I → I) (b : J → J) (ha : ∀ i, a i ≠ i) (hb : ∀ j, b j ≠ j)
    (i₀ : I) (j₀ : J) :
    invariant additive (score c L M) ↔ additive L ∧
      ∀ y, additive (fun x => complete M (corner M a b) x y) := by
  constructor
  · intro inv
    have test (s i u j w) := rectangle_test sym inv _ (rect_unit s i u j w) (invisible s i u j w)
    constructor
    · refine ⟨fun s i => L (s,i,j₀),fun s j => L (s,i₀,j)-L (s,i₀,j₀),fun s i j => ?_⟩
      have e := (test s i i₀ j j₀).1
      rw [alternating] at e
      linarith
    rintro ⟨t,k,l⟩
    let y : Grid G I J := (t,k,l)
    refine ⟨fun s i => M (s,i,b l) y,fun s j => M (s,a k,j) y-M (s,a k,b l) y,
      fun s i j => ?_⟩
    change complete M _ (s,i,j) y = _
    by_cases same : (s,i,j) = y
    · obtain ⟨rfl,rfl,rfl⟩ : s = t ∧ i = k ∧ j = l := by simpa [y] using same
      simp [complete,corner,y]
      ring
    have out : rect s i (a k) j (b l) y = 0 := by
      have h₁ : y ≠ (s,a k,b l) := by simp [y,Ne.symm (ha k)]
      have h₂ : y ≠ (s,a k,j) := by simp [y,Ne.symm (ha k)]
      have h₃ : y ≠ (s,i,b l) := by simp [y,Ne.symm (hb l)]
      simp only [rect,point,ite_eq_right (Ne.symm same),ite_eq_right h₁,ite_eq_right h₂,
        ite_eq_right h₃,add_zero,sub_zero]
    have e := (test s i (a k) j (b l)).2 y out
    rw [alternating] at e
    rw [complete,ite_eq_right same]
    linarith
  rintro ⟨lin,col⟩ u v hu hv eq
  rw [trace_shift c L M (corner M a b) hu,trace_shift c L M (corner M a b) hv]
  exact factor_score (completion_symmetric sym _) _ lin col u v eq

theorem normalization_needed :
    score 0 (fun _ : Unit => 0) (fun _ _ => 1) (fun _ => 3) = 9 ∧
    score 1 (fun _ : Unit => 0) (fun _ _ => 0) (fun _ => 3) = 1 := by
  norm_num [score,quad,inner]

theorem cancellation (a c : ℚ) : (a+c)^2+(a-c)^2-2*c^2 = 2*a^2 := by ring

end
end RhoFloor.Track119
