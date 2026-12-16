module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

def inner (u v : X → ℚ) := ∑ x, u x*v x
def quad (A : X → X → ℚ) (u v : X → ℚ) := ∑ y, inner (fun x => A x y) u*v y
def score (c : ℚ) (L : X → ℚ) (A : X → X → ℚ) (v : X → ℚ) := c+inner L v+quad A v v
def signs (v : X → ℚ) := ∀ x, v x = 1 ∨ v x = -1
def symmetric (A : X → X → ℚ) := ∀ x y, A x y = A y x
def invariant (P : (X → ℚ) → Prop) (f : (X → ℚ) → ℚ) :=
  ∀ u v, signs u → signs v → (∀ g, P g → inner g u = inner g v) → f u = f v

theorem swap_quad {A : X → X → ℚ} (sym : symmetric A) (u v : X → ℚ) :
    quad A u v = quad A v u := by
  simp only [quad,inner,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym i j]; ring

theorem factor_score {A : X → X → ℚ} (sym : symmetric A) (c : ℚ) {L : X → ℚ}
    {P : (X → ℚ) → Prop} (linear : P L) (columns : ∀ y, P (fun x => A x y))
    (u v : X → ℚ) (agree : ∀ g, P g → inner g u = inner g v) :
    score c L A u = score c L A v := by
  have left (w) : quad A u w = quad A v w :=
    sum_congr rfl fun i _ => by rw [agree _ (columns i)]
  rw [score,score,agree L linear,left,swap_quad sym v u,left]

def complete (M : X → X → ℚ) (d : X → ℚ) (x y : X) := if x = y then d x else M x y

omit [Fintype X] in
theorem completion_symmetric {M : X → X → ℚ} (sym : symmetric M) (d : X → ℚ) :
    symmetric (complete M d) := by
  intro x y
  by_cases h : x = y
  · rw [h]
  simp [complete,h,Ne.symm h,sym x y]

theorem trace_shift (c : ℚ) (L : X → ℚ) (M : X → X → ℚ) (d : X → ℚ)
    {v : X → ℚ} (hv : signs v) :
    score c L M v = score (c+∑ x, (M x x-d x)) L (complete M d) v := by
  have eq (y : X) : inner (fun x => M x y) v*v y -
      inner (fun x => complete M d x y) v*v y = M y y-d y := by
    rw [inner,inner,sum_mul,sum_mul,← sum_sub_distrib,sum_eq_single y]
    · simp only [complete,ite_true]
      rcases hv y with h|h <;> rw [h] <;> ring
    · intro x _ ne
      simp [complete,ne]
    simp
  have t := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [sum_sub_distrib] at t
  unfold score quad
  linarith

theorem flip_difference {M : X → X → ℚ} (sym : symmetric M) (c : ℚ) (L w r : X → ℚ) :
    score c L M (w+r)-score c L M (w-r) = 2*inner L r+4*quad M r w := by
  have add (a b u : X → ℚ) : inner u (a+b) = inner u a+inner u b := by
    simp [inner,mul_add,sum_add_distrib]
  have sub (a b u : X → ℚ) : inner u (a-b) = inner u a-inner u b := by
    simp [inner,mul_sub,sum_sub_distrib]
  have h := swap_quad sym w r
  unfold quad at h
  simp only [score,quad,add,sub,Pi.add_apply,Pi.sub_apply,add_mul,mul_add,sub_mul,mul_sub,
    sum_add_distrib,sum_sub_distrib]
  linarith

theorem rectangle_test {M : X → X → ℚ} (sym : symmetric M) {c : ℚ} {L : X → ℚ}
    {P : (X → ℚ) → Prop} (inv : invariant P (score c L M))
    (r : X → ℚ) (unit : ∀ x, r x = 0 ∨ r x = 1 ∨ r x = -1)
    (kill : ∀ g, P g → inner g r = 0) :
    inner L r = 0 ∧ ∀ y, r y = 0 → inner (fun x => M x y) r = 0 := by
  let f (x) := inner (fun i => M i x) r
  let w (v : X → ℚ) (i : X) := if r i = 0 then v i else 0
  have relation (v) (hv : signs v) : 2*inner L r+4*∑ x, f x*w v x = 0 := by
    rw [← show quad M r (w v) = ∑ x, f x*w v x from rfl,← flip_difference sym c,sub_eq_zero]
    apply inv
    · intro i
      rcases unit i with a|a|a <;> simp [w,a,hv i]
    · intro i
      rcases unit i with a|a|a <;> simp [w,a,hv i]
    intro g hg
    simp [inner,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      show (∑ x, g x*r x) = 0 from kill g hg]
  have h := relation (fun _ => 1) (fun _ => Or.inl rfl)
  have z : ∀ y, r y = 0 → f y = 0 := by
    intro y hy
    let v (i : X) : ℚ := if i = y then -1 else 1
    have t := relation v (by intro i; unfold v; split <;> simp)
    have e : (∑ x, f x*w (fun _ => 1) x)-(∑ x, f x*w v x) = 2*f y := by
      rw [← sum_sub_distrib,sum_eq_single y]
      · simp [w,v,hy]; ring
      · intro i _ ne; simp [w,v,ne]
      simp
    linarith
  have e : (∑ x, f x*w (fun _ => 1) x) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases a : r i = 0
    · rw [z _ a,zero_mul]
    simp [w,a]
  exact ⟨by linarith,z⟩

end
end RhoFloor.Track119
