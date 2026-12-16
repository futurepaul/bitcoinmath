module
public import RhoFloor.Frontier.Track102Adaptive

@[expose] public section
namespace RhoFloor.Track102
open Module
abbrev Five := Bit × Bit × Bit × Bit × Bit

def fiveWord (z : Five) : Bit := z.2.2.2.2 + z.2.2.2.1 * (z.1*z.2.1 + z.2.2.1)

def Aff5 (g : Five → Bit) := ∀ x y, g (x+y) = g x + g y - g 0

/-- Two products with affine operands at each stage, then an affine output. -/
def TwoGates (f : Five → Bit) : Prop :=
  ∃ A B C D E : Five → Bit, Aff5 A ∧ Aff5 B ∧ Aff5 C ∧ Aff5 D ∧ Aff5 E ∧
    ∀ z, f z = E z + D z * (A z * B z + C z)

theorem five_bill : TwoGates fiveWord ∧
    ∃ p q r : Five → Bit, Degree 2 p ∧ Degree 2 q ∧ Degree 2 r ∧
      ∃ T : Bit → Bit → Bit → Bit, ∀ z, fiveWord z = T (p z) (q z) (r z) := by
  constructor
  · exact ⟨fun z => z.1,fun z => z.2.1,fun z => z.2.2.1,fun z => z.2.2.2.1,
      fun z => z.2.2.2.2,by simp [Aff5],by simp [Aff5],by simp [Aff5],by simp [Aff5],
      by simp [Aff5],fun _ => rfl⟩
  refine ⟨fun z => z.2.2.2.2,fun z => z.2.2.2.1,fun z => z.1*z.2.1+z.2.2.1,
    ?_,?_,?_,fun t d p => t+d*p,fun _ => rfl⟩ <;>
    simp only [degree_base,degree_step,derivBit,Prod.fst_add,Prod.snd_add] <;> intros <;> ring

private theorem affine_cross (g : Five → Bit) (h : Degree 1 g) (x y z : Five) :
    g (x+y+z) = g (x+y) + (g (x+z)-g x) := by
  simp only [degree_base,degree_step,derivBit] at h
  rw [← h z (x+y) x]
  abel

/-- Each of c=ab and c=ab+1 spans the entire three-bit domain. -/
theorem spanning_graph (g : Five → Bit) (h : Degree 1 g) (e d t : Bit)
    (zero : ∀ a b, g (a,b,a*b+e,d,t) = 0) :
    ∀ a b c, g (a,b,c,d,t) = 0 := by
  let x : Five := (0,0,e,d,t)
  let v : Five := (0,0,1,0,0)
  have a0 : g x = 0 := by simpa [x] using zero 0 0
  have all (a b : Bit) : g (a,b,e,d,t) = 0 := by
    have step := affine_cross g h x (a,0,0,0,0) (0,b,0,0,0)
    simpa [x,show g (a,0,e,d,t) = 0 by simpa using zero a 0,
      show g (0,b,e,d,t) = 0 by simpa using zero 0 b,
      show g (0,0,e,d,t) = 0 from a0] using step
  have dv (a b : Bit) : g (a,b,1+e,d,t) = g (x+v) := by
    have step := affine_cross g h x (a,b,0,0,0) v
    rw [a0,sub_zero] at step
    simpa [x,v,all,add_comm e (1:Bit)] using step
  have drop : g (x+v) = 0 := by rw [← dv 1 1]; simpa using zero 1 1
  intro a b c
  rcases (by decide : ∀ c e : Bit, c = e ∨ c = 1+e) c e with rfl | rfl
  · exact all a b
  · exact (dv a b).trans drop

theorem factor_one_plus_d (g : Five → Bit) (h : Degree 2 g) (e : Bit)
    (zero : ∀ z, fiveWord z = e → g z = 0) :
    ∀ a b c d t, g (a,b,c,d,t) = (1+d) * g (a,b,c,0,t) := by
  rw [degree_step] at h
  have base (a b c : Bit) : g (a,b,c,0,e) = 0 := zero _ (by simp [fiveWord])
  have mid (a b c : Bit) : g (a,b,c,1,e) = 0 := by
    have step := spanning_graph _ (h (0,0,0,1,0)) 0 0 e (fun u v => by
      have z : g (u,v,u*v,1,e) = 0 := zero _ (by simp [fiveWord,CharTwo.add_self_eq_zero])
      simp [derivBit,z,base]) a b c
    simpa [derivBit,base] using step
  have tip (a b c : Bit) : g (a,b,c,1,e+1) = 0 := by
    have step := spanning_graph _ (h (0,0,0,0,1)) 1 1 e (fun u v => by
      have z : g (u,v,u*v+1,1,e+1) = 0 := zero _ (by
        simp [fiveWord,← add_assoc (u*v) (u*v),CharTwo.add_self_eq_zero,add_assoc e])
      simp [derivBit,z,mid]) a b c
    simpa [derivBit,mid] using step
  intro a b c d t
  rcases (by decide : ∀ d : Bit, d = 0 ∨ d = 1) d with rfl | rfl
  · simp
  rw [show (1:Bit)+1=0 by decide,zero_mul]
  rcases (by decide : ∀ t e : Bit, t = e ∨ t = e+1) t e with rfl | rfl
  · exact mid a b c
  · exact tip a b c

/-- On a square some colour is a singleton or an affine level set. -/
theorem square_colors (T : Bit → Bit → Bit) :
    (∃ e a b : Bit, ∀ x y, T x y = e ↔ x = a ∧ y = b) ∨
    ∃ a b c : Bit, ∀ x y, T x y = a*x + b*y + c := by
  let tab := fun (A B C D x y : Bit) =>
    if x = 0 then (if y = 0 then A else B) else (if y = 0 then C else D)
  have finite : ∀ A B C D : Bit,
      (∃ e a b : Bit, ∀ x y, tab A B C D x y = e ↔ x = a ∧ y = b) ∨
      ∃ a b c : Bit, ∀ x y, tab A B C D x y = a*x + b*y + c := by
    unfold tab
    decide
  have e : T = tab (T 0 0) (T 0 1) (T 1 0) (T 1 1) := by
    funext x y
    have split : ∀ a : Bit, a = 0 ∨ a = 1 := by decide
    rcases split x with rfl | rfl <;> rcases split y with rfl | rfl <;> rfl
  rw [e]
  exact finite _ _ _ _

theorem five_no_two (p q : Five → Bit) (hp : Degree 2 p) (hq : Degree 2 q)
    (T : Bit → Bit → Bit) : ¬ ∀ z, fiveWord z = T (p z) (q z) := by
  intro exactT
  have rigid (g : Five → Bit) (hg : Degree 2 g) (e a : Bit)
      (same : ∀ z, fiveWord z = e → g z = a) (t : Bit) : g (0,0,0,1,t) = a := by
    have drop := factor_one_plus_d _ (degree_sum 2 g _ hg (degree_const 2 (-a))) e
      (fun z hz => by rw [same z hz,add_neg_cancel]) 0 0 0 1 t
    rw [show (1:Bit)+1=0 by decide,zero_mul,← sub_eq_add_neg] at drop
    exact sub_eq_zero.mp drop
  rcases square_colors T with ⟨e,a,b,eq⟩ | ⟨a,b,c,eq⟩
  · have all (t : Bit) : t = e := by
      rw [show t = fiveWord (0,0,0,1,t) by simp [fiveWord]]
      rw [exactT,eq]
      exact ⟨rigid p hp e a (fun z hz => ((eq _ _).mp ((exactT z).symm.trans hz)).1) t,
        rigid q hq e b (fun z hz => ((eq _ _).mp ((exactT z).symm.trans hz)).2) t⟩
    exact zero_ne_one ((all 0).trans (all 1).symm)
  · have deg : Degree 2 fiveWord := by
      rw [show fiveWord = fun z => (a*p z+b*q z)+c from funext fun z => (exactT z).trans (eq _ _)]
      exact degree_sum _ _ _ (degree_sum _ _ _ (degree_scale _ a _ hp) (degree_scale _ b _ hq))
        (degree_const _ _)
    exact one_ne_zero (rigid fiveWord deg 0 0 (fun _ h => h) 1)

end RhoFloor.Track102
