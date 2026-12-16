module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n k : ℕ}

def second {V : Type} [AddCommGroup V] (g : V → F) (u v x : V) := diff (diff g u) v x

def direct (f : Cube n → Cube k → F) :=
  ∃ (l : Cube n → F) (r : Cube k → F) (P : Cube n → Cube k) (Q : Cube k → Cube n),
    ∀ x y, f x y = l x+r y+dot (P x) y+dot x (Q y)

def slopes (f : Cube n → F) : Cube n := fun i => f (Pi.single i 1)+f 0

private theorem affine_recover (f : Cube n → F) (h : ∀ u v x, second f u v x = 0)
    (x : Cube n) : f x = f 0 + dot x (slopes f) := by
  let g := fun y => f y+f 0
  have hg (u v) : g (u+v) = g u+g v := by
    have e := h v u 0
    simp only [second,diff,zero_add] at e
    exact (show ∀ a b c d : F, a+b+(c+d) = 0 → a+d = b+d+(c+d) by decide) _ _ _ _ e
  let L := AddMonoidHom.mk' g hg
  have he : g x = dot x (slopes f) := by
    change L x = _
    calc
      _ = L (∑ i, Pi.single i (x i)) := by rw [univ_sum_single]
      _ = _ := by
        rw [map_sum,dot]
        refine sum_congr rfl fun i _ => ?_
        rcases bit (x i) with h'|h' <;> simp [h',slopes]; rfl
  rw [← he]
  exact (show ∀ a b : F, a = b+(a+b) by decide) _ _

private theorem split_second (a b : Cube n → F) (u v x : Cube n) :
    second (fun z => a z+b z) u v x = second a u v x+second b u v x := by
  simp only [second,diff]; ac_rfl

private theorem linear_second (c : F) (a u v x : Cube n) :
    second (fun z => c+dot a z) u v x = 0 := by
  simp only [second,diff,dot_add]
  rw [show ∀ i j k l : F, i+(j+k+l)+(i+(j+k))+(i+(j+l)+(i+j)) = 0 by decide]

theorem fourth_criterion (f : Cube n → Cube k → F) :
    direct f ↔ ∀ u v w z x y,
      second (fun t => second (f t) w z y) u v x = 0 := by
  constructor
  · rintro ⟨l,r,P,Q,h⟩ u v w z x y
    have eq (a b) : f a b = (l a + dot (P a) b) + (r b + dot (Q b) a) := by
      rw [h,dot_comm (Q b)]; ac_rfl
    have van (b) : second (fun a => r b + dot (Q b) a) u v x = 0 := linear_second ..
    simp_rw [fun a => funext (eq a),split_second (fun b => l _ + dot (P _) b),linear_second,zero_add]
    simp only [second,diff] at van ⊢
    rw [show ∀ a b c d e i j k m n o p q r s t : F,
      a+b+(c+d)+(e+i+(j+k))+(m+n+(o+p)+(q+r+(s+t))) =
      (a+e+(m+q)+(b+i+(n+r)))+(c+j+(o+s)+(d+k+(p+t))) by
        intros; ac_rfl]
    simp_rw [van,twice]
  intro h
  let r := f 0
  let Q := fun b => slopes (fun a => f a b)
  let g := fun a b => f a b + (r b + dot a (Q b))
  have hz (a w z y) : second (g a) w z y = 0 := by
    let p := fun t => second (f t) w z y
    have hp := affine_recover p (fun u v x => h u v w z x y) a
    have eq : slopes p = Q (y+z+w)+Q (y+z)+(Q (y+w)+Q y) := by
      funext i
      simp only [slopes,Q,p,second,diff,Pi.add_apply]
      ac_rfl
    rw [eq,dot_add,dot_add,dot_add] at hp
    unfold g
    rw [split_second,split_second]
    have e : second (fun b => dot a (Q b)) w z y =
        dot a (Q (y+z+w))+dot a (Q (y+z))+(dot a (Q (y+w))+dot a (Q y)) := rfl
    rw [e]
    exact (congrArg (fun u => u + (p 0 +
      (dot a (Q (y+z+w))+dot a (Q (y+z))+(dot a (Q (y+w))+dot a (Q y))))) hp).trans (twice _)
  refine ⟨fun a => g a 0,r,fun a => slopes (g a),Q,fun a b => ?_⟩
  have he := affine_recover (g a) (hz a) b
  rw [dot_comm b] at he
  exact (show ∀ a b c d e : F, a+(b+c) = d+e → a = d+b+e+c by decide) _ _ _ _ _ he

end RhoFloor.Track95
