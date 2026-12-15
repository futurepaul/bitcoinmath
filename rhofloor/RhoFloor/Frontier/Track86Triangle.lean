module

public import RhoFloor.Frontier.Track86Cycles
public import RhoFloor.Frontier.Track86Atlas

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

open Track73.Atlas

theorem offset069f : ∀ a b c d : Bool,
    sign (table 0x069f ![a,b,c,d]) * (-sign c - sign d) = 1 + sign c * sign d :=
  by decide +kernel

theorem triangle_sum (a b c : Bool) :
    3 + sign a*sign b + sign b*sign c + sign c*sign a = 2*|sign a+sign b+sign c| ∧
    1 ≤ |sign a+sign b+sign c| ∧ |sign a+sign b+sign c| ≤ 3 := by
  revert a b c; decide +kernel

variable {I J : Type} [Fintype I] [Fintype J]

def triMap (p q : J → Fin 3 → I) (a b c : J → I) (x : Cube I) (j : J) : Fin 3 → Bool :=
  let f := fun k i h => table 0x069f ![x (p j k),x (q j k),x i,x h]
  ![f 0 (a j) (b j),f 1 (b j) (c j),f 2 (c j) (a j)]

theorem pair_rank (u v : Vec I) : (cross u v).rank ≤ 2 := by
  simpa using cross_rank (fun _ : Unit => u) (fun _ => v)

omit [Fintype J] in
theorem triangle_signal (p q : J → Fin 3 → I) (a b c : J → I) (j : J) :
    Signal liftSign (fun x s => ∀ k, triMap p q a b c x j k = s) 3 := by
  classical
  refine ⟨-unitV none,unitV (some (a j)) + unitV (some (b j)) + unitV (some (c j)),
    fun x y hy => ?_⟩
  have h0 := offset069f (x (p j 0)) (x (q j 0)) (x (a j)) (x (b j))
  have h1 := offset069f (x (p j 1)) (x (q j 1)) (x (b j)) (x (c j))
  have h2 := offset069f (x (p j 2)) (x (q j 2)) (x (c j)) (x (a j))
  change sign (triMap p q a b c x j 0) * _ = _ at h0
  change sign (triMap p q a b c x j 1) * _ = _ at h1
  change sign (triMap p q a b c x j 2) * _ = _ at h2
  rw [hy] at h0 h1 h2
  obtain ⟨he,hl,hu⟩ := triangle_sum (x (a j)) (x (b j)) (x (c j))
  simp only [unitV,neg_dotProduct,add_dotProduct,single_one_dotProduct,liftSign,
    Option.elim_none,Option.elim_some]
  exact ⟨by norm_num,by linarith only [h0,h1,h2,he,hl],by linarith only [h0,h1,h2,he,hu]⟩

theorem triangles069f (p q : J → Fin 3 → I) (a b c : J → I)
    (hn : 9*(Fintype.card I+1) ≤ 2*Fintype.card J) :
    Avoid (triMap p q a b c) := by
  obtain ⟨y,hy⟩ := signals liftSign lift_norm
    (fun x j s => ∀ k, triMap p q a b c x j k = s) rate3
    (by norm_num [rate3]) (by norm_num [rate3]) (by rw [Fintype.card_option]; exact budget3 hn)
    (fun j => ⟨_,_,covers3,triangle_signal p q a b c j⟩)
  exact ⟨fun j _ => y j,fun x hx => hy x fun j => congrFun (congrFun hx j)⟩
