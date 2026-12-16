module

public import RhoFloor.Frontier.Track95Walk

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {X : Type}

def decode (C : X → F → F) (x : X) := C x 0 + C x 1

def edge (C : X → F → F) (a : ℝ) (τ : F) (x y : X) :=
  a * val (τ+C x 0+C y 0) + |a| * val (C x 1+C y 1)

private theorem charge (a : ℝ) (x y : F) :
    a * val x ≤ a * val y + |a| * val (x+y) := by
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;>
    simp [val] <;> linarith [le_abs_self a,neg_le_abs a]

theorem reference_domination (C : X → F → F) (a : ℝ) (τ : F) (x y : X) :
    a * val (τ + decode C x + decode C y) ≤ edge C a τ x y ∧
    (C x 1 = 0 → C y 1 = 0 → edge C a τ x y = a * val (τ+decode C x+decode C y)) := by
  refine ⟨?_,fun hx hy => by simp [edge,decode,hx,hy,val]⟩
  have h := charge a (τ+decode C x+decode C y) (τ+C x 0+C y 0)
  rw [show τ+decode C x+decode C y+(τ+C x 0+C y 0) = C x 1+C y 1 by
    unfold decode
    calc
      _ = (τ+C x 0+C y 0)+(τ+C x 0+C y 0)+(C x 1+C y 1) := by ac_rfl
      _ = _ := by rw [twice,zero_add]] at h
  exact h

def toll (C : X → F → F) (a : ℝ) (l : List (X × X)) :=
  (l.map fun p => edge C |a| 0 p.1 p.2).sum

private theorem travel {e : X → X → Prop} {x y : X} {l : List (X × X)}
    (h : Walk e x y l) (C : X → F → F) (a : ℝ) :
    |a| * val (decode C x + decode C y) ≤ toll C a l := by
  induction l generalizing x with
  | nil => cases (show x = y from h); simp [toll,val]
  | cons p l ih =>
    obtain ⟨rfl,_,hh⟩ := h
    rw [toll,List.map_cons,List.sum_cons,← toll]
    refine le_trans ?_ (add_le_add (reference_domination C |a| 0 p.1 p.2).1 (ih hh))
    have E (u v w : F) : u+w+(u+v) = v+w := by revert u v w; decide
    simpa only [zero_add,abs_abs,E] using charge |a| (decode C p.1+decode C y)
      (decode C p.1+decode C p.2)

theorem walk_domination {e : X → X → Prop} {x y s t : X} {l r : List (X × X)}
    (hl : Walk e x s l) (hr : Walk e t y r) (C : X → F → F) (a : ℝ) (τ : F) :
    a * val (τ+decode C x+decode C y) ≤ toll C a l + edge C a τ s t + toll C a r := by
  refine le_trans ?_ (add_le_add (add_le_add (travel hl C a)
    (reference_domination C a τ s t).1) (travel hr C a))
  have step (u v w : F) : a * val (u+w) ≤ a * val (v+w) + |a| *val (u+v) := by
    simpa only [show ∀ i j k : F, i+k+(j+k) = i+j by decide] using charge a (u+w) (v+w)
  have h := step (decode C x) (decode C s) (τ+decode C y)
  rw [add_left_comm,← add_assoc,add_left_comm (decode C s),← add_assoc τ (decode C s)] at h
  have h' := step (decode C y) (decode C t) (τ+decode C s)
  rw [add_comm (decode C y),add_comm (decode C t) (τ+decode C s),
    add_comm (decode C y) (decode C t)] at h'
  linarith

theorem honest_walk (C : X → F → F) (a : ℝ) (τ : F) (s t : X) (l : List (X × X))
    (zero : ∀ u, C u 1 = 0) (copy : ∀ p ∈ l, C p.1 0 = C p.2 0) :
    toll C a l = 0 ∧ edge C a τ s t = a * val (τ+decode C s+decode C t) := by
  refine ⟨?_,(reference_domination ..).2 (zero s) (zero t)⟩
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  simp [edge,zero,copy p hp,val]

theorem decoder_gap {L K : ℕ} (u v w z : Fin L → F) (d : Fin K → F)
    (fail : (∃ j, u j*v j*w j = 1) ∨ ∃ i, d i = 1) :
    1 ≤ (∑ j, penalty (u j) (v j) (w j) (z j)) + ∑ i, val (d i) := by
  have hv (x : F) : 0 ≤ val x := by unfold val; split <;> norm_num
  have he (j) : 0 ≤ penalty (u j) (v j) (w j) (z j) := (hv _).trans (dominance ..).1
  rcases fail with ⟨j,h⟩|⟨i,h⟩
  · apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => hv _)
    apply le_trans _ (single_le_sum (fun k _ => he k) (mem_univ j))
    exact le_trans (by rw [h]; simp [val]) (dominance ..).1
  apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => he _) _
  exact le_trans (by rw [h]; simp [val]) (single_le_sum (f := fun i => val (d i))
    (fun _ _ => hv _) (mem_univ i))

theorem doubled_penalty (u v w z : F) :
    val (u*v*w) ≤ penalty u v w z ∧ penalty u v w (u*v) = val (u*v*w) ∧
    2*penalty u v w z = -val u-val v+3*val z+val w-val (u+v)+
      2*val (u+z)+2*val (v+z)-val (z+w) := by
  refine ⟨(dominance ..).1,(dominance u v w z).2.1,?_⟩
  rw [(dominance u v w z).2.2,linearCost]; ring

theorem unary_difference {Z : Type} (a b c : F → ℤ) (d : Z → ℤ) :
    ¬∀ u v w : F, IsLeast (Set.range fun z => a u + b v + c w + d z)
      (if u*v*w = 1 then 1 else 0) := by
  intro h
  obtain ⟨z,hz⟩ := (h 0 0 1).1
  have m (i : Z) : d z ≤ d i := by linarith [(h 0 0 1).2 ⟨i,rfl⟩]
  have eq (u v : F) : a u+b v+c 1+d z = if u*v*1 = 1 then 1 else 0 := by
    obtain ⟨y,hy⟩ := (h u v 1).1
    exact le_antisymm (by linarith [m y]) ((h u v 1).2 ⟨z,rfl⟩)
  have e := eq 0 0
  have f := eq 0 1
  have g := eq 1 0
  have k := eq 1 1
  simp at e f g k
  omega

end RhoFloor.Track95
