module
public import RhoFloor.Frontier.Track114Base

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

def value (x : Bit) : ℤ := if x = 0 then 0 else 1

def penalty (a b c z : Bit) : ℤ :=
  value a*value b - 2*value a*value z - 2*value b*value z + 3*value z + value z*value c

theorem clause_gap : ∀ a b c z : Bit, value (a*b*c) ≤ penalty a b c z ∧
    penalty a b c (a*b) = value (a*b*c) ∧
    2*penalty a b c z = -value a-value b+value c+3*value z-value (a+b)+
      2*value (a+z)+2*value (b+z)-value (z+c) := by
  unfold penalty value Bit
  decide +kernel

/-- Both changed coordinates factor through the same pair of conditioning bits. -/
theorem route_shift {X I : Type} (old new : X → I → Bit) (slot : I)
    (keep : ∀ x i, i ≠ slot → new x i = old x i)
    (bits : X → Bit × Bit) (first last : Bit → Bit)
    (a : ∀ x, old x slot = first (bits x).1) (b : ∀ x, new x slot = last (bits x).2)
    (tag tag' : Bit) :
    Fintype.card (Bit × Bit) = 4 ∧ ∀ y : Bit × Bit, ∃ δ : Bit × (I → Bit), ∀ x, bits x = y →
      (tag',new x) = (tag,old x)+δ := by
  refine ⟨by simp [Bit,ZMod.card],fun y => ⟨(tag'-tag,Pi.single slot (last y.2-first y.1)),?_⟩⟩
  intro x hx
  apply Prod.ext
  · simp
  funext i
  by_cases h : i = slot
  · subst i; simp [a,b,hx]
  simp [h,keep x i h]

def travel (x : Bit) (ys : List Bit) : ℤ :=
  ys.foldr (fun y next u => value (u+y) + next y) (fun _ => 0) x

theorem travel_cons (x y : Bit) (ys : List Bit) :
    travel x (y::ys) = value (x+y) + travel y ys := rfl

theorem route_cost (x : Bit) (ys : List Bit) :
    value (x+ys.getLastD x) ≤ travel x ys := by
  induction ys generalizing x with
  | nil => simp [travel,bit_cancel,value]
  | cons y ys ih =>
    have h : ∀ a b c : Bit, value (a+c) ≤ value (a+b)+value (b+c) := by unfold value Bit; decide
    rw [travel_cons,show (y::ys).getLastD x = ys.getLastD y by cases ys <;> rfl]
    exact (h x y _).trans (add_le_add_right (ih y) _)

theorem routed_clause (a b c z : Bit) (A B C : List Bit) :
    value (A.getLastD a * B.getLastD b * C.getLastD c) ≤
      travel a A + travel b B + travel c C + penalty a b c z := by
  have h : ∀ a b c u v w : Bit, value (u*v*w) ≤
      value (a+u)+value (b+v)+value (c+w)+value (a*b*c) := by unfold value Bit; decide +kernel
  exact (h a b c _ _ _).trans (add_le_add
    (add_le_add (add_le_add (route_cost a A) (route_cost b B)) (route_cost c C))
    (clause_gap a b c z).1)

theorem honest_route (x : Bit) (n : ℕ) :
    travel x (List.replicate n x) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,travel_cons,bit_cancel,ih,value]

theorem routed_sound {S I : Type} [Fintype S] [Fintype I] [Nonempty S]
    (fail : S → Bool) (cost : S → I → ℤ) (nonneg : ∀ x i, 0 ≤ cost x i)
    (caught : ∀ x, fail x → ∃ i, 1 ≤ cost x i)
    (gap : Fintype.card S ≤ 2*#{x | fail x}) :
    (1:ℝ)/2 ≤ (∑ x, ∑ i, (cost x i : ℝ)) / Fintype.card S := by
  have h (x : S) : (if fail x then (1:ℝ) else 0) ≤ ∑ i, (cost x i : ℝ) := by
    split_ifs with e
    · obtain ⟨i,hi⟩ := caught x e
      apply le_trans (by exact_mod_cast hi : (1:ℝ) ≤ cost x i)
      exact single_le_sum (f := fun j => (cost x j : ℝ))
        (fun j _ => by exact_mod_cast nonneg x j) (mem_univ i)
    exact sum_nonneg (fun i _ => by exact_mod_cast nonneg x i)
  have e := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_boole] at e
  rw [le_div_iff₀ (by positivity)]
  linarith [show (Fintype.card S : ℝ) ≤ 2*#{x | fail x} by exact_mod_cast gap]

theorem routed_witness :
    penalty 1 1 0 1 = 0 ∧ penalty 1 1 1 1 = 1 ∧ travel 1 [1,0,0] = 1 := by
  unfold penalty value
  decide +kernel

end
end RhoFloor.Track114
