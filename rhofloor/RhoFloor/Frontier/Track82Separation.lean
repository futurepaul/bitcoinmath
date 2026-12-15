module
public import RhoFloor.Frontier.Track82Parity
@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Equiv Function
private theorem cubic_apply (n : ℕ) (x : Cube (n+4)) : cubic n x = flip3 n x := rfl


theorem path_clean4 : Reach (clean (n := 4) (s := 1) id) (clean (cubic 0)) 3 := by
  let x₀ := clean (n := 4) (s := 1) id
  let x₁ := update x₀ (.inr 0) (x₀ (.inr 0) + x₀ (.inl 0)*x₀ (.inl 1))
  have h0 : Reach x₀ x₁ 1 := toggle (I := Wires 4 1) (x := x₀) (i := (Sum.inr 0)) (.ccx (Sum.inl 0) (Sum.inl 1) (by decide) (by decide) (by decide))
  let x₂ := update x₁ (.inl 3) (x₁ (.inl 3) + x₁ (.inr 0)*x₁ (.inl 2))
  have h1 : Reach x₁ x₂ 1 := toggle (I := Wires 4 1) (x := x₁) (i := (Sum.inl 3)) (.ccx (Sum.inr 0) (Sum.inl 2) (by decide) (by decide) (by decide))
  let x₃ := update x₂ (.inr 0) (x₂ (.inr 0) + x₂ (.inl 0)*x₂ (.inl 1))
  have h2 : Reach x₂ x₃ 1 := toggle (I := Wires 4 1) (x := x₂) (i := (Sum.inr 0)) (.ccx (Sum.inl 0) (Sum.inl 1) (by decide) (by decide) (by decide))
  have he : x₃ = clean (cubic 0) := by
    funext i x
    rcases i with i|i <;> fin_cases i <;>
      simp only [x₃,x₂,x₁,x₀,Function.update_apply] <;> norm_num [clean,coords,cubic_apply,flip3]
  rw [← he]
  exact h0 |>.seq h1 |>.seq h2

theorem path_clean5 : Reach (clean (n := 5) (s := 1) id) (clean (cubic 1)) 3 := by
  let x₀ := clean (n := 5) (s := 1) id
  let x₁ := update x₀ (.inl 4) (x₀ (.inl 4) + x₀ (.inl 3))
  have h0 : Reach x₀ x₁ 0 := toggle (I := Wires 5 1) (x := x₀) (i := (Sum.inl 4)) (.cx (Sum.inl 3) (by decide))
  let x₂ := update x₁ (.inr 0) (x₁ (.inr 0) + x₁ (.inl 0)*x₁ (.inl 1))
  have h1 : Reach x₁ x₂ 1 := toggle (I := Wires 5 1) (x := x₁) (i := (Sum.inr 0)) (.ccx (Sum.inl 0) (Sum.inl 1) (by decide) (by decide) (by decide))
  let x₃ := update x₂ (.inl 3) (x₂ (.inl 3) + x₂ (.inr 0)*x₂ (.inl 2))
  have h2 : Reach x₂ x₃ 1 := toggle (I := Wires 5 1) (x := x₂) (i := (Sum.inl 3)) (.ccx (Sum.inr 0) (Sum.inl 2) (by decide) (by decide) (by decide))
  let x₄ := update x₃ (.inr 0) (x₃ (.inr 0) + x₃ (.inl 0)*x₃ (.inl 1))
  have h3 : Reach x₃ x₄ 1 := toggle (I := Wires 5 1) (x := x₃) (i := (Sum.inr 0)) (.ccx (Sum.inl 0) (Sum.inl 1) (by decide) (by decide) (by decide))
  let x₅ := update x₄ (.inl 4) (x₄ (.inl 4) + x₄ (.inl 3))
  have h4 : Reach x₄ x₅ 0 := toggle (I := Wires 5 1) (x := x₄) (i := (Sum.inl 4)) (.cx (Sum.inl 3) (by decide))
  have he : x₅ = clean (cubic 1) := by
    funext i x
    rcases i with i|i <;> fin_cases i <;>
      simp only [x₅,x₄,x₃,x₂,x₁,x₀,Function.update_apply] <;> norm_num [clean,coords,cubic_apply,flip3]
    rw [add_assoc,← add_assoc (x 3),twice,zero_add]
  rw [← he]
  exact h0 |>.seq h1 |>.seq h2 |>.seq h3 |>.seq h4

theorem path_dirty4 (s : ℕ) : Reach (borrowed (n := 4) id (s+1)) (borrowed (cubic 0) (s+1)) 4 := by
  let x₀ := borrowed (n := 4) id (s+1)
  let x₁ := update x₀ (.inr 0) (x₀ (.inr 0) + x₀ (.inl 0)*x₀ (.inl 1))
  have h0 : Reach x₀ x₁ 1 := toggle (I := Wires 4 (s+1)) (x := x₀) (i := (Sum.inr 0)) (.ccx (Sum.inl 0) (Sum.inl 1) (by norm_num) (by norm_num) (by norm_num))
  let x₂ := update x₁ (.inl 3) (x₁ (.inl 3) + x₁ (.inr 0)*x₁ (.inl 2))
  have h1 : Reach x₁ x₂ 1 := toggle (I := Wires 4 (s+1)) (x := x₁) (i := (Sum.inl 3)) (.ccx (Sum.inr 0) (Sum.inl 2) (by norm_num) (by norm_num) (by norm_num))
  let x₃ := update x₂ (.inr 0) (x₂ (.inr 0) + x₂ (.inl 0)*x₂ (.inl 1))
  have h2 : Reach x₂ x₃ 1 := toggle (I := Wires 4 (s+1)) (x := x₂) (i := (Sum.inr 0)) (.ccx (Sum.inl 0) (Sum.inl 1) (by norm_num) (by norm_num) (by norm_num))
  let x₄ := update x₃ (.inl 3) (x₃ (.inl 3) + x₃ (.inr 0)*x₃ (.inl 2))
  have h3 : Reach x₃ x₄ 1 := toggle (I := Wires 4 (s+1)) (x := x₃) (i := (Sum.inl 3)) (.ccx (Sum.inr 0) (Sum.inl 2) (by norm_num) (by norm_num) (by norm_num))
  have he : x₄ = borrowed (cubic 0) (s+1) := by
    funext i x
    rcases i with i|i
    · fin_cases i <;>
      simp only [x₄,x₃,x₂,x₁,x₀,Function.update_apply] <;> norm_num [borrowed,cubic_apply,flip3]
      ring_nf; simp [show (2:B) = 0 by decide,show (3:B) = 1 by decide]
    · by_cases hi : i = 0
      · subst i; simp only [x₄,x₃,x₂,x₁,x₀,Function.update_apply]; norm_num [borrowed,add_assoc]
      · simp only [x₄,x₃,x₂,x₁,x₀,Function.update_apply]; simp [hi,borrowed]
  rw [← he]
  exact h0 |>.seq h1 |>.seq h2 |>.seq h3

theorem path_dirty5 (s : ℕ) : Reach (borrowed (n := 5) id s) (borrowed (cubic 1) s) 4 := by
  let x₀ := borrowed (n := 5) id s
  let x₁ := update x₀ (.inl 4) (x₀ (.inl 4) + x₀ (.inl 3))
  have h0 : Reach x₀ x₁ 0 := toggle (I := Wires 5 s) (x := x₀) (i := (Sum.inl 4)) (.cx (Sum.inl 3) (by norm_num))
  let x₂ := update x₁ (.inl 4) (x₁ (.inl 4) + x₁ (.inl 0)*x₁ (.inl 1))
  have h1 : Reach x₁ x₂ 1 := toggle (I := Wires 5 s) (x := x₁) (i := (Sum.inl 4)) (.ccx (Sum.inl 0) (Sum.inl 1) (by norm_num) (by norm_num) (by norm_num))
  let x₃ := update x₂ (.inl 3) (x₂ (.inl 3) + x₂ (.inl 4)*x₂ (.inl 2))
  have h2 : Reach x₂ x₃ 1 := toggle (I := Wires 5 s) (x := x₂) (i := (Sum.inl 3)) (.ccx (Sum.inl 4) (Sum.inl 2) (by norm_num) (by norm_num) (by norm_num))
  let x₄ := update x₃ (.inl 4) (x₃ (.inl 4) + x₃ (.inl 0)*x₃ (.inl 1))
  have h3 : Reach x₃ x₄ 1 := toggle (I := Wires 5 s) (x := x₃) (i := (Sum.inl 4)) (.ccx (Sum.inl 0) (Sum.inl 1) (by norm_num) (by norm_num) (by norm_num))
  let x₅ := update x₄ (.inl 3) (x₄ (.inl 3) + x₄ (.inl 4)*x₄ (.inl 2))
  have h4 : Reach x₄ x₅ 1 := toggle (I := Wires 5 s) (x := x₄) (i := (Sum.inl 3)) (.ccx (Sum.inl 4) (Sum.inl 2) (by norm_num) (by norm_num) (by norm_num))
  let x₆ := update x₅ (.inl 4) (x₅ (.inl 4) + x₅ (.inl 3))
  have h5 : Reach x₅ x₆ 0 := toggle (I := Wires 5 s) (x := x₅) (i := (Sum.inl 4)) (.cx (Sum.inl 3) (by norm_num))
  have he : x₆ = borrowed (cubic 1) s := by
    funext i x
    rcases i with i|i
    · fin_cases i <;>
      simp only [x₆,x₅,x₄,x₃,x₂,x₁,x₀,Function.update_apply] <;> norm_num [borrowed,cubic_apply,flip3]
      all_goals ring_nf; simp [show (2:B) = 0 by decide,show (3:B) = 1 by decide]
    · simp only [x₆,x₅,x₄,x₃,x₂,x₁,x₀,Function.update_apply]; simp [borrowed]
  rw [← he]
  exact h0 |>.seq h1 |>.seq h2 |>.seq h3 |>.seq h4 |>.seq h5


theorem cubic_swap : cubic 0 = swap ![1,1,1,0] ![1,1,1,1] := by
  ext x : 1
  have e : x = ![x 0,x 1,x 2,x 3] := by ext i; fin_cases i <;> rfl
  rw [e]
  exact (show ∀ a b c d : B, flip3 0 ![a,b,c,d] =
    swap (![1,1,1,0] : Cube 4) ![1,1,1,1] ![a,b,c,d] by decide) _ _ _ _

theorem no_aux_odd (t : ℕ) : ¬Dirty (cubic 0) 0 t := by
  intro h
  have e := no_aux_even (by decide) (cubic 0) h
  rw [cubic_swap,Perm.sign_swap (by decide)] at e
  contradiction

theorem separation_four :
    Tclean (cubic 0) = 3 ∧ (∀ s t, Dirty (cubic 0) s t → 4 ≤ t) ∧
    (∀ s, Dirty (cubic 0) (s+1) 4) ∧ ∀ t, ¬Dirty (cubic 0) 0 t := by
  classical
  obtain ⟨C,hc,ht,_⟩ := from_clean path_clean4
  exact ⟨le_antisymm ((Nat.find_min' (clean_exists _) ⟨C,hc,rfl⟩).trans ht)
    (clean_lower 0),fun _ _ => dirty_lower,path_dirty4,no_aux_odd⟩

theorem separation_five :
    Tclean (cubic 1) = 3 ∧ (∀ s t, Dirty (cubic 1) s t → 4 ≤ t) ∧
    (∀ s, Dirty (cubic 1) s 4) ∧ Perm.sign (cubic 1) = 1 := by
  classical
  obtain ⟨C,hc,ht,_⟩ := from_clean path_clean5
  exact ⟨le_antisymm ((Nat.find_min' (clean_exists _) ⟨C,hc,rfl⟩).trans ht)
    (clean_lower 1),fun _ _ => dirty_lower,path_dirty5,no_aux_even (by decide) _ (path_dirty5 0)⟩

end RhoFloor.Track82
