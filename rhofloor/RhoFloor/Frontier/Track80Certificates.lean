module

public import RhoFloor.Frontier.Track80Scrambler

/-! Finite identities for the four-gate example. Index 6 denotes the constant one. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Scrambler
open RhoFloor.Track67 Submodule

private def wire : Fin 7 → Signal 6 := ![X 0,X 1,X 2,X 3,X 4,X 5,1]
private def pol : List (Fin 7 × Fin 7) → Signal 6
  | [] => 0
  | (i,j)::tail => wire i*wire j + pol tail

private theorem deg (l : List (Fin 7 × Fin 7)) : pol l ∈ Q 6 := by
  have w (i : Fin 7) : wire i ∈ A 6 := by
    fin_cases i <;> simp [wire] <;> first | exact coordinate _ | exact one_le.mp unitA
  induction l with
  | nil => exact zero_mem _
  | cons p _ ih => exact add_mem (prodQ (w p.1) (w p.2)) ih

private theorem six {p q : Signal 6}
    (h : ∀ a b c d e f : B, p ![a,b,c,d,e,f] = q ![a,b,c,d,e,f]) : p = q := by
  ext x
  have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5] := by ext i; fin_cases i <;> rfl
  rw [he]; exact h _ _ _ _ _ _

private def inverseA : Fin 6 → Signal 6 :=
  ![X 1, X 0 + X 3, X 3 + X 5, X 1 + X 2 + X 4 + X 5, X 3, X 2 + X 3]

private theorem resistA : Resistant (diff killer dirA) := by
  have eq : diff killer dirA =
      pol [(6,6),(1,6),(0,1),(2,6),(0,2),(1,2),(3,6),(1,3),(2,3),(4,6),(3,4),(0,5),(1,5),(3,5)] := by
    apply six; decide +kernel
  apply rank_resistant (z := pol [(0,1),(2,5)]) (by rw [eq]; exact deg _) (deg _)
  refine dual_certificate X inverseA coordinate ?_ (by decide +kernel)
  intro i
  fin_cases i <;> simp [inverseA] <;> repeat first | exact coordinate _ | apply add_mem

private def inverseB : Fin 6 → Signal 6 :=
  ![X 2 + X 3 + X 4, X 3, X 0 + X 3 + X 4, X 0 + X 1 + X 2 + X 5, X 0 + X 2 + X 5, X 3 + X 4]

private theorem resistB : Resistant (diff killer dirB) := by
  have eq : diff killer dirB =
      pol [(6,6),(0,6),(3,6),(1,3),(2,3),(0,4),(2,4),(3,5),(4,5)] := by
    apply six; decide +kernel
  apply rank_resistant (z := pol [(0,2),(1,3)]) (by rw [eq]; exact deg _) (deg _)
  refine dual_certificate X inverseB coordinate ?_ (by decide +kernel)
  intro i
  fin_cases i <;> simp [inverseB] <;> repeat first | exact coordinate _ | apply add_mem

private def inverseC : Fin 6 → Signal 6 :=
  ![X 1 + X 4, X 0, X 4 + X 5, X 4, X 0 + X 2 + X 3 + X 5, X 2 + X 4]

private theorem resistC : Resistant (diff killer (dirA+dirB)) := by
  have eq : diff killer (dirA+dirB) =
      pol [(6,6),(0,6),(1,6),(0,1),(2,6),(0,2),(1,2),(4,6),(0,4),(2,4),(3,4),(0,5),(1,5),(4,5)] := by
    apply six; decide +kernel
  apply rank_resistant (z := pol [(0,1),(2,5)]) (by rw [eq]; exact deg _) (deg _)
  refine dual_certificate X inverseC coordinate ?_ (by decide +kernel)
  intro i
  fin_cases i <;> simp [inverseC] <;> repeat first | exact coordinate _ | apply add_mem

theorem killer_linear : waist_quad killer ≤ 2 := by
  let a : Signal 6 := X 1 + X 2 + X 3 + X 5
  let b : Signal 6 := X 0 + X 2 + X 4 + X 5
  let V := plus (plus 1 a) b
  have ha : a ∈ A 6 := add_mem (add_mem (add_mem (coordinate _) (coordinate _))
    (coordinate _)) (coordinate _)
  have hb : b ∈ A 6 := add_mem (add_mem (add_mem (coordinate _) (coordinate _))
    (coordinate _)) (coordinate _)
  have e : killer =
      pol [(6,6),(0,6),(1,6),(2,6),(3,6),(1,3),(4,6),(0,4),(1,5),(3,5)] +
      a*pol [(0,1),(0,2),(1,2),(2,4),(3,4)] + b*pol [(0,2),(1,2),(1,3),(2,3)] +
      (a*b)*pol [(0,3),(1,3)] := by
    apply six; decide +kernel
  have u : a ∈ flat V 1 := frozen (mem_sup_left (new_mem _ _))
  have v : b ∈ flat V 1 := frozen (new_mem _ _)
  apply waist_le (t := .linear) (V := V) (.step (.step .start ha) hb)
  rw [e]
  exact add_mem (add_mem (add_mem (global_flat (deg _)) (flat_scale u (global_flat (deg _))))
    (flat_scale v (global_flat (deg _)))) (flat_scale (flat_scale u v) (global_flat (deg _)))

theorem killer_quadratic : waist .quad killer ≤ 1 := by
  let q := pol [(0,1),(0,2),(1,2),(1,3),(2,3),(3,4),(0,5),(1,5),(3,5),(0,6),(2,6)]
  have e : killer =
      pol [(6,6),(1,6),(2,6),(1,2),(3,6),(2,3),(4,6),(0,4),(2,4),(0,5),(1,5),(2,5),(3,5)] +
      q*pol [(0,6),(0,1),(0,2),(1,2),(3,6),(4,6),(0,4),(2,4),(3,4),(5,6),(0,5),(1,5),(4,5)] := by
    apply six; decide +kernel
  rw [e]
  exact waist_le (.step .start (a := q) (deg _)) (add_mem (global_flat (deg _))
    (flat_scale (frozen (new_mem _ _)) (global_flat (deg _))))

theorem killer_exact : waist_quad killer = 2 ∧ waist_SR1 killer = 2 ∧
    waist .quad killer = 1 ∧ MCle killer 4 ∧ ¬ MCle killer 3 := by
  have h := killer_lower resistA resistB resistC
  have l := (hierarchy killer).2.2
  have u := killer_linear
  have g : 1 ≤ waist .quad killer := by
    by_contra! hg
    obtain ⟨V,hV,hf⟩ := waist_spec .quad killer
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hg)] at hV
    cases hV
    have : waist_quad killer ≤ 0 := waist_le .start hf
    omega
  exact ⟨by omega,by omega,le_antisymm killer_quadratic g,killer_program,fun hc => by
    have := sr_wall hc; omega⟩

end RhoFloor.Track80.Scrambler
