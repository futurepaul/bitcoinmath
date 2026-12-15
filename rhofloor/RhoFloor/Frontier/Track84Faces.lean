module

public import RhoFloor.Frontier.Track84Pairs

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {I : Type}

def third (u v w : Word I) : SignalOn I →ₗ[B] B :=
  let ev := LinearMap.proj (R := B) (φ := fun _ : Word I => B)
  ev 0 + ev u + (ev v + ev (u+v)) + (ev w + ev (u+w) + (ev (v+w) + ev (u+(v+w))))

private theorem sq_identity : ∀ a b c d e f g h : B,
    a*e+b*f+(c*g+(b+c+a)*(f+g+e))+
      (d*h+(b+d+a)*(f+h+e)+((c+d+a)*(g+h+e)+(b+(c+d+a)+a)*(f+(g+h+e)+e))) = 0 := by
  decide

theorem third_low (u v w : Word I) : vars I ^ 2 ≤ (third u v w).ker := by
  rw [sq]; apply Submodule.mul_le.mpr
  intro a ha b hb
  rw [LinearMap.mem_ker]
  change a 0*b 0+a u*b u+(a v*b v+a (u+v)*b (u+v))+
    (a w*b w+a (u+w)*b (u+w)+(a (v+w)*b (v+w)+a (u+(v+w))*b (u+(v+w)))) = 0
  simp only [difference_aff ha, difference_aff hb]
  exact sq_identity _ _ _ _ _ _ _ _

def faces : SignalOn (Fin 4) →ₗ[B] Cube 4 :=
  LinearMap.pi fun i => third (Pi.single (i+1) 1) (Pi.single (i+2) 1) (Pi.single (i+3) 1)

def inv4 (x : Cube 4) : Cube 4 :=
  let g₁ := x 1*x 2
  let g₂ := (g₁+x 0+x 1+x 2)*x 3
  let g₃ := (x 0+x 1+x 2)*(1+x 0+x 1+x 3+g₁)
  let g₄ := (1+x 0+x 2+g₁)*(x 1+x 2+g₂)
  let g₅ := (x 1+x 3)*(x 1+x 2+g₁+g₂+g₄)
  ![x 0+x 1+x 3+g₂+g₃,x 1+x 3+g₄,x 3+g₂+g₃+g₅,x 1+x 2+x 3+g₂]

def gf16Mul (x y : Cube 4) : Cube 4 :=
  let p₄ := x 1*y 3+x 2*y 2+x 3*y 1
  let p₅ := x 2*y 3+x 3*y 2
  let p₆ := x 3*y 3
  ![x 0*y 0+p₄,x 0*y 1+x 1*y 0+p₄+p₅,x 0*y 2+x 1*y 1+x 2*y 0+p₅+p₆,
    x 0*y 3+x 1*y 2+x 2*y 1+x 3*y 0+p₆]

theorem inv4_correct (x : Cube 4) :
    (inv4 0 = 0) ∧ (x ≠ 0 → gf16Mul x (inv4 x) = ![1,0,0,0]) := by
  constructor
  · ext i; fin_cases i <;> decide
  have hx : x = ![x 0,x 1,x 2,x 3] := by ext i; fin_cases i <;> rfl
  have test : ∀ a b c d : B, (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      ∀ i : Fin 4, gf16Mul ![a,b,c,d] (inv4 ![a,b,c,d]) i = ![1,0,0,0] i := by decide
  intro hn
  rw [hx]
  rcases test (x 0) (x 1) (x 2) (x 3) with ⟨h₀,h₁,h₂,h₃⟩|h
  · exact (hn (by rw [hx,h₀,h₁,h₂,h₃]; ext i; fin_cases i <;> rfl)).elim
  exact funext h

def invWitness : Fin 4 → SignalOn (Fin 4) :=
  ![coords inv4 3,coords inv4 2,coords inv4 1,coords inv4 0+coords inv4 3]

theorem inv4_rank : 4 ≤ cubicRank inv4 := by
  apply rank_witness _ faces
  · intro f hf; ext i; exact third_low _ _ _ hf
  intro i
  refine ⟨invWitness i,?_,?_⟩
  · fin_cases i
    · exact aff_mem _ 3
    · exact aff_mem _ 2
    · exact aff_mem _ 1
    exact add_mem (aff_mem _ 0) (aff_mem _ 3)
  intro j
  fin_cases i <;> fin_cases j <;> decide

theorem inv4_cost : Computes inv4 5 := by
  let x := coords (id : Cube 4 → _)
  have h (i) : x i ∈ vars (Fin 4) := aff_mem _ _
  have c := one_le.mp (aff_one x)
  have p := Program.gate .start (h 1) (h 2)
  have a := new_mem (vars (Fin 4)) (x 1*x 2)
  have b := add_mem (add_mem (add_mem a (p.le (h 0))) (p.le (h 1))) (p.le (h 2))
  have q := p.gate b (p.le (h 3))
  have ha := mem_sup_left (T := B ∙ ((x 1*x 2+x 0+x 1+x 2)*x 3)) a
  have hb := new_mem (plus (vars (Fin 4)) (x 1*x 2)) ((x 1*x 2+x 0+x 1+x 2)*x 3)
  have r := q.gate (q.le (add_mem (add_mem (h 0) (h 1)) (h 2)))
    (add_mem (q.le (add_mem (add_mem (add_mem c (h 0)) (h 1)) (h 3))) ha)
  let g₁ := x 1*x 2
  let g₂ := (g₁+x 0+x 1+x 2)*x 3
  let g₃ := (x 0+x 1+x 2)*(1+x 0+x 1+x 3+g₁)
  let g₄ := (1+x 0+x 2+g₁)*(x 1+x 2+g₂)
  let g₅ := (x 1+x 3)*(x 1+x 2+g₁+g₂+g₄)
  let U := plus (plus (vars (Fin 4)) g₁) g₂
  let V := plus U g₃
  let W := plus V g₄
  have s : Program (vars (Fin 4)) 4 W :=
    r.gate (mem_sup_left (add_mem (q.le (add_mem (add_mem c (h 0)) (h 2))) ha))
      (mem_sup_left (add_mem (q.le (add_mem (h 1) (h 2))) hb))
  have t : Program (vars (Fin 4)) 5 (plus W g₅) :=
    s.gate (s.le (add_mem (h 1) (h 3))) (add_mem
      (mem_sup_left (mem_sup_left (add_mem (add_mem (q.le (add_mem (h 1) (h 2))) ha) hb)))
      (new_mem _ _))
  have hb' : g₂ ∈ plus W g₅ := mem_sup_left (mem_sup_left (mem_sup_left hb))
  have hc : g₃ ∈ plus W g₅ := mem_sup_left (mem_sup_left (new_mem _ _))
  have hd : g₄ ∈ plus W g₅ := mem_sup_left (new_mem _ _)
  refine ⟨_,t,aff_le ((aff_one _).trans t.le) ?_⟩
  intro i
  fin_cases i
  · exact add_mem (add_mem (t.le (add_mem (add_mem (h 0) (h 1)) (h 3))) hb') hc
  · exact add_mem (t.le (add_mem (h 1) (h 3))) hd
  · exact add_mem (add_mem (add_mem (t.le (h 3)) hb') hc) (new_mem _ _)
  exact add_mem (t.le (add_mem (add_mem (h 1) (h 2)) (h 3))) hb'

theorem inv4_pair : Exact inv4 5 ∧ Exact (duo inv4 inv4) 10 :=
  duo_exact (by decide) inv4_rank inv4_cost

end RhoFloor.Track84
