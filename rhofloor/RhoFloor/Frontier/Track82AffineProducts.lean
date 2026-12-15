module

public import RhoFloor.Frontier.Track82Plotkin

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

variable {K I : Type} [Field K] [Algebra B K] [Fintype I] {j k : ℕ}

/-- Affine inputs to independent gates, followed by affine readout. -/
structure Products (K I : Type) [Field K] [Algebra B K] [Fintype I] (j : ℕ) where
  a : I → Pairs K j →ₗ[B] B
  b : I → Pairs K j →ₗ[B] B
  u : I → B
  v : I → B
  c : I → Fin j → K
  bias : Fin j → K
  wire : Fin j → Pairs K j →ₗ[B] K
  correct : ∀ (x : Pairs K j) l, (x l).1 * (x l).2 = bias l + wire l x +
    ∑ i, ((a i x + u i) * (b i x + v i)) • c i l

def Products.polar (C : Products K I j) : Quadratic K I j := by
  refine ⟨C.a,C.b,C.c,?_⟩
  intro x y l
  have h : (x l).1*(y l).2+(x l).2*(y l).1 =
      ((x+y) l).1*((x+y) l).2 - (x l).1*(x l).2 - (y l).1*(y l).2 +
        ((0 : Pairs K j) l).1*((0 : Pairs K j) l).2 := by simp; ring
  rw [h,C.correct,C.correct,C.correct,C.correct,map_add,map_zero]
  let g (z : Pairs K j) (i : I) := ((C.a i z+C.u i)*(C.b i z+C.v i)) • C.c i l
  trans ∑ i, (g (x+y) i - g x i - g y i + g 0 i)
  · simp only [g,sum_add_distrib,sum_sub_distrib]; abel
  apply sum_congr rfl
  intro i _
  simp only [g,← sub_smul,← add_smul,map_add,map_zero]
  congr 1
  ring

theorem affine_plotkin [Fintype K] (C : Products K I j)
    (e : K ≃ₗ[B] Cube k) (hk : 0 < k) :
    2*k*(2^k-1)*j ≤ 2^k * Fintype.card I := plotkin C.polar e hk

theorem affine_four (e : K ≃ₗ[B] Cube 2) (j : ℕ) :
    Nonempty (Products K (Fin j × Fin 3) j) ∧
    ∀ (I : Type) [Fintype I], Products K I j → 3*j ≤ Fintype.card I := by
  refine ⟨⟨⟨(f4Circuit e j).a,(f4Circuit e j).b,0,0,(f4Circuit e j).c,0,0,?_⟩⟩,
    fun I _ C => (quadratic_four e j).2 I C.polar⟩
  intro x l
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single l]
  · rw [f4_product e (x l).1 (x l).2,Fin.sum_univ_three]
    simp [f4Circuit]
  · intro i hi; simp [f4Circuit,hi]

end RhoFloor.Track82
