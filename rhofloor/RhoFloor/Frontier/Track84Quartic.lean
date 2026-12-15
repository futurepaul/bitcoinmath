module

public import RhoFloor.Frontier.Track84Pairs

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


def testInput (x : Cube 4) : PairBits (Fin 3) 3 :=
  Sum.elim ![x 0,x 1,x 2] ![x 3,x 3,0]

theorem test_image (x : Cube 4) : ∃ u, cyclic 3 u = testInput x := by
  by_cases h : ∃ i, ctrl (testInput x) i = 0
  · obtain ⟨i,hi⟩ := h
    obtain ⟨u,hu⟩ := (cycle_solve _ hi).surjective (dataBit (testInput x))
    refine ⟨Sum.elim (ctrl (testInput x)) u,?_⟩
    ext (j|j)
    · rfl
    exact congrFun hu j
  have hh : x 0 = 1 := (bit _).resolve_left (fun e => h ⟨0,e⟩)
  refine ⟨Sum.elim (ctrl (testInput x)) ![0,x 3,0],?_⟩
  ext (j|j)
  · rfl
  fin_cases j
  · change 0+x 0*x 3=x 3
    rw [hh,one_mul,zero_add]
  · change x 3+x 1*0=x 3
    rw [mul_zero,add_zero]
  change 0+x 2*0=0
  simp

theorem forced_quartic {G} (h : SectionOf (cyclic 3) G) (x : Cube 4) :
    dataBit (G (testInput x)) 0 + dataBit (G (testInput x)) 1 =
      x 0*x 3 + x 1*x 2*x 3 + x 0*x 1*x 2*x 3 := by
  obtain ⟨u,hu⟩ := test_image x
  have he := h u
  rw [hu] at he
  let z := G (testInput x)
  have hc : ctrl z = ctrl (testInput x) := funext fun i => congrFun he (.inl i)
  have hv (i : Fin 3) : dataBit z i + ctrl z i*dataBit z (i+1) = dataBit (testInput x) i :=
    congrFun he (.inr i)
  rw [hc] at hv
  exact (show ∀ a b c d u v w : B, u+a*v=d → v+b*w=d → w+c*u=0 →
    u+v=a*d+b*c*d+a*b*c*d by decide) _ _ _ _ _ _ _ (hv 0) (hv 1) (hv 2)

theorem no_cubic_section {G} (h : SectionOf (cyclic 3) G) :
    ¬ aff (coords G) ≤ vars (Fin 3 ⊕ Fin 3) ^ 3 := by
  intro hf
  let v := coords (id : Cube 4 → _)
  have he (i) : coords id i ∘ testInput ∈ vars (Fin 4) := by
    rcases i with i|i <;> fin_cases i
    · exact aff_mem v 0
    · exact aff_mem v 1
    · exact aff_mem v 2
    · exact aff_mem v 3
    · exact aff_mem v 3
    exact zero_mem _
  have hs := restrict_power testInput (aff_one _) he
    (hf (add_mem (aff_mem _ (Sum.inr 0)) (aff_mem _ (Sum.inr 1))))
  have ht : mon v univ ∈ vars (Fin 4) ^ 3 := by
    have h1 : v 0*v 3 ∈ vars (Fin 4) ^ 2 := by
      rw [sq]; exact mul_mem_mul (aff_mem v 0) (aff_mem v 3)
    have h2 : v 1*v 2*v 3 ∈ vars (Fin 4) ^ 3 := by
      rw [pow_succ,sq]; exact mul_mem_mul (mul_mem_mul (aff_mem v 1) (aff_mem v 2)) (aff_mem v 3)
    convert add_mem (add_mem (pow_up (aff_one _) (show 2 ≤ 3 by decide) h1) h2) hs using 1
    ext x
    change (∏ i : Fin 4, x i) = x 0*x 3+x 1*x 2*x 3+
      (dataBit (G (testInput x)) 0 + dataBit (G (testInput x)) 1)
    rw [forced_quartic h,← add_assoc,twice,zero_add]
    simp [Fin.prod_univ_succ,mul_assoc]
  have h0 := low_sum ht (by decide)
  have h1 := top_indicator (n := 4) univ univ rfl
  simp [moment,mon] at h1
  exact zero_ne_one (h0.symm.trans h1)

end RhoFloor.Track84
