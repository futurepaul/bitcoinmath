module

public import RhoFloor.Frontier.Track82Asymmetric

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open LinearMap Function
variable {n : ℕ}

private theorem factorMap (f : Cube 3 →ₗ[B] Cube n) (g : Cube 3 →ₗ[B] Cube 2)
    (h : ker f ≤ ker g) : ∃ P : Cube n →ₗ[B] Cube 2, ∀ x, P (f x) = g x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨P,hP⟩ := (g.comp s).exists_extend
  refine ⟨P,fun x => ?_⟩
  have he : f (s (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  refine (LinearMap.congr_fun hP (f.rangeRestrict x)).trans ?_
  apply sub_eq_zero.mp
  change g _ - g x = _
  rw [← map_sub]
  exact h (by rw [mem_ker,map_sub,he,sub_self])

theorem chart (v : Cube 2 → Cube n) (hv : Injective v) :
    ∃ P : Cube n →ₗ[B] Cube 2, ∀ i, P (v i + v 0) = i := by
  let a := v ![1,0] + v 0
  let b := v ![0,1] + v 0
  let c := v ![1,1] + v 0
  let f : Cube 3 →ₗ[B] Cube n := {
    toFun := fun x => x 0 • a + x 1 • b + x 2 • c
    map_add' := by intros; simp only [Pi.add_apply,add_smul]; abel
    map_smul' := by intros; simp [smul_add,mul_smul] }
  let g : Cube 3 →ₗ[B] Cube 2 := {
    toFun := fun x => ![x 0 + x 2,x 1 + x 2]
    map_add' := by intros; ext i; fin_cases i <;> simp <;> abel
    map_smul' := by intros; ext i; fin_cases i <;> simp [mul_add] }
  have e (i j : Cube 2) (h : i ≠ j) : v i + v j ≠ 0 := by
    intro he
    exact h (hv (add_right_cancel (he.trans (double _).symm)))
  have d (i j : Cube 2) (h : i ≠ j) : v i + v 0 + (v j + v 0) ≠ 0 := by
    rw [add_add_add_comm,double,add_zero]
    exact e i j h
  have q : ker f ≤ ker g := by
    intro x hx
    rw [mem_ker] at hx ⊢
    rcases bit (x 0) with h|h <;> rcases bit (x 1) with i|i <;> rcases bit (x 2) with j|j <;>
      simp [f,a,b,c,h,i,j] at hx <;>
      first | exact (e _ _ (by decide) hx).elim
            | exact (d _ _ (by decide) hx).elim
            | ext l; fin_cases l <;> simp [g,h,i,j]
  obtain ⟨P,hP⟩ := factorMap f g q
  have ha : P a = ![1,0] := by simpa [f,g] using hP ![1,0,0]
  have hb : P b = ![0,1] := by simpa [f,g] using hP ![0,1,0]
  have hc : P c = ![1,1] := by simpa [f,g] using hP ![0,0,1]
  refine ⟨P,fun i => ?_⟩
  have hi : i = ![i 0,i 1] := by ext l; fin_cases l <;> rfl
  rw [hi]
  rcases bit (i 0) with h|h <;> rcases bit (i 1) with j|j <;> rw [h,j]
  · rw [show (![0,0] : Cube 2) = 0 by decide,double,map_zero]
  · exact hb
  · exact ha
  · exact hc

theorem complement (P : Cube n →ₗ[B] Cube 2) (hp : Surjective P) :
    ∃ L : Cube n →ₗ[B] Cube (n-2), ∀ x y, P x = P y → L x = L y → x = y := by
  have hr := P.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hp,finrank_top] at hr
  simp [Cube,Word] at hr
  let e : ker P ≃ₗ[B] Cube (n-2) := LinearEquiv.ofFinrankEq _ _ (by simp [Cube,Word]; omega)
  obtain ⟨L,hL⟩ := e.toLinearMap.exists_extend
  refine ⟨L,fun x y h g => ?_⟩
  let z : ker P := ⟨x-y,by rw [mem_ker,map_sub,h,sub_self]⟩
  have hz : e z = 0 := by
    change e.toLinearMap z = _
    rw [← hL]
    change L (x-y) = _
    rw [map_sub,g,sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (e.map_eq_zero_iff.mp hz))

end RhoFloor.Track82
