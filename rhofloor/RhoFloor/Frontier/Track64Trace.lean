module

public import RhoFloor.Frontier.Track61ComplexFermatAndHessAlg

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

def cubicNorm (x y z : ℂ) := x^3 - 9*y^3 + 81*z^3 + 27*x*y*z

theorem sym3TraceCube_norm_values :
    cubicNorm 180 (-50) 18 = 3055392 ∧
    cubicNorm (-618) 405 (-225) = -236029032 ∧
    cubicNorm 8227 (-3737) 2220 = 69934528000 ∧
    cubicNorm 605 1258 (-555) = -42948542008 := by
  norm_num [cubicNorm]

private theorem norm_test (c : ℂ) (h : c^3 = -9) (x y z : ℂ)
    (hn : cubicNorm x y z ≠ 0) : x + y*c + z*c^2 ≠ 0 := by
  intro he
  apply hn
  unfold cubicNorm
  linear_combination
    (x^2+9*y*z-(x*y+9*z^2)*c+(y^2-x*z)*c^2)*he -
    (y*(y^2-x*z)-z*(x*y+9*z^2)+c*z*(y^2-x*z))*h

theorem sym3TraceCube_branch_norms_ne_zero (c : ℂ) (h : c^3 = -9) :
    180 - 50*c + 18*c^2 ≠ 0 ∧ 3 ≠ (0:ℂ) ∧ 1+c ≠ 0 ∧ 2+c ≠ 0 ∧
    -618 + 405*c - 225*c^2 ≠ 0 ∧ 8227 - 3737*c + 2220*c^2 ≠ 0 ∧
    605 + 1258*c - 555*c^2 ≠ 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := sym3TraceCube_norm_values
  refine ⟨?_,by norm_num,?_,?_,?_,?_,?_⟩
  · convert norm_test c h 180 (-50) 18 (by rw [h0]; norm_num) using 1; ring
  · simpa using norm_test c h 1 1 0 (by norm_num [cubicNorm])
  · simpa using norm_test c h 2 1 0 (by norm_num [cubicNorm])
  · convert norm_test c h (-618) 405 (-225) (by rw [h1]; norm_num) using 1; ring
  · convert norm_test c h 8227 (-3737) 2220 (by rw [h2]; norm_num) using 1; ring
  · convert norm_test c h 605 1258 (-555) (by rw [h3]; norm_num) using 1; ring

abbrev Six := Fin 6 → ℂ
def sym3TraceCubeForm (x : Six) :=
  x 0^3 + x 1^3 + x 2^3 + 3*(x 0+x 1)*x 3^2 + 3*(x 0+x 2)*x 4^2 +
    3*(x 1+x 2)*x 5^2 + 6*x 3*x 4*x 5

def sym3Matrix (x : Six) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x 0, x 3, x 4; x 3, x 1, x 5; x 4, x 5, x 2]

theorem sym3TraceCubeForm_eq_trace (x : Six) :
    sym3TraceCubeForm x = Matrix.trace (sym3Matrix x ^ 3) := by
  simp [sym3TraceCubeForm,sym3Matrix,Matrix.trace,Fin.sum_univ_succ,pow_succ]
  ring

def diagonalPoint (c : ℂ) : Six := ![1,2,c,0,0,0]

private theorem smooth_trace (c : ℂ) (hc : c^3 = -9) :
    SmoothZero sym3TraceCubeForm (diagonalPoint c) := by
  refine ⟨by norm_num [sym3TraceCubeForm,diagonalPoint,hc],![1,0,0,0,0,0],3,by norm_num,?_⟩
  have h := (((hasDerivAt_id' (0:ℂ)).const_add 1).pow 3).add_const (-1)
  convert h using 1
  · funext t; simp [sym3TraceCubeForm,diagonalPoint,hc]; ring
  · norm_num

private theorem two_constraints (W : Space (Fin 6)) (h : 2 < finrank ℂ W)
    (i j : Fin 6) : ∃ x ∈ W, x ≠ 0 ∧ x i = 0 ∧ x j = 0 := by
  let L := ((LinearMap.proj i).prod (LinearMap.proj j) : Six →ₗ[ℂ] ℂ × ℂ).comp W.subtype
  have h₁ := L.finrank_range_add_finrank_ker
  have h₂ := L.range.finrank_le
  rw [Module.finrank_prod,Module.finrank_self] at h₂
  obtain ⟨x,hx,hne⟩ := exists_mem_ne_zero_of_ne_bot (show L.ker ≠ ⊥ by
    intro he; rw [he,finrank_bot] at h₁; omega)
  exact ⟨x.val,x.property,fun h => hne (Subtype.ext h),Prod.mk.inj (show (x.val i,x.val j) = (0,0) from hx)⟩

private def Q (c : ℂ) (x : Six) :=
  18*x 1^2 + 3*x 3^2 + (1+c)*x 4^2 + (2+c)*x 5^2

private theorem slice (c : ℂ) (hc : c^3 = -9) (W : Space (Fin 6))
    (hw : diagonalPoint c ∈ W) (hz : ∀ x ∈ W, sym3TraceCubeForm x = 0)
    (x : Six) (hx : x ∈ W) (h2 : x 2 = 0) : x 0 = -4*x 1 ∧ Q c x = 0 := by
  have h := hz _ (W.add_mem hw hx)
  have k := hz _ (W.sub_mem hw hx)
  have l := hz _ hx
  simp [sym3TraceCubeForm,diagonalPoint,h2] at h k l
  have e : x 0 = -4*x 1 := by linear_combination (h-k-2*l)/6
  refine ⟨e,?_⟩
  unfold Q
  rw [e] at h k
  linear_combination (h+k-2*hc)/6

private theorem branch (t u h l : ℂ) (hh : h ≠ 0) (hr : -63*h - 54*l ≠ 0)
    (hq : 18*t^2 + h*u^2 = 0) (hf : -63*t^3 + 3*l*t*u^2 = 0) :
    t = 0 ∧ u = 0 := by
  have he : (-63*h - 54*l)*t^3 = 0 := by linear_combination h*hf - 3*l*t*hq
  have ht : t = 0 := by simpa using (mul_eq_zero.mp he).resolve_left hr
  rw [ht] at hq
  exact ⟨ht,by simpa [hh] using hq⟩

private theorem no_three (c : ℂ) (hc : c^3 = -9) (W : Space (Fin 6))
    (hw : diagonalPoint c ∈ W) (hz : ∀ x ∈ W, sym3TraceCubeForm x = 0) :
    finrank ℂ W ≤ 2 := by
  by_contra! h
  obtain ⟨_,h₁,h₂,h₃,_⟩ := sym3TraceCube_branch_norms_ne_zero c hc
  obtain ⟨e,he,ne,e2,e1⟩ := two_constraints W h 2 1
  obtain ⟨e0,qe⟩ := slice c hc W hw hz e he e2
  rw [e1,mul_zero] at e0
  have z := hz _ he
  simp [sym3TraceCubeForm,e0,e1,e2] at z
  have sep (x : Six) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0)
      (h3 : x 3 = 0) (h4 : x 4 = 0) (h5 : x 5 = 0) : x = 0 := by
    funext i; fin_cases i <;> assumption
  have cross (x : Six) (hx : x ∈ W) (h2 : x 2 = 0) :
      3*e 3*x 3 + (1+c)*e 4*x 4 + (2+c)*e 5*x 5 = 0 := by
    have q := (slice c hc W hw hz (e+x) (add_mem he hx) (by simp [e2,h2])).2
    have qx := (slice c hc W hw hz x hx h2).2
    simp only [Q,Pi.add_apply,e1] at q qe qx
    linear_combination (q-qe-qx)/2
  simp only [Q,e1] at qe
  rcases z with (e3|e4)|e5
  · have en : e 5 ≠ 0 := by
      intro h5
      exact ne (sep e e0 e1 e2 e3 (by simpa [e3,h5,h₂] using qe) h5)
    obtain ⟨x,hx,nx,x2,x4⟩ := two_constraints W h 2 4
    have x5 : x 5 = 0 := by simpa [e3,x4,h₃,en] using cross x hx x2
    obtain ⟨x0,qx⟩ := slice c hc W hw hz x hx x2
    obtain ⟨x1,x3⟩ := branch (x 1) (x 3) 3 (-3) h₁ (by norm_num)
      (by simpa [Q,x4,x5] using qx) (by
        have hf := hz _ hx
        simp [sym3TraceCubeForm,x0,x2,x4,x5] at hf
        linear_combination hf)
    exact nx (sep x (by rw [x0,x1,mul_zero]) x1 x2 x3 x4 x5)
  · have en : e 5 ≠ 0 := by
      intro h5
      exact ne (sep e e0 e1 e2 (by simpa [e4,h5] using qe) e4 h5)
    obtain ⟨x,hx,nx,x2,x3⟩ := two_constraints W h 2 3
    have x5 : x 5 = 0 := by simpa [e4,x3,h₃,en] using cross x hx x2
    obtain ⟨x0,qx⟩ := slice c hc W hw hz x hx x2
    have hr : -63*(1+c) - 54*(-4) ≠ 0 := by
      convert norm_test c hc 153 (-63) 0 (by norm_num [cubicNorm]) using 1; ring
    obtain ⟨x1,x4⟩ := branch (x 1) (x 4) (1+c) (-4) h₂ hr
      (by simpa [Q,x3,x5] using qx) (by
        have hf := hz _ hx
        simp [sym3TraceCubeForm,x0,x2,x3,x5] at hf
        linear_combination hf)
    exact nx (sep x (by rw [x0,x1,mul_zero]) x1 x2 x3 x4 x5)
  · have en : e 4 ≠ 0 := by
      intro h4
      exact ne (sep e e0 e1 e2 (by simpa [h4,e5] using qe) h4 e5)
    obtain ⟨x,hx,nx,x2,x3⟩ := two_constraints W h 2 3
    have x4 : x 4 = 0 := by simpa [e5,x3,h₂,en] using cross x hx x2
    obtain ⟨x0,qx⟩ := slice c hc W hw hz x hx x2
    have hr : -63*(2+c) - 54*1 ≠ 0 := by
      convert norm_test c hc (-180) (-63) 0 (by norm_num [cubicNorm]) using 1; ring
    obtain ⟨x1,x5⟩ := branch (x 1) (x 5) (2+c) 1 h₃ hr
      (by simpa [Q,x3,x4] using qx) (by
        have hf := hz _ hx
        simp [sym3TraceCubeForm,x0,x2,x3,x4] at hf
        linear_combination hf)
    exact nx (sep x (by rw [x0,x1,mul_zero]) x1 x2 x3 x4 x5)

theorem complex_sym3_traceCube_border_dc_ge_4 :
    4 ≤ borderDC ℂ sym3TraceCubeForm := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-9 : ℂ) (by decide : 0 < 3)
  have ha : alphaLin ℂ sym3TraceCubeForm (diagonalPoint c) ≤ 2 := by
    apply csSup_le'
    rintro _ ⟨W,hw,hz,rfl⟩
    exact no_three c hc W hw hz
  have hom (t : ℂ) (x : Six) : sym3TraceCubeForm (t • x) = t^3 * sym3TraceCubeForm x := by
    simp [sym3TraceCubeForm]; ring
  refine le_trans ?_ (grassmannian_linearSubspace_border_dc_lb
    (by unfold sym3TraceCubeForm; fun_prop) hom (smooth_trace c hc))
  change ((4 : ℕ) : ℕ∞) ≤ _
  rw [Nat.cast_le,Fintype.card_fin]
  omega

end
end RhoFloor.Track64
