module

public import RhoFloor.Frontier.Track58Pfaffian

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

open Matrix
open scoped Matrix
variable {K : Type} [Field K] [CharZero K]

theorem skew_scalar {c : K} (h : c = -c) : c = 0 :=
  (mul_eq_zero.mp (show (2:K)*c = 0 by linear_combination h)).resolve_left (by norm_num)

omit [CharZero K] in
theorem inverse_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) K) [Invertible A]
    (h : Aᵀ = -A) : (⅟A)ᵀ = -(⅟A) := by
  have h₁ := congrArg Matrix.transpose (mul_invOf_self A)
  rw [transpose_mul,h,Matrix.mul_neg,transpose_one,neg_eq_iff_eq_neg] at h₁
  calc
    _ = ((⅟A)ᵀ * A) * ⅟A := by rw [Matrix.mul_assoc,mul_invOf_self,Matrix.mul_one]
    _ = _ := by rw [h₁,Matrix.neg_mul,Matrix.one_mul]

theorem skew_square_field (m : ℕ) (M : Matrix (Fin (2*m)) (Fin (2*m)) K)
    (hs : Mᵀ = -M) : IsSquare M.det := by
  induction m with
  | zero => exact ⟨1,by simp⟩
  | succ m ih =>
    let e : Fin 2 ⊕ Fin (2*m) ≃ Fin (2*(m+1)) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let i := e (Sum.inl 0)
    by_cases hm : ∀ j, M i j = 0
    · rw [det_eq_zero_of_row_eq_zero i hm]
      exact ⟨0,by simp⟩
    push Not at hm
    obtain ⟨j,hj⟩ := hm
    have hji : i ≠ j := by
      rintro rfl
      exact hj (skew_scalar (congrFun (congrFun hs i) i))
    let g := e.trans (Equiv.swap (e (Sum.inl 1)) j)
    let N := M.submatrix g g
    have hN (a b) : N b a = -N a b := congrFun (congrFun hs (g a)) (g b)
    let A := N.toBlocks₁₁
    let B := N.toBlocks₁₂
    let C := N.toBlocks₂₁
    let D := N.toBlocks₂₂
    have ha : Aᵀ = -A := by ext a b; exact hN (.inl a) (.inl b)
    have hb : Bᵀ = -C := by ext a b; exact hN (.inr a) (.inl b)
    have hc : Cᵀ = -B := by ext a b; exact hN (.inl a) (.inr b)
    have hd : Dᵀ = -D := by ext a b; exact hN (.inr a) (.inr b)
    have hd₀ : A.det = (M i j)^2 := by
      have hg0 : g (Sum.inl 0) = i := Equiv.swap_apply_of_ne_of_ne
        (e.injective.ne (show (Sum.inl 0 : Fin 2 ⊕ Fin (2*m)) ≠ Sum.inl 1 by simp)) hji
      have hg1 : g (Sum.inl 1) = j := Equiv.swap_apply_left (e (Sum.inl 1)) j
      have ha0 (k) : A k k = 0 := skew_scalar (hN (.inl k) (.inl k))
      have ha1 : A 1 0 = -A 0 1 := hN (.inl 0) (.inl 1)
      have ha2 : A 0 1 = M i j := by change M (g _) (g _) = _; rw [hg0,hg1]
      rw [det_fin_two,ha0,ha0,ha1,ha2]; ring
    let _ := Matrix.invertibleOfIsUnitDet A (hd₀.symm ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hj))
    have hS : (D-C*⅟A*B)ᵀ = -(D-C*⅟A*B) := by
      rw [transpose_sub,transpose_mul,transpose_mul,hd,hb,hc,inverse_skew A ha]
      simp [Matrix.mul_assoc]; abel
    have he : M.det = A.det * (D-C*⅟A*B).det := by
      rw [← det_fromBlocks₁₁]
      simp [A,B,C,D,N,fromBlocks_toBlocks]
    rw [he,hd₀]
    exact (show IsSquare ((M i j)^2) from ⟨_,sq _⟩).mul (ih _ hS)

theorem skew_square_ring {R : Type} [CommRing R] [IsDomain R] [CharZero R] [IsIntegrallyClosed R]
    (m : ℕ) (M : Matrix (Fin (2*m)) (Fin (2*m)) R) (hs : Mᵀ = -M) : IsSquare M.det := by
  let φ := algebraMap R (FractionRing R)
  have h : (φ.mapMatrix M)ᵀ = -φ.mapMatrix M := by
    ext i j
    change φ (M j i) = -φ (M i j)
    rw [show M j i = -M i j from congrFun (congrFun hs i) j,map_neg]
  obtain ⟨a,ha⟩ := skew_square_field m _ h
  rw [← RingHom.map_det, ← sq] at ha
  have hi : IsIntegral R a := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [← ha]; exact isIntegral_algebraMap)
  obtain ⟨b,hb⟩ := (isIntegrallyClosed_iff (FractionRing R)).mp inferInstance hi
  refine ⟨b,IsFractionRing.injective R (FractionRing R) ?_⟩
  rw [map_mul,hb,← sq]
  exact ha


open MvPolynomial
abbrev CubicEquations := MvPolynomial (Mat₃ ℂ) ℂ

def triForm (a b c : Mat₃ ℂ) : CubicEquations :=
  X (a+b+c) - X (a+b) - X (a+c) - X (b+c) + X a + X b + X c

def universalK := skewBlock fun r i j => triForm (P_wit ℂ r) (unitCell j) (unitCell i)

def universalMinor := universalK.submatrix skipFirst skipFirst

theorem universal_skew : universalMinorᵀ = -universalMinor := by
  have h (a b c) : triForm a b c = triForm a c b := by
    unfold triForm; rw [add_right_comm a b c,add_comm b c]; ring
  have he : universalKᵀ = -universalK := by
    ext ⟨i,u⟩ ⟨j,v⟩
    fin_cases i <;> fin_cases j <;>
      simp [universalK,skewBlock,fun x => h x (unitCell u) (unitCell v)]
  rw [universalMinor,transpose_submatrix,he]
  rfl

theorem universal_eval (f : Mat₃ ℂ → ℂ) :
    MvPolynomial.eval f universalMinor.det = (principal f (P_wit ℂ)).det := by
  have h : (MvPolynomial.eval f).mapMatrix universalK = symK1 f (P_wit ℂ) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    fin_cases i <;> fin_cases j <;>
      simp [universalK,skewBlock,symK1,triForm,tri]
  rw [RingHom.map_det]
  exact congrArg (fun M => (M.submatrix skipFirst skipFirst).det) h

theorem universal_degree : universalMinor.det.totalDegree = 26 := by
  have h (a b c) : (triForm a b c).IsHomogeneous 1 := by
    unfold triForm
    repeat first | apply IsHomogeneous.add | apply IsHomogeneous.sub | apply isHomogeneous_X
  have he (i j : Place) : (universalK i j).IsHomogeneous 1 := by
    obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    fin_cases i <;> fin_cases j <;> simp [universalK,skewBlock] <;>
      first | apply isHomogeneous_zero | apply h | exact (h _ _ _).neg
  have hn : universalMinor.det ≠ 0 := by
    intro hz
    exact symK1_perm3_nonzero (by norm_num : (2:ℂ) ≠ 0)
      (by rw [← universal_eval,hz,map_zero])
  apply IsHomogeneous.totalDegree _ hn
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have hp : (∏ i, universalMinor (σ i) i).IsHomogeneous 26 := by
    simpa using IsHomogeneous.prod univ (fun i => universalMinor (σ i) i) (fun _ => 1)
      (fun _ _ => he _ _)
  simpa using hp.C_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- The square root is specified up to global sign. Variables denote evaluation
functionals on cubics, so the equation has degree thirteen in cubic data. -/
theorem degree13_pfaffian_separator :
    ∃ Q : CubicEquations, Q.totalDegree = 13 ∧ Q^2 = universalMinor.det ∧
      (∀ f ∈ closure (detOrbit ℂ), MvPolynomial.eval f Q = 0) ∧
      (MvPolynomial.eval perm₃ Q = 2 ∨ MvPolynomial.eval perm₃ Q = -2) := by
  obtain ⟨Q,hQ⟩ := skew_square_ring 13 universalMinor universal_skew
  have h : universalMinor.det = Q*Q := hQ
  have ht := universal_degree
  have hn : Q ≠ 0 := by
    rintro rfl
    rw [h,zero_mul,MvPolynomial.totalDegree_zero] at ht
    contradiction
  rw [h,MvPolynomial.totalDegree_mul_of_isDomain hn hn] at ht
  refine ⟨Q,by omega,by rw [sq,← h],?_,?_⟩
  · intro f hf
    have he := universal_eval f
    rw [h,map_mul,principal_vanishes _ hf] at he
    exact (mul_eq_zero.mp he).elim id id
  · have he := universal_eval perm₃
    rw [h,map_mul,symK1_perm3_pfaffian26_deg13_cert,← sq] at he
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he

end
end RhoFloor.Track58
