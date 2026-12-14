module

public import RhoFloor.Frontier.Track58JacData

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

variable {K : Type} [Field K]

instance jac_finite (f : Five K → K) : Module.Finite K (Jac₄ f) := by
  unfold Jac₄
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

theorem jac_eval_le {m : ℕ} (f : Five K → K) (x : Fin m → Five K)
    (g : Fin m → Fin 5 × Fin 5 × Fin 5) :
    (Matrix.of fun i j => jacGenerator f (g j) (x i)).rank ≤ finrank K (Jac₄ f) := by
  let L : Jac₄ f →ₗ[K] (Fin m → K) := {
    toFun := fun u i => u.val (x i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (finrank_mono ?_).trans L.finrank_range_le
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨jacGenerator f (g j),subset_span ⟨g j,rfl⟩⟩,rfl⟩

namespace JacCert
theorem dot_eq (a b n : ℕ) : dot a b n = ∑ i ∈ range n, digit a i * digit b i := by
  induction n with
  | zero => simp [dot]
  | succ n ih => rw [dot,ih,sum_range_succ]

def minor : Matrix (Fin 65) (Fin 65) ℤ := Matrix.of fun i j => entry i j

def inverse : Matrix (Fin 65) (Fin 65) (ZMod 5) :=
  Matrix.of fun i j => (digit (icols.getD j 0) i : ZMod 5)

theorem minor_mod (i j : Fin 65) :
    (entry i j : ZMod 5) = 2 * (digit (jrows.getD i 0) j : ZMod 5) := by
  have h : entry i j % 5 = 2 * (digit (jrows.getD i 0) j : ℤ) % 5 :=
    eq_of_beq (verify_spec entry_check i j)
  have he := congrArg (fun x : ℤ => (x : ZMod 5)) h
  change ((entry i j % (↑(5:ℕ) : ℤ) : ℤ) : ZMod 5) =
    ((2 * (digit (jrows.getD i 0) j : ℤ) % (↑(5:ℕ) : ℤ) : ℤ) : ZMod 5) at he
  rw [ZMod.intCast_mod,ZMod.intCast_mod] at he
  simpa using he

theorem product : (Int.castRingHom (ZMod 5)).mapMatrix minor * inverse =
    (2 : ZMod 5) • (1 : Matrix (Fin 65) (Fin 65) (ZMod 5)) := by
  ext i j
  have he : dot (jrows.getD i 0) (icols.getD j 0) 65 % 5 = if i.val == j.val then 1 else 0 :=
    eq_of_beq (verify_spec inverse_check i j)
  have hv := congrArg (fun x : ℕ => (x : ZMod 5)) he
  simp only [ZMod.natCast_mod,dot_eq,Finset.sum_range,Nat.cast_sum,Nat.cast_mul,beq_iff_eq,
    Fin.val_inj,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero] at hv
  simp only [Matrix.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,minor,inverse,
    Matrix.of_apply,Int.coe_castRingHom,minor_mod,mul_assoc,← Finset.mul_sum,hv,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]

theorem minor_ne : minor.det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det product
  rw [Matrix.det_mul,← RingHom.map_det,h,map_zero,zero_mul,Matrix.det_smul,Matrix.det_one,
    mul_one] at he
  exact (by decide +kernel : (2:ZMod 5) ^ Fintype.card (Fin 65) ≠ 0) he.symm


theorem cast_cubic (x : Five ℤ) : ((C₅ x : ℤ) : ℚ) = C₅ (fun i => (x i : ℚ)) := by
  simp [C₅,perm₃,L₅]

theorem cast_polar (k : Fin 5) (x : Five ℤ) :
    ((polar₂ C₅ k x : ℤ) : ℚ) = polar₂ C₅ k (fun i => (x i : ℚ)) := by
  have ep : (fun i => ((Pi.single k (1:ℤ) : Five ℤ) i : ℚ)) = Pi.single k 1 := by
    funext i; by_cases he : i = k <;> simp [he]
  unfold polar₂
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,cast_cubic]
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
  rw [ep]
  congr 3 <;> funext i <;> simp [congrFun ep i]

end JacCert

open JacCert in
theorem perm3_C5_jac4_rank_65_cert : 65 ≤ finrank ℚ (Jac₄ (C₅ (R := ℚ))) := by
  let x (i : Fin 65) (k : Fin 5) := (sample i k : ℚ)
  let g (j : Fin 65) := generator j
  let A := Matrix.of fun i j => jacGenerator C₅ (g j) (x i)
  have he : (Int.castRingHom ℚ).mapMatrix minor = (2 : ℚ) • A := by
    ext i j
    change (entry i j : ℚ) = 2 * jacGenerator C₅ (g j) (x i)
    simp only [entry,Int.cast_mul,cast_polar,jacGenerator,x,g]
    ring
  have hne : A.det ≠ 0 := by
    intro hz
    have h := congrArg Matrix.det he
    rw [← RingHom.map_det, Matrix.det_smul,hz,mul_zero] at h
    change ((minor.det : ℤ) : ℚ) = 0 at h
    exact minor_ne (Int.cast_eq_zero.mp h)
  have hr : A.rank = 65 := (Matrix.rank_of_det_ne_zero hne).trans (Fintype.card_fin 65)
  exact hr.ge.trans (jac_eval_le _ x g)

section Nodes
open scoped Pointwise

def linearForms (K : Type) [Field K] : Submodule K (Five K → K) :=
  span K (Set.range (fun i : Fin 5 => fun x : Five K => x i))

def quartics (K : Type) [Field K] := linearForms K ^ 4

def mono₄ (s : Sym (Fin 5) 4) (x : Five K) := (s.val.map x).prod

theorem quartics_span : quartics K ≤ span K (Set.range (mono₄ (K := K))) := by
  rw [quartics, show linearForms K ^ 4 = linearForms K ^ 2 * linearForms K ^ 2 from pow_add _ 2 2, sq, linearForms, span_mul_span,span_mul_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩,_,⟨_,⟨c,rfl⟩,_,⟨d,rfl⟩,rfl⟩,rfl⟩
  apply subset_span
  refine ⟨⟨{a,b,c,d},by simp⟩,?_⟩
  funext x
  simp [mono₄,mul_assoc]

instance mon_finite : Module.Finite K (span K (Set.range (mono₄ (K := K)))) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

instance quartics_finite : Module.Finite K (quartics K) :=
  Module.Finite.of_injective (Submodule.inclusion quartics_span) (Submodule.inclusion_injective _)

theorem quartics_cap : finrank K (quartics K) ≤ 70 := by
  refine (finrank_mono quartics_span).trans ((finrank_range_le_card _).trans ?_)
  rw [Sym.card_sym_eq_choose,Fintype.card_fin]
  decide

def evaluate₆ (p : Fin 6 → Five K) : quartics K →ₗ[K] (Fin 6 → K) where
  toFun v i := v.val (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def CubicGradient (f : Five K → K) := ∀ k, polar₂ f k ∈ linearForms K ^ 2

theorem jac_quartic {f : Five K → K} (h : CubicGradient f) : Jac₄ f ≤ quartics K := by
  apply span_le.mpr
  rintro _ ⟨⟨k,i,j⟩,rfl⟩
  have hl (i : Fin 5) : (fun x : Five K => x i) ∈ linearForms K := subset_span ⟨i,rfl⟩
  have hm := Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (Submodule.smul_mem _ ((2:K)⁻¹) (h k)) (hl i)) (hl j)
  rw [← pow_succ,← pow_succ] at hm
  have he : jacGenerator f (k,i,j) = ((2:K)⁻¹ • polar₂ f k) *
      (fun x : Five K => x i) * (fun x : Five K => x j) := by
    funext x; simp [jacGenerator,div_eq_inv_mul,mul_assoc]
  rw [he]
  exact hm

theorem det3_six_independent_nodes_jac4_rank_le_64 (f : Five K → K)
    (hc : CubicGradient f) (p : Fin 6 → Five K)
    (hn : ∀ i, f (p i) = 0 ∧ ∀ k, polar₂ f k (p i) = 0)
    (hi : Function.Surjective (evaluate₆ p)) : finrank K (Jac₄ f) ≤ 64 := by
  let L := evaluate₆ p
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hi,finrank_top,Module.finrank_pi,Fintype.card_fin] at h
  have he : Jac₄ f ≤ L.ker.map (quartics K).subtype := by
    apply span_le.mpr
    rintro _ ⟨t,rfl⟩
    refine ⟨⟨_,jac_quartic hc (subset_span ⟨t,rfl⟩)⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change jacGenerator f t (p i) = 0
    simp [jacGenerator,(hn i).2]
  have ht := finrank_mono he
  rw [finrank_map_subtype_eq] at ht
  have hq := quartics_cap (K := K)
  omega

/-- Dual formulation of no three collinear. -/
def NoThree (p : Fin 6 → Five K) :=
  ∀ i j k, i ≠ j → i ≠ k →
    ∃ l ∈ linearForms K, l (p i) = 1 ∧ l (p j) = 0 ∧ l (p k) = 0

theorem no_three_quartic_evaluations (p : Fin 6 → Five K) (h : NoThree p) :
    Function.Surjective (evaluate₆ p) := by
  have hδ (i : Fin 6) : Pi.single i 1 ∈ (evaluate₆ p).range := by
    let e := Equiv.swap i 5
    have he : e 5 = i := Equiv.swap_apply_right _ _
    have hi (a : Fin 6) (ha : a ≠ 5) : i ≠ e a := by rw [← he]; exact e.injective.ne ha.symm
    obtain ⟨a,ha,ai,a0,a1⟩ := h i (e 0) (e 1) (hi _ (by decide)) (hi _ (by decide))
    obtain ⟨b,hb,bi,b2,b3⟩ := h i (e 2) (e 3) (hi _ (by decide)) (hi _ (by decide))
    obtain ⟨c,hc,ci,c4,_⟩ := h i (e 4) (e 4) (hi _ (by decide)) (hi _ (by decide))
    have hm : a*b*(c*c) ∈ quartics K := by
      rw [quartics, show 4 = 2+2 by rfl, pow_add, sq]
      exact Submodule.mul_mem_mul (Submodule.mul_mem_mul ha hb) (Submodule.mul_mem_mul hc hc)
    refine ⟨⟨_,hm⟩,?_⟩
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    change (a*b*(c*c)) (p (e j)) = _
    by_cases hj : j = 5
    · subst j; simp [he,ai,bi,ci]
    rw [Pi.single_eq_of_ne (hi j hj).symm]
    fin_cases j <;> simp_all only [Pi.mul_apply,Fin.zero_eta,Fin.reduceFinMk,zero_mul,mul_zero]
  intro u
  change u ∈ (evaluate₆ p).range
  rw [show u = ∑ i, u i • Pi.single i 1 by ext; simp [Pi.single_apply]]
  exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (hδ i))

end Nodes

end
end RhoFloor.Track58
