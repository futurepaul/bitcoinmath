module

public import RhoFloor.Frontier.Track67Moore
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

open exteriorPower
variable {K : Type} [Field K] [CharP K 2] [Algebra B K] {d s : ℕ}

def frobRow (d : ℕ) : K →ₗ[B] (Fin d → K) where
  toFun x j := x^(2^j.val)
  map_add' := by intros; ext; simp [add_pow_char_pow _ _ 2]
  map_smul' := by
    intro a x
    rcases bit a with rfl|rfl <;> ext <;> simp

def consecutive (K : Type) [Field K] [CharP K 2] [Algebra B K] (d : ℕ) :
    K [⋀^Fin d]→ₗ[B] K where
  toFun v := Matrix.detRowAlternating (frobRow d ∘ v)
  map_update_add' := by
    intros
    simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
  map_update_smul' := by
    intro _ v i a x
    rcases bit a with rfl|rfl <;> simp [Function.comp_update]
  map_eq_zero_of_eq' := by
    intro v i j h ne
    exact Matrix.detRowAlternating.map_eq_zero_of_eq _ (by simp [h] : (frobRow d ∘ v) i =
      (frobRow d ∘ v) j) ne

theorem every_column_active (v : Fin d → K) (hv : LinearIndependent B v) :
    consecutive K d v ≠ 0 := by
  let M := Matrix.of (fun i j : Fin d => v i ^ (2^j.val))
  have h : LinearIndependent K M.row := moore_square v hv
  exact ((M.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_row_iff_isUnit.mp h)).ne_zero

private theorem consecutive_eq (v : Fin d → K) :
    (Matrix.of (fun i j : Fin d => v i ^ (2^j.val))).det = consecutive K d v := rfl

omit [CharP K 2] [Algebra B K] in
private theorem power31 [Fintype K] (h : Fintype.card K = 256) (y : K) :
    (y^181)^31 = y := by
  by_cases hz : y = 0
  · simp [hz]
  have he := FiniteField.pow_card_sub_one_eq_one y hz
  rw [h] at he
  rw [← pow_mul,show 181*31 = (256-1)*22+1 by decide,pow_succ,pow_mul,he,one_pow,one_mul]

private theorem ontoFive [Fintype K] [FiniteDimensional B K] (hk : finrank B K = 8) :
    Function.Surjective (alternatingMapLinearEquiv (consecutive K 5)) := by
  let e := finBasisOfFinrankEq B K hk
  let v := e ∘ Fin.castLEEmb (by decide : 5 ≤ 8)
  have hv := every_column_active v (e.linearIndependent.comp _ (Fin.castLEEmb _).injective)
  have hc : Fintype.card K = 256 := by rw [Module.card_fintype e,Fintype.card_fin,ZMod.card]; decide
  intro y
  let z := (y / consecutive K 5 v)^181
  refine ⟨ιMulti B 5 (fun i => z * v i),?_⟩
  rw [alternatingMapLinearEquiv_apply_ιMulti]
  let M := Matrix.of (fun i j : Fin 5 => v i ^ (2^j.val))
  have he := Matrix.det_mul_row (fun j : Fin 5 => z ^ (2^j.val)) M
  rw [prod_pow_eq_pow_sum,show (∑ j : Fin 5, 2^j.val : ℕ) = 31 by decide] at he
  have hz : z^31 = y / consecutive K 5 v := power31 hc _
  rw [hz,show M.det = consecutive K 5 v from consecutive_eq v,div_mul_cancel₀ _ hv] at he
  rw [← consecutive_eq]
  simp_rw [mul_pow]
  exact he

/-- At k=4 only the five early rows survive in degree five. -/
theorem detector_kernel_8 :
    let K := GaloisField 2 8
    let D := alternatingMapLinearEquiv (consecutive K 5)
    finrank B (⋀[B]^5 K) = 56 ∧ finrank B (LinearMap.range D) = 8 ∧
      finrank B (LinearMap.ker D) = 48 ∧ ¬ Function.Injective D := by
  intro K D
  let _ : Fintype K := Fintype.ofFinite _
  have hk : finrank B K = 8 := GaloisField.finrank _ (by decide)
  have hd : finrank B (⋀[B]^5 K) = 56 := by rw [finrank_eq,hk]; decide
  have hr : finrank B (LinearMap.range D) = 8 := by
    rw [LinearMap.range_eq_top.mpr (ontoFive hk),finrank_top,hk]
  have he := D.finrank_range_add_finrank_ker
  rw [hd,hr] at he
  refine ⟨hd,hr,by omega,fun h => ?_⟩
  rw [LinearMap.ker_eq_bot.mpr h,finrank_bot] at he
  omega

def polarRead (u : Fin s ⊕ Fin s → K) (n : ℕ) :=
  ∑ i : Fin s, (u (.inl i) * u (.inr i)^(2^n) + u (.inr i) * u (.inl i)^(2^n))

/-- Independent factors in a symplectic decomposition of a rank-2s
polar form. The syndrome list need only have length s. -/
theorem quadratic_syndromes (hs : 0 < s) (u : Fin s ⊕ Fin s → K)
    (hu : LinearIndependent B u) : ∃ j, 1 ≤ j ∧ j ≤ s ∧ polarRead u j ≠ 0 := by
  by_contra! h
  have hz (j : ℕ) (hj : j ≤ s) : polarRead u j = 0 := by
    cases j with
    | zero => exact sum_eq_zero fun i _ => by simp [mul_comm,CharTwo.add_self_eq_zero]
    | succ j => exact h _ (Nat.succ_pos _) hj
  let I := Fin s ⊕ Fin s
  let τ := Equiv.sumComm (Fin s) (Fin s)
  let A (v : I → K) : Matrix (Fin (s+1)) I K := Matrix.of fun i j => v j ^ (2^i.val)
  have rk (v : I → K) (hv : LinearIndependent B v) : (A v).rank = s+1 := by
    let e : Fin (s+s) ≃ I := finSumFinEquiv.symm
    let M : Matrix (Fin (s+s)) (Fin (s+s)) K := Matrix.of fun i j => v (e j) ^ (2^i.val)
    have hc : LinearIndependent K M.col := moore_square _ (hv.comp e e.injective)
    have hr := Matrix.linearIndependent_row_iff_isUnit.mpr
      (Matrix.linearIndependent_col_iff_isUnit.mp hc)
    have ha : LinearIndependent K (A v).row :=
      LinearIndependent.of_comp (LinearMap.funLeft K K e)
        (hr.comp (Fin.castLEEmb (show s+1 ≤ s+s by omega)) (Fin.castLEEmb _).injective)
    exact ha.rank_matrix.trans (Fintype.card_fin _)
  have eq (i j : Fin (s+1)) (hij : i ≤ j) :
      ∑ l : Fin s, (u (.inl l)^(2^i.val) * u (.inr l)^(2^j.val) +
        u (.inr l)^(2^i.val) * u (.inl l)^(2^j.val)) = 0 := by
    have he := congrArg (iterateFrobenius K 2 i.val) (hz (j.val-i.val) (by omega))
    simp only [polarRead,map_sum,map_add,map_mul,map_zero,iterateFrobenius_def,← pow_mul,
      ← pow_add,Nat.sub_add_cancel hij] at he
    exact he
  have ortho : A u * (A (u ∘ τ)).transpose = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, A, I,
      Fintype.sum_sum_type, Matrix.of_apply, Function.comp_apply, τ, Equiv.sumComm_apply,
      Sum.swap_inl,Sum.swap_inr, ← sum_add_distrib]
    rcases le_total i j with h|h
    · exact eq _ _ h
    simpa [mul_comm,add_comm] using eq _ _ h
  have ht := Matrix.rank_add_rank_le_card_of_mul_eq_zero ortho
  rw [Matrix.rank_transpose,rk _ hu,rk _ (hu.comp τ τ.injective)] at ht
  simp [I] at ht
  omega


variable {V : Type} [AddCommGroup V] [Module B V]

def quadratic (L : Fin s ⊕ Fin s → V →ₗ[B] B) (x : V) :=
  ∑ i : Fin s, L (.inl i) x * L (.inr i) x

def polar (L : Fin s ⊕ Fin s → V →ₗ[B] B) :=
  (Fintype.linearCombination B (L ∘ Equiv.sumComm _ _)).comp (LinearMap.pi L)

theorem quadratic_rank (L : Fin s ⊕ Fin s → V →ₗ[B] B) (h : LinearIndependent B L) :
    (∀ x y, polar L x y = quadratic L (x+y) + quadratic L x + quadratic L y) ∧
      finrank B (LinearMap.range (polar L)) = 2*s := by
  constructor
  · intro x y
    simp only [polar,LinearMap.comp_apply,Fintype.linearCombination_apply,LinearMap.sum_apply,
      LinearMap.pi_apply,Function.comp_apply,
      Fintype.sum_sum_type,Equiv.sumComm_apply,Sum.swap_inl,Sum.swap_inr,
      quadratic,map_add,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    exact (show ∀ a b c d : B, a*d+c*b = (a+b)*(c+d)+a*c+b*d by decide) _ _ _ _
  let A := LinearMap.pi L
  have ha : LinearMap.range A = ⊤ := by
    by_contra hn
    obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    let c (i : Fin s ⊕ Fin s) := f (Pi.single i 1)
    have eq (v : Word (Fin s ⊕ Fin s)) : f v = ∑ i, c i * v i := by
      have he : ∑ i, v i • (Pi.single i 1 : Word (Fin s ⊕ Fin s)) = v := by
        ext; simp [Pi.single_apply]
      simpa [c,map_sum,mul_comm] using (congrArg f he).symm
    have hz : ∑ i, c i • L i = 0 := by
      ext x
      have h₀ : f (A x) = 0 := hker ⟨x,rfl⟩
      rw [eq] at h₀
      simpa [A,LinearMap.sum_apply] using h₀
    have hc := Fintype.linearIndependent_iff.mp h c hz
    apply hf
    apply LinearMap.ext
    intro v
    rw [eq]
    simp [hc]
  rw [polar,LinearMap.range_comp,ha,Submodule.map_top,LinearMap.finrank_range_of_inj
    (h.comp _ (Equiv.sumComm (Fin s) (Fin s)).injective).fintypeLinearCombination_injective]
  simp [two_mul]

end RhoFloor.Track90
