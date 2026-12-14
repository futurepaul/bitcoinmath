module

public import RhoFloor.Frontier.Track66GateClassification
public import RhoFloor.Frontier.Track66Schedules
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60 RangeAvoidanceDeepFloor
variable {m N : ℕ}

theorem real_regularization {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    (a b : J → Vec ι) : ((Rat.castHom ℝ).mapMatrix (reg a b)).PosDef := by
  rw [reg, map_add, map_one, map_sum]
  apply PosDef.one.add_posSemidef
  apply posSemidef_sum
  intro i _
  have aux (x : Vec ι) : ((Rat.castHom ℝ).mapMatrix (vecMulVec x x)).PosSemidef := by
    have he : (Rat.castHom ℝ).mapMatrix (vecMulVec x x) =
        vecMulVec ((Rat.castHom ℝ) ∘ x) (star ((Rat.castHom ℝ) ∘ x)) := by
      ext
      simp [vecMulVec]
    rw [he]
    exact posSemidef_vecMulVec_self_star _
  rw [cov, map_add]
  exact (aux _).add (aux _)

theorem real_test_energy (G : AndXorGen m N) (x : Dial m) :
    let D := (Rat.castHom ℝ).mapMatrix (reg (left G) (right G))
    let v := (Real.sqrt 3)⁻¹ • ((Rat.castHom ℝ) ∘ test x)
    v ⬝ᵥ D *ᵥ v ≤ 6 * N + 4 * m + 1 := by
  intro D v
  let f := Rat.castHom ℝ
  have ht : f (test x ⬝ᵥ reg (left G) (right G) *ᵥ test x) ≤ 3 * (6 * (N : ℝ) + 4 * m + 1) := by
    change (↑(test x ⬝ᵥ reg (left G) (right G) *ᵥ test x) : ℝ) ≤ _
    exact_mod_cast reg_energy G x
  rw [RingHom.map_dotProduct, show f ∘ (reg (left G) (right G) *ᵥ test x) = D *ᵥ (f ∘ test x)
    from funext (RingHom.map_mulVec _ _ _)] at ht
  unfold v
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_le_iff₀ (by norm_num)]
  exact ht

/-- Output restriction takes exactly an even number of hard gates, including when N is odd. -/
theorem all256_sharp_fixed_avoid (G : Printer m N) (hg : NC03 G) (hm : 1 ≤ m)
    (hN : 803*m + 400 ≤ N) : ∃ ystar : Dial N, Avoids G ystar := by
  classical
  let A : Finset (Fin N) := univ.filter fun i => Other fun x => G x i
  by_cases ha : 3*m ≤ A.card
  · apply on_subset A ha G
    intro w hw
    have hh : ∀ i, Other fun x => G x (w i) := fun i => (mem_filter.mp (hw i)).2
    unfold Other at hh
    choose e he using hh
    exact mixed_232_linear_3m_avoid (fun x => G x ∘ w) e hm le_rfl he
  have hb : 400*(2*m+1) ≤ Aᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  apply on_subset Aᶜ hb G
  intro w hw
  have hh : ∀ i, Hard fun x => G x (w i) := by
    intro i
    obtain ⟨v,f,hf⟩ := hg (w i)
    exact (classify _ v f hf).resolve_left fun h =>
      mem_compl.mp (hw i) (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold Hard at hh
  choose a b c γ he using hh
  obtain ⟨y,hy⟩ := andXor_sharp_fixed_avoid ⟨a,b,c,γ⟩
    (show Even (400*(2*m+1)) from ⟨200*(2*m+1),by omega⟩) le_rfl
  exact ⟨y, fun x hx => hy x (funext fun i => (he i x).symm.trans (congrFun hx i))⟩

theorem all256_nc03_trueLinear_avoid (G : Printer m N) (hg : NC03 G) (hm : 1 ≤ m)
    (hN : 2803*m + 1400 ≤ N) : ∃ ystar : Fin N → ZMod 2, Avoids G ystar :=
  all256_sharp_fixed_avoid G hg hm (by omega)
