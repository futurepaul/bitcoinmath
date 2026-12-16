module

public import RhoFloor.Frontier.Track96Signed
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace RhoFloor.Track96
open Track73 Matrix Finset
open scoped Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {D : Mat ι}

-- Rational pivot elimination following the argument for weighted traces in Track 73.
private theorem residual_psd (hd : D.PosSemidef) (i : ι) (hi : 0 < D i i) :
    (D - pivot D i).PosSemidef := by
  have hm : (vecMulVec (D.col i) (D.col i)).IsHermitian := by
    simpa using (posSemidef_vecMulVec_self_star (D.col i)).1
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hd.1.sub (hm.smul (star_trivial _)),fun x => ?_⟩
  let e : Vec ι := Pi.single i 1
  have he : D *ᵥ e = D.col i := mulVec_single_one _ _
  have ha : e ⬝ᵥ D *ᵥ x = x ⬝ᵥ D.col i := by rw [hd.1.isSymm.dotProduct_mulVec_comm,he]
  have hb : e ⬝ᵥ D.col i = D i i := single_one_dotProduct _ _
  have ht := qnn hd ((D i i) • x - (x ⬝ᵥ D.col i) • e)
  simp only [mulVec_sub, mulVec_smul, he, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, ha, hb] at ht
  rw [star_trivial, sub_mulVec, dotProduct_sub, pivot, smul_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm _ x]
  field_simp
  apply le_of_mul_le_mul_left _ hi
  linarith only [ht]


theorem gram_squares (hd : D.PosSemidef) :
    ∃ L : List (ι → ℝ), ∀ x : ι → ℝ, x ⬝ᵥ D.map (Rat.castHom ℝ) *ᵥ x =
      (L.map fun v => (v ⬝ᵥ x)^2).sum := by
  suffices hs : ∀ F : Finset ι, ∀ M : Mat ι, M.PosSemidef →
      (∀ i, i ∉ F → M.col i = 0) →
      ∃ L : List (ι → ℝ), ∀ x : ι → ℝ, x ⬝ᵥ M.map (Rat.castHom ℝ) *ᵥ x =
        (L.map fun v => (v ⬝ᵥ x)^2).sum from hs univ D hd (by simp)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro M _ hz
    have he : M = 0 := by ext i j; exact congrFun (hz j (by simp)) i
    exact ⟨[], by simp [he]⟩
  | @insert i F hi ih =>
    intro M hm hz
    rcases (show 0 ≤ M i i from hm.diag_nonneg).eq_or_lt with he|hp
    · apply ih M hm
      intro j hj
      by_cases hji : j = i
      · subst j
        rw [← mulVec_single_one, ← hm.dotProduct_mulVec_zero_iff, star_trivial, mulVec_single_one,
          single_one_dotProduct]
        exact he.symm
      exact hz j (by simp [hji,hj])
    have hr : ∀ j, j ∉ F → (M - pivot M i).col j = 0 := by
      intro j hj
      funext k
      change M k j - (M i i)⁻¹ * (M k i * M j i) = 0
      by_cases hji : j = i
      · subst j
        field_simp
        ring
      have hh (l) : M l j = 0 := congrFun (hz j (by simp [hj,hji])) l
      rw [show M j i = M i j by simpa using hm.1.apply i j, hh, hh, mul_zero, mul_zero, sub_zero]

    obtain ⟨L,hl⟩ := ih _ (residual_psd hm i hp) hr
    let y := Rat.castHom ℝ ∘ M.col i
    let d := (↑(M i i) : ℝ)⁻¹
    have h : 0 ≤ d := inv_nonneg.mpr (by exact_mod_cast hp.le)
    refine ⟨(Real.sqrt d • y)::L,fun x => ?_⟩
    have eq : (M-pivot M i).map (Rat.castHom ℝ) =
        M.map (Rat.castHom ℝ) - d • vecMulVec y y := by
      ext j k
      simp [pivot,vecMulVec,d,y]
    rw [List.map_cons,List.sum_cons,← hl,eq,sub_mulVec,dotProduct_sub,smul_mulVec,
      vecMulVec_mulVec,op_smul_eq_smul,dotProduct_smul,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_pow,Real.sq_sqrt h,dotProduct_comm x y]
    ring

def realQ (F : Form ι) (z : ι → ℝ) :=
  z ⬝ᵥ F.1.map (Rat.castHom ℝ) *ᵥ z - 2*((Rat.castHom ℝ ∘ F.2.1) ⬝ᵥ z) + (F.2.2 : ℝ)

theorem real_squares {F : Form ι} (hs : F.1.PosDef) :
    ∃ L : List (ι → ℝ), ∀ z, realQ F z - (minimumQ F : ℝ) =
      (L.map fun v => (v ⬝ᵥ (z - Rat.castHom ℝ ∘ center F))^2).sum := by
  obtain ⟨L,hL⟩ := gram_squares hs.posSemidef
  let A := F.1.map (Rat.castHom ℝ)
  let y := Rat.castHom ℝ ∘ center F
  let w := Rat.castHom ℝ ∘ F.2.1
  have hy : A *ᵥ y = w := by
    ext i
    exact ((Rat.castHom ℝ).map_mulVec F.1 (center F) i).symm.trans
      (congrArg (Rat.castHom ℝ) (congrFun (solve hs F.2.1) i))
  have ha : A.IsSymm := by
    ext i j
    exact congrArg (Rat.castHom ℝ) (hs.1.isSymm.apply i j)
  refine ⟨L,fun z => ?_⟩
  rw [← hL]
  change z ⬝ᵥ A *ᵥ z - 2*(w ⬝ᵥ z) + _ - (Rat.castHom ℝ) (F.2.2 - F.2.1 ⬝ᵥ center F) =
    (z-y) ⬝ᵥ A *ᵥ (z-y)
  rw [map_sub,RingHom.map_dotProduct,mulVec_sub,hy,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,ha.dotProduct_mulVec_comm (x := y) (y := z),hy,dotProduct_comm z w,dotProduct_comm y w]
  change _ - ((F.2.2 : ℝ)-w ⬝ᵥ y) = _
  ring

theorem real_minimum {F : Form ι} (hs : F.1.PosDef) :
    IsLeast (Set.range (realQ F)) (minimumQ F : ℝ) := by
  obtain ⟨L,hL⟩ := real_squares hs
  constructor
  · refine ⟨Rat.castHom ℝ ∘ center F,sub_eq_zero.mp ?_⟩
    rw [hL]
    simp
  rintro _ ⟨z,rfl⟩
  rw [← sub_nonneg,hL]
  exact List.sum_nonneg (by intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact sq_nonneg _)

theorem four_sos {J : Type} [Fintype J] [Nonempty J] (a b c : J → Literal ι)
    (hn : Fintype.card J = 4*Fintype.card ι) :
    let G := fun j => block (a j) (b j) (c j)
    ∃ (w : J → Bool × ℚ × ℚ) (F : Form ι) (L : List (ι → ℝ)),
      (∀ z, realQ F z - (minimumQ F : ℝ) =
        (L.map fun v => (v ⬝ᵥ (z - Rat.castHom ℝ ∘ center F))^2).sum) ∧
      (∀ z, valQ F z = eps*(z ⬝ᵥ z)+∑ j, localCost (G j) z (w j)) ∧
      eps*Fintype.card ι + (∑ j, (credit (w j)-fee+eps)) ≤ minimumQ F ∧
      (∀ j z, Hit (G j) z (w j).1 → localCost (G j) z (w j) < credit (w j)-fee+eps) ∧
      ∀ x, (fun j => signedQ (a j) (b j) (c j) x) ≠ fun j => (w j).1 := by
  classical
  intro G
  let l := (univ : Finset J).toList
  have hl : l.Nodup := nodup_toList _
  have hall : l.toFinset = univ := by simp [l]
  have hc : 951301*Fintype.card ι ≤ 256909*Fintype.card J := by omega
  obtain ⟨hs,hv,hc',hh⟩ := certificate G l hl hall hc
  obtain ⟨L,hL⟩ := real_squares hs
  refine ⟨_,_,L,hL,hv,hc',hh,fun x e => pure_avoid G l hl hall hc _ (spin_norm x) (fun j => ?_)⟩
  rw [← congrFun e j]
  exact signed_hit ..
