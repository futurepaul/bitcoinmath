module

public import RhoFloor.Frontier.Track68Wall
public import Mathlib.Algebra.Field.ZMod

/-! Stacked matrix rank, scalar extension, and literal-labelled span programs. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix LinearMap

section Rank

variable {I J K F E : Type} [Fintype I] [Fintype J] [Field F] [Field E]

omit [Fintype I] in
theorem rank_factor (M : Matrix I J F) :
    ∃ (U : Matrix I (Fin M.rank) F) (V : Matrix (Fin M.rank) J F), M = U * V := by
  classical
  unfold Matrix.rank
  let e := (Module.finBasis F (LinearMap.range M.mulVecLin)).equivFun
  refine ⟨toMatrix' ((LinearMap.range M.mulVecLin).subtype ∘ₗ e.symm.toLinearMap),
    toMatrix' (e.toLinearMap ∘ₗ M.mulVecLin.rangeRestrict), ?_⟩
  rw [← toMatrix'_comp, comp_assoc, ← comp_assoc M.mulVecLin.rangeRestrict, e.symm_comp,
    id_comp, subtype_comp_rangeRestrict, ← toLin'_apply', toMatrix'_toLin']

theorem rank_extend (M : Matrix I J F) (φ : F →+* E) : (M.map φ).rank = M.rank := by
  classical
  apply le_antisymm
  · obtain ⟨U,V,h⟩ := rank_factor M
    have e : M.map φ = U.map φ * V.map φ := by
      exact (congrArg (fun X => Matrix.map X φ) h).trans Matrix.map_mul
    rw [e]
    exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (Fintype.card_fin _).le)
  · let e : LinearMap.range M.mulVecLin ≃ₗ[F] (Fin M.rank → F) := (Module.finBasis F (LinearMap.range M.mulVecLin)).equivFun
    obtain ⟨l, hl⟩ := exists_leftInverse_of_injective _ (Submodule.ker_subtype
      (LinearMap.range M.mulVecLin))
    obtain ⟨r, hr⟩ := exists_rightInverse_of_surjective _ (range_rangeRestrict M.mulVecLin)
    have hr2 : M.mulVecLin ∘ₗ r = M.mulVecLin.range.subtype := by
      change M.mulVecLin.range.subtype ∘ₗ (M.mulVecLin.rangeRestrict ∘ₗ r) = _
      rw [hr, comp_id]
    let A : Matrix (Fin M.rank) I F := toMatrix' (e.toLinearMap ∘ₗ l)
    let B : Matrix J (Fin M.rank) F := toMatrix' (r ∘ₗ e.symm.toLinearMap)
    have h : A * M * B = 1 := by
      have hM : toMatrix' M.mulVecLin = M := by rw [← toLin'_apply', toMatrix'_toLin']
      calc
        _ = A * toMatrix' M.mulVecLin * B := by rw [hM]
        _ = _ := by
          unfold A B
          rw [← toMatrix'_comp, ← toMatrix'_comp, comp_assoc, ← comp_assoc e.symm.toLinearMap r M.mulVecLin,
            hr2, comp_assoc,
            ← comp_assoc e.symm.toLinearMap, hl, id_comp, e.comp_symm, toMatrix'_id]
    have h' : A.map φ * M.map φ * B.map φ = 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero φ) (map_one φ)]
    have hle := (rank_mul_le_left (A.map φ * M.map φ) (B.map φ)).trans (rank_mul_le_right _ _)
    simpa [h'] using hle

omit [Fintype I] in
theorem rank_bound [Fintype K] (M : Matrix I J F) (u : I → K → F) (v : K → J → F)
    (h : ∀ i j, M i j = ∑ a, u i a * v a j) : M.rank ≤ Fintype.card K := by
  have e : M = of u * of v := Matrix.ext h
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

end Rank

variable {n : ℕ} {f : Input n → Bit}

def rkKW (f : Input n → Bit) := sInf {r | ∃ P ∈ MKW f, (stack P).rank = r}

theorem rkKW_le {P : Kernel n} (h : P ∈ MKW f) : rkKW f ≤ (stack P).rank :=
  Nat.sInf_le ⟨P,h,rfl⟩

theorem rkKW_attained (f : Input n → Bit) : ∃ P ∈ MKW f, (stack P).rank = rkKW f :=
  Nat.sInf_mem (s := {r | ∃ P ∈ MKW f, (stack P).rank = r})
    ⟨_, cheat f, cheat_member f, rfl⟩

/-- A row can be used exactly when its coordinate has the indicated value.
The target has value one in every column. -/
structure Program (n : ℕ) (I J : Type) where
  coord : I → Fin n
  label : I → Bit
  rows : Matrix I J Bit

def Program.accepts {I J : Type} [Fintype I] (S : Program n I J) (x : Input n) :=
  ∃ c : I → Bit, (∀ i, x (S.coord i) ≠ S.label i → c i = 0) ∧
    ∀ j, ∑ i, c i * S.rows i j = 1

abbrev Rows (n r : ℕ) := Fin n × Fin r × Bit

def toProgram {r : ℕ} (f : Input n → Bit) (V : Matrix (Fin r) (Fin n × Input n) Bit) :
    Program n (Rows n r) {y // f y = 0} :=
  ⟨Prod.fst, fun i => i.2.2, of fun i y => (i.2.2 + y.val i.1) * V i.2.1 (i.1, y.val)⟩

theorem span_correct {P : Kernel n} (hp : P ∈ MKW f) {r : ℕ}
    (U : Matrix (Input n) (Fin r) Bit) (V : Matrix (Fin r) (Fin n × Input n) Bit)
    (he : stack P = U * V) (x : Input n) :
    (toProgram f V).accepts x ↔ f x = 1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    rcases bit_cases (f x) with hx | hx
    · have e := h ⟨x,hx⟩
      rw [Finset.sum_eq_zero] at e
      · exact (zero_ne_one e).elim
      · intro i _
        by_cases hi : x i.1 = i.2.2
        · simp [toProgram, hi, CharTwo.add_self_eq_zero]
        · rw [hc i hi, zero_mul]
    · exact hx
  · intro hx
    refine ⟨fun i => if x i.1 = i.2.2 then U x i.2.1 else 0, fun i h => ite_eq_right h, ?_⟩
    intro y
    have e := hp x y.val
    rw [hx, y.property, add_zero] at e
    rw [← e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    have he' : P k x y.val = ∑ a, U x a * V a (k, y.val) := congrFun (congrFun he x) (k,y.val)
    rw [he', Finset.mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp [toProgram, ite_mul]
    ring

theorem span_compilation {P : Kernel n} (hp : P ∈ MKW f) :
    ∃ S : Program n (Rows n (stack P).rank) {y // f y = 0},
      Fintype.card (Rows n (stack P).rank) = 2 * n * (stack P).rank ∧
      ∀ x, S.accepts x ↔ f x = 1 := by
  obtain ⟨U,V,h⟩ := rank_factor (stack P)
  exact ⟨toProgram f V, by simp [Rows, Bit, ZMod.card]; ring, span_correct hp U V h⟩

end RhoFloor.Track68
