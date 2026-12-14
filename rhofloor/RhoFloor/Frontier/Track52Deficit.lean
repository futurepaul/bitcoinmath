module

public import RhoFloor.Frontier.Track52Span

/-! Thirteen independent plane indicators and a cubic that distinguishes two matrices on which
all thirteen agree. The cubic uses repeated factors for terms of degree below three. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open Module Submodule RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track48
local notation "F" => ZMod 2
local notation "Mat3" => Mat48 3 3

private def normal : Fin 7 → Vec 3 := ![![1,0,0],![0,1,0],![1,1,0],![0,0,1],![1,0,1],![0,1,1],![1,1,1]]
private def sample : Fin 7 → Mat3 :=
  ![!![0,0,0;0,1,0;0,0,1],
    !![0,0,0;1,0,0;0,0,1],
    !![0,0,0;1,1,0;0,0,1],
    !![0,0,0;1,0,0;0,1,0],
    !![0,0,0;0,1,0;1,0,1],
    !![0,0,0;1,0,0;0,1,1],
    !![0,0,0;1,1,0;1,0,1]]

private def testPlane (i : Fin 7) (A : Mat3) : F :=
  ∏ j, (1 + A j ⬝ᵥ normal i)

private lemma sample_hit : ∀ i j, testPlane i (sample j) = if i = j then 1 else 0 := by
  decide +kernel

private lemma sample_transpose : ∀ i j, testPlane i (sample j).transpose = if i = 0 then 1 else 0 := by
  decide +kernel

private def form (i : Fin 7) : Vec 3 →ₗ[F] F where
  toFun v := v ⬝ᵥ normal i
  map_add' _ _ := add_dotProduct ..
  map_smul' _ _ := smul_dotProduct ..

private lemma plane (i : Fin 7) : finrank F (LinearMap.ker (form i)) = 2 := by
  have h : form i (normal i) ≠ 0 ∨ ∃ j, form i (Pi.single j 1) ≠ 0 := by
    revert i; decide +kernel
  have hn : ∃ x, form i x ≠ 0 := by
    rcases h with h | ⟨j,h⟩
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  obtain ⟨x,hx⟩ := hn
  have hp := (Module.finrank_pos_iff_exists_ne_zero (R := F) (M := LinearMap.range (form i))).mpr
    ⟨⟨_,LinearMap.mem_range_self (form i) x⟩,fun h => hx (congrArg Subtype.val h)⟩
  have hl := (LinearMap.range (form i)).finrank_le
  rw [finrank_self] at hl
  have he := (form i).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at he
  omega

private lemma test_eq (i : Fin 7) (A : Mat3) : testPlane i A =
    containsSpace ⟨_,plane i⟩ (span F (Set.range A.row)) := by
  classical
  unfold containsSpace testPlane
  split
  · rename_i h
    apply prod_eq_one
    intro j _
    have hz : A j ⬝ᵥ normal i = 0 := h (subset_span ⟨j,rfl⟩)
    rw [hz,add_zero]
  · rename_i h
    have h' : ∃ j, A j ⬝ᵥ normal i ≠ 0 := by
      by_contra! hn
      exact h (span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hn j))
    obtain ⟨j,hj⟩ := h'
    exact prod_eq_zero (mem_univ j) (by rw [(zmod2_eq_zero_or_one _).resolve_left hj,zmod2_add_self])

private lemma test_code (i : Fin 7) : testPlane i ∈ singularCubics := by
  constructor
  · let L (j : Fin 3) : Mat3 →ₗ[F] F :=
      { toFun := fun A => A j ⬝ᵥ normal i
        map_add' := fun _ _ => add_dotProduct ..
        map_smul' := fun c A => smul_dotProduct c (A j) (normal i) }
    change IsDegLe 3 (fun A => ∏ j, (1 + L j A))
    simpa using deg_prod48 univ (fun j A => 1+L j A) (fun _ => 1)
      (fun j _ => isDegLe_add (isDegLe_const 1 1) (isDegLe_linear 1 le_rfl (L j)))
  · intro A ha
    rw [test_eq] at ha
    unfold containsSpace at ha
    rw [Matrix.rank_eq_finrank_span_row]
    refine le_trans ?_ (plane i).le
    split at ha
    · exact Submodule.finrank_mono ‹_›
    · contradiction

private def family : Fin 7 ⊕ Fin 6 → Mat3 → F
  | .inl i => testPlane i
  | .inr i => fun A => testPlane i.succ A.transpose

private lemma ind_family : LinearIndependent F family := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have h (A : Mat3) := congrFun hc A
  simp only [Finset.sum_apply,Fintype.sum_sum_type,Pi.smul_apply,smul_eq_mul,family,Pi.zero_apply] at h
  have h1 (i : Fin 7) : c (.inl i) = 0 := by
    simpa [sample_hit,sample_transpose] using h (sample i)
  rintro (i|i)
  · exact h1 _
  · simpa [h1,sample_hit] using h (sample i.succ).transpose

private def U := span F (Set.range family)

private lemma dimU : finrank F U = 13 := by
  exact (linearIndependent_iff_card_eq_finrank_span.mp ind_family).symm.trans (by simp)

private lemma sub_rc : U ≤ rowColSpan 3 2 := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply subset_span
  cases i with
  | inl i => exact ⟨.inl ⟨_,plane i⟩,funext fun _ => (test_eq i _).symm⟩
  | inr i => exact ⟨.inr ⟨_,plane i.succ⟩,funext fun A => (test_eq i.succ A.transpose).symm⟩

private lemma sub_code : U ≤ singularCubics := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  cases i with
  | inl i => exact test_code _
  | inr i =>
    have hi : IsDegLe 3 (testPlane i.succ) ∧ ∀ A, testPlane i.succ A ≠ 0 → A.rank ≤ 2 := test_code i.succ
    let tr : Mat3 →ₗ[F] Mat3 := { toFun := Matrix.transpose, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    rw [show family (.inr i) = (fun A => testPlane i.succ (tr A)) from rfl]
    constructor
    · exact isDegLe_comp_linear tr hi.1
    · intro A h
      exact (Matrix.rank_transpose A).symm.le.trans (hi.2 A.transpose h)

private def triples : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0,0,0),(1,1,1),(2,2,2),(3,3,3),(1,2,3),(4,4,4),(0,4,0),(0,2,4),(5,5,5),(0,5,0),
   (1,5,1),(0,1,5),(6,6,6),(1,2,6),(1,3,6),(2,3,6),(0,4,6),(2,4,6),(0,5,6),(4,5,6),
   (7,7,7),(0,7,0),(0,2,7),(3,7,3),(0,3,7),(2,4,7),(0,5,7),(1,5,7),(3,5,7),(8,8,8),
   (0,8,0),(1,8,1),(0,1,8),(3,8,3),(0,3,8),(1,3,8),(4,8,4),(1,4,8),(3,4,8)]

private def bit (A : Mat3) (j : Fin 9) := A ⟨j.val/3,by omega⟩ ⟨j.val%3,by omega⟩

private def cubic (l : List (Fin 9 × Fin 9 × Fin 9)) (A : Mat3) :=
  (l.map (fun p => bit A p.1 * bit A p.2.1 * bit A p.2.2)).sum

private lemma cubic_deg (l) : IsDegLe 3 (cubic l) := by
  have h (i) : IsDegLe 1 (fun A => bit A i) :=
    isDegLe_linear 1 le_rfl { toFun := fun A => bit A i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  induction l with
  | nil => exact isDegLe_const 3 0
  | cons p l ih => exact isDegLe_add (isDegLe_mul (isDegLe_mul (h p.1) (h p.2.1)) (h p.2.2)) ih

private lemma cubic_zero : ∀ a b c d e f g h i : F,
    let A := !![a,b,c; d,e,f; g,h,i]
    A.det ≠ 0 → cubic triples A = 0 := by
  simp only [Matrix.det_fin_three]
  decide +kernel

private lemma cubic_mem : cubic triples ∈ singularCubics := by
  refine ⟨cubic_deg _,fun A ha => ?_⟩
  by_contra! hh
  have hr : A.rank = Fintype.card (Fin 3) := by rw [Fintype.card_fin]; have := A.rank_le_height; omega
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr)
  have hz := cubic_zero (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2)
  have he : !![A 0 0,A 0 1,A 0 2; A 1 0,A 1 1,A 1 2; A 2 0,A 2 1,A 2 2] = A := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [he] at hz
  exact ha (hz ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero)

private def P : Mat3 := !![0,0,0;0,0,1;0,1,0]
private def Q : Mat3 := !![0,0,0;0,1,1;0,1,0]

private lemma extra : cubic triples ∉ U := by
  have eq (f : Mat3 → F) (h : f ∈ U) : f P = f Q := by
    induction h using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨i,rfl⟩ := hf
      exact (show ∀ j, family j P = family j Q by decide +kernel) i
    | zero => rfl
    | add _ _ _ _ ha hb => simp [ha,hb]
    | smul _ _ _ ih => simp [ih]
  exact fun h => (show cubic triples P ≠ cubic triples Q by decide +kernel) (eq _ h)

theorem indicator_gap_332 : finrank F (rowColSpan 3 2) = 13 ∧
    14 ≤ finrank F singularCubics ∧ rowColSpan 3 2 < singularCubics := by
  have hu := Submodule.finrank_mono sub_rc
  have he := row_col_span_deficit 3 2
  have := plane_count_le
  rw [dimU] at hu
  have h : U = rowColSpan 3 2 := eq_of_le_of_finrank_le sub_rc (by rw [dimU]; omega)
  have hl : U < singularCubics := lt_of_le_not_ge sub_code fun ht => extra (ht cubic_mem)
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  rw [dimU] at hd
  rw [← h,dimU]
  exact ⟨rfl,hd,hl⟩
