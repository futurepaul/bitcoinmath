module

public import RhoFloor.Frontier.Track68Rank

/-! Internal fan-out counts the two ports of an AND separately. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix

variable {n t : ℕ}

namespace Net
variable (C : Net n t Bit)

def side (j : Fin t) (s : Bool) := if s then C.a j else C.b j

def SingleUse : Prop :=
  ∀ i j s, (C.side j s).wire i ≠ 0 →
    C.out.wire i = 0 ∧ ∀ l b, (C.side l b).wire i ≠ 0 → j = l ∧ s = b

def back (A B : Fin t → Bit) := C.out.wire ᵥ* (1 - C.K A B)⁻¹

theorem back_eq (h : C.Legal) (A B : Fin t → Bit) (i : Fin t) :
    C.back A B i = C.out.wire i + ∑ j, C.back A B j * C.K A B j i := by
  have e : C.back A B ᵥ* (1 - C.K A B) = C.out.wire := by
    rw [back, vecMul_vecMul, nonsing_inv_mul _ (by rw [(C.strictK h A B).det]; exact isUnit_one),
      vecMul_one]
  rw [vecMul_sub, vecMul_one] at e
  exact congrFun (sub_eq_iff_eq_add.mp e) i

theorem back_paths (h : C.Legal) (hs : C.SingleUse) (i : Fin t) :
    (∀ A B, C.back A B i = C.out.wire i) ∨
    ∃ j, i < j ∧ ((∀ A B, C.back A B i = C.back A B j * A j) ∨
      (∀ A B, C.back A B i = C.back A B j * B j)) := by
  by_cases e : ∃ j s, (C.side j s).wire i ≠ 0
  · obtain ⟨j,s,he⟩ := e
    obtain ⟨ho, hu⟩ := hs i j s he
    have hlt : i < j := lt_of_not_ge fun hj =>
      he (by cases s <;> simp [side, (h j i hj).1, (h j i hj).2])
    have path : ∀ A B, C.back A B i = C.back A B j * C.K A B j i := by
      intro A B
      rw [C.back_eq h, ho, zero_add, Finset.sum_eq_single j]
      · intro l _ hlj
        have hz : ∀ b, (C.side l b).wire i = 0 := fun b =>
          by_contra fun hb => hlj (hu l b hb).1.symm
        simp [K, show (C.a l).wire i = 0 from hz true, show (C.b l).wire i = 0 from hz false]
      · simp
    refine Or.inr ⟨j,hlt,?_⟩
    have one : (C.side j s).wire i = 1 := (bit_cases _).resolve_left he
    have zero : (C.side j (!s)).wire i = 0 :=
      by_contra fun hb => (show s ≠ !s by cases s <;> decide) (hu j _ hb).2
    cases s
    · left
      simp [side] at one zero
      intro A B
      simpa [K, one, zero] using path A B
    · right
      simp [side] at one zero
      intro A B
      simpa [K, one, zero] using path A B
  · push Not at e
    left
    intro A B
    rw [C.back_eq h]
    simp [K, show ∀ j, (C.a j).wire i = 0 from fun j => e j true,
      show ∀ j, (C.b j).wire i = 0 from fun j => e j false]

def generators : Option (Fin t) → Input n → Bit
  | none => 1
  | some j => fun x => C.back (C.left x) 1 j * C.left x j

def factors := Submodule.span Bit (Set.range C.generators)

theorem generator_mem (j : Option (Fin t)) : C.generators j ∈ C.factors :=
  Submodule.subset_span (Set.mem_range_self _)

theorem back_split (h : C.Legal) (hs : C.SingleUse) (i : Fin t) :
    (∀ A B, C.back A B i = C.back A 1 i * C.back 1 B i) ∧
    (fun x => C.back (C.left x) 1 i) ∈ C.factors := by
  induction i using (measure (fun j : Fin t => t - j.val)).wf.induction with
  | h i ih =>
    rcases C.back_paths h hs i with base | ⟨j,hij,path⟩
    · constructor
      · intro A B
        simp only [base]
        rcases bit_cases (C.out.wire i) with e | e <;> simp [e]
      · simp only [base]
        have hm := C.factors.smul_mem (C.out.wire i) (C.generator_mem none)
        simpa [generators, Pi.smul_def, Pi.one_def] using hm
    · obtain ⟨splitj, memj⟩ := ih j (by change t - j.val < t - i.val; omega)
      rcases path with p | p
      · constructor
        · intro A B
          rw [p, p, p, splitj A B, Pi.one_apply]
          ring
        · simp only [p]
          exact C.generator_mem (some j)
      · constructor
        · intro A B
          rw [p, p, p, splitj A B, Pi.one_apply]
          ring
        · simpa only [p, Pi.one_apply, mul_one] using memj

theorem formula_rank (h : C.Legal) (hs : C.SingleUse) : (stack C.psi).rank ≤ t+1 := by
  rw [rank_eq_finrank_span_cols]
  have dim : Module.finrank Bit C.factors ≤ t+1 := by
    simpa only [Fintype.card_option, Fintype.card_fin] using! finrank_range_le_card C.generators
  refine (Submodule.finrank_mono (show Submodule.span Bit _ ≤ C.factors from
    Submodule.span_le.mpr ?_)).trans dim
  rintro _ ⟨⟨k,y⟩,rfl⟩
  let A := C.left
  let B := C.right y
  let p := fun i x => C.back (A x) 1 i
  let q := C.back 1 B
  let term := fun i => (q i * (C.b i).inp k) • C.generators (some i) +
    (q i * B i * (C.a i).inp k) • p i
  have eq : (stack C.psi).col (k,y) = C.out.inp k • C.generators none + ∑ i, term i := by
    funext x
    change (border _ _ _ _).det = _
    rw [schur _ _ _ (C.strictK h (A x) B).det, Pi.add_apply, Finset.sum_apply]
    congr 1
    · simp [generators]
    · apply Finset.sum_congr rfl
      intro i _
      change C.back (A x) B i * C.v (A x) B k i = _
      rw [(C.back_split h hs i).1]
      simp [v, term, q, p, generators, A]
      ring
  rw [eq]
  refine C.factors.add_mem (C.factors.smul_mem _ (C.generator_mem none))
    (Submodule.sum_mem _ fun i _ => ?_)
  exact C.factors.add_mem (C.factors.smul_mem _ (C.generator_mem (some i)))
    (C.factors.smul_mem _ (C.back_split h hs i).2)

end Net

def FormulaSize (f : Input n → Bit) (t : ℕ) :=
  ∃ C : Net n t Bit, C.Legal ∧ C.SingleUse ∧ C.eval = f

def formulaMC (f : Input n → Bit) := sInf {t | FormulaSize f t}

theorem formula_bound {f : Input n → Bit} (hf : ∃ t, FormulaSize f t) :
    rkKW f ≤ formulaMC f + 1 := by
  obtain ⟨C,h,hs,he⟩ : FormulaSize f (formulaMC f) :=
    Nat.sInf_mem (s := {t | FormulaSize f t}) hf
  have hle := (rkKW_le (C.member h)).trans (C.formula_rank h hs)
  rwa [he] at hle

end RhoFloor.Track68
