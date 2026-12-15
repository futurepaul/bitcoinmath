module

public import RhoFloor.Frontier.Track78Crossing
public import RhoFloor.LayerSliceMCFloor

/-! Exact AND count in the unrestricted affine-wiring DAG model. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78
open RhoFloor.LayerSliceMCFloor RhoFloor.FullBasisGateElimFloor

variable {N : ℕ}

/-- A layer of affine equalities followed by a single unbounded conjunction. -/
def parityGate (i : Fin (2*N)) : MCAffine (4*N) :=
  ((MCAffine.var (leftBit i)).add (.var (rightBit i))).not

theorem depth_two (x : Bits N) :
    crossingBits N x = true ↔ ∀ i : Fin (2*N), (parityGate i).eval x = true := by
  rw [crossingBits_iff]
  apply forall_congr'
  intro i
  rw [parityGate, MCAffine.eval_not, MCAffine.eval_add, MCAffine.eval_var, MCAffine.eval_var]
  cases x (leftBit i) <;> cases x (rightBit i) <;> decide

/-- Compile a conjunction while preserving all primary inputs at every step. -/
private theorem compile_and {n : ℕ} (m : ℕ) (f : Fin (m+1) → MCAffine n) :
    ∃ (P : MCProgram n m) (a : MCAffine (n+m)), ∀ x,
      a.eval (P.allWires x) = true ↔ ∀ i, (f i).eval x = true := by
  induction m with
  | zero => exact ⟨.empty, f 0, fun x ↦ by simp [MCProgram.allWires]⟩
  | succ m ih =>
    obtain ⟨P,a,ha⟩ := ih (fun i ↦ f i.succ)
    let b := (f 0).bind (fun i ↦ MCAffine.var (Fin.castAdd m i))
    refine ⟨.gate P ⟨b,a⟩, .var (Fin.last (n+m)), fun x ↦ ?_⟩
    have hb : b.eval (P.allWires x) = (f 0).eval x := by
      rw [show b = _ from rfl, MCAffine.eval_bind]
      congr 1
      funext i
      rw [MCAffine.eval_var]
      exact P.allWires_input x i
    rw [MCAffine.eval_var, MCProgram.allWires]
    have he := Fin.snoc_last (α := fun _ ↦ Bool)
      (b.eval (P.allWires x) && a.eval (P.allWires x)) (P.allWires x)
    exact (iff_of_eq (congrArg (· = true) he)).trans (by
      rw [Fin.forall_fin_succ, Bool.and_eq_true, hb, ha])

theorem crossing_upper (hN : 1 ≤ N) :
    ∃ C : MCCircuit (4*N) 1, C.mcSize = 2*N - 1 ∧ ∀ x, C.eval x 0 = crossingBits N x := by
  let e : Fin (2*N - 1 + 1) ≃ Fin (2*N) := finCongr (by omega)
  obtain ⟨P,a,ha⟩ := compile_and (2*N-1) (fun i ↦ parityGate (e i))
  refine ⟨⟨_,P,fun _ ↦ a⟩,rfl,fun x ↦ ?_⟩
  apply Bool.eq_iff_iff.mpr
  exact (ha x).trans (e.forall_congr_right.trans (depth_two x).symm)

def firstHalf (N : ℕ) : Finset (Fin (4*N)) :=
  Finset.univ.image (leftBit (N := N))

theorem firstHalf_card (N : ℕ) : (firstHalf N).card = 2*N := by
  have hi : Function.Injective (leftBit (N := N)) :=
    fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (4*N) ↦ i.val) h)
  rw [firstHalf, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem crossing_coefficient (N : ℕ) :
    f2MonomialCoeff (crossingBits N) (firstHalf N) = 1 := by
  let z : Bits N := fun _ ↦ false
  have hz : z ∈ f2Cube (firstHalf N) := by simp [f2Cube, z]
  unfold f2MonomialCoeff
  rw [Finset.sum_eq_single_of_mem z hz]
  · rw [(crossingBits_iff z).mpr (fun _ ↦ rfl)]; rfl
  intro x hx hne
  have hzero := (Finset.mem_filter.mp hx).2
  have hr (i : Fin (2*N)) : x (rightBit i) = false := by
    apply hzero
    intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have he := congrArg Fin.val hj
    simp [leftBit, rightBit] at he
    omega
  have hf : crossingBits N x ≠ true := by
    intro h
    apply hne
    funext j
    by_cases hj : j ∈ firstHalf N
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact ((crossingBits_iff x).mp h i).trans (hr i)
    · exact hzero j hj
  simp [boolToZ2, hf]

theorem exact_mc (hN : 1 ≤ N) :
    f2Degree (crossingBits N) = 2*N ∧
    IsLeast {m : ℕ | ∃ C : MCCircuit (4*N) 1, C.mcSize = m ∧
      ∀ x, C.eval x 0 = crossingBits N x} (2*N - 1) := by
  have hl : 2*N ≤ f2Degree (crossingBits N) := by
    rw [← firstHalf_card N]
    exact f2Degree_le_iff.mp le_rfl _ (by rw [crossing_coefficient]; exact one_ne_zero)
  have hu (C : MCCircuit (4*N) 1) (he : ∀ x, C.eval x 0 = crossingBits N x) :
      f2Degree (crossingBits N) ≤ C.mcSize + 1 := by
    simpa only [show (fun x ↦ C.eval x 0) = crossingBits N from funext he]
      using f2Degree_le_mcSize_add_one C
  obtain ⟨C,hc,he⟩ := crossing_upper hN
  refine ⟨by have := hu C he; omega, ⟨C,hc,he⟩, ?_⟩
  rintro m ⟨C',rfl,he'⟩
  have := hu C' he'
  omega

end RhoFloor.Frontier.Track78
