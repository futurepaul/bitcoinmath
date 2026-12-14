module
public import RhoFloor.Frontier.Track65Tower
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
namespace RhoFloor.Track65
open Track59 Frontier.Track38 Frontier.Track51 Module Equiv Equiv.Perm
noncomputable section
variable {n a : ℕ}

def CleanToffoliCircuit.computesDirty (T : CleanToffoliCircuit n a) (F : Input n → Input n) :=
  ∀ x i, runLogic T.gates (pad a x) (.inl i) = F x i

theorem dirtyToffoli_mc {F : Input n → Input n} (T : CleanToffoliCircuit n a)
    (ht : T.computesDirty F) :
    ∃ C : MCCircuit n n, C.computes (onBits F) ∧ C.mcSize ≤ T.toffoliCount := by
  obtain ⟨U,h⟩ := run_trace (pad a) T.gates T.valid
  rw [show live (pad (n := n) a) = coords 1 from pad_live a 1] at h
  have he : coords (1 : Perm (Input n)) ≤ hull (signals .nil) := by
    have e : signals (MCProgram.nil (n := n)) = fun i x => x i := by
      funext i x; simp [signals, MCProgram.evalWires, asBool]
    rw [e]; exact le_rfl
  obtain ⟨k,Q,hq,eq⟩ := h.scan .nil (le_refl _) he
  rw [sup_eq_right.mpr h.left] at eq
  have hout := (hull_le _).mp (h.rev.left.trans (le_sup_right.trans hq))
  choose o ho using fun j => affine_signal Q (hout.2 (.inl j))
  refine ⟨⟨k,Q,o⟩,?_,show k ≤ toffoliCount T.gates by have := h.rank; omega⟩
  intro x
  funext j
  apply boolToZ2_injective
  simpa [MCCircuit.eval,onBits,asBool] using (ho j (bits x)).trans (ht _ j)

def dirtyList : List (LogicGate (Fin 4 ⊕ Fin 19)) :=
  [.xor (.inr 5) (.inl 0),
   .xor (.inr 5) (.inl 1),
   .toffoli (.inr 0) (.inr 5) (.inl 2),
   .xor (.inr 7) (.inl 1),
   .xor (.inr 7) (.inr 0),
   .toffoli (.inr 1) (.inr 7) (.inl 3),
   .xor (.inr 9) (.inl 0),
   .xor (.inr 9) (.inl 3),
   .xor (.inr 10) (.inl 0),
   .xor (.inr 10) (.inr 0),
   .toffoli (.inr 2) (.inr 9) (.inr 10),
   .xor (.inr 12) (.inl 2),
   .xor (.inr 12) (.inr 0),
   .xor (.inr 12) (.inr 1),
   .xor (.inr 12) (.inr 2),
   .toffoli (.inr 3) (.inl 0) (.inr 12),
   .xor (.inr 13) (.inl 0),
   .xor (.inr 13) (.inl 2),
   .xor (.inr 14) (.inl 0),
   .xor (.inr 14) (.inr 0),
   .xor (.inr 14) (.inr 1),
   .xor (.inr 14) (.inr 3),
   .toffoli (.inr 4) (.inr 13) (.inr 14),
   .xor (.inr 15) (.inl 0),
   .xor (.inr 15) (.inl 2),
   .xor (.inr 15) (.inr 1),
   .xor (.inr 16) (.inl 1),
   .xor (.inr 16) (.inl 0),
   .xor (.inr 16) (.inl 2),
   .xor (.inr 16) (.inl 3),
   .xor (.inr 16) (.inr 2),
   .xor (.inr 16) (.inr 4),
   .xor (.inr 17) (.inl 2),
   .xor (.inr 17) (.inl 0),
   .xor (.inr 17) (.inr 1),
   .xor (.inr 17) (.inr 2),
   .xor (.inr 17) (.inr 3),
   .xor (.inr 18) (.inl 3),
   .xor (.inr 18) (.inl 1),
   .xor (.inr 18) (.inr 3),
   .xor (.inl 0) (.inr 15),
   .xor (.inl 1) (.inr 16),
   .xor (.inl 2) (.inr 17),
   .xor (.inl 3) (.inr 18)]

def dirtyFive : CleanToffoliCircuit 4 19 := ⟨dirtyList, by
  simp [dirtyList,legal]⟩

lemma dirtyFive_count : dirtyFive.toffoliCount = 5 := rfl

lemma dirtyFive_eval : dirtyFive.computesDirty fiveProducts := by
  intro x i
  let g0 := 0 + (0 + x 0 + x 1) * (x 2)
  let g1 := 0 + (0 + x 1 + g0) * (x 3)
  let g2 := 0 + (0 + x 0 + x 3) * (0 + x 0 + g0)
  let g3 := 0 + (x 0) * (0 + x 2 + g0 + g1 + g2)
  let g4 := 0 + (0 + x 0 + x 2) * (0 + x 0 + g0 + g1 + g3)
  fin_cases i
  · change x 0 + (0 + x 0 + x 2 + g1) = fiveProducts x 0
    simp [fiveProducts,g0,g1]
    grind
  · change x 1 + (0 + x 1 + x 0 + x 2 + x 3 + g2 + g4) = fiveProducts x 1
    simp [fiveProducts,g0,g1,g2,g3,g4]
    grind
  · change x 2 + (0 + x 2 + x 0 + g1 + g2 + g3) = fiveProducts x 2
    simp [fiveProducts,g0,g1,g2,g3]
    grind
  · change x 3 + (0 + x 3 + x 1 + g3) = fiveProducts x 3
    simp [fiveProducts,g0,g1,g2,g3]
    grind

theorem gf16_dirty_clean :
    (∃ b : Basis (Fin 4) Bit (GaloisField 2 4), fieldFunc b Inv.inv = fiveProducts) ∧
    (∃ C : MCCircuit 4 4, C.computes (onBits fiveProducts) ∧ C.mcSize = 5) ∧
    (∀ C : MCCircuit 4 4, C.computes (onBits fiveProducts) → 5 ≤ C.mcSize) ∧
    dirtyFive.computesDirty fiveProducts ∧ dirtyFive.toffoliCount = 5 ∧
    (∀ m (T : CleanToffoliCircuit 4 m), T.computesDirty fiveProducts → 5 ≤ T.toffoliCount) ∧
    (∀ m (T : CleanToffoliCircuit 4 m), T.computesClean fiveProducts → 6 ≤ T.toffoliCount) := by
  classical
  let K := GaloisField 2 4
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 16 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  obtain ⟨b,hb⟩ := tower_basis hc
  have hmc : ∀ C : MCCircuit 4 4, C.computes (onBits fiveProducts) → 5 ≤ C.mcSize := by
    rw [← hb]; exact gf2n_inv_mc (by decide) b
  obtain ⟨C,he,hl⟩ := dirtyToffoli_mc dirtyFive dirtyFive_eval
  refine ⟨⟨b,hb⟩,⟨C,he,le_antisymm hl (hmc C he)⟩,hmc,dirtyFive_eval,dirtyFive_count,?_,?_⟩
  · intro m T ht
    obtain ⟨D,hd,hu⟩ := dirtyToffoli_mc T ht
    exact (hmc D hd).trans hu
  · intro m T ht
    rw [← hb] at ht hmc
    exact oddPerm_cleanToffoli_ge_mc_succ (by decide)
      (b.equivFun.toEquiv.permCongr (invertPerm K))
      (by rw [sign_permCongr,inv_sign (by decide : 2 ≤ 4) hc]) 5 hmc T ht

end
end RhoFloor.Track65
