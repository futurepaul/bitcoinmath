module

public import RhoFloor.Frontier.Track69Elliptic
public import RhoFloor.Frontier.Track69Fourier
public import RhoFloor.Frontier.Track69Three

/-! Literal P-521 scalar parity on valid abscissas in the low 520-bit interval.
Only the three-party statements require the genus-37 four-shift estimate. -/

@[expose] public section

namespace RhoFloor.Frontier.Track69

set_option exponentiation.threshold 1024

open Finset RhoFloor.ForsterSignRankFloor
open RhoFloor.FixedGenWeilTransferFloor hiding p521_p p521_n p521_b p521_a p521_Gx p521_Gy
open RhoFloor.GoldreichLevin RhoFloor.PTFFloor
open RhoFloor.Frontier.Track6
open RhoFloor.BitcoinPQShrincsVsP521Floor RhoFloor.WeilCharSumEngine

theorem p521_raphLevien_G4_only_floors :
    TwoFloors (Correct p521FixedGen) 579142918328559574 21957150655471942 60 :=
  plateau_floors p521FixedGen p521_full_G4

theorem p521_pairedSine_floors :
    TwoFloors (Correct p521FixedGen) 661045473883396953 28289911337927963 60 :=
  sine_floors p521FixedGen p521_full_G4 p521_full_E1

theorem p521_compressedKey_raphLevien_floors :
    CompressedTwo p521FixedGen 579142918328559574 21957150655471942 60 :=
  compressed_two p521FixedGen p521_raphLevien_G4_only_floors

theorem p521_compressedKey_pairedSine_floors :
    CompressedTwo p521FixedGen 661045473883396953 28289911337927963 60 :=
  compressed_two p521FixedGen p521_pairedSine_floors

theorem p521_raphLevien_4shift_floors (h : HasLangSheaf4ShiftBound p521FixedGen) :
    ThreeFloors (CorrectThree p521FixedGen plateauSplit) 1223 1494149 11 :=
  plateau_three p521FixedGen p521_full_G4 h

theorem p521_pairedSine_4shift_floors (h : HasLangSheaf4ShiftBound p521FixedGen) :
    ThreeFloors (CorrectThree p521FixedGen sineSplit) 1007 1013334 10 :=
  sine_three p521FixedGen p521_full_G4 p521_full_E1 h

theorem p521_compressedKey_4shift_floors (h : HasLangSheaf4ShiftBound p521FixedGen) (j : Fin 3) :
    ThreeFloors (CorrectCompressed p521FixedGen plateauSplit j) 1223 1494149 11 :=
  compressed_three (p521_raphLevien_4shift_floors h) j

theorem p521_compressedKey_sine_4shift_floors (h : HasLangSheaf4ShiftBound p521FixedGen) (j : Fin 3) :
    ThreeFloors (CorrectCompressed p521FixedGen sineSplit j) 1007 1013334 10 :=
  compressed_three (p521_pairedSine_4shift_floors h) j

/-- The original numerical targets, with the four-shift assumption localized. -/
theorem p521_headlines :
    (∀ {s} (C : RealThrOfLTF s Row Col), Correct p521FixedGen C.eval → 34 ≤ s) ∧
    (HasLangSheaf4ShiftBound p521FixedGen →
      ThreeFloors (CorrectThree p521FixedGen plateauSplit) 1223 1490000 11 ∧
      ∀ j, ThreeFloors (CorrectCompressed p521FixedGen plateauSplit j) 1223 1490000 11) := by
  have weaken {X : Fin 3 → Type} {ok : ((∀ j, X j) → Bool) → Prop}
      (h : ThreeFloors ok 1223 1494149 11) : ThreeFloors ok 1223 1490000 11 :=
    ⟨h.1, fun B f hf => le_trans (by decide) (h.2.1 B f hf), h.2.2⟩
  exact ⟨fun C hc => le_trans (by decide) (p521_raphLevien_G4_only_floors.2.2.2 C hc),
    fun h => ⟨weaken (p521_raphLevien_4shift_floors h),
      fun j => weaken (p521_compressedKey_4shift_floors h j)⟩⟩

/-- Two-party bounds use the proved E1 and G4 estimates. Three-party bounds
have one explicit analytic premise and allow any holder of the parity bit. -/
theorem track69_master_capstone :
    HasLangSheafEllipticBound p521FixedGen ∧
    HasLangSheafGenus4Bound p521FixedGen ∧
    p521FixedGen.HasCcCosYWeilBound (7 / 2) ∧
    TwoFloors (Correct p521FixedGen) 579142918328559574 21957150655471942 60 ∧
    TwoFloors (Correct p521FixedGen) 661045473883396953 28289911337927963 60 ∧
    CompressedTwo p521FixedGen 579142918328559574 21957150655471942 60 ∧
    CompressedTwo p521FixedGen 661045473883396953 28289911337927963 60 ∧
    (HasLangSheaf4ShiftBound p521FixedGen →
      ThreeFloors (CorrectThree p521FixedGen plateauSplit) 1223 1494149 11 ∧
      ThreeFloors (CorrectThree p521FixedGen sineSplit) 1007 1013334 10 ∧
      (∀ j, ThreeFloors (CorrectCompressed p521FixedGen plateauSplit j) 1223 1494149 11) ∧
      (∀ j, ThreeFloors (CorrectCompressed p521FixedGen sineSplit j) 1007 1013334 10)) :=
  ⟨p521_full_E1, p521_full_G4, p521_cc_cos_y,
    p521_raphLevien_G4_only_floors, p521_pairedSine_floors,
    p521_compressedKey_raphLevien_floors, p521_compressedKey_pairedSine_floors,
    fun h => ⟨p521_raphLevien_4shift_floors h, p521_pairedSine_4shift_floors h,
      p521_compressedKey_4shift_floors h, p521_compressedKey_sine_4shift_floors h⟩⟩

end RhoFloor.Frontier.Track69
