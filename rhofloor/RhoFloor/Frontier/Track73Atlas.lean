module

public import RhoFloor.Frontier.Track73Tables

@[expose] public section
namespace RhoFloor.Track73.Atlas

theorem checkedblock0 : block0.all valid = true := by decide +kernel
theorem countedblock0 : sizes block0 = true := by decide +kernel

theorem checkedblock1 : block1.all valid = true := by decide +kernel
theorem countedblock1 : sizes block1 = true := by decide +kernel

theorem checkedblock2 : block2.all valid = true := by decide +kernel
theorem countedblock2 : sizes block2 = true := by decide +kernel

theorem checkedblock3 : block3.all valid = true := by decide +kernel
theorem countedblock3 : sizes block3 = true := by decide +kernel

theorem checkedblock4 : block4.all valid = true := by decide +kernel
theorem countedblock4 : sizes block4 = true := by decide +kernel

theorem checkedblock5 : block5.all valid = true := by decide +kernel
theorem countedblock5 : sizes block5 = true := by decide +kernel

theorem checkedblock6 : block6.all valid = true := by decide +kernel
theorem countedblock6 : sizes block6 = true := by decide +kernel

theorem checkedblock7 : block7.all valid = true := by decide +kernel
theorem countedblock7 : sizes block7 = true := by decide +kernel

theorem checkedblock8 : block8.all valid = true := by decide +kernel
theorem countedblock8 : sizes block8 = true := by decide +kernel

theorem checkedblock9 : block9.all valid = true := by decide +kernel
theorem countedblock9 : sizes block9 = true := by decide +kernel

theorem checkedblock10 : block10.all valid = true := by decide +kernel
theorem countedblock10 : sizes block10 = true := by decide +kernel

theorem checkedblock11 : block11.all valid = true := by decide +kernel
theorem countedblock11 : sizes block11 = true := by decide +kernel

theorem checks : rows.all valid = true ∧ sizes rows = true := by
  constructor
  · simp only [rows, List.flatten_cons, List.flatten_nil, List.all_append,
      checkedblock0, checkedblock1, checkedblock2, checkedblock3, checkedblock4, checkedblock5, checkedblock6, checkedblock7, checkedblock8, checkedblock9, checkedblock10, checkedblock11, List.all_nil, Bool.and_self]
  · have step (a b : List Row) : sizes (a ++ b) = (sizes a && sizes b) := List.all_append
    have empty : sizes [] = true := rfl
    simp only [rows, List.flatten_cons, List.flatten_nil, step, empty,
      countedblock0, countedblock1, countedblock2, countedblock3, countedblock4, countedblock5,
      countedblock6, countedblock7, countedblock8, countedblock9, countedblock10, countedblock11, Bool.and_self]

theorem exhaustive : unionMask rows = full := by decide +kernel

theorem census :
    tally rows (fun _ => true) = (222,65536) ∧
    tally rows (fun r => uac r.rep) = (52,7224) ∧
    tally rows Row.quad = (181,57574) ∧
    tally rows Row.covered = (193,58944) ∧
    tally rows Row.hard = (29,6592) ∧
    tally rows (fun r => bent r.rep) = (4,896) ∧
    tally rows (fun r => mono r.rep) = (5,512) ∧
    tally rows (fun r => r.hard && resilient r.rep) = (2,144) := by decide +kernel
