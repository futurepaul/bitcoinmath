module

public import RhoFloor.Frontier.Track87Heawood
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace RhoFloor.Track87

private theorem band0 : cutBand 0 = true := by decide +kernel
private theorem band1 : cutBand 1 = true := by decide +kernel
private theorem band2 : cutBand 2 = true := by decide +kernel
private theorem band3 : cutBand 3 = true := by decide +kernel
private theorem band4 : cutBand 4 = true := by decide +kernel
private theorem band5 : cutBand 5 = true := by decide +kernel
private theorem band6 : cutBand 6 = true := by decide +kernel
private theorem band7 : cutBand 7 = true := by decide +kernel
private theorem band8 : cutBand 8 = true := by decide +kernel
private theorem band9 : cutBand 9 = true := by decide +kernel
private theorem band10 : cutBand 10 = true := by decide +kernel
private theorem band11 : cutBand 11 = true := by decide +kernel
private theorem band12 : cutBand 12 = true := by decide +kernel
private theorem band13 : cutBand 13 = true := by decide +kernel
private theorem band14 : cutBand 14 = true := by decide +kernel
private theorem band15 : cutBand 15 = true := by decide +kernel
private theorem band16 : cutBand 16 = true := by decide +kernel
private theorem band17 : cutBand 17 = true := by decide +kernel
private theorem band18 : cutBand 18 = true := by decide +kernel
private theorem band19 : cutBand 19 = true := by decide +kernel
private theorem band20 : cutBand 20 = true := by decide +kernel
private theorem band21 : cutBand 21 = true := by decide +kernel
private theorem band22 : cutBand 22 = true := by decide +kernel
private theorem band23 : cutBand 23 = true := by decide +kernel
private theorem band24 : cutBand 24 = true := by decide +kernel
private theorem band25 : cutBand 25 = true := by decide +kernel
private theorem band26 : cutBand 26 = true := by decide +kernel
private theorem band27 : cutBand 27 = true := by decide +kernel
private theorem band28 : cutBand 28 = true := by decide +kernel
private theorem band29 : cutBand 29 = true := by decide +kernel
private theorem band30 : cutBand 30 = true := by decide +kernel
private theorem band31 : cutBand 31 = true := by decide +kernel

private theorem bands (i : Fin 32) : cutBand i.val = true := by
  fin_cases i
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19
  · exact band20
  · exact band21
  · exact band22
  · exact band23
  · exact band24
  · exact band25
  · exact band26
  · exact band27
  · exact band28
  · exact band29
  · exact band30
  · exact band31

theorem heawood_cut (s : ℕ) (hs : s < 16384) :
    heawoodCut false s ≤ 3*heawoodCut true s := by
  have h := List.all_eq_true.mp (bands ⟨s/512,by omega⟩) (s%512)
    (List.mem_range.mpr (by omega))
  have he : heawoodCut false (512*(s/512)+s%512) ≤ 3*heawoodCut true (512*(s/512)+s%512) :=
    of_decide_eq_true h
  rwa [Nat.div_add_mod] at he

theorem tight_cut : IsLeast {x : ℝ | ∃ s < 16384, 0 < heawoodCut false s ∧
    x = (heawoodCut true s : ℝ) / heawoodCut false s} (1/3) := by
  obtain ⟨_,_,_,he,hd⟩ := heawood_graph
  constructor
  · exact ⟨1419,by decide,by omega,by rw [he,hd]; norm_num⟩
  rintro _ ⟨s,hs,hp,rfl⟩
  rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
  exact_mod_cast heawood_cut s hs

end RhoFloor.Track87
