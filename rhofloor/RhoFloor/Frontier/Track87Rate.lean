module

public import RhoFloor.Frontier.Track87Witness

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
variable {M Y : Type} {T : ℕ} {B : ℝ}
variable {P : Protocol cage farPairs M Y T} (H : Information P B)
include H

/-- All fourteen rows for arbitrary causal transmissions and Shannon data.
The LP's other 6060 rows are unnecessary for this implication. -/
theorem heawood_rate (hB : 0 ≤ B) : B ≤ 9/32 := by
  let x (i : ℕ) := if i = 0 then B else sym H (cluster (
    if i = 1 then 1 else if i = 6 then 30 else if i = 11 then 130 else if i = 15 then 138
    else if i = 21 then 158 else if i = 27 then 213 else if i = 46 then 414 else if i = 48 then 435
    else if i = 86 then 1438 else if i = 109 then 1950 else if i = 125 then 3870
    else if i = 126 then 3871 else if i = 131 then 3935 else 16383))
  have top : cluster 16383 = Set.univ := Set.eq_univ_of_forall
    (show ∀ i : Fin 14, (16383:ℕ).testBit i.val = true by decide +kernel)
  have total : sym H Set.univ = 28*B := by simpa using sym_total H
  change x 0 ≤ _
  apply heawood_dual x
  · have a := diamond H 158 414 8350 8606 (by decide +kernel)
    rw [label8350,label8606] at a
    exact a
  · have a := shared H hB 138 8212 8350 (by decide +kernel) (by decide +kernel)
    rw [label8212,label8350,← two_mul] at a
    exact a
  · have a := diamond H 1438 1950 9630 10142 (by decide +kernel)
    rw [label9630,label10142] at a
    exact a
  · have a := shared H hB 128 85 213 (by decide +kernel) (by decide +kernel)
    rw [label128,label85] at a
    exact a
  · have a := diamond H 30 158 286 414 (by decide +kernel)
    rw [label286,← two_mul] at a
    exact a
  · exact (two_full H).1
  · have a := diamond H 414 1438 8606 9630 (by decide +kernel)
    rw [label8606,label9630,← two_mul] at a
    exact a
  · change sym H (cluster 16383) ≤ 28*B
    rw [top,total]
  · have a := five_blocks H; rw [← top] at a; exact a
  · exact (two_full H).2
  · have a := diamond H 1950 3998 10142 12190 (by decide +kernel)
    rw [label3998,label10142,label12190,← two_mul] at a
    exact a
  · have a := diamond H 8350 8606 10398 10654 (by decide +kernel)
    rw [label8350,label8606,label10398,label10654,← two_mul] at a
    exact a
  · have a := diamond H 128 130 136 138 (by decide +kernel)
    rw [label128,label136,← two_mul] at a
    exact a
  · have a := singleton_blocks H; rw [← top] at a; exact a

end RhoFloor.Track87
