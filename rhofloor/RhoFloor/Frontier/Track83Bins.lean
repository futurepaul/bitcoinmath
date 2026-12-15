module

public import RhoFloor.Frontier.Track83Blocks

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

private theorem strip12_0 (q : ℚ) (h : 0 ≤ q) :
    envelope (2) 3 (1/3) (tilt q) ≤ (-7/12) + (2)*q := by
  by_cases e0 : q ≤ 2/5
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 7/5
  · refine price_bin (l := 2/5) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 7/5) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e1) (tilt_identity h).2.1.le ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

theorem greedy12 : Plan true 12 (1/3) (2) (envelope (2) 3 (1/3)) := by
  exact single_block (by norm_num) (by norm_num) strip12_0 (by norm_num)

private theorem strip20_0 (q : ℚ) (h : 0 ≤ q) :
    envelope (14/5) 5 (13/50) (tilt q) ≤ (-7/12) + (5/2)*q := by
  by_cases e0 : q ≤ 2/5
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 7/5
  · refine price_bin (l := 2/5) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 7/5) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e1) (tilt_identity h).2.1.le ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

theorem greedy20 : Plan true 20 (13/50) (5/2) (envelope (14/5) 5 (13/50)) := by
  exact single_block (by norm_num) (by norm_num) strip20_0 (by norm_num)

private theorem strip9_0 (q : ℚ) (h : 0 ≤ q) :
    envelope (9/5) 3 (9/25) (tilt q) ≤ (0) + (7/5)*q := by
  by_cases e0 : q ≤ 1/3
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 2/3
  · refine price_bin (l := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e2 : q ≤ 25/27
  · refine price_bin (l := 2/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e1) (tilt_mono h e2) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 25/27) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e2) (tilt_identity h).2.1.le ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

private theorem strip9_1 (q : ℚ) (h : 0 ≤ q) (hx : (1:ℚ)*q ≤ 1/(9/25)) :
    envelope (9/5) 3 (9/25) (tilt q) ≤ (-9/20) + (7/5)*q := by
  by_cases e0 : q ≤ 1/3
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 2/3
  · refine price_bin (l := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e2 : q ≤ 25/27
  · refine price_bin (l := 2/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e1) (tilt_mono h e2) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e3 : q ≤ 17/10
  · refine price_bin (l := 25/27) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e2) (tilt_mono h e3) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 17/10) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e3) (tilt_mono h (show q ≤ 25/9 by linarith only [hx])) ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

private theorem strip9_3 (q : ℚ) (h : 0 ≤ q) (hx : (3:ℚ)*q ≤ 1/(9/25)) :
    envelope (9/5) 3 (9/25) (tilt q) ≤ (-27/50) + (7/5)*q := by
  by_cases e0 : q ≤ 1/3
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 2/3
  · refine price_bin (l := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 2/3) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e1) (tilt_mono h (show q ≤ 25/27 by linarith only [hx])) ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

theorem greedy9 : Plan true 9 (9/25) (7/5) (envelope (9/5) 3 (9/25)) := by
  exact three_blocks (s := 1) (r := 3) (by decide) (by decide)
    (by norm_num) (by norm_num) strip9_0 (by simpa using strip9_1)
    (by simpa using strip9_3) (by norm_num)

private theorem strip16_0 (q : ℚ) (h : 0 ≤ q) :
    envelope (11/4) 5 (27/100) (tilt q) ≤ (-1/4) + (17/10)*q := by
  by_cases e0 : q ≤ 1/3
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 2/3
  · refine price_bin (l := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e2 : q ≤ 20/27
  · refine price_bin (l := 2/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e1) (tilt_mono h e2) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e3 : q ≤ 3/2
  · refine price_bin (l := 20/27) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e2) (tilt_mono h e3) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 3/2) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e3) (tilt_identity h).2.1.le ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

private theorem strip16_2 (q : ℚ) (h : 0 ≤ q) (hx : (2:ℚ)*q ≤ 1/(27/100)) :
    envelope (11/4) 5 (27/100) (tilt q) ≤ (-7/20) + (17/10)*q := by
  by_cases e0 : q ≤ 1/3
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 2/3
  · refine price_bin (l := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e2 : q ≤ 20/27
  · refine price_bin (l := 2/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e1) (tilt_mono h e2) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e3 : q ≤ 7/5
  · refine price_bin (l := 20/27) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e2) (tilt_mono h e3) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 7/5) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e3) (tilt_mono h (show q ≤ 50/27 by linarith only [hx])) ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

private theorem strip16_5 (q : ℚ) (h : 0 ≤ q) (hx : (5:ℚ)*q ≤ 1/(27/100)) :
    envelope (11/4) 5 (27/100) (tilt q) ≤ (-1/2) + (17/10)*q := by
  by_cases e0 : q ≤ 1/3
  · refine price_bin (l := 0) (by norm_num) (by norm_num) (by norm_num)
      h (tilt_mono h e0) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  by_cases e1 : q ≤ 2/3
  · refine price_bin (l := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (le_of_not_ge e0) (tilt_mono h e1) ?_ ?_ <;>
      norm_num [envelope,shell,rate,tilt,max_le_iff]
  refine price_bin (l := 2/3) (by norm_num) (by norm_num) (by norm_num)
    (le_of_not_ge e1) (tilt_mono h (show q ≤ 20/27 by linarith only [hx])) ?_ ?_ <;>
    norm_num [envelope,shell,rate,tilt,max_le_iff]

theorem greedy16 : Plan true 16 (27/100) (17/10) (envelope (11/4) 5 (27/100)) := by
  exact three_blocks (s := 2) (r := 5) (by decide) (by decide)
    (by norm_num) (by norm_num) strip16_0 (by simpa using strip16_2)
    (by simpa using strip16_5) (by norm_num)
