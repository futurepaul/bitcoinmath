module
public import RhoFloor.Frontier.Track92Geometry
public import RhoFloor.Frontier.Track92Residual

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype

/-- The first coordinate is the message size. All quantities here use 1/256 units. -/
def point : List ℕ := [72, 528, 944, 1280, 1360, 1628, 1776, 1896, 2016, 2016, 900, 800, 1172, 1272, 1474, 1072, 1444, 1544, 1698, 1644, 1787, 1816, 1930, 1314, 1648, 1902, 2016, 2016, 2016, 2016, 2016, 1400, 1500, 1668, 1300, 1528, 1400, 1628, 1768, 1628, 1728, 1728, 1857, 1508, 1718, 1807, 1856, 1936, 1856, 1964, 1908, 2016, 1600, 1814, 1929, 1648, 1845, 1960, 2016, 2016, 2016, 2016, 2016, 2016, 1832, 1702, 1838, 1842, 1862, 1957, 1665, 1859, 1896, 1963, 2016, 2016, 2016, 2016, 2016, 2016, 1612, 1712, 1786, 1812, 1812, 1877, 1896, 1942, 1918, 1970, 2016, 1876, 1938, 1896, 1904, 1966, 1984, 2016, 1987, 2016, 1990, 2016, 2016, 2016, 2016, 2016, 1844, 1963, 1914, 1936, 1969, 2016, 1990, 2016, 1990, 2016, 1993, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 1936, 1976, 2016, 2016, 2016, 2016, 2016, 2016, 1996, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 2016, 2016]

def samples : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 1, 169), (3, 2, 218), (5, 2, 171), (9, 2, 266), (14, 4, 294), (15, 5, 283), (17, 2, 179), (33, 2, 216), (65, 2, 169), (129, 10, 53), (133, 13, 197), (145, 13, 253), (193, 13, 199), (257, 11, 28), (259, 12, 218), (261, 12, 174), (289, 12, 216), (321, 12, 172), (455, 54, 331), (513, 10, 29), (515, 13, 171), (529, 13, 260), (545, 13, 169), (1025, 11, 84), (1033, 12, 266), (1041, 12, 182), (1057, 12, 237), (1089, 12, 180), (1792, 4, 126), (1793, 16, 140), (1806, 81, 119), (1807, 82, 283), (2048, 1, 0), (2049, 10, 52), (2053, 13, 212), (2057, 13, 179), (2062, 17, 215), (2063, 20, 212), (2081, 13, 177), (3840, 6, 16), (4097, 11, 30), (4099, 12, 229), (4101, 12, 188), (4105, 12, 274), (4113, 12, 190), (8193, 10, 28), (8195, 13, 185), (8201, 13, 187), (8257, 13, 204), (9091, 54, 163), (9159, 118, 110), (16383, 145, 0)]

def entry (m : ℕ) :=
  let row := (samples.find? fun x => x.1 == m).getD (0,146,0)
  if m = 0 then 0 else point[row.2.1]?.getD 99999

def pointCMI (a b s : ℕ) : ℕ := entry (a ||| s) + entry (b ||| s) -
  (entry s + entry (a ||| b ||| s))

def separated (w : ℕ) (p : ℕ × ℕ) := digit w p.1 != digit w p.2

def cutsOff (m w : ℕ) :=
  heawood.edges.all fun e => !separated w e || near m.testBit e

def overlap := heawood.pairs.filter fun d =>
  separated 4298399381928996118212737 d && separated 4293603228470242859593857 d

theorem point_keys : point.length = 146 ∧ point[0]? = some 72 ∧ entry 16383 = 2016 ∧
    samples.all (fun x => x.2.1 < 146 && x.2.2 < 336 &&
      images (lookupChange x.2.2).vert x.1 == representatives[x.2.1]?.getD 16384) := by
  decide +kernel

theorem overlap_gap : cutsOff 455 4298399381928996118212737 ∧ cutsOff 9091 4293603228470242859593857 ∧
    455 &&& 9091 ≠ 0 ∧ overlap.length = 26 ∧ pointCMI 455 9091 0 = 1842 ∧
    overlap.length * 72 = 1872 ∧ pointCMI 455 9091 0 < overlap.length * 72 := by decide +kernel

theorem ingleton_gap : pointCMI 1 14 0 = 260 ∧ pointCMI 1 14 1792 = 10 ∧
    pointCMI 1 14 2048 = 129 ∧ pointCMI 1792 2048 0 = 112 ∧
    pointCMI 1 14 0 = pointCMI 1 14 1792 + pointCMI 1 14 2048 + pointCMI 1792 2048 0 + 9 := by
  decide +kernel

theorem singleton_gap :
    let outside := heawood.pairs.filter fun d => !near (1 : ℕ).testBit d
    let cmi := outside.map fun d => pointCMI (2^d.1) (2^d.2) 1
    outside.length = 24 ∧ cmi.all (· == 44) ∧ entry 16383 - entry 1 = 1488 ∧
    cmi.sum = 1056 ∧ entry 16383 - entry 1 = cmi.sum + 432 := by decide +kernel

private theorem color_recovery {B M : ℝ} {h : Table heawood} (H : History heawood B M h)
    (m w : ℕ) (ok : cutsOff m w) (p : heawood.Item → Prop)
    (sep : ∀ i, p i → separated w (heawood.pairs.get i)) :
    h (seen heawood m ∪ msgs heawood p) ≤ h (seen heawood m) := by
  let l := (List.finRange heawood.pairs.length).filter fun i => separated w (heawood.pairs.get i)
  have step (i : heawood.Item) (hi : separated w (heawood.pairs.get i)) :
      h (seen heawood m ∪ {Sum.inr i}) - h (seen heawood m) ≤ 0 := by
    let s := fun u => decide (digit w u = digit w (heawood.pairs.get i).1)
    apply sub_nonpos.mpr
    apply cut_recovery H s
    · rintro (e|d) he
      · change s (heawood.edges.get e).1 ≠ s (heawood.edges.get e).2 at he
        have diff : separated w (heawood.edges.get e) := by
          apply bne_iff_ne.mpr
          intro eq
          apply he
          simp only [s,eq]
        have := List.all_eq_true.mp ok _ (List.get_mem heawood.edges e)
        change near m.testBit (heawood.edges.get e) = true
        simpa only [diff,Bool.not_true,Bool.false_or] using this
      exact False.elim he
    · rw [Set.singleton_subset_iff]
      change near s (heawood.pairs.get i) = true
      simp [near,s]
    rw [Set.singleton_subset_iff]
    change near _ (heawood.pairs.get i) = true
    have ne := (bne_iff_ne.mp hi).symm
    simp [near,s]; exact ne
  have t := H.toPoly.batch l (seen heawood m) (fun i => {Sum.inr i}) (fun _ => 0)
    (seen heawood m ∪ msgs heawood p) (by
      rintro j (hj|hj)
      · exact .inl hj
      rcases j with e|i
      · exact False.elim hj
      exact .inr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,sep _ hj⟩,rfl⟩)
    (fun i hi => step i (List.mem_filter.mp hi).2)
  simpa using t

/-- The two component colorings certify common decoders, even when a demand
has no endpoint in a tested set. -/
theorem overlap_law {B M : ℝ} {h : Table heawood} (H : History heawood B M h) :
    h (seen heawood 9159) + 26*B ≤ h (seen heawood 455) + h (seen heawood 9091) := by
  let p := fun i : heawood.Item => separated 4298399381928996118212737 (heawood.pairs.get i) &&
    separated 4293603228470242859593857 (heawood.pairs.get i)
  let d := msgs heawood (fun i => p i)
  have x : h (seen heawood 455 ∪ d) ≤ h (seen heawood 455) :=
    color_recovery H _ _ overlap_gap.1 _ fun _ hi => (Bool.and_eq_true_iff.mp hi).1
  have y : h (seen heawood 9091 ∪ d) ≤ h (seen heawood 9091) :=
    color_recovery H _ _ overlap_gap.2.1 _ fun _ hi => (Bool.and_eq_true_iff.mp hi).2
  have hd : h d = 26*B := by
    unfold d
    rw [H.independent,show card {i // p i} = 26 by decide +kernel]
    norm_num
  rw [show (9159 : ℕ) = 455 ||| 9091 by decide,seen_union,← hd]
  exact (H.toPoly.merge (Set.union_subset_union Set.subset_union_left Set.subset_union_left)
    Set.subset_union_right Set.subset_union_right).trans (add_le_add x y)

theorem overlap_exclusion {M : ℝ} {h : Table heawood} (H : History heawood (72/256) M h)
    (sample : ∀ m ∈ [455,9091,9159], h (seen heawood m) = (entry m : ℝ)/256) : False := by
  have e := overlap_law H
  rw [sample 9159 (by simp),sample 455 (by simp),sample 9091 (by simp),
    show entry 455 = 1929 by decide +kernel,show entry 9091 = 1929 by decide +kernel,
    show entry 9159 = 2016 by decide +kernel] at e
  norm_num at e

theorem singleton_exclusion {B M : ℝ} {h : Table heawood} (H : History heawood B M h)
    (rem : residual h 1 = 1488/256)
    (terms : ∀ i : heawood.Item, near (1 : ℕ).testBit (heawood.pairs.get i) = false →
      asks heawood (residual h) (i,1) = 44/256) : False := by
  let outside := (List.finRange heawood.pairs.length).filter fun i =>
    !near (1 : ℕ).testBit (heawood.pairs.get i)
  let plan := outside.map fun i => (i,1)
  have d := adaptive_decoder H 1 plan (by unfold Adaptive; decide +kernel)
  have e : (plan.map (asks heawood (residual h))) = outside.map (fun _ => (44 : ℝ)/256) := by
    unfold plan
    rw [List.map_map]
    exact List.map_congr_left fun i hi => terms i (by simpa using (List.mem_filter.mp hi).2)
  rw [e,List.map_const',List.sum_replicate,show outside.length = 24 by decide +kernel,rem] at d
  norm_num at d

end RhoFloor.Track92
