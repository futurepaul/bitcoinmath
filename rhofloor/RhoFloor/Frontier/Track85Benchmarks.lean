module

public import RhoFloor.Frontier.Track85Incidence
public import RhoFloor.Frontier.Track85Duads

@[expose] public section
namespace RhoFloor.Track85.Cuts

def minimum (P : Board) (p q : ℕ) : Prop :=
  (∀ c, p * size c P.pairs ≤ q * size c P.edges) ∧
  ∃ c, 0 < size c P.pairs ∧ p * size c P.pairs = q * size c P.edges

private def heawood0 : List Star :=
  [(7,[0,1,3]),(8,[1,2,4]),(9,[2,3,5]),(10,[3,4,6]),(11,[0,4,5]),(12,[1,5,6]),(13,[0,2,6])]

private def heawood1 : List Star :=
  [(0,[7,11,13]),(1,[7,8,12]),(2,[8,9,13]),(3,[7,9,10]),(4,[8,10,11]),(5,[9,11,12]),(6,[10,12,13])]

theorem heawood_cut : minimum heawood 1 3 := by
  refine ⟨fun c => ?_,Nat.testBit 910,by decide +kernel⟩
  exact incidence_cut heawood [0,1,2,3,4,5,6] [7,8,9,10,11,12,13] c (d := 3) (n := 7) (by decide)
    heawood0 heawood1 (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)

private def plane0 : List Star :=
  [(13,[0,1,3,9]),(14,[1,2,4,10]),(15,[2,3,5,11]),(16,[3,4,6,12]),(17,[0,4,5,7]),(18,[1,5,6,8]),(19,[2,6,7,9]),(20,[3,7,8,10]),(21,[4,8,9,11]),(22,[5,9,10,12]),(23,[0,6,10,11]),(24,[1,7,11,12]),(25,[0,2,8,12])]

private def plane1 : List Star :=
  [(0,[13,17,23,25]),(1,[13,14,18,24]),(2,[14,15,19,25]),(3,[13,15,16,20]),(4,[14,16,17,21]),(5,[15,17,18,22]),(6,[16,18,19,23]),(7,[17,19,20,24]),(8,[18,20,21,25]),(9,[13,19,21,22]),(10,[14,20,22,23]),(11,[15,21,23,24]),(12,[16,22,24,25])]

theorem plane_cut : minimum plane 16 69 := by
  refine ⟨fun c => ?_,Nat.testBit 34070591,by decide +kernel⟩
  exact incidence_cut plane [0,1,2,3,4,5,6,7,8,9,10,11,12] [13,14,15,16,17,18,19,20,21,22,23,24,25] c (d := 4) (n := 13) (by decide)
    plane0 plane1 (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel)

private def tutte0 : List Star :=
  [(15,[0,9,14]),(16,[0,10,13]),(17,[0,11,12]),(18,[1,6,14]),(19,[1,7,13]),(20,[1,8,12]),(21,[2,5,14]),(22,[2,7,11]),(23,[2,8,10]),(24,[3,5,13]),(25,[3,6,11]),(26,[3,8,9]),(27,[4,5,12]),(28,[4,6,10]),(29,[4,7,9])]

private def big0 : List Star :=
  [(0,[0,1,2,3,4]),(0,[0,5,6,7,8]),(0,[1,5,9,10,11]),(0,[2,6,9,12,13]),(0,[3,7,10,12,14]),(0,[4,8,11,13,14])]

private def tutte1 : List Star :=
  [(0,[15,16,17]),(1,[18,19,20]),(2,[21,22,23]),(3,[24,25,26]),(4,[27,28,29]),(5,[21,24,27]),(6,[18,25,28]),(7,[19,22,29]),(8,[20,23,26]),(9,[15,26,29]),(10,[16,23,28]),(11,[17,22,25]),(12,[17,20,27]),(13,[16,19,24]),(14,[15,18,21])]

private def big1 : List Star :=
  [(0,[15,19,23,25,27]),(0,[15,20,22,24,28]),(0,[16,18,22,26,27]),(0,[16,20,21,25,29]),(0,[17,18,23,24,29]),(0,[17,19,21,26,28])]

theorem tutte_cut : minimum tutte 1 8 := by
  refine ⟨fun c => ?_,Nat.testBit 918556636,by decide +kernel⟩
  have a := design_cut c tutte [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] tutte0 big0 (by decide +kernel)
  have b := design_cut c tutte [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] tutte1 big1 (by decide +kernel)
  have h := perm c (xs := blocks big0 ++ blocks big1) (ys := tutte.pairs) (by decide +kernel)
  rw [size_add] at h
  omega

theorem planar_cut : minimum planar 4 3 := by
  refine ⟨fun c => ?_,Nat.testBit 21,by decide +kernel⟩
  have test : ∀ x0 x1 x2 x3 x4 x5 : Bool,
      4 * (0 + (if x2 != x3 then 1 else 0) + (if x4 != x5 then 1 else 0) + (if x0 != x1 then 1 else 0)) ≤
      3 * (0 + (if x2 != x5 then 1 else 0) + (if x2 != x4 then 1 else 0) + (if x1 != x5 then 1 else 0) + (if x1 != x4 then 1 else 0) + (if x1 != x3 then 1 else 0) + (if x0 != x5 then 1 else 0) + (if x0 != x4 then 1 else 0) + (if x0 != x3 then 1 else 0)) := by decide +kernel
  simp only [size,planar,Track76.Finite.miss,Track76.Finite.triple,List.countP_cons,List.countP_nil]
  exact test (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)

theorem petersen_cut : minimum petersen 5 3 := by
  refine ⟨fun c => ?_,Nat.testBit 191,by decide +kernel⟩
  have test : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool,
      5 * (0 + (if x8 != x7 then 1 else 0) + (if x3 != x6 then 1 else 0) + (if x5 != x9 then 1 else 0)) ≤
      3 * (0 + (if x4 != x9 then 1 else 0) + (if x3 != x8 then 1 else 0) + (if x2 != x7 then 1 else 0) + (if x1 != x6 then 1 else 0) + (if x0 != x5 then 1 else 0) + (if x9 != x6 then 1 else 0) + (if x8 != x5 then 1 else 0) + (if x7 != x9 then 1 else 0) + (if x6 != x8 then 1 else 0) + (if x5 != x7 then 1 else 0) + (if x4 != x0 then 1 else 0) + (if x3 != x4 then 1 else 0) + (if x2 != x3 then 1 else 0) + (if x1 != x2 then 1 else 0) + (if x0 != x1 then 1 else 0)) := by decide +kernel
  simp only [size,petersen,List.countP_cons,List.countP_nil]
  exact test (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)

theorem contracted_cut : minimum contracted 5 3 := by
  refine ⟨fun c => ?_,Nat.testBit 39,by decide +kernel⟩
  have test : ∀ x0 x1 x2 x3 x4 x5 x6 : Bool,
      5 * (0 + (if x5 != x6 then 1 else 0) + (if x1 != x3 then 1 else 0) + (if x2 != x4 then 1 else 0)) ≤
      3 * (0 + (if x4 != x6 then 1 else 0) + (if x4 != x5 then 1 else 0) + (if x3 != x6 then 1 else 0) + (if x2 != x5 then 1 else 0) + (if x2 != x3 then 1 else 0) + (if x1 != x6 then 1 else 0) + (if x1 != x2 then 1 else 0) + (if x0 != x5 then 1 else 0) + (if x0 != x4 then 1 else 0) + (if x0 != x3 then 1 else 0) + (if x0 != x1 then 1 else 0) + (if x0 != x1 then 1 else 0)) := by decide +kernel
  simp only [size,contracted,List.countP_cons,List.countP_nil]
  exact test (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)

theorem tripartite_cut : minimum tripartite 2 1 := by
  refine ⟨fun c => ?_,Nat.testBit 73,by decide +kernel⟩
  have test : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 : Bool,
      2 * (0 + (if x7 != x8 then 1 else 0) + (if x6 != x8 then 1 else 0) + (if x6 != x7 then 1 else 0) + (if x4 != x5 then 1 else 0) + (if x3 != x5 then 1 else 0) + (if x3 != x4 then 1 else 0) + (if x1 != x2 then 1 else 0) + (if x0 != x2 then 1 else 0) + (if x0 != x1 then 1 else 0)) ≤
      1 * (0 + (if x5 != x8 then 1 else 0) + (if x5 != x7 then 1 else 0) + (if x5 != x6 then 1 else 0) + (if x4 != x8 then 1 else 0) + (if x4 != x7 then 1 else 0) + (if x4 != x6 then 1 else 0) + (if x3 != x8 then 1 else 0) + (if x3 != x7 then 1 else 0) + (if x3 != x6 then 1 else 0) + (if x2 != x8 then 1 else 0) + (if x2 != x7 then 1 else 0) + (if x2 != x6 then 1 else 0) + (if x2 != x5 then 1 else 0) + (if x2 != x4 then 1 else 0) + (if x2 != x3 then 1 else 0) + (if x1 != x8 then 1 else 0) + (if x1 != x7 then 1 else 0) + (if x1 != x6 then 1 else 0) + (if x1 != x5 then 1 else 0) + (if x1 != x4 then 1 else 0) + (if x1 != x3 then 1 else 0) + (if x0 != x8 then 1 else 0) + (if x0 != x7 then 1 else 0) + (if x0 != x6 then 1 else 0) + (if x0 != x5 then 1 else 0) + (if x0 != x4 then 1 else 0) + (if x0 != x3 then 1 else 0)) := by decide +kernel
  simp only [size,tripartite,List.countP_cons,List.countP_nil]
  exact test (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)

end RhoFloor.Track85.Cuts
