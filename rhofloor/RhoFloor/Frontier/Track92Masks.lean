module
public import RhoFloor.Frontier.Track92Residual

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype
variable {P : Board} {B M : ℝ} {h : Table P}

def tag (P : Board) : Site P → ℕ :=
  Sum.elim Fin.val fun i => P.edges.length + i.val

def bag (P : Board) (m : ℕ) : Set (Site P) := {i | m.testBit (tag P i)}

def val (h : Table P) (m : ℕ) := h (bag P m)

def cost (h : Table P) (a z : ℕ) := val h (z ||| a) - val h z

def sub (a b : ℕ) := (a ||| b) == b

theorem bag_join (P : Board) (a b : ℕ) : bag P (a ||| b) = bag P a ∪ bag P b := by
  ext; simp [bag,Nat.testBit_or]

theorem bag_le {a b : ℕ} (ok : sub a b) : bag P a ⊆ bag P b := by
  have eq : a ||| b = b := beq_iff_eq.mp ok
  exact Set.subset_union_left.trans ((bag_join P a b).symm.le.trans (by rw [eq]))

theorem mask_mono (H : History P B M h) {a b : ℕ} (ok : sub a b) : val h a ≤ val h b :=
  H.mono (bag_le ok)

theorem cost_weaken (H : History P B M h) (y f a z : ℕ) (ok : sub (f ||| a) z) (inside : sub a y) :
    cost h y z ≤ cost h y f - cost h a f := by
  have t : bag P f ∪ bag P a ⊆ bag P z := by rw [← bag_join]; exact bag_le ok
  have u := H.toPoly.weaken (a := bag P f ∪ bag P a)
    (b := (bag P f ∪ bag P a) ∪ bag P y) Set.subset_union_left t
    (show bag P z ∪ bag P y ⊆ _ ∪ bag P z by grind)
  have sa : bag P a ⊆ bag P y := bag_le inside
  have v := H.mono (show ((bag P f ∪ bag P a) ∪ bag P y) ⊆ bag P f ∪ bag P y by grind)
  unfold cost val
  simp only [bag_join]
  linarith

theorem cost_antitone (H : History P B M h) (y f z : ℕ) (ok : sub f z) :
    cost h y z ≤ cost h y f := by
  unfold cost val
  simp only [bag_join]
  apply H.toPoly.weaken Set.subset_union_left (bag_le ok)
  grind

theorem cost_two (H : History P B M h) (x y z : ℕ) :
    cost h (x ||| y) z ≤ cost h x z + cost h y z := by
  have t := H.toPoly.merge (show bag P z ∪ (bag P x ∪ bag P y) ⊆
      (bag P z ∪ bag P x) ∪ (bag P z ∪ bag P y) by grind)
    Set.subset_union_left Set.subset_union_left
  unfold cost val
  simp only [bag_join]
  linarith

theorem cost_three (H : History P B M h) (a b c z : ℕ) :
    cost h (a ||| b ||| c) z ≤ cost h a z + cost h b z + cost h c z := by
  linarith only [cost_two H a b z,cost_two H (a ||| b) c z]

theorem cost_four (H : History P B M h) (a b c d z : ℕ) :
    cost h (a ||| b ||| c ||| d) z ≤ cost h a z + cost h b z + cost h c z + cost h d z := by
  linarith only [cost_three H a b c z,cost_two H (a ||| b ||| c) d z]

def Pure (P : Board) (m k : ℕ) : Prop :=
  (∀ e : P.Wire, m.testBit e.val = false) ∧
  card {i : P.Item // m.testBit (P.edges.length + i.val)} = k

instance decPure (P : Board) (m k : ℕ) : Decidable (Pure P m k) := by unfold Pure; infer_instance

theorem pure_count (H : History P B M h) (m k : ℕ) (ok : Pure P m k) :
    val h m = k * B := by
  have e : bag P m = msgs P (fun i => m.testBit (P.edges.length + i.val)) := by
    ext j
    cases j with
    | inl e => simp [bag,tag,msgs,ok.1 e]
    | inr => rfl
  unfold val
  rw [e,H.independent,ok.2]

def Cut (P : Board) (s y f k : ℕ) : Prop :=
  (∀ e : P.Wire, y.testBit e.val = (s.testBit (P.edges.get e).1 != s.testBit (P.edges.get e).2)) ∧
  (∀ i : P.Item, y.testBit (P.edges.length + i.val) = false) ∧
  (∀ i : P.Item, f.testBit (P.edges.length + i.val) =
    (s.testBit (P.pairs.get i).1 != s.testBit (P.pairs.get i).2)) ∧
  card {e : P.Wire // y.testBit e.val} = k

instance decCut (P : Board) (s y f k : ℕ) : Decidable (Cut P s y f k) := by unfold Cut; infer_instance

theorem cut_price (H : History P B M h) (s y f k l : ℕ) (cy : Cut P s y f k)
    (cf : Pure P f l) : cost h y f ≤ k*M - l*B := by
  have bd : border P s.testBit ⊆ bag P y := by
    rintro (e|i) he
    · change y.testBit e.val = true
      rw [cy.1]; exact bne_iff_ne.mpr he
    exact False.elim he
  have dd : bag P f ⊆ zone P s.testBit ∩ zone P (fun i => !s.testBit i) := by
    rintro (e|i) hi
    · exact False.elim (Bool.false_ne_true ((cf.1 e).symm.trans hi))
    change f.testBit (P.edges.length + i.val) = true at hi
    rw [cy.2.2.1,bne_iff_ne] at hi
    change near s.testBit (P.pairs.get i) = true ∧ near (fun j => !s.testBit j) (P.pairs.get i) = true
    unfold near
    grind
  have recov := cut_recovery H s.testBit bd (dd.trans Set.inter_subset_left)
    (dd.trans Set.inter_subset_right)
  let L := {e : P.Wire // y.testBit e.val}
  have cap := H.toPoly.batch (Finset.univ : Finset L).toList ∅
    (fun e => {Sum.inl e.val}) (fun _ => M) (bag P y) (by
      rintro (e|i) hi
      · exact .inr ⟨⟨e,hi⟩,by simp,rfl⟩
      exact False.elim (Bool.false_ne_true ((cy.2.1 i).symm.trans hi)))
    (by intro e _; simp [H.zero,H.capacity])
  have len : card L = k := cy.2.2.2
  simp only [H.zero,sub_zero,List.map_const',List.sum_replicate,Finset.length_toList,
    Finset.card_univ,len,nsmul_eq_mul] at cap
  unfold cost
  rw [pure_count H f l cf]
  refine sub_le_sub ?_ le_rfl
  unfold val
  rw [bag_join,Set.union_comm]
  exact recov.trans cap

def Island (P : Board) (s a k : ℕ) : Prop :=
  (∀ e : P.Wire, s.testBit (P.edges.get e).1 ≠ s.testBit (P.edges.get e).2 → a.testBit e.val) ∧
  (∀ i : P.Item, near s.testBit (P.pairs.get i) → a.testBit (P.edges.length + i.val)) ∧
  (∀ j : Site P, k.testBit (tag P j) → a.testBit (tag P j) || near s.testBit (ends P j))

instance decIsland (P : Board) (s a k : ℕ) : Decidable (Island P s a k) := by unfold Island; infer_instance

theorem island_replay (H : History P B M h) (s a k : ℕ) (ok : Island P s a k) :
    val h (a ||| k) ≤ val h a := by
  have bd : border P s.testBit ⊆ bag P a := by
    rintro (e|i) he
    · exact ok.1 e he
    exact False.elim he
  have recov := replay H s.testBit bd (fun i hi => ok.2.1 i hi) (Set.Subset.refl _)
  unfold val
  rw [bag_join]
  apply le_trans _ recov
  apply H.mono
  rintro j (hj|hj)
  · exact .inl hj
  exact Bool.or_eq_true_iff.mp (ok.2.2 j hj)

def Stars (P : Board) (u a : ℕ) : Prop :=
  (∀ e : P.Wire, near u.testBit (P.edges.get e) → a.testBit e.val) ∧
  (∀ i : P.Item, a.testBit (P.edges.length + i.val) ||
    (near u.testBit (P.pairs.get i) && ((P.pairs.get i).1 != (P.pairs.get i).2)))

instance decStars (P : Board) (u a : ℕ) : Decidable (Stars P u a) := by unfold Stars; infer_instance

theorem stars_total (H : History P B M h) (u a : ℕ) (ok : Stars P u a) :
    val h a = P.pairs.length * B := by
  have hs : star P u.testBit ⊆ bag P a := by
    rintro (e|i) he
    · exact ok.1 e he
    exact False.elim he
  have aux (i : P.Item) : h (bag P a ∪ {Sum.inr i}) - h (bag P a) ≤ 0 := by
    apply sub_nonpos.mpr
    rcases Bool.or_eq_true_iff.mp (ok.2 i) with hi|hi
    · have hi : Sum.inr i ∈ bag P a := hi
      rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hi)]
    obtain ⟨nearby,ne⟩ := Bool.and_eq_true_iff.mp hi
    exact H.toPoly.attach (endpoint H i (bne_iff_ne.mp ne) _ nearby) hs
  have b := H.toPoly.batch (List.finRange P.pairs.length) (bag P a)
    (fun i => {Sum.inr i}) (fun _ => 0) (msgs P (fun _ => True))
    (by rintro (e|i) hi; exact False.elim hi; exact .inr ⟨i,List.mem_finRange _,rfl⟩)
    (fun i _ => aux i)
  rw [H.independent] at b
  simp [Board.Item] at b
  exact le_antisymm ((H.mono (Set.subset_univ _)).trans H.total.le) b

end RhoFloor.Track92
