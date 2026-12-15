module
public import RhoFloor.Frontier.Track92History

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype
variable {P : Board} {B M : ℝ} {h : Table P}

def seen (P : Board) (m : ℕ) := zone P m.testBit

def residual (h : Table P) (m : ℕ) := h Set.univ - h (seen P m)

def J (x : ℕ → ℝ) (r u v : ℕ) :=
  x r - x (r ||| 2^u) - x (r ||| 2^v) + x (r ||| 2^u ||| 2^v)

theorem endpoint (H : History P B M h) (i : P.Item)
    (ne : (P.pairs.get i).1 ≠ (P.pairs.get i).2)
    (s : ℕ → Bool) (hs : near s (P.pairs.get i)) :
    h (star P s ∪ {Sum.inr i}) ≤ h (star P s) := by
  obtain ⟨v,hv,hd⟩ : ∃ v, s v ∧ ((P.pairs.get i).1 = v ∨ (P.pairs.get i).2 = v) := by
    rcases Bool.or_eq_true_iff.mp hs with l|r
    · exact ⟨_,l,.inl rfl⟩
    exact ⟨_,r,.inr rfl⟩
  apply cut_recovery H (fun j => decide (j = v))
  · rintro (e|j)
    · change decide ((P.edges.get e).1 = v) ≠ decide ((P.edges.get e).2 = v) →
        near s (P.edges.get e) = true
      simp only [near]; grind
    exact False.elim
  · rw [Set.singleton_subset_iff]
    change near _ (P.pairs.get i) = true
    simpa [near] using hd
  rw [Set.singleton_subset_iff]
  change near _ (P.pairs.get i) = true
  simp [near]
  grind

theorem view_residual (H : History P B M h)
    (ok : ∀ i : P.Item, (P.pairs.get i).1 ≠ (P.pairs.get i).2) (m : ℕ) :
    residual h m = h Set.univ - h (view P m) := by
  let l := (List.finRange P.pairs.length).filter fun i => near m.testBit (P.pairs.get i)
  have t := H.toPoly.batch l (view P m) (fun i => {Sum.inr i}) (fun _ => 0)
    (seen P m) (by
      rintro (e|i) hi
      · exact .inl hi
      exact .inr ⟨i,by exact List.mem_filter.mpr ⟨List.mem_finRange _,hi⟩,rfl⟩)
    (fun i hi => sub_nonpos.mpr (endpoint H i (ok i) _ (List.mem_filter.mp hi).2))
  have q : view P m ⊆ seen P m := by rintro (e|i) hi; exact hi; exact False.elim hi
  simp only [List.map_const',List.sum_replicate,nsmul_zero] at t
  unfold residual
  linarith [H.mono q]

theorem seen_union (P : Board) (a b : ℕ) :
    seen P (a ||| b) = seen P a ∪ seen P b := by
  ext j
  simp [seen,zone,near,Nat.testBit_or]
  tauto

theorem common_named (H : History P B M h) (a b : ℕ) (p : P.Item → Prop) [DecidablePred p]
    (ok : ∀ i, p i → near a.testBit (P.pairs.get i) ∧ near b.testBit (P.pairs.get i)) :
    residual h a + residual h b - residual h (a ||| b) +
      (↑(card {i // p i}) - P.pairs.length) * B ≤ 0 := by
  have d : msgs P p ⊆ seen P a ∩ seen P b := by
    rintro (e|i) hi
    · exact False.elim hi
    exact ok i hi
  have t := H.toPoly.merge (seen_union P a b).le (d.trans Set.inter_subset_left)
    (d.trans Set.inter_subset_right)
  rw [H.independent] at t
  unfold residual
  rw [H.total]
  linarith

theorem cmi_nonneg (H : History P B M h) (r u v : ℕ) :
    0 ≤ J (residual h) r u v := by
  unfold J residual
  simp only [seen_union]
  have t := H.toPoly.merge
    (show (seen P r ∪ seen P (2^u)) ∪ seen P (2^v) ⊆
      (seen P r ∪ seen P (2^u)) ∪ (seen P r ∪ seen P (2^v)) by grind)
    Set.subset_union_left Set.subset_union_left
  linarith

def asks (P : Board) (x : ℕ → ℝ) (d : P.Item × ℕ) :=
  J x d.2 (P.pairs.get d.1).1 (P.pairs.get d.1).2

def Adaptive (P : Board) (s : ℕ) (l : List (P.Item × ℕ)) : Prop :=
  (∀ i : P.Item, near s.testBit (P.pairs.get i) = false → l.any fun p => p.1 == i) ∧
  (l.all fun p => (p.2 ||| s) == s)

theorem adaptive_decoder (H : History P B M h) (s : ℕ) (l : List (P.Item × ℕ))
    (ok : Adaptive P s l) : residual h s ≤ (l.map (asks P (residual h))).sum := by
  have all : h (msgs P (fun _ => True)) = h Set.univ := by
    rw [H.independent,H.total]; simp [Board.Item]
  conv => lhs; unfold residual; rw [← all]
  apply H.toPoly.batch l _ (fun d => {Sum.inr d.1})
  · rintro (e|i) hi
    · exact False.elim hi
    by_cases he : near s.testBit (P.pairs.get i)
    · exact .inl he
    obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp (ok.1 i (by simpa using he))
    exact .inr ⟨p,hp,congrArg Sum.inr (beq_iff_eq.mp eq).symm⟩
  rintro ⟨i,r⟩ hi
  have hr : r ||| s = s := beq_iff_eq.mp (List.all_eq_true.mp ok.2 _ hi)
  have incl : seen P r ⊆ seen P s := (Set.subset_union_left.trans
    ((seen_union P r s).symm.le.trans (by rw [hr])))
  let d : Set (Site P) := {Sum.inr i}
  have cost := H.toPoly.weaken (b := seen P r ∪ d) Set.subset_union_left incl
    (show seen P s ∪ d ⊆ seen P r ∪ d ∪ seen P s by grind)
  let u := (P.pairs.get i).1
  let v := (P.pairs.get i).2
  have hu : d ⊆ seen P (2^u) := by
    rw [Set.singleton_subset_iff]
    change near _ (P.pairs.get i) = true
    simp [near,Nat.testBit_two_pow,u]
  have hv : d ⊆ seen P (2^v) := by
    rw [Set.singleton_subset_iff]
    change near _ (P.pairs.get i) = true
    simp [near,Nat.testBit_two_pow,v]
  have term := H.toPoly.merge
    (show (seen P r ∪ seen P (2^u)) ∪ seen P (2^v) ⊆
      (seen P r ∪ seen P (2^u)) ∪ (seen P r ∪ seen P (2^v)) by grind)
    (Set.union_subset_union (Set.Subset.refl _) hu)
    (Set.union_subset_union (Set.Subset.refl _) hv)
  change h (seen P s ∪ d) - h (seen P s) ≤ J (residual h) r u v
  unfold J residual
  simp only [seen_union]
  linarith

end RhoFloor.Track92
