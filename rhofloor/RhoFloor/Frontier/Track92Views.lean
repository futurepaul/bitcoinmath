module
public import RhoFloor.Frontier.Track92Residual
public import RhoFloor.Frontier.Track92Geometry

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Track85 Fintype
variable {P : Board} {B M : ℝ} {h : Table P}

def Isolated (P : Board) (m c : ℕ) : Prop :=
  ∀ e : P.Wire, c.testBit (P.edges.get e).1 ≠ c.testBit (P.edges.get e).2 →
    near m.testBit (P.edges.get e)

instance decIsolated (P : Board) (m c : ℕ) : Decidable (Isolated P m c) := by unfold Isolated; infer_instance

theorem split_views (H : History P B M h) (m c n : ℕ)
    (iso : Isolated P m c)
    (co : ∀ j : Site P, near n.testBit (ends P j) =
      (near m.testBit (ends P j) || near (fun i => !c.testBit i) (ends P j))) :
    residual h m = residual h (m ||| c) + residual h n := by
  have eq : seen P n = seen P m ∪ zone P (fun i => !c.testBit i) := by
    ext j; exact (congrArg (· = true) (co j)).to_iff.trans Bool.or_eq_true_iff
  have sub : border P c.testBit ⊆ seen P m := by
    rintro (e|i) h
    · exact iso e h
    exact False.elim h
  have := component_split H c.testBit (seen P m) sub
  unfold residual seen at *
  rw [show zone P (m ||| c).testBit = _ from seen_union P m c,eq]
  unfold seen
  linarith

theorem no_inside (H : History P B M h) (m : ℕ)
    (ok : ∀ i : P.Item, near m.testBit (P.pairs.get i)) : residual h m = 0 := by
  have low : msgs P (fun _ => True) ⊆ seen P m := by
    rintro (e|i) h
    · exact False.elim h
    exact ok i
  have q := H.mono low
  rw [H.independent] at q
  simp only [Board.Item,card_subtype_true,card_fin] at q
  exact sub_eq_zero.mpr (le_antisymm (H.total.le.trans q) (H.mono (Set.subset_univ _)))

theorem drop_island (H : History P B M h) (m c n : ℕ)
    (ok : Isolated P m c ∧ n = m ||| c ∧
      ∀ i : P.Item, near (fun j => !c.testBit j) (P.pairs.get i)) :
    residual h m = residual h n := by
  have sub : border P c.testBit ⊆ seen P m := by
    rintro (e|i) h
    · exact ok.1 e h
    exact False.elim h
  let a := seen P m ∪ zone P (fun i => !c.testBit i)
  have low : msgs P (fun _ => True) ⊆ a := by
    rintro (e|i) h
    · exact False.elim h
    exact .inr (ok.2.2 i)
  have q := H.mono low
  rw [H.independent] at q
  simp only [Board.Item,card_subtype_true,card_fin] at q
  have he : h (seen P m ∪ seen P c) + h a = h Set.univ + h (seen P m) :=
    component_split H c.testBit (seen P m) sub
  unfold residual
  rw [ok.2.1,seen_union]
  linarith [H.total,H.mono (Set.subset_univ a)]

def paint (k : ℕ) (colors : List ℕ) (i : ℕ) := Fin.ofNat (k+1) (colors[i]?.getD 0)

def Fits (P : Board) (k : ℕ) (colors ms : List ℕ) (cost : ℕ) : Prop :=
  let g := paint k colors
  (∀ j : Fin (k+1), ∀ x : Site P, near (ms[j.val]?.getD 0).testBit (ends P x) →
    g (ends P x).1 = j ∨ g (ends P x).2 = j) ∧
  card {e : P.Wire // g (P.edges.get e).1 ≠ g (P.edges.get e).2} = cost

instance decFits (P : Board) (k : ℕ) (colors ms : List ℕ) (cost : ℕ) :
    Decidable (Fits P k colors ms cost) := by unfold Fits; dsimp only; infer_instance

theorem partition_price (H : History P B M h) (k : ℕ) (colors ms : List ℕ) (cost : ℕ)
    (ok : Fits P k colors ms cost) :
    (∑ j : Fin (k+1), h (seen P (ms[j.val]?.getD 0))) ≤ h Set.univ + cost * M := by
  let g := paint k colors
  have sub (j : Fin (k+1)) : seen P (ms[j.val]?.getD 0) ⊆ block P g j := by
    intro x hx
    change (_ || _) = true
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact ok.1 j _ hx
  refine (Finset.sum_le_sum (fun j _ => H.mono (sub j))).trans ((H.partition g).trans ?_)
  apply add_le_add le_rfl
  let p := fun e : P.Wire => g (P.edges.get e).1 ≠ g (P.edges.get e).2
  have cnt : card {e // p e} = cost := ok.2
  calc
    _ ≤ ∑ e, if p e then M else 0 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : p e
      · exact (ite_eq_left he).le.trans ((H.capacity e).trans (ite_eq_left he).ge)
      rw [ite_eq_right he,ite_eq_right he]
    _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,← card_subtype,cnt,nsmul_eq_mul]

def sameMask (m n j : ℕ) : Prop :=
  j < changes.length ∧ ∀ i : Site heawood, near n.testBit (ends heawood i) =
    near (m.testBit ∘ digit (lookupChange j).vert) (ends heawood i)

instance decSameMask (m n j : ℕ) : Decidable (sameMask m n j) := by unfold sameMask; infer_instance

theorem orbit_step {h : Table heawood} (inv : Invariant heawood h) (m n j : ℕ)
    (ok : sameMask m n j) : residual h n = residual h m := by
  have hj : lookupChange j ∈ changes := by
    unfold lookupChange
    rw [List.getElem?_eq_getElem ok.1]; exact List.getElem_mem _
  have good := of_decide_eq_true (List.all_eq_true.mp automorphisms _ hj)
  let σ := action _ good
  have eq : seen heawood n = relabel σ (seen heawood m) := by
    ext i
    have compat : Compatible σ.v (ends heawood i) (ends heawood (Equiv.sumCongr σ.e σ.d i)) := by
      cases i with
      | inl e => exact σ.wire e
      | inr d => exact σ.demand d
    change near n.testBit (ends heawood i) = true ↔ near m.testBit _ = true
    rw [ok.2]
    change near (m.testBit ∘ σ.v) _ = true ↔ _
    rcases compat with ⟨a,b⟩|⟨a,b⟩ <;> simp only [near,Function.comp_apply,a,b,Bool.or_comm]
  unfold residual
  rw [eq,inv]

end RhoFloor.Track92
