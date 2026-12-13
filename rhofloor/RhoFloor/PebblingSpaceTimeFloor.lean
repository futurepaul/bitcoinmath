module

public import RhoFloor.BranchingProgramFloor
public import RhoFloor.Secp256k1
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Pebbling and time–space bounds

The black game uses separate placement and removal moves. Tree and pyramid
heights count edges. For branching programs, an edge can write several indexed
outputs. The unconditional batch-distinctness tradeoff below is for scans
alternating between the two input halves.
-/

@[expose] public section

namespace RhoFloor.PebblingSpaceTimeFloor

open scoped BigOperators

structure PebbleDAG (V : Type) where
  pred : V → Finset V
  rank : V → ℕ
  rank_lt : ∀ {u v}, u ∈ pred v → rank u < rank v

section Games

variable {V : Type} [DecidableEq V]

inductive BlackMove (G : PebbleDAG V) : Finset V → Finset V → Prop
  | place (C : Finset V) (v : V) : v ∉ C → G.pred v ⊆ C →
      BlackMove G C (insert v C)
  | remove (C : Finset V) (v : V) : v ∈ C → BlackMove G C (C.erase v)

structure BWConfig (V : Type) where
  black : Finset V
  white : Finset V
  deriving DecidableEq

def BWConfig.space (C : BWConfig V) : ℕ := C.black.card + C.white.card

inductive BWMove (G : PebbleDAG V) : BWConfig V → BWConfig V → Prop
  | placeBlack (C : BWConfig V) (v : V) : v ∉ C.black ∪ C.white →
      G.pred v ⊆ C.black ∪ C.white →
      BWMove G C ⟨insert v C.black, C.white⟩
  | removeBlack (C : BWConfig V) (v : V) : v ∈ C.black →
      BWMove G C ⟨C.black.erase v, C.white⟩
  | placeWhite (C : BWConfig V) (v : V) : v ∉ C.black ∪ C.white →
      BWMove G C ⟨C.black, insert v C.white⟩
  | removeWhite (C : BWConfig V) (v : V) : v ∈ C.white →
      G.pred v ⊆ C.black ∪ C.white → BWMove G C ⟨C.black, C.white.erase v⟩

/-- A finite trace with one transition per clock tick. -/
structure Trace {C : Type} (move : C → C → Prop) (start finish : C) where
  steps : ℕ
  atTime : Fin (steps + 1) → C
  first : atTime 0 = start
  last : atTime (Fin.last steps) = finish
  legal : ∀ i : Fin steps, move (atTime i.castSucc) (atTime i.succ)

def Trace.maxPebbles {C : Type} {move : C → C → Prop} {a b : C}
    (P : Trace move a b) (space : C → ℕ) : ℕ :=
  Finset.univ.sup (space ∘ P.atTime)

abbrev BlackPebbling (G : PebbleDAG V) (v : V) :=
  Trace (BlackMove G) ∅ {v}

abbrev BWPebbling (G : PebbleDAG V) (v : V) :=
  Trace (BWMove G) (⟨∅, ∅⟩ : BWConfig V) ⟨{v}, ∅⟩

theorem move_toBW {G : PebbleDAG V} {C D : Finset V} (hm : BlackMove G C D) :
    BWMove G ⟨C, ∅⟩ ⟨D, ∅⟩ := by
  cases hm with
  | place v hv hp => simpa using BWMove.placeBlack (⟨_, ∅⟩ : BWConfig V) v (by simpa) (by simpa)
  | remove v hv => exact BWMove.removeBlack ⟨_, ∅⟩ v hv

def BlackPebbling.toBW {G : PebbleDAG V} {v : V} (P : BlackPebbling G v) :
    BWPebbling G v where
  steps := P.steps
  atTime i := ⟨P.atTime i, ∅⟩
  first := by rw [P.first]
  last := by rw [P.last]
  legal i := move_toBW (P.legal i)

theorem BlackPebbling.toBW_space {G : PebbleDAG V} {v : V} (P : BlackPebbling G v) :
    P.toBW.maxPebbles BWConfig.space = P.maxPebbles Finset.card := by
  unfold Trace.maxPebbles
  apply Finset.sup_congr rfl
  intro i _
  change (P.atTime i).card + (∅ : Finset V).card = _
  simp [Function.comp_def]

/-- Bounded reachability, including the empty initial configuration. -/
inductive BlackReach (G : PebbleDAG V) (S : ℕ) : Finset V → Prop
  | empty : BlackReach G S ∅
  | step {C D : Finset V} : BlackReach G S C → BlackMove G C D → D.card ≤ S →
      BlackReach G S D

theorem BlackReach.move_or_eq {G : PebbleDAG V} {S : ℕ} {C D : Finset V}
    (h : BlackReach G S C) (hm : BlackMove G C D ∨ C = D) (hs : D.card ≤ S) :
    BlackReach G S D := by
  rcases hm with hm | rfl
  · exact h.step hm hs
  · exact h

theorem BlackReach.card_le {G : PebbleDAG V} {S : ℕ} {C : Finset V}
    (h : BlackReach G S C) : C.card ≤ S := by
  cases h with
  | empty => simp
  | step _ _ hs => exact hs

theorem BlackReach.mono {G : PebbleDAG V} {S U : ℕ} {C : Finset V}
    (h : BlackReach G S C) (hle : S ≤ U) : BlackReach G U C := by
  induction h with
  | empty => exact .empty
  | step _ hm hs ih => exact ih.step hm (hs.trans hle)

theorem Trace.blackReach {G : PebbleDAG V} {C : Finset V}
    (P : Trace (BlackMove G) ∅ C) :
    BlackReach G (P.maxPebbles Finset.card) C := by
  have go (j : ℕ) (hj : j ≤ P.steps) :
      BlackReach G (P.maxPebbles Finset.card) (P.atTime ⟨j, by omega⟩) := by
    induction j with
    | zero =>
      rw [show (⟨0, by omega⟩ : Fin (P.steps + 1)) = 0 from rfl, P.first]
      exact .empty
    | succ j ih =>
      have hi : j < P.steps := by omega
      exact (ih (by omega)).step (P.legal ⟨j, hi⟩)
        (Finset.le_sup (f := Finset.card ∘ P.atTime) (Finset.mem_univ _))
  have ht := go P.steps (Nat.le_refl _)
  change BlackReach G _ (P.atTime (Fin.last P.steps)) at ht
  rwa [P.last] at ht

end Games

section Trees

variable {V : Type} [DecidableEq V]

def child (b : Bool) : V ↪ Option (Bool × V) where
  toFun v := some (b, v)
  inj' := by simp [Function.Injective]

/-- Join two disjoint copies of a rooted DAG beneath a new sink. -/
def binaryJoin (G : PebbleDAG V) (r : V) : PebbleDAG (Option (Bool × V)) where
  pred
    | none => {some (false, r), some (true, r)}
    | some (b, v) => (G.pred v).map (child b)
  rank
    | none => G.rank r + 1
    | some (_, v) => G.rank v
  rank_lt := by
    intro u v hu
    cases v with
    | none =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact Nat.lt_succ_self _
    | some v =>
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
      exact G.rank_lt hw

def TreeVertex : ℕ → Type
  | 0 => Unit
  | h + 1 => Option (Bool × TreeVertex h)

instance (h : ℕ) : DecidableEq (TreeVertex h) := by
  induction h with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ h ih => exact inferInstanceAs (DecidableEq (Option (Bool × TreeVertex h)))

instance (h : ℕ) : Fintype (TreeVertex h) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih => exact inferInstanceAs (Fintype (Option (Bool × TreeVertex h)))

def treeRoot : (h : ℕ) → TreeVertex h
  | 0 => ()
  | _ + 1 => none

def completeBinTree : (h : ℕ) → PebbleDAG (TreeVertex h)
  | 0 => ⟨fun _ => ∅, fun _ => 0, by simp⟩
  | h + 1 => binaryJoin (completeBinTree h) (treeRoot h)

theorem tree_card (h : ℕ) : Fintype.card (TreeVertex h) = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    change Fintype.card (Option (Bool × TreeVertex h)) = _
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    have := Nat.two_pow_pos (h + 1)
    omega

variable [Fintype V]

private def side (b : Bool) (C : Finset (Option (Bool × V))) : Finset V :=
  Finset.univ.filter fun v => child b v ∈ C

private theorem mem_side {b : Bool} {C : Finset (Option (Bool × V))} {v : V} :
    v ∈ side b C ↔ child b v ∈ C := by simp [side]

private theorem side_card_le (b : Bool) (C : Finset (Option (Bool × V))) :
    (side b C).card ≤ C.card := by
  rw [← Finset.card_map (f := child b)]
  exact Finset.card_le_card (by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact mem_side.mp hv)

private theorem side_card_lt {b : Bool} {C : Finset (Option (Bool × V))}
    (h : (side (!b) C).Nonempty) : (side b C).card < C.card := by
  obtain ⟨w, hw⟩ := h
  rw [← Finset.card_map (f := child b)]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact mem_side.mp hv
  · intro he
    have hm : child (!b) w ∈ (side b C).map (child b) := by rw [he]; exact mem_side.mp hw
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hm
    cases b <;> change some (_, v) = some (_, w) at hv <;> simp at hv

private theorem side_insert (b : Bool) (v : V) (C : Finset (Option (Bool × V))) :
    side b (insert (child b v) C) = insert v (side b C) := by
  ext x
  simp [mem_side]

private theorem side_erase (b : Bool) (v : V) (C : Finset (Option (Bool × V))) :
    side b (C.erase (child b v)) = (side b C).erase v := by
  ext x
  simp [mem_side]

private theorem side_insert_other (b : Bool) (w : Option (Bool × V))
    (C : Finset (Option (Bool × V))) (h : ∀ x, child b x ≠ w) :
    side b (insert w C) = side b C := by
  ext x
  simp [mem_side, h]

private theorem side_erase_other (b : Bool) (w : Option (Bool × V))
    (C : Finset (Option (Bool × V))) (h : ∀ x, child b x ≠ w) :
    side b (C.erase w) = side b C := by
  ext x
  simp [mem_side, h]

private theorem project_move {G : PebbleDAG V} {r : V} (b : Bool)
    {C D : Finset (Option (Bool × V))} (hm : BlackMove (binaryJoin G r) C D) :
    BlackMove G (side b C) (side b D) ∨ side b C = side b D := by
  cases hm with
  | place w hw hp =>
    by_cases he : ∃ v, child b v = w
    · obtain ⟨v, rfl⟩ := he
      rw [side_insert]
      exact Or.inl (.place _ _ (fun h => hw (mem_side.mp h)) (by
        intro u hu
        exact mem_side.mpr (hp (Finset.mem_map_of_mem _ hu))))
    · exact Or.inr (side_insert_other b w C (fun x hx => he ⟨x, hx⟩)).symm
  | remove w hw =>
    by_cases he : ∃ v, child b v = w
    · obtain ⟨v, rfl⟩ := he
      rw [side_erase]
      exact Or.inl (.remove _ _ (mem_side.mpr hw))
    · exact Or.inr (side_erase_other b w C (fun x hx => he ⟨x, hx⟩)).symm

private theorem project_reach {G : PebbleDAG V} {r : V} {S : ℕ}
    {C : Finset (Option (Bool × V))} (h : BlackReach (binaryJoin G r) S C) (b : Bool) :
    BlackReach G S (side b C) := by
  induction h with
  | empty => simpa [side] using (BlackReach.empty : BlackReach G S ∅)
  | step _ hm hs ih => exact ih.move_or_eq (project_move b hm) ((side_card_le b _).trans hs)

private theorem both_sides {G : PebbleDAG V} {r : V} {S : ℕ}
    {C : Finset (Option (Bool × V))} (h : BlackReach (binaryJoin G r) S C)
    (hleft : (side false C).Nonempty) (hright : (side true C).Nonempty) :
    ∃ b, BlackReach G (S - 1) (side b C) := by
  induction h with
  | empty => simp [side] at hleft
  | @step C D _ hm hs ih =>
    have advance (b : Bool) (hb : (side (!b) D).Nonempty)
        (hc : BlackReach G (S - 1) (side b C)) :
        BlackReach G (S - 1) (side b D) :=
      hc.move_or_eq (project_move b hm) (by have := side_card_lt hb; omega)
    by_cases hl : (side false C).Nonempty
    · by_cases hr : (side true C).Nonempty
      · obtain ⟨b, hb⟩ := ih hl hr
        exact ⟨b, advance b (by cases b <;> assumption) hb⟩
      · exact ⟨true, advance true hleft (by rw [Finset.not_nonempty_iff_eq_empty.mp hr]; exact .empty)⟩
    · exact ⟨false, advance false hright (by rw [Finset.not_nonempty_iff_eq_empty.mp hl]; exact .empty)⟩

/-- Space with separate placement and removal. Height is measured in edges. -/
def treeSpace : ℕ → ℕ
  | 0 => 1
  | h + 1 => h + 3

private theorem join_root_floor {G : PebbleDAG V} {r : V} {S : ℕ}
    {C : Finset (Option (Bool × V))}
    (h : BlackReach (binaryJoin G r) S C) (hr : none ∈ C) :
    3 ≤ S ∧ ∃ D : Finset V, r ∈ D ∧ BlackReach G (S - 1) D := by
  induction h with
  | empty => simp at hr
  | @step C D hc hm hs ih =>
    by_cases hold : none ∈ C
    · exact ih hold
    · cases hm with
      | remove _ _ => exact (hold (Finset.mem_of_mem_erase hr)).elim
      | place w hw hp =>
        have he : none = w := (Finset.mem_insert.mp hr).resolve_right hold
        subst w
        have hl : child false r ∈ C := hp (by simp [binaryJoin, child])
        have hh : child true r ∈ C := hp (by simp [binaryJoin, child])
        have hthree : ({none, child false r, child true r} :
            Finset (Option (Bool × V))).card ≤ (insert none C).card :=
          Finset.card_le_card (by simp [Finset.insert_subset_iff, hl, hh])
        have hcard : ({none, child false r, child true r} :
            Finset (Option (Bool × V))).card = 3 := by simp [child]
        obtain ⟨b, hb⟩ := both_sides hc ⟨r, mem_side.mpr hl⟩ ⟨r, mem_side.mpr hh⟩
        exact ⟨by omega, side b C, mem_side.mpr (by cases b <;> assumption), hb⟩

theorem completeBinTree_space_lower (h S : ℕ) {C : Finset (TreeVertex h)}
    (H : BlackReach (completeBinTree h) S C) (hr : treeRoot h ∈ C) :
    treeSpace h ≤ S := by
  induction h generalizing S with
  | zero =>
    have := Finset.card_pos.mpr ⟨_, hr⟩
    have := H.card_le
    simp only [treeSpace]
    omega
  | succ h ih =>
    obtain ⟨hs, D, hd, hreach⟩ := join_root_floor H hr
    have := ih (S - 1) hreach hd
    cases h <;> simp only [treeSpace] at * <;> omega

omit [Fintype V] in
private theorem frame_reach {G : PebbleDAG V} {r : V} {S : ℕ} {D : Finset V}
    (H : BlackReach G S D) (b : Bool) (F : Finset (Option (Bool × V)))
    (hF : ∀ v, child b v ∉ F) {U : ℕ} (hU : S + F.card ≤ U)
    (HF : BlackReach (binaryJoin G r) U F) :
    BlackReach (binaryJoin G r) U (D.map (child b) ∪ F) := by
  induction H with
  | empty => simpa using HF
  | @step C D _ hm hs ih =>
    have hb (E : Finset V) (he : E.card ≤ S) : (E.map (child b) ∪ F).card ≤ U := by
      exact (Finset.card_union_le ..).trans (by simpa using (Nat.add_le_add_right he F.card).trans hU)
    refine ih.step ?_ (hb D hs)
    cases hm with
    | place v hv hp =>
      rw [Finset.map_insert, Finset.insert_union]
      exact .place _ _ (by simp [hF, hv]) (by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
        exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (hp hx)))
    | remove v hv =>
      rw [Finset.map_erase]
      have he : F.erase (child b v) = F := Finset.erase_eq_of_notMem (hF v)
      rw [← he, ← Finset.erase_union_distrib, he]
      exact .remove _ _ (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hv))

omit [Fintype V] in
private theorem finish_join {G : PebbleDAG V} {r : V} {S U : ℕ}
    (H : BlackReach G S {r}) (hU : S + 1 ≤ U) (h3 : 3 ≤ U) :
    BlackReach (binaryJoin G r) U {none} := by
  let l := child false r
  let d := child true r
  have hld : l ≠ d := by simp [l, d, child]
  have hnl : (none : Option (Bool × V)) ≠ l := by simp [l, child]
  have hnd : (none : Option (Bool × V)) ≠ d := by simp [d, child]
  have L : BlackReach (binaryJoin G r) U {l} := by
    simpa [l] using frame_reach (r := r) H false ∅ (by simp) (by simp; omega) .empty
  have LR : BlackReach (binaryJoin G r) U {d, l} := by
    simpa [d, Finset.singleton_union] using frame_reach H true {l}
      (by simp [l, child]) (by simpa using hU) L
  have hcard : ({none, d, l} : Finset (Option (Bool × V))).card = 3 := by
    simp [hnl, hnd, Ne.symm hld]
  have LRD : BlackReach (binaryJoin G r) U {none, d, l} :=
    LR.step (.place _ _ (by simp [hnl, hnd]) (by
      intro w hw
      simp [binaryJoin, l, d, child] at hw ⊢
      tauto)) (hcard ▸ h3)
  have DL : BlackReach (binaryJoin G r) U {none, l} := by
    have hm : BlackMove (binaryJoin G r) {none, d, l} (({none, d, l} : Finset (Option (Bool × V))).erase d) :=
      .remove _ _ (by simp)
    have he : ({none, d, l} : Finset (Option (Bool × V))).erase d = {none, l} := by
      ext x
      simp
      aesop
    exact LRD.step (he ▸ hm) (by simp [hnl]; omega)
  have hm : BlackMove (binaryJoin G r) {none, l} (({none, l} : Finset (Option (Bool × V))).erase l) :=
    .remove _ _ (by simp)
  have he : ({none, l} : Finset (Option (Bool × V))).erase l = {none} := by
    ext x
    simp
    aesop
  exact DL.step (he ▸ hm) (by simp; omega)

theorem completeBinTree_space_upper (h : ℕ) :
    BlackReach (completeBinTree h) (treeSpace h) {treeRoot h} := by
  induction h with
  | zero =>
    have hm : BlackMove (completeBinTree 0) ∅ (insert (treeRoot 0) ∅) :=
      .place _ _ (Finset.notMem_empty _) (by rw [completeBinTree])
    convert
      (BlackReach.empty.step hm (show (insert (treeRoot 0) (∅ : Finset (TreeVertex 0))).card ≤ treeSpace 0 by decide)) using 1
    ext v
    simp
  | succ h ih =>
    exact finish_join ih (by cases h <;> simp [treeSpace]) (by simp [treeSpace])

theorem completeBinTree_trace_floor (h : ℕ) (P : BlackPebbling (completeBinTree h) (treeRoot h)) :
    treeSpace h ≤ P.maxPebbles Finset.card :=
  completeBinTree_space_lower h _ P.blackReach (Finset.mem_singleton_self _)

end Trees

section Pyramid

abbrev PyramidVertex (h : ℕ) := (i : Fin (h + 1)) × Fin (i.val + 1)

def pyramidAt (h i j : ℕ) (hi : i ≤ h) (hj : j ≤ i) : PyramidVertex h :=
  ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩⟩

def pyramidRoot (h : ℕ) : PyramidVertex h := pyramidAt h 0 0 (Nat.zero_le _) (by omega)

def pyramid (h : ℕ) : PebbleDAG (PyramidVertex h) where
  pred v :=
    if hi : v.1.val < h then
      {pyramidAt h (v.1.val + 1) v.2.val (by omega) (by have := v.2.isLt; omega),
        pyramidAt h (v.1.val + 1) (v.2.val + 1) (by omega) (by have := v.2.isLt; omega)}
    else ∅
  rank v := h - v.1.val
  rank_lt := by
    intro u v hu
    split at hu
    next hi =>
      rcases Finset.mem_insert.mp hu with rfl | hu
      · change h - (v.1.val + 1) < h - v.1.val
        omega
      · rw [Finset.mem_singleton] at hu
        subst u
        change h - (v.1.val + 1) < h - v.1.val
        omega
    next => simp at hu

theorem pyramid_card (h : ℕ) :
    Fintype.card (PyramidVertex h) = (h + 1) * (h + 2) / 2 := by
  have hs (k : ℕ) : 2 * (∑ i : Fin k, (i.val + 1)) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      nlinarith
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← hs (h + 1), Nat.mul_comm]
  simp

/-- Downward root-to-source paths, expressed by their column at each depth. -/
structure PyramidPath (h : ℕ) where
  col : ℕ → ℕ
  start : col 0 = 0
  next : ∀ i, i < h → col i ≤ col (i + 1) ∧ col (i + 1) ≤ col i + 1

theorem PyramidPath.col_le {h : ℕ} (p : PyramidPath h) (i : ℕ) (hi : i ≤ h) :
    p.col i ≤ i := by
  induction i with
  | zero => simp [p.start]
  | succ i ih =>
    have := (p.next i (by omega)).2
    have := ih (by omega)
    omega

def PyramidPath.vertex {h : ℕ} (p : PyramidPath h) (i : Fin (h + 1)) : PyramidVertex h :=
  pyramidAt h i.val (p.col i.val) (by have := i.isLt; omega) (p.col_le _ (by have := i.isLt; omega))

theorem PyramidPath.pred_vertex {h : ℕ} (p : PyramidPath h) (i : ℕ) (hi : i < h) :
    p.vertex ⟨i + 1, by omega⟩ ∈ (pyramid h).pred (p.vertex ⟨i, by omega⟩) := by
  have ⟨hl, hu⟩ := p.next i hi
  have hc : p.col (i + 1) = p.col i ∨ p.col (i + 1) = p.col i + 1 := by omega
  simp only [PyramidPath.vertex, pyramid, pyramidAt, hi, dite_true, Finset.mem_insert,
    Finset.mem_singleton]
  rcases hc with hc | hc
  · left
    congr 2
  · right
    congr 2

private theorem PyramidPath.bounds {h : ℕ} (p : PyramidPath h) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ h) : p.col i ≤ p.col j ∧ p.col j ≤ p.col i + (j - i) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i; simp
    · have ⟨ha, hb⟩ := ih (by omega) (by omega)
      have ⟨hc, hd⟩ := p.next j (by omega)
      omega

/-- The alternate path leaves at depth l, then continues straight to the base. -/
def PyramidPath.detour {h : ℕ} (p : PyramidPath h) (l : ℕ) (_hl : l < h) : PyramidPath h where
  col i := if i ≤ l then p.col i else if p.col (l + 1) = p.col l then p.col l + (i - l) else p.col l
  start := by simp [p.start]
  next i hi := by
    by_cases h₁ : i + 1 ≤ l
    · simpa [h₁, show i ≤ l by omega] using p.next i hi
    · by_cases h₂ : i ≤ l
      · have : i = l := by omega
        subst i
        by_cases he : p.col (l + 1) = p.col l <;> simp [h₁, he]
      · by_cases he : p.col (l + 1) = p.col l <;> simp [h₁, h₂, he]; omega

private theorem PyramidPath.detour_disjoint {h : ℕ} (p : PyramidPath h)
    {l k i : ℕ} (hlk : l < k) (hk : k < h) (hki : k < i) (hi : i ≤ h) :
    (p.detour l (hlk.trans hk)).col i ≠ (p.detour k hk).col i := by
  have hl : l < h := hlk.trans hk
  have ⟨al, bl⟩ := p.next l hl
  have ⟨ak, bk⟩ := p.next k hk
  have ⟨cl, dl⟩ := p.bounds (show l + 1 ≤ k by omega) (show k ≤ h by omega)
  have ⟨el, fl⟩ := p.bounds (show l + 1 ≤ i by omega) hi
  have ⟨ek, fk⟩ := p.bounds (show k + 1 ≤ i by omega) hi
  simp only [detour, show ¬ i ≤ l by omega, show ¬ i ≤ k by omega, ite_false]
  split <;> split <;> omega

def PyramidBlocked {h : ℕ} (C : Finset (PyramidVertex h)) : Prop :=
  ∀ p : PyramidPath h, ∃ i : Fin (h + 1), p.vertex i ∈ C

private theorem pyramid_blocking_step {h : ℕ} {C D : Finset (PyramidVertex h)}
    (hm : BlackMove (pyramid h) C D) (ho : ¬ PyramidBlocked C) (hb : PyramidBlocked D) :
    h + 1 ≤ D.card := by
  classical
  simp only [PyramidBlocked, not_forall, not_exists] at ho
  obtain ⟨p, hp⟩ := ho
  cases hm with
  | remove v _ =>
    obtain ⟨i, hi⟩ := hb p
    exact (hp i (Finset.mem_of_mem_erase hi)).elim
  | place v hv hpred =>
    obtain ⟨i, hi⟩ := hb p
    have he : p.vertex i = v := (Finset.mem_insert.mp hi).resolve_right (hp i)
    have hiH : i.val = h := by
      by_contra hn
      have hiL : i.val < h := by have := i.isLt; omega
      exact hp ⟨i.val + 1, by omega⟩ (hpred (he ▸ p.pred_vertex _ hiL))
    have hdet (l : Fin h) :
        ∃ j : Fin (h + 1), l.val < j.val ∧ (p.detour l.val l.isLt).vertex j ∈ C := by
      obtain ⟨j, hj⟩ := hb (p.detour l.val l.isLt)
      have hjl : l.val < j.val := by
        by_contra hn
        have e : (p.detour l.val l.isLt).vertex j = p.vertex j := by
          simp [PyramidPath.vertex, PyramidPath.detour, show j.val ≤ l.val by omega]
        have hjv := (Finset.mem_insert.mp (e ▸ hj)).resolve_right (hp j)
        have := congrArg (fun w : PyramidVertex h => w.1.val) (hjv.trans he.symm)
        change j.val = i.val at this
        have := l.isLt
        omega
      have hjnot : (p.detour l.val l.isLt).vertex j ≠ v := by
        intro e
        have ee := e.trans he.symm
        have ej := congrArg (fun w : PyramidVertex h => w.1.val) ee
        change j.val = i.val at ej
        have eji : j = i := Fin.ext ej
        subst j
        have ec := congrArg (fun w : PyramidVertex h => w.2.val) ee
        change (p.detour l.val l.isLt).col i.val = p.col i.val at ec
        have ⟨a, b⟩ := p.next l.val l.isLt
        have ⟨c, d⟩ := p.bounds (show l.val + 1 ≤ i.val by omega) (show i.val ≤ h by omega)
        simp only [PyramidPath.detour, show ¬ i.val ≤ l.val by omega, ite_false] at ec
        split at ec <;> omega
      exact ⟨j, hjl, (Finset.mem_insert.mp hj).resolve_left hjnot⟩
    choose j hjlt hjmem using hdet
    let f : Fin h → PyramidVertex h := fun l => (p.detour l.val l.isLt).vertex (j l)
    have hf : Function.Injective f := by
      have ordered (l k : Fin h) (hlk : l.val < k.val) : f l ≠ f k := by
        intro e
        have er := congrArg (fun w : PyramidVertex h => w.1.val) e
        change (j l).val = (j k).val at er
        have ec := congrArg (fun w : PyramidVertex h => w.2.val) e
        change (p.detour l.val l.isLt).col (j l).val = (p.detour k.val k.isLt).col (j k).val at ec
        have hj := hjlt k
        have ht := (j l).isLt
        exact p.detour_disjoint hlk k.isLt (show k.val < (j l).val by omega)
          (show (j l).val ≤ h by omega) (by simpa only [er] using ec)
      intro l k e
      rcases lt_trichotomy l.val k.val with hlk | hlk | hkl
      · exact (ordered l k hlk e).elim
      · exact Fin.ext hlk
      · exact (ordered k l hkl e.symm).elim
    have hC : h ≤ C.card := by
      simpa using Finset.card_le_card
        (show Finset.univ.map (⟨f, hf⟩ : Fin h ↪ PyramidVertex h) ⊆ C by
          intro w hw
          obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hw
          exact hjmem l)
    rw [Finset.card_insert_of_notMem hv]
    omega

theorem pyramid_space_lower (h S : ℕ) {C : Finset (PyramidVertex h)}
    (H : BlackReach (pyramid h) S C) (hr : pyramidRoot h ∈ C) : h + 1 ≤ S := by
  have allBlocked : PyramidBlocked C := by
    intro p
    exact ⟨0, by simpa [PyramidPath.vertex, pyramidRoot, p.start] using hr⟩
  clear hr
  induction H with
  | empty =>
    obtain ⟨i, hi⟩ := allBlocked (⟨fun _ => 0, rfl, by simp⟩ : PyramidPath h)
    simp at hi
  | @step C D _ hm hs ih =>
    by_cases hb : PyramidBlocked C
    · exact ih hb
    · exact (pyramid_blocking_step hm hb allBlocked).trans hs

end Pyramid


section Robustness

variable {V : Type} [DecidableEq V]

/-- Path size counts vertices. -/
def DepthRobust (G : PebbleDAG V) (e d : ℕ) : Prop :=
  ∀ U : Finset V, U.card ≤ e → ∃ p : Fin d → V,
    (∀ i : Fin (d - 1), p ⟨i.val, by have := i.isLt; omega⟩ ∈
      G.pred (p ⟨i.val + 1, by have := i.isLt; omega⟩)) ∧
    ∀ i, p i ∉ U

theorem Trace.space_at {C : Type} {M : C → C → Prop} {a b : C}
    (P : Trace M a b) (space : C → ℕ) (i : Fin (P.steps + 1)) :
    space (P.atTime i) ≤ P.maxPebbles space :=
  Finset.le_sup (f := space ∘ P.atTime) (Finset.mem_univ i)

private theorem BlackMove.old_or_pred {G : PebbleDAG V} {C D : Finset V}
    (hm : BlackMove G C D) {v : V} (hv : v ∈ D) : v ∈ C ∨ G.pred v ⊆ C := by
  cases hm with
  | remove w hw => exact Or.inl (Finset.mem_of_mem_erase hv)
  | place w hw hp =>
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Or.inr hp
    · exact Or.inl hv

/-- Checkpoints spaced d moves apart must hit every d-vertex path once
the trace has visited every vertex. -/
theorem depthRobust_checkpoint_floor {G : PebbleDAG V} {e d : ℕ} (hd : 0 < d)
    (hr : DepthRobust G e d) {C : Finset V} (P : Trace (BlackMove G) ∅ C)
    (visits : ∀ v : V, ∃ i, v ∈ P.atTime i) :
    e < (P.steps / d + 1) * P.maxPebbles Finset.card := by
  let clock (j : Fin (P.steps / d + 1)) : Fin (P.steps + 1) :=
    ⟨j.val * d, Nat.lt_succ_of_le ((Nat.mul_le_mul_right d (Nat.le_of_lt_succ j.isLt)).trans
      (Nat.div_mul_le_self _ _))⟩
  let U := Finset.univ.biUnion fun j => P.atTime (clock j)
  by_contra hn
  have hU : U.card ≤ e := calc
    U.card ≤ ∑ j : Fin (P.steps / d + 1), (P.atTime (clock j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin (P.steps / d + 1), P.maxPebbles Finset.card :=
      Finset.sum_le_sum fun j _ => P.space_at Finset.card (clock j)
    _ ≤ e := by simpa using Nat.le_of_not_gt hn
  obtain ⟨p, hp, hav⟩ := hr U hU
  have checkpoint (t : ℕ) (ht : t ≤ P.steps) (hm : t % d = 0) (i : Fin d) :
      p i ∉ P.atTime ⟨t, Nat.lt_succ_of_le ht⟩ := by
    intro hx
    apply hav i
    have hq : t / d ≤ P.steps / d := Nat.div_le_div_right ht
    refine Finset.mem_biUnion.mpr ⟨⟨t / d, Nat.lt_succ_of_le hq⟩, Finset.mem_univ _, ?_⟩
    have hEq : (t / d) * d = t := by
      have h := Nat.mod_add_div t d
      rw [hm, zero_add, Nat.mul_comm] at h
      exact h
    rwa [show clock ⟨t / d, Nat.lt_succ_of_le hq⟩ = ⟨t, Nat.lt_succ_of_le ht⟩ from Fin.ext hEq]
  have progress (t : ℕ) (ht : t ≤ P.steps) (i : Fin d)
      (hx : p i ∈ P.atTime ⟨t, Nat.lt_succ_of_le ht⟩) : i.val < t % d := by
    induction t generalizing i with
    | zero => exact (checkpoint 0 ht (Nat.zero_mod d) i hx).elim
    | succ t ih =>
      by_cases h0 : (t + 1) % d = 0
      · exact (checkpoint _ ht h0 i hx).elim
      have hd1 : 1 < d := by
        by_contra hn
        have : d = 1 := by omega
        subst d
        exact h0 (Nat.mod_one _)
      have hs : (t + 1) % d = t % d + 1 := by
        have hw := Nat.add_mod t 1 d
        rw [Nat.mod_eq_of_lt hd1] at hw
        have hb := Nat.mod_lt t hd
        have he : t % d + 1 < d := by
          by_contra hn
          have he : t % d + 1 = d := by omega
          rw [he, Nat.mod_self] at hw
          exact h0 hw
        rw [hw, Nat.mod_eq_of_lt he]
      rw [hs]
      rcases (P.legal ⟨t, by omega⟩).old_or_pred hx with hold | hpre
      · exact (ih (by omega) i hold).trans (Nat.lt_succ_self _)
      · by_cases hi : i.val = 0
        · omega
        · have hib := i.isLt
          let j : Fin (d - 1) := ⟨i.val - 1, by omega⟩
          have hj : j.val + 1 = i.val := by dsimp [j]; omega
          have hm := hp j
          rw [show (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin d) = i from Fin.ext hj] at hm
          have hh := ih (by omega) ⟨j.val, by omega⟩ (hpre hm)
          change j.val < t % d at hh
          omega
  let last : Fin d := ⟨d - 1, by omega⟩
  obtain ⟨i, hi⟩ := visits (p last)
  have hr := progress i.val (Nat.le_of_lt_succ i.isLt) last hi
  have hm := Nat.mod_lt i.val hd
  dsimp [last] at hr
  omega

end Robustness

section Programs

variable {ι α O β : Type} [DecidableEq O] [DecidableEq β] {T W : ℕ}

/-- Each edge may write a finite set of indexed output values. The width is W
and an S-bit program uses W = 2^S. -/
structure MultiOutputBP (ι α O β : Type) [DecidableEq O] [DecidableEq β] (T W : ℕ) where
  start : Fin W
  query : Fin T → Fin W → ι
  next : Fin T → Fin W → α → Fin W
  emit : Fin T → Fin W → α → Finset (O × β)

def MultiOutputBP.tick (P : MultiOutputBP ι α O β T W) (x : ι → α) (a : ℕ) (s : Fin W) :
    Fin W × Finset (O × β) :=
  if h : a < T then
    let i : Fin T := ⟨a, h⟩
    let z := x (P.query i s)
    (P.next i s z, P.emit i s z)
  else (s, ∅)

def MultiOutputBP.runFrom (P : MultiOutputBP ι α O β T W) (x : ι → α)
    (a : ℕ) : ℕ → Fin W → Fin W × Finset (O × β)
  | 0, s => (s, ∅)
  | k + 1, s =>
    let u := P.runFrom x a k s
    let v := P.tick x (a + k) u.1
    (v.1, u.2 ∪ v.2)

theorem MultiOutputBP.runFrom_add (P : MultiOutputBP ι α O β T W) (x : ι → α)
    (a k l : ℕ) (s : Fin W) :
    P.runFrom x a (k + l) s =
      let u := P.runFrom x a k s
      let v := P.runFrom x (a + k) l u.1
      (v.1, u.2 ∪ v.2) := by
  induction l with
  | zero => simp [MultiOutputBP.runFrom]
  | succ l ih =>
    rw [show k + (l + 1) = k + l + 1 by omega]
    simp only [MultiOutputBP.runFrom, ih, Nat.add_assoc, Finset.union_assoc]

def MultiOutputBP.outputs (P : MultiOutputBP ι α O β T W) (x : ι → α) :
    Finset (O × β) := (P.runFrom x 0 T P.start).2

private def epochOutput (P : MultiOutputBP ι α O β T W) (x : ι → α)
    (k j : ℕ) : Finset (O × β) :=
  (P.runFrom x (j * k) k (P.runFrom x 0 (j * k) P.start).1).2

private theorem epoch_union (P : MultiOutputBP ι α O β T W) (x : ι → α)
    (k q : ℕ) :
    (P.runFrom x 0 (q * k) P.start).2 =
      (Finset.range q).biUnion (epochOutput P x k) := by
  induction q with
  | zero => simp [MultiOutputBP.runFrom]
  | succ q ih =>
    rw [Nat.succ_mul, P.runFrom_add]
    have he : Finset.range (q + 1) = insert q (Finset.range q) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    simp only [zero_add, he, Finset.biUnion_insert]
    rw [← ih, Finset.union_comm]
    rfl

/-- Integer form of epoch splitting. B bounds the number of sampled inputs on
which any fixed start state can emit r correct outputs in the indicated block.
The threshold q*(r-1)<m is the rounded form of the averaging argument. -/
theorem epoch_counting_floor (P : MultiOutputBP ι α O β T W) (X : Finset (ι → α))
    (truth : (ι → α) → Finset (O × β)) (q k r m B : ℕ)
    (hT : T = q * k) (hr : 0 < r) (hm : q * (r - 1) < m)
    (correct : ∀ x ∈ X, P.outputs x = truth x ∧ m ≤ (truth x).card)
    (short : ∀ (j : Fin q) (s : Fin W),
      Finset.card (X.filter (fun x => r ≤ (P.runFrom x (j.val * k) k s).2.card ∧
        (P.runFrom x (j.val * k) k s).2 ⊆ truth x)) ≤ B) :
    X.card ≤ q * W * B := by
  classical
  let good (a : Fin q × Fin W) := X.filter fun x =>
    r ≤ (P.runFrom x (a.1.val * k) k a.2).2.card ∧
      (P.runFrom x (a.1.val * k) k a.2).2 ⊆ truth x
  have hcov : X ⊆ Finset.univ.biUnion good := by
    intro x hx
    obtain ⟨he, hc⟩ := correct x hx
    have hu : (Finset.range q).biUnion (epochOutput P x k) = truth x := by
      rw [← epoch_union, ← hT]
      exact he
    have hex : ∃ j ∈ Finset.range q, r ≤ (epochOutput P x k j).card := by
      by_contra hn
      have ht : (truth x).card ≤ q * (r - 1) := calc
        (truth x).card ≤ ∑ j ∈ Finset.range q, (epochOutput P x k j).card :=
          hu ▸ Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.range q, (r - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' : ¬ r ≤ (epochOutput P x k j).card := fun h => hn ⟨j, hj, h⟩
          omega
        _ = q * (r - 1) := by simp
      exact (not_lt_of_ge (hc.trans ht)) hm
    obtain ⟨j, hj, hcount⟩ := hex
    let a : Fin q × Fin W := ⟨⟨j, Finset.mem_range.mp hj⟩, (P.runFrom x 0 (j*k) P.start).1⟩
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hcount, ?_⟩⟩
    intro z hz
    rw [← hu]
    exact Finset.mem_biUnion.mpr ⟨j, hj, hz⟩
  calc
    X.card ≤ (Finset.univ.biUnion good).card := Finset.card_le_card hcov
    _ ≤ ∑ a : Fin q × Fin W, (good a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin q × Fin W, B := Finset.sum_le_sum fun a _ => short a.1 a.2
    _ = q * W * B := by simp

end Programs


section Scans

/-- A scan alternates the two input halves. Each block reads all n coordinates
of its half in order, using S bits of state. Only the final state is accepted. -/
structure TwoBlockScan (α : Type) (n q S : ℕ) where
  start : Fin (2 ^ S)
  step : Fin q → Fin n → Fin (2 ^ S) → α → Fin (2 ^ S)
  accept : Fin (2 ^ S) → Bool

variable {α : Type} {n q S : ℕ}

def TwoBlockScan.readHalf (P : TwoBlockScan α n q S) (i : Fin q)
    (x : Fin n → α) (s : Fin (2 ^ S)) : Fin (2 ^ S) :=
  (List.ofFn fun j : Fin n => j).foldl (fun t j => P.step i j t (x j)) s

def TwoBlockScan.run (P : TwoBlockScan α n q S) (x y : Fin n → α) :
    ℕ → Fin (2 ^ S)
  | 0 => P.start
  | t + 1 => if h : t < q then
      P.readHalf ⟨t, h⟩ (if t % 2 = 0 then x else y) (P.run x y t)
    else P.run x y t

def TwoBlockScan.eval (P : TwoBlockScan α n q S) (x y : Fin n → α) : Bool :=
  P.accept (P.run x y q)

def TwoBlockScan.time (_P : TwoBlockScan α n q S) : ℕ := n * q

/-- The diagonal transcripts of a deterministic equality protocol are distinct.
This uses the whole state at every boundary, allowing arbitrary re-reading in
subsequent passes. -/
theorem scan_equality_space (P : TwoBlockScan α n q S)
    (left right : (Fin n → Bool) → Fin n → α)
    (correct : ∀ x y, P.eval (left x) (right y) = true ↔ x = y) :
    n ≤ q * S := by
  let sig (x : Fin n → Bool) (t : Fin q) := P.run (left x) (right x) (t.val + 1)
  have hi : Function.Injective sig := by
    intro x y he
    have agree (t : ℕ) (ht : t ≤ q) :
        P.run (left x) (right x) t = P.run (left y) (right y) t := by
      cases t with
      | zero => rfl
      | succ t => exact congrFun he ⟨t, by omega⟩
    have hybrid (t : ℕ) (ht : t ≤ q) :
        P.run (left x) (right y) t = P.run (left x) (right x) t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have htq : t < q := by omega
        by_cases hp : t % 2 = 0
        · simp only [TwoBlockScan.run, htq, dite_true, hp, ite_true, ih (by omega)]
        · rw [agree (t+1) ht]
          simp only [TwoBlockScan.run, htq, dite_true, hp, ite_false, ih (by omega),
            agree t (by omega)]
    apply (correct x y).mp
    unfold TwoBlockScan.eval
    rw [hybrid q (Nat.le_refl _)]
    exact (correct x x).mpr rfl
  have hc := Fintype.card_le_of_injective sig hi
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hc
  rw [← pow_mul] at hc
  exact Nat.mul_comm S q ▸ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc)

/-- Two keys per tag. The tag ensures that the only possible collision is
between the two entries associated to the same coordinate. -/
def taggedBatch {A : Type} (key : Fin n × Bool → A) (x y : Fin n → Bool) :
    Sum (Fin n) (Fin n) → A :=
  Sum.elim (fun i => key (i, x i)) (fun i => key (i, !y i))

theorem taggedBatch_injective_iff {A : Type} {key : Fin n × Bool → A}
    (hk : Function.Injective key) (x y : Fin n → Bool) :
    Function.Injective (taggedBatch key x y) ↔ x = y := by
  constructor
  · intro hi
    funext i
    by_contra h
    have he : x i = !y i := by cases hx : x i <;> cases hy : y i <;> simp_all
    have heq : taggedBatch key x y (.inl i) = taggedBatch key x y (.inr i) := by
      simp [taggedBatch, he]
    have hbad := hi heq
    cases hbad
  · rintro rfl a b he
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (congrArg Prod.fst (hk he))
      | inr j =>
        have e := hk he
        have hij := congrArg Prod.fst e
        change i = j at hij
        subst j
        have hbit := congrArg Prod.snd e
        change x i = !x i at hbit
        cases hh : x i <;> simp [hh] at hbit
    | inr i =>
      cases b with
      | inl j =>
        have e := hk he
        have hij := congrArg Prod.fst e
        change i = j at hij
        subst j
        have hbit := congrArg Prod.snd e
        change (!x i) = x i at hbit
        cases hh : x i <;> simp [hh] at hbit
      | inr j => exact congrArg Sum.inr (congrArg Prod.fst (hk he))

theorem scan_distinctness_time_space (P : TwoBlockScan α n q S)
    (key : Fin n × Bool ↪ α)
    (correct : ∀ x y : Fin n → α,
      P.eval x y = true ↔ Function.Injective (Sum.elim x y)) :
    n * n ≤ P.time * S := by
  have h := scan_equality_space P (fun x i => key (i, x i)) (fun y i => key (i, !y i))
    (fun x y => (correct _ _).trans (taggedBatch_injective_iff key.injective x y))
  exact (Nat.mul_le_mul_left n h).trans_eq (Nat.mul_assoc ..).symm

open BitTensorGauge in
/-- Fixed-pass scans of 2n keys require time × space at least n², even on
the embedded nonzero compressed secp256k1 keys. -/
theorem secp256k1_scan_distinctness_time_space
    (P : TwoBlockScan (Fin 257 → Bool) n q S) (hn : n + n ≤ 2 ^ 120)
    (correct : ∀ x y : Fin n → (Fin 240 → Bool),
      P.eval (wordToCompressedSecp (w := 120) ∘ x) (wordToCompressedSecp (w := 120) ∘ y) = true ↔
        Function.Injective (Sum.elim x y)) :
    (n + n) * (n + n) ≤ 4 * (P.time * S) := by
  have hcard : Fintype.card (Fin n × Bool) ≤ Fintype.card (Fin 240 → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [Nat.mul_comm, two_mul]
    exact hn.trans (by decide)
  obtain ⟨emb⟩ := (Function.Embedding.nonempty_of_card_le hcard)
  let key : Fin n × Bool ↪ (Fin 257 → Bool) :=
    emb.trans ⟨wordToCompressedSecp (w := 120), wordToCompressedSecp_injective (Nat.le_refl _)⟩
  have h := scan_equality_space P (fun x i => key (i, x i)) (fun y i => key (i, !y i))
    (fun x y => (correct _ _).trans (taggedBatch_injective_iff emb.injective x y))
  have h' : n * n ≤ P.time * S := (Nat.mul_le_mul_left n h).trans_eq (Nat.mul_assoc ..).symm
  have hb := Nat.mul_le_mul_left 4 h'
  nlinarith only [hb]

open BitTensorGauge AC0ECBridge in
set_option maxRecDepth 2048 in
theorem secp256k1_subgroup_distinctness_time_space
    (P : TwoBlockScan (Fin 257 → Bool) n q S) (hn : n + n ≤ 2 ^ 120)
    (correct : ∀ x y : Fin n → Secp256k1.Subgroup,
      (∀ i, x i ≠ 0) → (∀ i, y i ≠ 0) →
      (P.eval (encodeCompressedSecpPoint ∘ x) (encodeCompressedSecpPoint ∘ y) = true ↔
        Function.Injective (Sum.elim x y))) :
    (n + n) * (n + n) ≤ 4 * (P.time * S) := by
  apply secp256k1_scan_distinctness_time_space P hn
  intro x y
  have hx : encodeCompressedSecpPoint ∘ (wordToSecpPoint (w := 120) ∘ x) =
      wordToCompressedSecp (w := 120) ∘ x := by
    funext i
    simpa only [Function.comp_apply] using encodeCompressedSecpPoint_wordToSecpPoint (w := 120) (Nat.le_refl _) (x i)
  have hy : encodeCompressedSecpPoint ∘ (wordToSecpPoint (w := 120) ∘ y) =
      wordToCompressedSecp (w := 120) ∘ y := by
    funext i
    simpa only [Function.comp_apply] using encodeCompressedSecpPoint_wordToSecpPoint (w := 120) (Nat.le_refl _) (y i)
  have hk := correct (wordToSecpPoint (w := 120) ∘ x) (wordToSecpPoint (w := 120) ∘ y)
    (fun i => wordToSecpPoint_ne_zero (w := 120) (Nat.le_refl _) (x i))
    (fun i => wordToSecpPoint_ne_zero (w := 120) (Nat.le_refl _) (y i))
  rw [hx, hy] at hk
  refine hk.trans ?_
  have he : Sum.elim (wordToSecpPoint (w := 120) ∘ x) (wordToSecpPoint (w := 120) ∘ y) =
      wordToSecpPoint (w := 120) ∘ Sum.elim x y := by
    funext i
    cases i <;> rfl
  rw [he]
  exact (wordToSecpPoint_injective (w := 120) (Nat.le_refl _)).of_comp_iff (Sum.elim x y)

end Scans

section PathTime

variable {V : Type} [DecidableEq V] {G : PebbleDAG V} {C : Finset V}

/-- A black pebble cannot reach the end of a path before one clock tick per vertex. -/
theorem path_visit_time (P : Trace (BlackMove G) ∅ C) {d : ℕ} (p : Fin d → V)
    (hp : ∀ i : Fin (d - 1), p ⟨i.val, by have := i.isLt; omega⟩ ∈
      G.pred (p ⟨i.val + 1, by have := i.isLt; omega⟩))
    (t : Fin (P.steps + 1)) (i : Fin d) (hv : p i ∈ P.atTime t) :
    i.val < t.val := by
  have aux (u : ℕ) (hu : u ≤ P.steps) (j : Fin d)
      (hj : p j ∈ P.atTime ⟨u, Nat.lt_succ_of_le hu⟩) : j.val < u := by
    induction u generalizing j with
    | zero =>
      change p j ∈ P.atTime 0 at hj
      rw [P.first] at hj
      exact (Finset.notMem_empty _ hj).elim
    | succ u ih =>
      rcases (P.legal ⟨u, by omega⟩).old_or_pred hj with hold | hpred
      · exact (ih (by omega) j hold).trans (Nat.lt_succ_self _)
      · by_cases hz : j.val = 0
        · omega
        · have hjb := j.isLt
          let l : Fin (d - 1) := ⟨j.val - 1, by omega⟩
          have he : l.val + 1 = j.val := by dsimp [l]; omega
          have hh := hp l
          rw [show (⟨l.val + 1, by have := l.isLt; omega⟩ : Fin d) = j from Fin.ext he] at hh
          have hearly := ih (by omega) ⟨l.val, by omega⟩ (hpred hh)
          change l.val < u at hearly
          omega
  exact aux t.val (Nat.le_of_lt_succ t.isLt) i hv

theorem depthRobust_time_space {e d : ℕ} (hd : 0 < d) (hr : DepthRobust G e d)
    (P : Trace (BlackMove G) ∅ C) (visits : ∀ v : V, ∃ i, v ∈ P.atTime i) :
    (e + 1) * d ≤ 2 * (P.steps * P.maxPebbles Finset.card) := by
  obtain ⟨p, hp, _⟩ := hr ∅ (by simp)
  let j : Fin d := ⟨d - 1, by omega⟩
  obtain ⟨t, ht⟩ := visits (p j)
  have hdepth := path_visit_time P p hp t j ht
  have htmax := t.isLt
  have hdT : d ≤ P.steps := by dsimp [j] at hdepth; omega
  let S := P.maxPebbles Finset.card
  have hprod : (e + 1) * d ≤ ((P.steps / d + 1) * S) * d :=
    Nat.mul_le_mul_right d (depthRobust_checkpoint_floor hd hr P visits)
  have hwidth : (P.steps / d + 1) * d ≤ 2 * P.steps := by
    rw [Nat.add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hdT
  calc
    (e + 1) * d ≤ ((P.steps / d + 1) * S) * d := hprod
    _ = ((P.steps / d + 1) * d) * S := Nat.mul_right_comm ..
    _ ≤ (2 * P.steps) * S := Nat.mul_le_mul_right S hwidth
    _ = 2 * (P.steps * S) := Nat.mul_assoc ..

end PathTime

section CurveSum

/-- Evaluation of a fixed balanced curve-addition circuit, using the inputs
at the leaves and one subgroup addition at each internal vertex. -/
def balancedCurveSum : (h : ℕ) → (TreeVertex h → Secp256k1.Subgroup) →
    TreeVertex h → Secp256k1.Subgroup
  | 0, x, v => x v
  | h + 1, x, none =>
    balancedCurveSum h (x ∘ child false) (treeRoot h) +
      balancedCurveSum h (x ∘ child true) (treeRoot h)
  | h + 1, x, some (b, v) => balancedCurveSum h (x ∘ child b) v

theorem balancedCurveSum_gate (h : ℕ) (x : TreeVertex (h + 1) → Secp256k1.Subgroup) :
    balancedCurveSum (h + 1) x (treeRoot (h + 1)) =
      balancedCurveSum (h + 1) x (child false (treeRoot h)) +
        balancedCurveSum (h + 1) x (child true (treeRoot h)) := rfl

end CurveSum

section Separation

private inductive BWAction (V : Type)
  | placeBlack (v : V)
  | removeBlack (v : V)
  | placeWhite (v : V)
  | removeWhite (v : V)

private def BWAction.applyTo {V : Type} [DecidableEq V] (C : BWConfig V) :
    BWAction V → BWConfig V
  | .placeBlack v => ⟨insert v C.black, C.white⟩
  | .removeBlack v => ⟨C.black.erase v, C.white⟩
  | .placeWhite v => ⟨C.black, insert v C.white⟩
  | .removeWhite v => ⟨C.black, C.white.erase v⟩

private def BWAction.enabled {V : Type} [DecidableEq V] (G : PebbleDAG V) (C : BWConfig V) :
    BWAction V → Prop
  | .placeBlack v => v ∉ C.black ∪ C.white ∧ G.pred v ⊆ C.black ∪ C.white
  | .removeBlack v => v ∈ C.black
  | .placeWhite v => v ∉ C.black ∪ C.white
  | .removeWhite v => v ∈ C.white ∧ G.pred v ⊆ C.black ∪ C.white

private instance {V : Type} [DecidableEq V] (G : PebbleDAG V) (C : BWConfig V)
    (a : BWAction V) : Decidable (a.enabled G C) := by
  cases a <;> unfold BWAction.enabled <;> infer_instance

private theorem BWAction.legal {V : Type} [DecidableEq V] {G : PebbleDAG V} {C : BWConfig V}
    {a : BWAction V} (h : a.enabled G C) : BWMove G C (a.applyTo C) := by
  cases a with
  | placeBlack v => exact .placeBlack C v h.1 h.2
  | removeBlack v => exact .removeBlack C v h
  | placeWhite v => exact .placeWhite C v h
  | removeWhite v => exact .removeWhite C v h.1 h.2

/-- Heap numbering starting at one, used to write the height-three trace. -/
private def vertexThree (k : ℕ) : TreeVertex 3 :=
  if k = 1 then none else some (k = 3 || (6 ≤ k && k < 8) || 12 ≤ k,
    if k < 4 then none else some (k = 5 || k = 7 || k % 4 ≥ 2 && k ≥ 8,
      if k < 8 then none else some (k % 2 = 1, ())))

private def threeScript : List (BWAction (TreeVertex 3)) :=
  let place := fun k => BWAction.placeBlack (vertexThree k)
  let drop := fun k => BWAction.removeBlack (vertexThree k)
  [place 8, place 9, place 4, drop 8, drop 9,
   place 10, place 11, place 5, drop 10, drop 11, place 2, drop 4, drop 5,
   place 12, place 13, place 6, drop 12, drop 13,
   .placeWhite (vertexThree 7), place 3, drop 6, place 1, drop 2, drop 3,
   place 14, place 15, .removeWhite (vertexThree 7), drop 14, drop 15]

private def threeConfig : ℕ → BWConfig (TreeVertex 3)
  | 0 => ⟨∅, ∅⟩
  | t + 1 =>
    ((threeScript[t]?).getD (.removeBlack (vertexThree 1))).applyTo (threeConfig t)

set_option maxRecDepth 4096 in
private theorem threeLegal : ∀ i : Fin threeScript.length,
    (threeScript[i.val]'i.isLt).enabled (completeBinTree 3) (threeConfig i.val) := by decide

private def threeTrace : BWPebbling (completeBinTree 3) (treeRoot 3) where
  steps := threeScript.length
  atTime i := threeConfig i.val
  first := rfl
  last := by decide
  legal i := by
    change BWMove (completeBinTree 3) (threeConfig i.val) (threeConfig (i.val + 1))
    rw [threeConfig, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    exact BWAction.legal (threeLegal i)

set_option maxRecDepth 4096 in
private theorem threeSpace : ∀ i : Fin (threeScript.length + 1),
    (threeConfig i.val).space ≤ 4 := by decide

theorem completeBinTree_height_three_separation :
    ∃ P : BWPebbling (completeBinTree 3) (treeRoot 3),
      P.maxPebbles BWConfig.space ≤ 4 ∧
      ∀ Q : BlackPebbling (completeBinTree 3) (treeRoot 3),
        P.maxPebbles BWConfig.space < Q.maxPebbles Finset.card := by
  have h : threeTrace.maxPebbles BWConfig.space ≤ 4 :=
    Finset.sup_le (fun i _ => threeSpace i)
  exact ⟨threeTrace, h, fun Q => h.trans_lt (completeBinTree_trace_floor 3 Q)⟩

end Separation


section ReachTraces

variable {V : Type} [DecidableEq V] {G : PebbleDAG V}

private theorem reach_trace {S : ℕ} {D : Finset V}
    (h : BlackReach G S D) :
    ∃ P : Trace (BlackMove G) ∅ D, ∀ i, (P.atTime i).card ≤ S := by
  induction h with
  | empty =>
    refine ⟨⟨0, fun _ => ∅, rfl, rfl, ?_⟩, by simp⟩
    intro i
    exact i.elim0
  | @step C D _ hm hs ih =>
    obtain ⟨P, hP⟩ := ih
    let atTime (i : Fin (P.steps + 1 + 1)) : Finset V :=
      if hi : i.val ≤ P.steps then P.atTime ⟨i.val, Nat.lt_succ_of_le hi⟩ else D
    have first : atTime 0 = ∅ := by
      simpa [atTime] using P.first
    have last : atTime (Fin.last (P.steps + 1)) = D := by
      simp [atTime]
    have legal (i : Fin (P.steps + 1)) : BlackMove G (atTime i.castSucc) (atTime i.succ) := by
      have hi : i.val ≤ P.steps := Nat.le_of_lt_succ i.isLt
      by_cases hl : i.val < P.steps
      · simp only [atTime, Fin.val_castSucc, Fin.val_succ, hi, Nat.succ_le_of_lt hl, dite_true]
        exact P.legal ⟨i.val, hl⟩
      · have he : i.val = P.steps := by omega
        have hz : ¬ i.val + 1 ≤ P.steps := by omega
        have hj : (⟨i.val, Nat.lt_succ_of_le hi⟩ : Fin (P.steps + 1)) = Fin.last P.steps :=
          Fin.ext he
        simp only [atTime, Fin.val_castSucc, hi, dite_true, Fin.val_succ, hz, dite_false, hj, P.last]
        exact hm
    refine ⟨⟨P.steps + 1, atTime, first, last, legal⟩, ?_⟩
    intro i
    change (atTime i).card ≤ S
    unfold atTime
    split
    · exact hP _
    · exact hs

theorem completeBinTree_optimal_trace (h : ℕ) :
    ∃ P : BlackPebbling (completeBinTree h) (treeRoot h),
      P.maxPebbles Finset.card = treeSpace h := by
  obtain ⟨P, hP⟩ := reach_trace (completeBinTree_space_upper h)
  exact ⟨P, Nat.le_antisymm (Finset.sup_le (fun i _ => hP i)) (completeBinTree_trace_floor h P)⟩

end ReachTraces


section Visits

variable {V : Type} [DecidableEq V] {G : PebbleDAG V} {C : Finset V}

theorem Trace.placed_before_visit (P : Trace (BlackMove G) ∅ C)
    {v : V} (h : ∃ i, v ∈ P.atTime i) :
    ∃ j : Fin P.steps, v ∉ P.atTime j.castSucc ∧ v ∈ P.atTime j.succ := by
  obtain ⟨i, hi⟩ := h
  have aux (t : ℕ) (ht : t ≤ P.steps)
      (hv : v ∈ P.atTime ⟨t, Nat.lt_succ_of_le ht⟩) :
      ∃ j : Fin P.steps, v ∉ P.atTime j.castSucc ∧ v ∈ P.atTime j.succ := by
    induction t with
    | zero =>
      change v ∈ P.atTime 0 at hv
      rw [P.first] at hv
      exact (Finset.notMem_empty _ hv).elim
    | succ t ih =>
      let j : Fin P.steps := ⟨t, by omega⟩
      by_cases hh : v ∈ P.atTime j.castSucc
      · exact ih (by omega) hh
      · exact ⟨j, hh, hv⟩
  exact aux i.val (Nat.le_of_lt_succ i.isLt) hi

theorem Trace.visits_predecessors (P : Trace (BlackMove G) ∅ C) {u v : V}
    (hv : ∃ i, v ∈ P.atTime i) (hu : u ∈ G.pred v) :
    ∃ i, u ∈ P.atTime i := by
  obtain ⟨j, hn, hh⟩ := P.placed_before_visit hv
  exact ⟨j.castSucc, ((P.legal j).old_or_pred hh).resolve_left hn hu⟩

private theorem placement_unique {A B : Finset V} (hm : BlackMove G A B)
    {u v : V} (hu : u ∉ A) (hv : v ∉ A) (huB : u ∈ B) (hvB : v ∈ B) : u = v := by
  cases hm with
  | remove w hw => exact (hu (Finset.mem_of_mem_erase huB)).elim
  | place w hw hp =>
    exact ((Finset.mem_insert.mp huB).resolve_right hu).trans
      ((Finset.mem_insert.mp hvB).resolve_right hv).symm

theorem Trace.card_le_steps_of_visits_all [Fintype V] (P : Trace (BlackMove G) ∅ C)
    (h : ∀ v : V, ∃ i, v ∈ P.atTime i) :
    Fintype.card V ≤ P.steps := by
  classical
  choose f hf using fun v => P.placed_before_visit (h v)
  have hi : Function.Injective f := by
    intro u v he
    have hu := hf u
    rw [he] at hu
    exact placement_unique (P.legal (f v)) hu.1 (hf v).1 hu.2 (hf v).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem completeBinTree_pred_closed (h : ℕ) (A : TreeVertex h → Prop)
    (closed : ∀ {u v}, u ∈ (completeBinTree h).pred v → A v → A u)
    (root : A (treeRoot h)) (v : TreeVertex h) : A v := by
  induction h with
  | zero =>
    have he : v = treeRoot 0 := Subsingleton.elim (α := Unit) v ()
    exact he ▸ root
  | succ h ih =>
    change Option (Bool × TreeVertex h) at v
    cases v with
    | none => exact root
    | some w =>
      obtain ⟨b, v⟩ := w
      apply ih (fun v => A (child b v))
      · intro u v hu hv
        exact closed (v := child b v) (Finset.mem_map_of_mem (child b) hu) hv
      · apply closed _ root
        change child b (treeRoot h) ∈
          ({child false (treeRoot h), child true (treeRoot h)} : Finset (Option (Bool × TreeVertex h)))
        cases b with
        | false => exact Finset.mem_insert_self _ _
        | true => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem completeBinTree_time_lower (h : ℕ)
    (P : BlackPebbling (completeBinTree h) (treeRoot h)) :
    2 ^ (h + 1) - 1 ≤ P.steps := by
  rw [← tree_card]
  apply P.card_le_steps_of_visits_all
  apply completeBinTree_pred_closed h
  · exact fun hpred hv => P.visits_predecessors hv hpred
  · exact ⟨Fin.last P.steps, by rw [P.last]; exact Finset.mem_singleton_self _⟩

/-- Time–space floor for the balanced secp256k1 addition circuit. -/
theorem secp256k1_balanced_sum_time_space (h : ℕ)
    (P : BlackPebbling (completeBinTree h) (treeRoot h)) :
    (2 ^ (h + 1) - 1) * treeSpace h ≤ P.steps * P.maxPebbles Finset.card :=
  Nat.mul_le_mul (completeBinTree_time_lower h P) (completeBinTree_trace_floor h P)

end Visits


section Examples

theorem pyramid_indegree_le_two (h : ℕ) (v : PyramidVertex h) :
    ((pyramid h).pred v).card ≤ 2 := by
  simp only [pyramid]
  split
  · exact Finset.card_le_two
  · simp

/-- An explicit family of indegree-one depth-robust graphs. The vertex
count is (e+1)*d, so this construction gives product e*d of linear size. -/
def parallelPaths (e d : ℕ) : PebbleDAG (Fin (e + 1) × Fin d) where
  pred v := if hv : 0 < v.2.val then {⟨v.1, ⟨v.2.val - 1, by have := v.2.isLt; omega⟩⟩} else ∅
  rank v := v.2.val
  rank_lt := by
    intro u v hu
    split at hu
    next hv =>
      rw [Finset.mem_singleton] at hu
      subst u
      change v.2.val - 1 < v.2.val
      omega
    next => exact (Finset.notMem_empty _ hu).elim

theorem parallelPaths_indegree (e d : ℕ) (v : Fin (e + 1) × Fin d) :
    ((parallelPaths e d).pred v).card ≤ 1 := by
  simp only [parallelPaths]
  split <;> simp

theorem parallelPaths_depthRobust (e d : ℕ) : DepthRobust (parallelPaths e d) e d := by
  intro U hU
  have hc : (U.image Prod.fst).card < e + 1 :=
    Finset.card_image_le.trans_lt (Nat.lt_succ_of_le hU)
  obtain ⟨a, ha⟩ : ∃ a : Fin (e + 1), a ∉ U.image Prod.fst := by
    by_contra hn
    have hw : U.image Prod.fst = Finset.univ := Finset.eq_univ_of_forall (by
      intro a
      by_contra ha
      exact hn ⟨a, ha⟩)
    simp [hw] at hc
  refine ⟨fun j => (a, j), ?_, ?_⟩
  · intro i
    simp [parallelPaths]
  · intro j hj
    exact ha (Finset.mem_image_of_mem Prod.fst hj)

end Examples


section BasicBWBounds

variable {V : Type} [DecidableEq V] {G : PebbleDAG V} {v : V}

private theorem BWMove.black_old_or_space {A B : BWConfig V}
    (hm : BWMove G A B) (hv : v ∈ B.black) :
    v ∈ A.black ∨ (G.pred v).card + 1 ≤ B.space := by
  cases hm with
  | placeBlack w hw hp =>
    rcases Finset.mem_insert.mp hv with rfl | hv
    · right
      have hn : v ∉ G.pred v := fun h => (Nat.lt_irrefl _) (G.rank_lt h)
      rw [← Finset.card_insert_of_notMem hn]
      apply (Finset.card_le_card (t := insert v A.black ∪ A.white) ?_).trans
        (Finset.card_union_le ..)
      rw [Finset.insert_union]
      exact Finset.insert_subset_insert _ hp
    · exact Or.inl hv
  | removeBlack w hw => exact Or.inl (Finset.mem_of_mem_erase hv)
  | placeWhite w hw => exact Or.inl hv
  | removeWhite w hw hp => exact Or.inl hv

theorem BWPebbling.pred_space (P : BWPebbling G v) :
    (G.pred v).card + 1 ≤ P.maxPebbles BWConfig.space := by
  have aux (j : ℕ) (hj : j ≤ P.steps)
      (hv : v ∈ (P.atTime ⟨j, Nat.lt_succ_of_le hj⟩).black) :
      (G.pred v).card + 1 ≤ P.maxPebbles BWConfig.space := by
    induction j with
    | zero =>
      change v ∈ (P.atTime 0).black at hv
      rw [P.first] at hv
      exact (Finset.notMem_empty _ hv).elim
    | succ j ih =>
      let i : Fin P.steps := ⟨j, by omega⟩
      rcases (P.legal i).black_old_or_space hv with hold | hspace
      · exact ih (by omega) hold
      · exact hspace.trans (P.space_at BWConfig.space i.succ)
  apply aux P.steps (Nat.le_refl _)
  change v ∈ (P.atTime (Fin.last P.steps)).black
  rw [P.last]
  exact Finset.mem_singleton_self _

theorem completeBinTree_bw_space_three (h : ℕ)
    (P : BWPebbling (completeBinTree (h + 1)) (treeRoot (h + 1))) :
    3 ≤ P.maxPebbles BWConfig.space := by
  have hcard : ((completeBinTree (h + 1)).pred (treeRoot (h + 1))).card = 2 := by
    change ({child false (treeRoot h), child true (treeRoot h)} :
      Finset (Option (Bool × TreeVertex h))).card = 2
    have hn : child false (treeRoot h) ≠ child true (treeRoot h) := by simp [child]
    simp [hn]
  simpa only [hcard] using P.pred_space

end BasicBWBounds

theorem finite_alphabet_scan_distinctness {n q S M : ℕ}
    (P : TwoBlockScan (Fin M) n q S) (hM : n + n ≤ M)
    (correct : ∀ x y : Fin n → Fin M, P.eval x y = true ↔
      Function.Injective (Sum.elim x y)) :
    (n + n) * (n + n) ≤ 4 * (P.time * S) := by
  have hcard : Fintype.card (Fin n × Bool) ≤ Fintype.card (Fin M) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hb := Nat.mul_le_mul_left 4 (scan_distinctness_time_space P emb correct)
  nlinarith only [hb]


theorem tree_height_log2_card (h : ℕ) : (Fintype.card (TreeVertex h)).log2 = h := by
  rw [tree_card]
  have hp := Nat.two_pow_pos h
  have he : 2 ^ (h + 1) = 2 ^ h * 2 := pow_succ ..
  exact (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by omega⟩

/-- Every vertex depends directly on all earlier vertices. -/
def completeOrderDAG (N : ℕ) : PebbleDAG (Fin N) where
  pred v := Finset.univ.filter (fun u => u < v)
  rank v := v.val
  rank_lt := fun h => (Finset.mem_filter.mp h).2

theorem completeOrderDAG_depthRobust (N e d : ℕ) (h : e + d ≤ N) :
    DepthRobust (completeOrderDAG N) e d := by
  intro U hU
  have hcard : d ≤ (Uᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let f := (Uᶜ).orderIsoOfFin rfl
  refine ⟨fun j => (f (Fin.castLE hcard j)).val, ?_, ?_⟩
  · intro i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, f.strictMono ?_⟩
    exact Nat.lt_succ_self i.val
  · intro j
    exact Finset.mem_compl.mp (f (Fin.castLE hcard j)).property

/-- A dense example in which the checkpoint theorem yields a quadratic product. -/
theorem completeOrderDAG_quadratic (n : ℕ) (hn : 0 < n)
    (P : BlackPebbling (completeOrderDAG (n + n)) ⟨n + n - 1, by omega⟩) :
    (n + n) * (n + n) ≤ 8 * (P.steps * P.maxPebbles Finset.card) := by
  have hvisit (v : Fin (n + n)) : ∃ i, v ∈ P.atTime i := by
    let r : Fin (n + n) := ⟨n + n - 1, by omega⟩
    have hr : ∃ i, r ∈ P.atTime i :=
      ⟨Fin.last P.steps, by rw [P.last]; exact Finset.mem_singleton_self _⟩
    by_cases he : v = r
    · exact he ▸ hr
    · apply P.visits_predecessors hr
      have hv := v.isLt
      have hn : v.val ≠ r.val := fun h => he (Fin.ext h)
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, show v.val < r.val by dsimp [r] at *; omega⟩
  have hb := depthRobust_time_space hn (completeOrderDAG_depthRobust (n+n) n n (Nat.le_refl _)) P hvisit
  have hc := Nat.mul_le_mul_left 4 hb
  nlinarith only [hc]

section VisitingTrees

variable {V U : Type} [DecidableEq V] [DecidableEq U] [Fintype U]

private def bwProject (e : U ↪ V) (C : BWConfig V) : BWConfig U :=
  ⟨Finset.univ.filter (fun u => e u ∈ C.black),
    Finset.univ.filter (fun u => e u ∈ C.white)⟩

omit [DecidableEq U] in
private theorem bwProject_empty (e : U ↪ V) :
    bwProject e ⟨∅, ∅⟩ = ⟨∅, ∅⟩ := by simp [bwProject]

private theorem bwProject_legal {G : PebbleDAG V} {H : PebbleDAG U} (e : U ↪ V)
    (pred : ∀ u, (H.pred u).map e = G.pred (e u)) {C D : BWConfig V}
    (move : BWMove G C D ∨ C = D) :
    BWMove H (bwProject e C) (bwProject e D) ∨ bwProject e C = bwProject e D := by
  have ins (s : Finset V) (v : U) :
      (Finset.univ.filter fun u => e u ∈ insert (e v) s) =
        insert v (Finset.univ.filter fun u => e u ∈ s) := by
    ext u
    simp [e.injective.eq_iff]
  have era (s : Finset V) (v : U) :
      (Finset.univ.filter fun u => e u ∈ s.erase (e v)) =
        (Finset.univ.filter fun u => e u ∈ s).erase v := by
    ext u
    simp [e.injective.eq_iff]
  have insOther (s : Finset V) {v : V} (hv : ¬ ∃ u, e u = v) :
      (Finset.univ.filter fun u => e u ∈ insert v s) =
        (Finset.univ.filter fun u => e u ∈ s) := by
    ext u
    simp [show e u ≠ v from fun h => hv ⟨u, h⟩]
  have eraOther (s : Finset V) {v : V} (hv : ¬ ∃ u, e u = v) :
      (Finset.univ.filter fun u => e u ∈ s.erase v) =
        (Finset.univ.filter fun u => e u ∈ s) := by
    ext u
    simp [show e u ≠ v from fun h => hv ⟨u, h⟩]
  have deps (A : BWConfig V) (u : U) (h : G.pred (e u) ⊆ A.black ∪ A.white) :
      H.pred u ⊆ (bwProject e A).black ∪ (bwProject e A).white := by
    intro w hw
    have he : e w ∈ G.pred (e u) := pred u ▸ Finset.mem_map_of_mem e hw
    simpa [bwProject] using h he
  rcases move with move | rfl
  · cases move with
    | placeBlack v hv hp =>
      by_cases h : ∃ u, e u = v
      · obtain ⟨u, rfl⟩ := h
        left
        simp only [bwProject, ins]
        exact .placeBlack _ u (by simpa [bwProject] using hv) (deps C u hp)
      · exact Or.inr (by simp only [bwProject, insOther _ h])
    | removeBlack v hv =>
      by_cases h : ∃ u, e u = v
      · obtain ⟨u, rfl⟩ := h
        left
        simp only [bwProject, era]
        exact .removeBlack _ u (by simpa [bwProject] using hv)
      · exact Or.inr (by simp only [bwProject, eraOther _ h])
    | placeWhite v hv =>
      by_cases h : ∃ u, e u = v
      · obtain ⟨u, rfl⟩ := h
        left
        simp only [bwProject, ins]
        exact .placeWhite _ u (by simpa [bwProject] using hv)
      · exact Or.inr (by simp only [bwProject, insOther _ h])
    | removeWhite v hv hp =>
      by_cases h : ∃ u, e u = v
      · obtain ⟨u, rfl⟩ := h
        left
        simp only [bwProject, era]
        exact .removeWhite _ u (by simpa [bwProject] using hv) (deps C u hp)
      · exact Or.inr (by simp only [bwProject, eraOther _ h])
  · exact Or.inr rfl

private theorem bw_black_step {G : PebbleDAG V} {A B : BWConfig V} {v : V}
    (step : BWMove G A B) (hv : v ∈ B.black) :
    v ∈ A.black ∨ G.pred v ⊆ A.black ∪ A.white := by
  cases step with
  | placeBlack w _ hp =>
    rcases Finset.mem_insert.mp hv with rfl | hold
    · exact Or.inr hp
    · exact Or.inl hold
  | removeBlack _ _ => exact Or.inl (Finset.mem_of_mem_erase hv)
  | placeWhite _ _ => exact Or.inl hv
  | removeWhite _ _ _ => exact Or.inl hv

private theorem bw_white_step {G : PebbleDAG V} {A B : BWConfig V} {v : V}
    (step : BWMove G A B) (hv : v ∈ A.white) :
    v ∈ B.white ∨ G.pred v ⊆ A.black ∪ A.white := by
  cases step with
  | placeBlack _ _ _ => exact Or.inl hv
  | removeBlack _ _ => exact Or.inl hv
  | placeWhite _ _ => exact Or.inl (Finset.mem_insert_of_mem hv)
  | removeWhite w _ hp =>
    by_cases he : v = w
    · exact Or.inr (he.symm ▸ hp)
    · exact Or.inl (Finset.mem_erase.mpr ⟨he, hv⟩)

private theorem bw_critical {G : PebbleDAG V} (C : ℕ → BWConfig V) {a b t : ℕ} {v : V}
    (hat : a ≤ t) (htb : t ≤ b)
    (legal : ∀ i, a ≤ i → i < b → BWMove G (C i) (C (i + 1)) ∨ C i = C (i + 1))
    (ha : v ∉ (C a).black) (hb : v ∉ (C b).white)
    (ht : v ∈ (C t).black ∪ (C t).white) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ G.pred v ⊆ (C i).black ∪ (C i).white := by
  have black (t : ℕ) (hat : a ≤ t) (htb : t ≤ b) (ht : v ∈ (C t).black) :
      ∃ i, a ≤ i ∧ i ≤ b ∧ G.pred v ⊆ (C i).black ∪ (C i).white := by
    induction t with
    | zero =>
      have : a = 0 := by omega
      exact (ha (this ▸ ht)).elim
    | succ t ih =>
      by_cases h : a ≤ t
      · have step := legal t h (by omega)
        rcases step with step | he
        · rcases bw_black_step step ht with hold | deps
          · exact ih h (by omega) hold
          · exact ⟨t, h, by omega, deps⟩
        · exact ih h (by omega) (he ▸ ht)
      · have : a = t + 1 := by omega
        exact (ha (this ▸ ht)).elim
  have white (l : ℕ) (i : ℕ) (hai : a ≤ i) (hil : i + l = b) (hi : v ∈ (C i).white) :
      ∃ j, a ≤ j ∧ j ≤ b ∧ G.pred v ⊆ (C j).black ∪ (C j).white := by
    induction l generalizing i with
    | zero =>
      have : i = b := by omega
      exact (hb (this ▸ hi)).elim
    | succ l ih =>
      have step := legal i hai (by omega)
      rcases step with step | he
      · rcases bw_white_step step hi with hold | deps
        · exact ih (i + 1) (by omega) (by omega) hold
        · exact ⟨i, hai, by omega, deps⟩
      · exact ih (i + 1) (by omega) (by omega) (he ▸ hi)
  rcases Finset.mem_union.mp ht with h | h
  · exact black t hat htb h
  · exact white (b - t) t hat (by omega) h

private def grandchild {h : ℕ} (c : Bool × Bool) : TreeVertex h ↪ TreeVertex (h + 2) :=
  (child c.2).trans (child c.1)

private theorem grandchild_pred {h : ℕ} (c : Bool × Bool) (u : TreeVertex h) :
    ((completeBinTree h).pred u).map (grandchild c) =
      (completeBinTree (h + 2)).pred (grandchild c u) := by
  change _ = (((completeBinTree h).pred u).map (child c.2)).map (child c.1)
  rw [Finset.map_map]
  rfl

private theorem grandchild_disjoint {h : ℕ} {c d : Bool × Bool} (hcd : c ≠ d)
    (u v : TreeVertex h) : grandchild c u ≠ grandchild d v := by
  intro he
  change some (c.1, some (c.2, u)) = some (d.1, some (d.2, v)) at he
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  exact hcd (Prod.ext he.1 he.2.1)

private theorem grandchild_empty_of_full {h : ℕ} {c d : Bool × Bool} (hcd : c ≠ d)
    (C : BWConfig (TreeVertex (h + 2)))
    (full : C.space ≤ (bwProject (grandchild (h := h) c) C).space) :
    bwProject (grandchild (h := h) d) C = ⟨∅, ∅⟩ := by
  have same (s : Finset (TreeVertex (h + 2)))
      (hs : s.card ≤ (Finset.univ.filter fun u => grandchild c u ∈ s).card) :
      (Finset.univ.filter fun u => grandchild d u ∈ s) = ∅ := by
    have sub : (Finset.univ.filter fun u => grandchild c u ∈ s).map (grandchild c) ⊆ s := by
      simp [Finset.subset_iff]
    have he := Finset.eq_of_subset_of_card_le sub (by simpa using hs)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hm : grandchild d v ∈ s := (Finset.mem_filter.mp hv).2
    rw [← he] at hm
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hm
    exact grandchild_disjoint hcd u v hu
  have hblack : (bwProject (grandchild c) C).black.card ≤ C.black.card := by
    rw [← Finset.card_map (f := grandchild c)]
    exact Finset.card_le_card (by simp [bwProject, Finset.subset_iff])
  have hwhite : (bwProject (grandchild c) C).white.card ≤ C.white.card := by
    rw [← Finset.card_map (f := grandchild c)]
    exact Finset.card_le_card (by simp [bwProject, Finset.subset_iff])
  unfold BWConfig.space at full
  refine congrArg₂ BWConfig.mk (same C.black ?_) (same C.white ?_)
  · change C.black.card ≤ (bwProject (grandchild c) C).black.card
    omega
  · change C.white.card ≤ (bwProject (grandchild c) C).white.card
    omega

private theorem grandchild_full_excludes_parent {h : ℕ} (c : Bool × Bool) (d : Bool)
    (C : BWConfig (TreeVertex (h + 2)))
    (hs : C.space ≤ (bwProject (grandchild c) C).space) :
    child d (treeRoot (h + 1)) ∉ C.black ∪ C.white := by
  have hsub : ((bwProject (grandchild c) C).black.map (grandchild c)) ⊆ C.black :=
    by simp [bwProject, Finset.subset_iff]
  have hsub' : ((bwProject (grandchild c) C).white.map (grandchild c)) ⊆ C.white :=
    by simp [bwProject, Finset.subset_iff]
  have hb' := Finset.card_le_card hsub
  have hw' := Finset.card_le_card hsub'
  simp only [Finset.card_map] at hb' hw'
  unfold BWConfig.space at hs
  have eb := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_map]
    omega)
  have ew := Finset.eq_of_subset_of_card_le hsub' (by
    rw [Finset.card_map]
    omega)
  intro hm
  rw [← eb, ← ew] at hm
  rcases Finset.mem_union.mp hm with hm | hm <;>
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hm <;>
    change some (c.1, some (c.2, u)) = some (d, none) at hu <;> simp at hu

private theorem tree_visit_space (h : ℕ) (C : ℕ → BWConfig (TreeVertex h)) (a b : ℕ)
    (first : C a = ⟨∅, ∅⟩) (last : C b = ⟨∅, ∅⟩)
    (legal : ∀ i, a ≤ i → i < b →
      BWMove (completeBinTree h) (C i) (C (i + 1)) ∨ C i = C (i + 1))
    (visit : ∃ t, a ≤ t ∧ t ≤ b ∧ treeRoot h ∈ (C t).black ∪ (C t).white) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ h / 2 + 1 ≤ (C i).space := by
  induction h using Nat.twoStepInduction generalizing a b with
  | zero =>
    obtain ⟨t, hat, htb, ht⟩ := visit
    have hp := Finset.card_pos.mpr ⟨_, ht⟩
    have hc := Finset.card_union_le (s := (C t).black) (t := (C t).white)
    exact ⟨t, hat, htb, by unfold BWConfig.space; omega⟩
  | one =>
    obtain ⟨t, hat, htb, ht⟩ := visit
    have hp := Finset.card_pos.mpr ⟨_, ht⟩
    have hc := Finset.card_union_le (s := (C t).black) (t := (C t).white)
    exact ⟨t, hat, htb, by unfold BWConfig.space; omega⟩
  | more h ih _ =>
    classical
    by_contra! low
    obtain ⟨t, hat, htb, ht⟩ := visit
    obtain ⟨w, haw, hwb, hw⟩ := bw_critical C hat htb legal
      (by simp [first]) (by simp [last]) ht
    let full (i : ℕ) := ∃ c : Bool × Bool, h / 2 + 1 ≤
      (bwProject (grandchild (h := h) c) (C i)).space
    have outside {i : ℕ} (hi : a ≤ i) (hi' : i ≤ b) {c d : Bool × Bool}
        (hc : h / 2 + 1 ≤ (bwProject (grandchild c) (C i)).space) (hcd : c ≠ d) :
        bwProject (grandchild d) (C i) = ⟨∅, ∅⟩ :=
      grandchild_empty_of_full hcd _ (by have := low i hi hi'; omega)
    -- Cut immediately inside the closest full-subtree configurations around
    -- the root's critical move. At most two grandchildren can meet the cuts.
    let lefts := (Finset.Icc a w).filter full
    let rights := (Finset.Icc w b).filter full
    let l := if hL : lefts.Nonempty then lefts.max' hL else a
    let r := if hR : rights.Nonempty then rights.min' hR else b
    have lSpec : a ≤ l ∧ l ≤ w ∧
        (l = a ∨ full l) ∧ ∀ i, l < i → i ≤ w → ¬ full i := by
      dsimp only [l]
      split
      · rename_i hL
        have hm := Finset.mem_filter.mp (lefts.max'_mem hL)
        obtain ⟨ha, hw⟩ := Finset.mem_Icc.mp hm.1
        exact ⟨ha, hw, Or.inr hm.2, fun i hi hi' hf =>
          (not_lt_of_ge (lefts.le_max' i (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hi'⟩, hf⟩))) hi⟩
      · rename_i hL
        exact ⟨le_rfl, haw, Or.inl rfl, fun i hi hi' hf =>
          hL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi'⟩, hf⟩⟩⟩
    have rSpec : w ≤ r ∧ r ≤ b ∧
        (r = b ∨ full r) ∧ ∀ i, w ≤ i → i < r → ¬ full i := by
      dsimp only [r]
      split
      · rename_i hR
        have hm := Finset.mem_filter.mp (rights.min'_mem hR)
        obtain ⟨hw, hb⟩ := Finset.mem_Icc.mp hm.1
        exact ⟨hw, hb, Or.inr hm.2, fun i hi hi' hf =>
          (not_lt_of_ge (rights.min'_le i (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩, hf⟩))) hi'⟩
      · rename_i hR
        exact ⟨hwb, le_rfl, Or.inl rfl, fun i hi hi' hf =>
          hR ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩, hf⟩⟩⟩
    obtain ⟨cl, hl⟩ : ∃ c : Bool × Bool, ∀ d, c ≠ d →
        bwProject (grandchild d) (C l) = ⟨∅, ∅⟩ := by
      rcases lSpec.2.2.1 with he | ⟨c, hc⟩
      · exact ⟨(false, false), fun d _ => by rw [he, first, bwProject_empty]⟩
      · exact ⟨c, fun _ hd => outside lSpec.1 (lSpec.2.1.trans hwb) hc hd⟩
    obtain ⟨cr, hr⟩ : ∃ c : Bool × Bool, ∀ d, c ≠ d →
        bwProject (grandchild d) (C r) = ⟨∅, ∅⟩ := by
      rcases rSpec.2.2.1 with he | ⟨c, hc⟩
      · exact ⟨(false, false), fun d _ => by rw [he, last, bwProject_empty]⟩
      · exact ⟨c, fun _ hd => outside (haw.trans rSpec.1) rSpec.2.1 hc hd⟩
    have another : ∀ c c' : Bool × Bool, ∃ d : Bool × Bool, c ≠ d ∧ c' ≠ d := by decide
    obtain ⟨d, hld, hrd⟩ := another cl cr
    have parentAbsent {i : ℕ} (hai : a ≤ i) (hib : i ≤ b)
        (empty : C i = ⟨∅, ∅⟩ ∨ full i) :
        child d.1 (treeRoot (h + 1)) ∉ (C i).black ∪ (C i).white := by
      rcases empty with he | ⟨c, hc⟩
      · rw [he]
        exact Finset.notMem_empty _
      · exact grandchild_full_excludes_parent c d.1 (C i) (by have := low i hai hib; omega)
    have parentL := parentAbsent lSpec.1 (lSpec.2.1.trans hwb)
      (lSpec.2.2.1.imp (fun (he : l = a) => he.symm ▸ first) id)
    have parentR := parentAbsent (haw.trans rSpec.1) rSpec.2.1
      (rSpec.2.2.1.imp (fun (he : r = b) => he.symm ▸ last) id)
    have parentW : child d.1 (treeRoot (h + 1)) ∈ (C w).black ∪ (C w).white :=
      hw (by
        generalize d.1 = x
        cases x
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨u, hlu, hur, hu⟩ := bw_critical C lSpec.2.1 rSpec.1
      (fun i hi hi' => legal i (lSpec.1.trans hi) (hi'.trans_le rSpec.2.1))
      (fun h => parentL (Finset.mem_union_left _ h))
      (fun h => parentR (Finset.mem_union_right _ h)) parentW
    have hroot : grandchild d (treeRoot h) ∈ (C u).black ∪ (C u).white :=
      hu (Finset.mem_map_of_mem _ (by
        generalize d.2 = x
        cases x
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨i, hli, hir, hi⟩ := ih (fun i => bwProject (grandchild d) (C i)) l r
      (hl d hld) (hr d hrd)
      (fun i hi hi' => bwProject_legal _ (grandchild_pred d)
        (legal i (lSpec.1.trans hi) (hi'.trans_le rSpec.2.1)))
      ⟨u, hlu, hur, by simpa [bwProject] using hroot⟩
    have hil : l < i := by
      by_contra! h
      have he : i = l := by omega
      rw [he, hl d hld] at hi
      simp [BWConfig.space] at hi
    have hir' : i < r := by
      by_contra! h
      have he : i = r := by omega
      rw [he, hr d hrd] at hi
      simp [BWConfig.space] at hi
    by_cases he : i ≤ w
    · exact lSpec.2.2.2 i hil he ⟨d, hi⟩
    · exact rSpec.2.2.2 i (by omega) hir' ⟨d, hi⟩

/-- The black–white space of a complete binary tree grows at least as half its height. -/
theorem completeBinTree_bw_space_lower (h : ℕ)
    (P : BWPebbling (completeBinTree h) (treeRoot h)) :
    h / 2 + 1 ≤ P.maxPebbles BWConfig.space := by
  let C (i : ℕ) := if hi : i ≤ P.steps then P.atTime ⟨i, by omega⟩ else ⟨∅, ∅⟩
  have hlast : C P.steps = ⟨{treeRoot h}, ∅⟩ := by
    dsimp only [C]
    rw [dite_eq_left le_rfl]
    exact P.last
  obtain ⟨i, _, hi, hs⟩ := tree_visit_space h C 0 (P.steps + 1)
    (by simpa [C] using P.first) (by simp [C]) (by
      intro i _ hi
      by_cases ht : i < P.steps
      · exact Or.inl (by simpa [C, show i ≤ P.steps by omega, show i + 1 ≤ P.steps by omega]
          using (P.legal ⟨i, ht⟩))
      · have he : i = P.steps := by omega
        subst i
        rw [hlast]
        simp only [C, show ¬ P.steps + 1 ≤ P.steps by omega, dite_false]
        exact Or.inl (by simpa using (BWMove.removeBlack (G := completeBinTree h)
          (⟨{treeRoot h}, ∅⟩ : BWConfig _) (treeRoot h) (Finset.mem_singleton_self _))))
    ⟨P.steps, Nat.zero_le _, by omega, by simp [hlast]⟩
  by_cases ht : i ≤ P.steps
  · simp only [C, dite_eq_left ht] at hs
    exact hs.trans (P.space_at BWConfig.space ⟨i, by omega⟩)
  · simp [C, ht, BWConfig.space] at hs

end VisitingTrees

section LinearPrograms

variable {F B : Type} [Field F] [DecidableEq B] {m T W : ℕ}

/-- Every square submatrix induces an injective linear map. -/
def HasNonsingularMinors (A : Fin m → Fin m → F) : Prop :=
  ∀ (r : ℕ) (row col : Fin r ↪ Fin m),
    Function.Injective (fun z : Fin r → F => fun i => ∑ j, A (row i) (col j) * z j)

private def queried (P : MultiOutputBP (Fin m) B (Fin m) B T W) (x : Fin m → B)
    (a : ℕ) (s : Fin W) : ℕ → Finset (Fin m)
  | 0 => ∅
  | k + 1 =>
    if h : a + k < T then
      insert (P.query ⟨a + k, h⟩ (P.runFrom x a k s).1) (queried P x a s k)
    else queried P x a s k

private theorem queried_card (P : MultiOutputBP (Fin m) B (Fin m) B T W) (x : Fin m → B)
    (a : ℕ) (s : Fin W) (k : ℕ) : (queried P x a s k).card ≤ k := by
  induction k with
  | zero => simp [queried]
  | succ k ih =>
    rw [queried]
    split
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
    · exact ih.trans (Nat.le_succ _)

private theorem queried_congr (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (x y : Fin m → B) (a : ℕ) (s : Fin W) (k : ℕ)
    (agree : ∀ i ∈ queried P x a s k, x i = y i) :
    queried P x a s k = queried P y a s k ∧ P.runFrom x a k s = P.runFrom y a k s := by
  induction k with
  | zero => simp [queried, MultiOutputBP.runFrom]
  | succ k ih =>
    have sub : queried P x a s k ⊆ queried P x a s (k + 1) := by
      rw [queried]
      split
      · exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    obtain ⟨hq, hr⟩ := ih (fun i hi => agree i (sub hi))
    by_cases ht : a + k < T
    · have he := agree (P.query ⟨a + k, ht⟩ (P.runFrom x a k s).1)
        (by simp [queried, ht])
      simp only [queried, dite_eq_left ht, MultiOutputBP.runFrom, MultiOutputBP.tick, ← hr, ← hq, he]
      exact ⟨trivial, trivial⟩
    · simp [queried, ht, hq, MultiOutputBP.runFrom, MultiOutputBP.tick, hr]

/-- Graph of the linear map, with field symbols encoded through an equivalence. -/
noncomputable def linearProgramTruth (A : Fin m → Fin m → F) (e : F ≃ B)
    (x : Fin m → B) : Finset (Fin m × B) :=
  Finset.univ.image fun i => (i, e (∑ j, A i j * e.symm (x j)))

private theorem mem_linearProgramTruth {A : Fin m → Fin m → F} {e : F ≃ B}
    {x : Fin m → B} {i : Fin m} {v : B} :
    (i, v) ∈ linearProgramTruth A e x ↔ v = e (∑ j, A i j * e.symm (x j)) := by
  simp [linearProgramTruth, eq_comm]

private theorem linearProgramTruth_card (A : Fin m → Fin m → F) (e : F ≃ B)
    (x : Fin m → B) : (linearProgramTruth A e x).card = m := by
  unfold linearProgramTruth
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

private def selectIndices {r : ℕ} (s : Finset (Fin m)) (hs : r ≤ s.card) : Fin r ↪ Fin m where
  toFun i := (s.orderIsoOfFin rfl (Fin.castLE hs i)).val
  inj' := by
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val ((s.orderIsoOfFin rfl).injective (Subtype.ext hij)))

private theorem selectIndices_mem {r : ℕ} (s : Finset (Fin m)) (hs : r ≤ s.card) (i : Fin r) :
    selectIndices s hs i ∈ s := (s.orderIsoOfFin rfl (Fin.castLE hs i)).property

private noncomputable def overwrite {r : ℕ} (col : Fin r ↪ Fin m) (x : Fin m → B)
    (z : Fin r → B) (j : Fin m) : B :=
  open Classical in if h : ∃ l, col l = j then z h.choose else x j

omit [DecidableEq B] in
private theorem overwrite_at {r : ℕ} (col : Fin r ↪ Fin m) (x : Fin m → B)
    (z : Fin r → B) (l : Fin r) : overwrite col x z (col l) = z l := by
  let h : ∃ u, col u = col l := ⟨l, rfl⟩
  rw [overwrite, dite_eq_left h, col.injective h.choose_spec]

variable [Fintype B]

/-- An adaptive epoch admits at most |B|^(m-r) successful inputs. Overwriting r
unread columns preserves the transcript, and the emitted rows recover their
original values by nonsingularity. -/
theorem linearProgram_epoch_bound (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (A : Fin m → Fin m → F) (hA : HasNonsingularMinors A) (e : F ≃ B)
    (a k r : ℕ) (s : Fin W) (hkr : k + r ≤ m) :
    ((Finset.univ : Finset (Fin m → B)).filter (fun x =>
      r ≤ (P.runFrom x a k s).2.card ∧
      (P.runFrom x a k s).2 ⊆ linearProgramTruth A e x)).card ≤ Fintype.card B ^ (m - r) := by
  classical
  let G : Finset (Fin m → B) := Finset.univ.filter fun x =>
    r ≤ (P.runFrom x a k s).2.card ∧ (P.runFrom x a k s).2 ⊆ linearProgramTruth A e x
  change G.card ≤ _
  let col (x : Fin m → B) := selectIndices (r := r) (queried P x a s k)ᶜ (by
    rw [Finset.card_compl, Fintype.card_fin]
    have := queried_card P x a s k
    omega)
  have subset (x : G) : (P.runFrom x.val a k s).2 ⊆ linearProgramTruth A e x.val :=
    (Finset.mem_filter.mp x.property).2.2
  have enough (x : G) : r ≤ ((P.runFrom x.val a k s).2.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    · exact (Finset.mem_filter.mp x.property).2.1
    · rintro ⟨i, v⟩ hv ⟨j, u⟩ hu (he : i = j)
      subst j
      exact congrArg (Prod.mk i)
        ((mem_linearProgramTruth.mp (subset x hv)).trans (mem_linearProgramTruth.mp (subset x hu)).symm)
  let pack (xz : G × (Fin r → B)) := overwrite (col xz.1.val) xz.1.val xz.2
  have track (x : G) (z : Fin r → B) :
      queried P x.val a s k = queried P (pack (x, z)) a s k ∧
      P.runFrom x.val a k s = P.runFrom (pack (x, z)) a k s := by
    apply queried_congr
    intro i hi
    have hn : ¬ ∃ l, col x.val l = i := by
      rintro ⟨l, hl⟩
      have hmem : col x.val l ∈ (queried P x.val a s k)ᶜ := selectIndices_mem _ _ l
      exact Finset.mem_compl.mp hmem (hl.symm ▸ hi)
    simp [pack, overwrite, hn]
  have inj : Function.Injective pack := by
    rintro ⟨x, z⟩ ⟨y, w⟩ he
    have hx := track x z
    have hy := track y w
    rw [he] at hx
    have hq := hx.1.trans hy.1.symm
    have hout := congrArg Prod.snd (hx.2.trans hy.2.symm)
    have hc : col x.val = col y.val := by
      have equal {U V : Finset (Fin m)} (he : U = V) (hU : r ≤ U.card) (hV : r ≤ V.card) :
          selectIndices U hU = selectIndices V hV := by subst V; rfl
      exact equal (congrArg (fun t : Finset (Fin m) => tᶜ) hq) _ _
    have he' : overwrite (col x.val) x.val z = overwrite (col y.val) y.val w := he
    have sameOff (i : Fin m) (hi : i ∉ Finset.univ.map (col x.val)) : x.val i = y.val i := by
      have hn : ¬ ∃ l, col x.val l = i := by simpa [Finset.mem_map] using hi
      simpa only [← hc, overwrite, dite_eq_right hn] using congrFun he' i
    let rows := selectIndices ((P.runFrom x.val a k s).2.image Prod.fst) (enough x)
    have hs : (fun i => ∑ j, A (rows i) (col x.val j) * e.symm (x.val (col x.val j))) =
        (fun i => ∑ j, A (rows i) (col x.val j) * e.symm (y.val (col x.val j))) := by
      funext i
      obtain ⟨⟨j, v⟩, hj, (heq : j = rows i)⟩ :=
        Finset.mem_image.mp (selectIndices_mem _ (enough x) i)
      subst j
      have hv := mem_linearProgramTruth.mp (subset x hj)
      have hw := mem_linearProgramTruth.mp (subset y (hout ▸ hj))
      have hsum := e.injective (hv.symm.trans hw)
      let J : Finset (Fin m) := Finset.univ.map (col x.val)
      have splitSum (z : Fin m → B) :
          (∑ j ∈ J, A (rows i) j * e.symm (z j)) +
            (∑ j ∈ Jᶜ, A (rows i) j * e.symm (z j)) = ∑ j, A (rows i) j * e.symm (z j) :=
        Finset.sum_add_sum_compl J _
      have same : (∑ j ∈ Jᶜ, A (rows i) j * e.symm (x.val j)) =
          ∑ j ∈ Jᶜ, A (rows i) j * e.symm (y.val j) :=
        Finset.sum_congr rfl (fun j hj => by rw [sameOff j (Finset.mem_compl.mp hj)])
      rw [← splitSum x.val, ← splitSum y.val, same] at hsum
      simpa [J, Finset.sum_map] using add_right_cancel hsum
    have original := hA r rows (col x.val) hs
    have hxy : x = y := by
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ Finset.univ.map (col x.val)
      · obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hi
        exact e.symm.injective (congrFun original l)
      · exact sameOff i hi
    have hzw : z = w := by
      funext l
      rw [← hc] at he'
      simpa only [overwrite_at] using congrFun he' (col x.val l)
    exact Prod.ext hxy hzw
  have hcard := Fintype.card_le_of_injective pack inj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hcard
  have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨e 0⟩
  have hm : Fintype.card B ^ m = Fintype.card B ^ (m - r) * Fintype.card B ^ r := by
    rw [← pow_add, show m - r + r = m by omega]
  rw [hm] at hcard
  exact Nat.le_of_mul_le_mul_right hcard (pow_pos hpos _)

/-- The short-epoch bound for every output threshold, including thresholds
larger than the number of inputs the epoch leaves unread. -/
theorem linearProgram_epoch_bound_min (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (A : Fin m → Fin m → F) (hA : HasNonsingularMinors A) (e : F ≃ B)
    (a k r : ℕ) (s : Fin W) (hk : k ≤ m) :
    ((Finset.univ : Finset (Fin m → B)).filter (fun x =>
      r ≤ (P.runFrom x a k s).2.card ∧
      (P.runFrom x a k s).2 ⊆ linearProgramTruth A e x)).card ≤
      Fintype.card B ^ (m - min r (m - k)) := by
  classical
  refine (Finset.card_le_card ?_).trans
    (linearProgram_epoch_bound P A hA e a k (min r (m - k)) s (by omega))
  intro x hx
  obtain ⟨hu, hr, hs⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hu, (min_le_left _ _).trans hr, hs⟩

/-- Exact unrestricted time–width lower bound for equally sized epochs. -/
theorem linearProgram_time_width (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (A : Fin m → Fin m → F) (hA : HasNonsingularMinors A) (e : F ≃ B)
    (q k r : ℕ) (hT : T = q * k) (hr : 0 < r) (hm : q * (r - 1) < m)
    (hkr : k + r ≤ m) (correct : ∀ x, P.outputs x = linearProgramTruth A e x) :
    Fintype.card B ^ r ≤ q * W := by
  classical
  have h := epoch_counting_floor P Finset.univ (linearProgramTruth A e) q k r m
    (Fintype.card B ^ (m - r)) hT hr hm
    (fun x _ => ⟨correct x, (linearProgramTruth_card A e x).ge⟩)
    (fun j s => linearProgram_epoch_bound P A hA e (j.val * k) k r s hkr)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨e 0⟩
  have he : Fintype.card B ^ m = Fintype.card B ^ r * Fintype.card B ^ (m - r) := by
    rw [← pow_add, show r + (m - r) = m by omega]
  rw [he] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos hpos _)

private def padProgram {L : ℕ} (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (defaultQuery : Fin m) : MultiOutputBP (Fin m) B (Fin m) B L W where
  start := P.start
  query i s := if h : i.val < T then P.query ⟨i.val, h⟩ s else defaultQuery
  next i s x := if h : i.val < T then P.next ⟨i.val, h⟩ s x else s
  emit i s x := if h : i.val < T then P.emit ⟨i.val, h⟩ s x else ∅

omit [Fintype B] in
private theorem padProgram_outputs {L : ℕ} (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (defaultQuery : Fin m) (hTL : T ≤ L) (x : Fin m → B) :
    (padProgram (L := L) P defaultQuery).outputs x = P.outputs x := by
  let Q := padProgram (L := L) P defaultQuery
  have tick (a : ℕ) (s : Fin W) : Q.tick x a s = P.tick x a s := by
    by_cases ht : a < T
    · simp [Q, MultiOutputBP.tick, padProgram, ht, ht.trans_le hTL]
    · by_cases hl : a < L <;> simp [Q, MultiOutputBP.tick, padProgram, ht, hl]
  have run (j : ℕ) : Q.runFrom x 0 j Q.start = P.runFrom x 0 j P.start := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [MultiOutputBP.runFrom, ih, tick]
  have rest (j : ℕ) (s : Fin W) : P.runFrom x T j s = (s, ∅) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp [MultiOutputBP.runFrom, ih, MultiOutputBP.tick, show ¬ T + j < T by omega]
  change (Q.runFrom x 0 L Q.start).2 = _
  rw [run, show L = T + (L - T) by omega, P.runFrom_add]
  simp [rest, MultiOutputBP.outputs]

/-- Arbitrary runtimes can use a final partial epoch, by padding the program. -/
theorem linearProgram_time_width_padded (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (A : Fin m → Fin m → F) (hA : HasNonsingularMinors A) (e : F ≃ B)
    (q k r : ℕ) (hT : T ≤ q * k) (hr : 0 < r) (hm : q * (r - 1) < m)
    (hkr : k + r ≤ m) (correct : ∀ x, P.outputs x = linearProgramTruth A e x) :
    Fintype.card B ^ r ≤ q * W :=
  linearProgram_time_width (padProgram P ⟨0, by omega⟩) A hA e q k r rfl hr hm hkr
    (fun x => (padProgram_outputs P _ hT x).trans (correct x))

omit [Fintype B] in
private theorem linearProgram_query_lower (P : MultiOutputBP (Fin m) B (Fin m) B T W)
    (A : Fin m → Fin m → F) (hA : HasNonsingularMinors A) (e : F ≃ B)
    (hm : 0 < m) (correct : ∀ x, P.outputs x = linearProgramTruth A e x) : m ≤ T := by
  classical
  by_contra! h
  let x : Fin m → B := fun _ => e 0
  let Q := queried P x 0 P.start T
  have hn : Q ≠ Finset.univ := by
    intro he
    have hc := queried_card P x 0 P.start T
    change Q.card ≤ T at hc
    rw [he, Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨j, _, hj⟩ := Finset.not_subset.mp
    (show ¬ (Finset.univ : Finset (Fin m)) ⊆ Q from fun hs => hn (Finset.Subset.antisymm (Finset.subset_univ Q) hs))
  let y : Fin m → B := Function.update x j (e 1)
  have hy : P.outputs x = P.outputs y := congrArg Prod.snd
    (queried_congr P x y 0 P.start T (fun i hi => by
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [y, hne])).2
  have eqTruth := (correct x).symm.trans (hy.trans (correct y))
  let i : Fin m := ⟨0, hm⟩
  have hmem : (i, e 0) ∈ linearProgramTruth A e y := by
    rw [← eqTruth, mem_linearProgramTruth]
    simp [x]
  have hs := e.injective (mem_linearProgramTruth.mp hmem)
  have hsum : (∑ l, A i l * e.symm (y l)) = A i j := by
    rw [Finset.sum_eq_single j]
    · simp [y]
    · intro l _ hl
      simp [y, hl, x]
    · simp
  rw [hsum] at hs
  let row : Fin 1 ↪ Fin m := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩
  let col : Fin 1 ↪ Fin m := ⟨fun _ => j, fun _ _ _ => Subsingleton.elim ..⟩
  have collapse : (fun l : Fin 1 => ∑ k : Fin 1, A (row l) (col k) * (0 : F)) =
      (fun l : Fin 1 => ∑ k : Fin 1, A (row l) (col k) * (1 : F)) := by
    funext l
    simp only [Fin.sum_univ_one, row, col, mul_zero, mul_one]
    exact hs
  exact zero_ne_one (congrFun (hA 1 row col collapse) 0)

/-- Grigoriev's quadratic time–space floor for unrestricted adaptive programs.
The logarithms are base two, and alphabet size is measured in whole bits. -/
theorem linearProgram_time_space {S : ℕ} (P : MultiOutputBP (Fin m) B (Fin m) B T (2 ^ S))
    (A : Fin m → Fin m → F) (hA : HasNonsingularMinors A) (e : F ≃ B)
    (hm : 2 ≤ m) (correct : ∀ x, P.outputs x = linearProgramTruth A e x) :
    m * m * (Fintype.card B).log2 ≤ 6 * T * (S + (T + 1).log2 + 1) := by
  let k := m / 2
  have hk : 0 < k := by dsimp [k]; omega
  have htime := linearProgram_query_lower P A hA e (by omega) correct
  let q := T / k + 1
  have hdiv : T / k * k ≤ T := Nat.div_mul_le_self _ _
  have hqk : T < q * k := by
    dsimp [q]
    rw [Nat.add_mul, one_mul]
    have he := Nat.mod_add_div' T k
    have ht := Nat.mod_lt T hk
    omega
  have hq : 2 ≤ q := by
    have : 1 ≤ T / k := (Nat.le_div_iff_mul_le hk).mpr (by dsimp [k]; omega)
    dsimp [q]
    omega
  let r := (m - 1) / q + 1
  have hr : 0 < r := Nat.succ_pos _
  have hqr : q * (r - 1) < m := by
    dsimp [r]
    exact ((by simpa [Nat.mul_comm] using Nat.div_mul_le_self (m - 1) q : q * ((m - 1) / q) ≤ m - 1)).trans_lt (by omega)
  have hmr : m ≤ q * r := by
    have he := Nat.mod_add_div (m - 1) q
    have ht := Nat.mod_lt (m - 1) (show 0 < q by omega)
    dsimp [r]
    rw [Nat.mul_add, mul_one]
    omega
  have hkr : k + r ≤ m := by
    have hle : (m - 1) / q ≤ (m - 1) / 2 := Nat.div_le_div_left hq (by decide)
    dsimp [k, r]
    omega
  have bound := linearProgram_time_width_padded P A hA e q k r hqk.le hr hqr hkr correct
  have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨e 0⟩
  have bits : r * (Fintype.card B).log2 ≤ S + (T + 1).log2 + 1 := by
    have hlow : 2 ^ (r * (Fintype.card B).log2) ≤ Fintype.card B ^ r := by
      rw [Nat.mul_comm r, pow_mul]
      exact Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt hpos)) _
    have hqT : q ≤ T + 1 := Nat.succ_le_succ (Nat.div_le_self _ _)
    have upper : q * 2 ^ S < 2 ^ (S + (T + 1).log2 + 1) := by
      rw [show S + (T + 1).log2 + 1 = ((T + 1).log2 + 1) + S by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (hqT.trans_lt Nat.lt_log2_self) (Nat.two_pow_pos _)
    have hb := (hlow.trans bound).trans_lt upper
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hb
    omega
  have hk' : m ≤ 3 * k := by dsimp [k]; omega
  have hqk' : q * k ≤ 2 * T := by
    dsimp [q]
    rw [Nat.add_mul, one_mul]
    have : k ≤ T := by dsimp [k]; omega
    omega
  have size : m * m ≤ 6 * T * r := calc
    _ ≤ (3 * k) * (q * r) := Nat.mul_le_mul hk' hmr
    _ = 3 * (q * k) * r := by ring
    _ ≤ 3 * (2 * T) * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 3 hqk')
    _ = 6 * T * r := by ring
  calc
    _ ≤ (6 * T * r) * (Fintype.card B).log2 := Nat.mul_le_mul_right _ size
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (6 * T) bits

end LinearPrograms

section CauchyPrograms

open Polynomial

variable {F : Type} [Field F] {m : ℕ}

/-- Cauchy matrix with row parameters a and column parameters b. -/
def cauchyCoefficients (a b : Fin m → F) (i j : Fin m) : F := (a i + b j)⁻¹

/-- Clearing denominators gives a polynomial of degree less than the number of
selected rows. Evaluating the zero polynomial at each pole isolates a coefficient. -/
theorem cauchyCoefficients_nonsingular (a b : Fin m → F)
    (ha : Function.Injective a) (hb : Function.Injective b) (hne : ∀ i j, a i + b j ≠ 0) :
    HasNonsingularMinors (cauchyCoefficients a b) := by
  classical
  intro r row col x y he
  let d (j : Fin r) := x j - y j
  let f (j : Fin r) : F[X] := X + C (b (col j))
  let p : F[X] := ∑ j, C (d j) * ∏ l ∈ Finset.univ.erase j, f l
  have hzero (i : Fin r) : ∑ j, (a (row i) + b (col j))⁻¹ * d j = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact congrFun he i
  have hroot (i : Fin r) : p.eval (a (row i)) = 0 := by
    let D := ∏ j : Fin r, (a (row i) + b (col j))
    calc
      _ = ∑ j : Fin r, d j * ∏ l ∈ Finset.univ.erase j, (a (row i) + b (col l)) := by
        simp [p, f, Polynomial.eval_finsetSum, Polynomial.eval_prod]
      _ = ∑ j : Fin r, ((a (row i) + b (col j))⁻¹ * d j) * D := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [D]
        have hD := Finset.prod_erase_mul Finset.univ
          (fun l : Fin r => a (row i) + b (col l)) (Finset.mem_univ j)
        rw [← hD]
        symm
        calc
          _ = ((a (row i) + b (col j))⁻¹ * (a (row i) + b (col j))) *
              (d j * ∏ l ∈ Finset.univ.erase j, (a (row i) + b (col l))) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (hne _ _), one_mul]
      _ = 0 := by rw [← Finset.sum_mul, hzero, zero_mul]
  have hp : p = 0 := by
    by_cases hr : r = 0
    · subst r
      simp [p]
    by_contra hp
    have hd : p.natDegree ≤ r - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      apply (Polynomial.natDegree_mul_le ..).trans
      simp only [Polynomial.natDegree_C, zero_add]
      apply (Polynomial.natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _l ∈ Finset.univ.erase j, 1 := by
          apply Finset.sum_le_sum
          intro l _
          exact (Polynomial.natDegree_add_le ..).trans (by simp)
        _ = r - 1 := by simp [Finset.card_erase_of_mem]
    have hcard := Polynomial.card_le_degree_of_subset_roots (p := p)
      (Z := Finset.univ.image (a ∘ row)) (by
        intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show v ∈ Finset.univ.image (a ∘ row) from hv)
        exact (Polynomial.mem_roots hp).mpr (hroot i))
    rw [Finset.card_image_of_injective _ (ha.comp row.injective), Finset.card_univ,
      Fintype.card_fin] at hcard
    omega
  funext j
  have hn (l : Fin r) (hl : l ≠ j) : -b (col j) + b (col l) ≠ 0 := by
    intro hz
    have he : b (col l) = b (col j) := by linear_combination hz
    exact hl (col.injective (hb he))
  have evalTerm (l : Fin r) (hl : l ≠ j) :
      d l * (∏ k ∈ Finset.univ.erase l, (-b (col j) + b (col k))) = 0 := by
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hl, Finset.mem_univ j⟩)
      (neg_add_cancel _), mul_zero]
  have ev : p.eval (-b (col j)) = d j *
      ∏ l ∈ Finset.univ.erase j, (-b (col j) + b (col l)) := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, f, Polynomial.eval_add, Polynomial.eval_X]
    exact Finset.sum_eq_single j (fun l _ hl => evalTerm l hl) (by simp)
  rw [hp, Polynomial.eval_zero] at ev
  exact sub_eq_zero.mp ((mul_eq_zero.mp ev.symm).resolve_right
    (Finset.prod_ne_zero_iff.mpr (fun l hl => hn l (Finset.mem_erase.mp hl).1)))

end CauchyPrograms

section CurvePrograms

open Secp256k1

private theorem secp_sum_scalar {m : ℕ} (a : Fin m → ZMod n) (x : Fin m → Subgroup) :
    scalarEquiv (∑ j, a j * scalarEquiv.symm (x j)) = ∑ j, a j • x j := by
  change (∑ j, a j * scalarEquiv.symm (x j)) • gen = _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul]
  exact congrArg (fun p : Subgroup => a j • p) (scalarEquiv.apply_symm_apply (x j))

private theorem secp_program_truth {m : ℕ} (A : Fin m → Fin m → ZMod n)
    (x : Fin m → Subgroup) :
    linearProgramTruth A scalarEquiv x =
      Finset.univ.image (fun i => (i, ∑ j, A i j • x j)) := by
  unfold linearProgramTruth
  congr 1
  funext i
  exact congrArg (Prod.mk i) (secp_sum_scalar (A i) x)

/-- The unrestricted epoch lower bound for prime-order secp256k1 subgroup inputs
and outputs. The program may query and emit arbitrary subgroup points. -/
theorem secp256k1_cauchy_time_width {m T W : ℕ}
    (P : MultiOutputBP (Fin m) Subgroup (Fin m) Subgroup T W)
    (a b : Fin m → ZMod n) (ha : Function.Injective a) (hb : Function.Injective b)
    (hne : ∀ i j, a i + b j ≠ 0) (q k r : ℕ)
    (hT : T = q * k) (hr : 0 < r) (hm : q * (r - 1) < m) (hkr : k + r ≤ m)
    (correct : ∀ x, P.outputs x =
      Finset.univ.image fun i => (i, ∑ j, cauchyCoefficients a b i j • x j)) :
    n ^ r ≤ q * W := by
  rw [← card_subgroup]
  exact linearProgram_time_width P _ (cauchyCoefficients_nonsingular a b ha hb hne)
    scalarEquiv q k r hT hr hm hkr (fun x => (correct x).trans (secp_program_truth _ x).symm)

/-- Valid compressed encodings of points in the prime-order subgroup. -/
noncomputable abbrev CompressedSubgroup :=
  Set.range AC0ECBridge.encodeCompressedSecpPoint

noncomputable def compressedSubgroupEquiv : Subgroup ≃ CompressedSubgroup :=
  Equiv.ofInjective _ AC0ECBridge.encodeCompressedSecpPoint_injective

open Classical in
noncomputable instance : Fintype CompressedSubgroup :=
  Fintype.ofEquiv Subgroup compressedSubgroupEquiv

/-- The quadratic floor for compressed secp256k1 Cauchy combinations, with
consecutive row parameters 0 through m-1 and column parameters 1 through m. -/
theorem secp256k1_compressed_cauchy_time_space {m T S : ℕ}
    (P : MultiOutputBP (Fin m) CompressedSubgroup (Fin m) CompressedSubgroup T (2 ^ S))
    (hm : 2 ≤ m) (hm' : m ≤ 2 ^ 120)
    (correct : ∀ x, P.outputs x = Finset.univ.image fun i =>
      (i, compressedSubgroupEquiv (∑ j, cauchyCoefficients
        (fun i : Fin m => (i.val : ZMod n)) (fun j : Fin m => ((j.val + 1 : ℕ) : ZMod n))
        i j • compressedSubgroupEquiv.symm (x j)))) :
    m * m * 255 ≤ 6 * T * (S + (T + 1).log2 + 1) := by
  let a (i : Fin m) : ZMod n := i.val
  let b (j : Fin m) : ZMod n := (j.val + 1 : ℕ)
  have size : 2 * m < n := by
    have h : 2 * 2 ^ 120 < n := by decide
    exact (Nat.mul_le_mul_left 2 hm').trans_lt h
  have ha : Function.Injective a := by
    intro i j h
    have eq := congrArg ZMod.val h
    change (i.val : ZMod n).val = (j.val : ZMod n).val at eq
    rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega),
      ZMod.val_natCast_of_lt (by have := j.isLt; omega)] at eq
    exact Fin.ext eq
  have hb : Function.Injective b := by
    intro i j h
    have eq := congrArg ZMod.val h
    change ((i.val + 1 : ℕ) : ZMod n).val = ((j.val + 1 : ℕ) : ZMod n).val at eq
    rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega),
      ZMod.val_natCast_of_lt (by have := j.isLt; omega)] at eq
    exact Fin.ext (by omega)
  have hne (i j : Fin m) : a i + b j ≠ 0 := by
    intro hz
    have eq := congrArg ZMod.val hz
    change ((i.val : ZMod n) + ((j.val + 1 : ℕ) : ZMod n)).val = (0 : ZMod n).val at eq
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by have := i.isLt; have := j.isLt; omega),
      ZMod.val_zero] at eq
    omega
  let enc := scalarEquiv.trans compressedSubgroupEquiv
  have hcorrect (x : Fin m → CompressedSubgroup) :
      P.outputs x = linearProgramTruth (cauchyCoefficients a b) enc x := by
    rw [correct]
    unfold linearProgramTruth
    congr 1
    funext i
    exact congrArg (fun p : Subgroup => (i, compressedSubgroupEquiv p))
      (secp_sum_scalar (cauchyCoefficients a b i) (fun j => compressedSubgroupEquiv.symm (x j))).symm
  have bound := linearProgram_time_space P _ (cauchyCoefficients_nonsingular a b ha hb hne)
    enc hm hcorrect
  have hcard : Fintype.card CompressedSubgroup = n :=
    (Fintype.card_congr compressedSubgroupEquiv.symm).trans card_subgroup
  rw [hcard, show n.log2 = 255 by decide] at bound
  exact bound

end CurvePrograms

section SparsePebbling

/-- Disjoint ordered blocks. Each vertex depends only on earlier vertices in
its own block. -/
def orderedBlocksDAG (b w : ℕ) : PebbleDAG (Fin b × Fin w) where
  pred v := ((completeOrderDAG w).pred v.2).map
    ⟨fun j => (v.1, j), fun _ _ h => congrArg Prod.snd h⟩
  rank v := v.2.val
  rank_lt := by
    intro u v hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hu
    exact (completeOrderDAG w).rank_lt hj

theorem orderedBlocksDAG_indegree (b w : ℕ) (v : Fin b × Fin w) :
    ((orderedBlocksDAG b w).pred v).card ≤ w - 1 := by
  unfold orderedBlocksDAG completeOrderDAG
  simp only [Finset.card_map]
  have hn : v.2 ∉ (Finset.univ : Finset (Fin w)).filter (· < v.2) := by simp
  have hs : insert v.2 (Finset.univ.filter (· < v.2)) ⊆ Finset.univ := Finset.subset_univ _
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hn, Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem orderedBlocksDAG_depthRobust (b w e d : ℕ)
    (h : e < b * (w - d + 1)) (hd : d ≤ w) :
    DepthRobust (orderedBlocksDAG b w) e d := by
  classical
  intro U hU
  let row (i : Fin b) := Finset.univ.filter fun j : Fin w => (i, j) ∈ U
  have small : ∃ i, (row i).card ≤ w - d := by
    by_contra! no
    let pack (p : (i : Fin b) × row i) : U :=
      ⟨(p.1, p.2.val), (Finset.mem_filter.mp p.2.property).2⟩
    have injective : Function.Injective pack := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ he
      have hh := congrArg Subtype.val he
      obtain ⟨hi, hj⟩ := Prod.mk.inj hh
      dsimp only at hi hj
      subst i'
      have e' : j = j' := Subtype.ext hj
      subst j'
      rfl
    have hc := Fintype.card_le_of_injective pack injective
    simp only [Fintype.card_sigma, Fintype.card_coe] at hc
    have lower : b * (w - d + 1) ≤ ∑ i, (row i).card := by
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin b)))
        (f := fun _ => w - d + 1) (g := fun i => (row i).card) (fun i _ => by have := no i; omega))
    omega
  obtain ⟨i, hi⟩ := small
  obtain ⟨p, hp, untouched⟩ :=
    completeOrderDAG_depthRobust w (w - d) d (by omega) (row i) hi
  refine ⟨fun j => (i, p j), ?_, ?_⟩
  · intro j
    exact Finset.mem_map_of_mem _ (hp j)
  · intro j hj
    exact untouched j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- The ordered-block floor. Choosing d logarithmic in b gives logarithmic
indegree and a superlinear product in the vertex count 2 * b * d. -/
theorem orderedBlocksDAG_time_space (b d : ℕ) (hb : 0 < b) (hd : 0 < d)
    {C : Finset (Fin b × Fin (2 * d))}
    (P : Trace (BlackMove (orderedBlocksDAG b (2 * d))) ∅ C)
    (visits : ∀ v, ∃ t, v ∈ P.atTime t) :
    b * d * d ≤ 2 * (P.steps * P.maxPebbles Finset.card) := by
  have h : b * d - 1 < b * (2 * d - d + 1) := by
    have he : 2 * d - d + 1 = d + 1 := by omega
    rw [he, Nat.mul_succ]
    omega
  have hp : 0 < b * d := Nat.mul_pos hb hd
  have bound := depthRobust_time_space hd
    (orderedBlocksDAG_depthRobust b (2 * d) (b * d - 1) d h (by omega)) P visits
  rwa [Nat.sub_add_cancel (show 1 ≤ b * d by omega)] at bound

/-- On 2 * 2^d * d vertices these graphs have indegree at most 2*d and
a product lower bound of order N log N. -/
theorem logarithmicIndegree_time_space (d : ℕ) (hd : 0 < d)
    {C : Finset (Fin (2 ^ d) × Fin (2 * d))}
    (P : Trace (BlackMove (orderedBlocksDAG (2 ^ d) (2 * d))) ∅ C)
    (visits : ∀ v, ∃ t, v ∈ P.atTime t) :
    (∀ v, ((orderedBlocksDAG (2 ^ d) (2 * d)).pred v).card ≤ 2 * d) ∧
      Fintype.card (Fin (2 ^ d) × Fin (2 * d)) * d ≤
        4 * (P.steps * P.maxPebbles Finset.card) := by
  refine ⟨fun v => (orderedBlocksDAG_indegree _ _ v).trans (Nat.sub_le _ _), ?_⟩
  have h := Nat.mul_le_mul_left 2 (orderedBlocksDAG_time_space (2 ^ d) d (Nat.two_pow_pos _) hd P visits)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  linarith

/-- A single-sink, indegree-two family with a time–space floor of
N times (h + 1), where N is the triangular vertex count. -/
theorem pyramid_time_space (h : ℕ) (P : BlackPebbling (pyramid h) (pyramidRoot h)) :
    Fintype.card (PyramidVertex h) * (h + 1) ≤ P.steps * P.maxPebbles Finset.card := by
  have visit (i : ℕ) (hi : i ≤ h) (j : ℕ) (hj : j ≤ i) :
      ∃ t, pyramidAt h i j hi hj ∈ P.atTime t := by
    induction i generalizing j with
    | zero =>
      have he : j = 0 := by omega
      subst j
      exact ⟨Fin.last P.steps, by rw [P.last]; exact Finset.mem_singleton_self _⟩
    | succ i ih =>
      by_cases he : j ≤ i
      · apply P.visits_predecessors (ih (by omega) j he)
        simp only [pyramid, pyramidAt, dite_eq_left (show i < h by omega)]
        exact Finset.mem_insert_self _ _
      · have hj' : j = i + 1 := by omega
        subst j
        apply P.visits_predecessors (ih (by omega) i le_rfl)
        simp only [pyramid, pyramidAt, dite_eq_left (show i < h by omega)]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have time := P.card_le_steps_of_visits_all (by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp only at hj
    exact visit i (by omega) j (by omega))
  have space : h + 1 ≤ P.maxPebbles Finset.card :=
    pyramid_space_lower h _ P.blackReach (Finset.mem_singleton_self _)
  exact Nat.mul_le_mul time space

end SparsePebbling

end RhoFloor.PebblingSpaceTimeFloor
