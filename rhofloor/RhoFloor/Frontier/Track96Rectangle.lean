module

public import RhoFloor.Frontier.Track96Adversary

@[expose] public section
namespace RhoFloor.Track96

open Finset Track73

def smallLabels : Fin 7 → Finset (Fin 3) :=
  ![{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}]

def fours : Fin 4 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0,1,2),(0,3,4),(1,3,5),(0,5,6)]

theorem selected_pivots (j : Fin 4) :
    let p := fours j
    let s := smallLabels p.2.2
    s ∈ composite 3 ∧ ∃ i ∈ s, (∀ j ∈ s, i ≤ j) ∧
      smallLabels p.1 = {i} ∧ smallLabels p.2.1 = s.erase i := by
  decide +revert +kernel

variable {I J : Type}

def mixedGate (rows : J → Pin I × Pin I × Pin I)
    (x : (I → Bool) × (I → Bool) × (Pin I → Bool)) : (Pin I → Bool) × (J → Bool) :=
  (fun p => (x.1 p.1 && x.2.1 p.2) ^^ x.2.2 p,
   fun j => x.2.2 (rows j).1 ^^ x.2.2 (rows j).2.1 ^^ x.2.2 (rows j).2.2)

def window (l : Fin 7 → I) (r : Fin 11 → I) (j : Fin 5) (i : Fin 7) : Pin I :=
  (l i,r ⟨j.val+i.val,by omega⟩)

theorem rectangle_lift (rows : J → Pin I × Pin I × Pin I)
    (l : Fin 7 → I) (r : Fin 11 → I) (sel : Fin 5 × Fin 4 ↪ J)
    (hs : ∀ j, let p := fours j.2
      let z := window l r j.1
      rows (sel j) = (z p.1,z p.2.1,z p.2.2)) :
    Avoid (mixedGate rows) := by
  classical
  obtain ⟨y,hy⟩ := rectangle_hole
  let b := Function.extend sel y (fun _ => false)
  refine ⟨(fun _ => false,b),fun x h => ?_⟩
  have e (p : Pin I) : x.2.2 p = (x.1 p.1 && x.2.1 p.2) := by
    have he := congrFun (congrArg Prod.fst h) p
    change ((x.1 p.1 && x.2.1 p.2) ^^ x.2.2 p) = false at he
    generalize (x.1 p.1 && x.2.1 p.2) = u at *
    cases u <;> cases h' : x.2.2 p <;> simp_all
  apply hy (x.1 ∘ l,x.2.1 ∘ r)
  funext j
  have hk := congrFun (congrArg Prod.snd h) (sel j)
  have hb : b (sel j) = y j := sel.injective.extend_apply _ _ _
  change (mixedGate rows x).2 (sel j) = b (sel j) at hk
  rw [hb] at hk
  simp only [mixedGate,hs,e,window] at hk
  exact hk

theorem cyclic_window [AddCommGroup I] (l : I) (i : Fin 7) (j : Fin 5) :
    window (fun a => l + a.val • l) (fun a => l + a.val • l) j i =
      leaf (j.val • l) (l+i.val • l) := by
  simp only [window,leaf,add_smul]
  congr 1
  abel

noncomputable section
variable {k : ℕ} [AddCommGroup I]

def vertex (e : I ≃ ↥(labels k)) (s : Finset (Fin k)) :=
  if h : s ∈ labels k then e.symm ⟨s,h⟩ else 0

theorem vertex_label (e : I ≃ ↥(labels k)) (s : Finset (Fin k)) (h : s ∈ labels k) :
    (e (vertex e s)).val = s := by simp [vertex,h]

def pivotRows (e : I ≃ ↥(labels k)) (j : I × ↥(composite k)) :=
  let s := j.2.val
  let i := s.min' (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp j.2.property).1).1)
  (leaf j.1 (vertex e {i}),leaf j.1 (vertex e (s.erase i)),leaf j.1 (vertex e s))

theorem pivot_description (e : I ≃ ↥(labels k)) (j : I × ↥(composite k)) :
    let s := j.2.val
    let p := pivotRows e j
    ∃ i ∈ s, (e p.1.1).val = {i} ∧ (e p.2.1.1).val = s.erase i ∧ (e p.2.2.1).val = s ∧
      (∀ l ∈ s, i ≤ l) ∧ Line (codes e) p.1 p.2.1 p.2.2 := by
  intro s p
  obtain ⟨hs,hc⟩ := mem_filter.mp j.2.property
  let i := s.min' (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
  have hi : i ∈ s := s.min'_mem _
  have he : s.erase i ∈ labels k := by
    have h : 1 < s.card := hc
    exact mem_erase.mpr ⟨(card_pos.mp (by rw [card_erase_of_mem hi]; omega)).ne_empty,mem_univ _⟩
  have a : (e p.1.1).val = {i} := vertex_label e _ (by simp [labels])
  have b : (e p.2.1.1).val = s.erase i := vertex_label e _ he
  have c : (e p.2.2.1).val = s := vertex_label e _ hs
  refine ⟨i,hi,a,b,c,fun l hl => s.min'_le l hl,?_⟩
  apply make_line j.1 (codes e) p.1.1 p.2.1.1 p.2.2.1
  · intro eq
    rw [eq,b] at a
    exact (notMem_erase _ _) (a.symm ▸ mem_singleton_self i)
  · intro eq
    rw [eq,c] at b
    exact (notMem_erase _ _) (b ▸ hi)
  · intro eq
    rw [eq,a] at c
    have h : 1 < s.card := hc
    rw [← c,card_singleton] at h
    omega
  unfold codes
  rw [a,b,c,add_comm,add_comm (labelVec {i}),← add_assoc]
  exact pivot_line s i hi

theorem pivot_surjective (e : I ≃ ↥(labels k)) :
    Function.Surjective (fun x : Pin I → Bit => fun j =>
      let p := pivotRows e j
      x p.2.2 - x p.2.1 - x p.1) := by
  intro y
  let Y := fun t s => if h : s ∈ composite k then y (t,⟨s,h⟩) else 0
  refine ⟨fun p => solvePins (Y (shift p)) 0 (e p.1).val,?_⟩
  funext j
  obtain ⟨i,hi,a,b,c,lo,_⟩ := pivot_description e j
  have hs (u : I) : shift (leaf j.1 u) = j.1 := by simp [shift,leaf]
  have ha : shift (pivotRows e j).1 = j.1 := hs _
  have hb : shift (pivotRows e j).2.1 = j.1 := hs _
  have hc : shift (pivotRows e j).2.2 = j.1 := hs _
  dsimp only
  rw [ha,hb,hc,a,b,c]
  have h := (independent (Y j.1) 0).1 j.2.val j.2.property
  have hne : j.2.val.Nonempty := ⟨_,hi⟩
  have he : j.2.val.min' hne = i := le_antisymm (j.2.val.min'_le i hi) (lo _ (j.2.val.min'_mem _))
  rw [pivotCheck,dite_eq_left hne,he] at h
  exact h.trans (by simp [Y,j.2.property])

private theorem small_label_facts :
    (∀ i, (smallLabels i).Nonempty) ∧ (∀ i j, smallLabels i = smallLabels j → i = j) ∧
    ∀ i j, (fours i).2.2 = (fours j).2.2 → i = j := by
  decide +kernel

omit [AddCommGroup I] in
theorem consecutive_labels [Fintype I] (hk : 3 ≤ k) (hn : Fintype.card I = 2^k-1)
    (l : Fin 7 → I) (hl : Function.Injective l) :
    ∃ e : I ≃ ↥(labels k), ∀ i, (e (l i)).val = (smallLabels i).map (Fin.castLEEmb hk) := by
  obtain ⟨e⟩ := match_labels hn
  let g := fun i => (⟨(smallLabels i).map (Fin.castLEEmb hk),
    mem_erase.mpr ⟨((small_label_facts.1 i).map).ne_empty,mem_univ _⟩⟩ : ↥(labels k))
  have hg : Function.Injective g := fun _ _ h =>
    small_label_facts.2.1 _ _ (map_injective _ (congrArg Subtype.val h))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ l) g (e.injective.comp hl) hg
  exact ⟨e.trans σ,fun i => congrArg Subtype.val (hσ i)⟩

omit [AddCommGroup I] in
theorem selected_mem (hk : 3 ≤ k) (j : Fin 4) :
    (smallLabels (fours j).2.2).map (Fin.castLEEmb hk) ∈ composite k := by
  have h := (mem_filter.mp (selected_pivots j).1).2
  apply mem_filter.mpr
  exact ⟨mem_erase.mpr ⟨((small_label_facts.1 _).map).ne_empty,mem_univ _⟩,by rwa [card_map]⟩

theorem consecutive_row (hk : 3 ≤ k) (e : I ≃ ↥(labels k)) (l : Fin 7 → I)
    (he : ∀ i, (e (l i)).val = (smallLabels i).map (Fin.castLEEmb hk)) (t : I) (j : Fin 4) :
    let u := fours j
    pivotRows e (t,⟨_,selected_mem hk j⟩) =
      (leaf t (l u.1),leaf t (l u.2.1),leaf t (l u.2.2)) := by
  intro u
  let v := (t,(⟨_,selected_mem hk j⟩ : ↥(composite k)))
  let f := Fin.castLEEmb hk
  obtain ⟨_,i,hi,hle,h₁,h₂⟩ := selected_pivots j
  obtain ⟨b,hb,ha,hd,hc,low,_⟩ := pivot_description e v
  have eq : b = f i := by
    refine le_antisymm (low _ (mem_map.mpr ⟨i,hi,rfl⟩)) ?_
    obtain ⟨a,h',rfl⟩ := mem_map.mp hb
    exact hle a h'
  subst b
  have a : (pivotRows e v).1.1 = l u.1 := by
    apply e.injective
    apply Subtype.ext
    rw [ha,he,h₁,map_singleton]
  have b : (pivotRows e v).2.1.1 = l u.2.1 := by
    apply e.injective
    apply Subtype.ext
    rw [hd,he,h₂,map_erase]
  have c : (pivotRows e v).2.2.1 = l u.2.2 := e.injective (Subtype.ext (hc.trans (he _).symm))
  rw [← a,← b,← c]
  rfl

theorem independent_projection (hk : 3 ≤ k) (n : ℕ) [NeZero n] (hn : n = 2^k-1) :
    ∃ e : ZMod n ≃ ↥(labels k), Avoid (mixedGate (pivotRows e)) := by
  have hpow : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have nat_inj (a b : ℕ) (ha : a < n) (hb : b < n) (h : (a : ZMod n) = b) : a = b := by
    simpa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h
  let l := fun i : Fin 7 => (1 : ZMod n)+i.val • (1 : ZMod n)
  let r := fun i : Fin 11 => (1 : ZMod n)+i.val • (1 : ZMod n)
  have hl : Function.Injective l := by
    intro i j h
    exact Fin.ext (nat_inj _ _ (by omega) (by omega) (by simpa [l] using h))
  obtain ⟨e,he⟩ := consecutive_labels hk ((ZMod.card n).trans hn) l hl
  let sel := fun j : Fin 5 × Fin 4 =>
    (j.1.val • (1 : ZMod n),(⟨_,selected_mem hk j.2⟩ : ↥(composite k)))
  have hs : Function.Injective sel := by
    intro i j h
    have a := congrArg Prod.fst h
    have b := congrArg (fun x => x.2.val) h
    apply Prod.ext
    · exact Fin.ext (nat_inj _ _ (by omega) (by omega) (by simpa [sel] using a))
    exact small_label_facts.2.2 _ _ (small_label_facts.2.1 _ _ (map_injective _ b))
  refine ⟨e,rectangle_lift _ l r ⟨sel,hs⟩ ?_⟩
  intro j
  dsimp only [Function.Embedding.coeFn_mk,sel]
  rw [consecutive_row hk e l he]
  simp only [l,r,cyclic_window]
