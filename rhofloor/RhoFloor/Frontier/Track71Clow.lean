module

public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RhoFloor.Track71.MV
open Multiset
variable {V : Type} [LinearOrder V]

/-- A word stores the head once. The closing edge is implicit. -/
abbrev Clow (V : Type) := V × List V
abbrev Bag (V : Type) := Multiset (Clow V)
abbrev State (V : Type) := List V × Bag V

def word (c : Clow V) := c.1 :: c.2

def Above (x : V) (s : Multiset V) := ∀ y ∈ s, x < y

def Rooted (c : Clow V) := Above c.1 c.2

def verts (S : Bag V) := S.bind (fun c => (word c : Multiset V))

/-- Distinct heads impose a unique increasing order without carrying a sort. -/
def Valid (S : Bag V) := (S.map Prod.fst).Nodup ∧ ∀ c ∈ S, Rooted c

def visits (X : State V) := (X.1 : Multiset V) + verts X.2
def pack (h : V) (X : State V) : Bag V := (h,X.1) ::ₘ X.2

omit [LinearOrder V] in
@[simp] theorem verts_cons (c : Clow V) (S : Bag V) :
    verts (c ::ₘ S) = ↑(word c) + verts S := cons_bind _ _ _

omit [LinearOrder V] in
theorem verts_pack (h : V) (X : State V) :
    verts (pack h X) = h ::ₘ visits X := by
  rw [pack,verts_cons,visits]
  exact cons_add h (↑X.1) (verts X.2)

omit [LinearOrder V] in
theorem head_mem {c : Clow V} {S : Bag V} (hc : c ∈ S) : c.1 ∈ verts S :=
  mem_bind.mpr ⟨c,hc,mem_coe.mpr (List.mem_cons_self ..)⟩

theorem rooted_min {c : Clow V} (hr : Rooted c) {x : V} (hx : x ∈ word c) :
    c.1 ≤ x := by
  rcases List.mem_cons.mp hx with rfl|h
  · exact le_rfl
  · exact (hr _ (mem_coe.mpr h)).le

theorem valid_cons {c : Clow V} {S : Bag V} (h : Valid (c ::ₘ S)) :
    c.1 ∉ S.map Prod.fst ∧ Rooted c ∧ Valid S := by
  have hh := h.1
  rw [map_cons,nodup_cons] at hh
  exact ⟨hh.1,h.2 c (mem_cons_self ..),hh.2,fun d hd => h.2 d (mem_cons_of_mem hd)⟩

omit [LinearOrder V] in
theorem clean_heads {S : Bag V} (hc : (verts S).Nodup) : (S.map Prod.fst).Nodup := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons c S ih =>
    rw [verts_cons,nodup_add] at hc
    rw [map_cons,nodup_cons]
    refine ⟨?_,ih hc.2.1⟩
    intro hm
    obtain ⟨d,hd,he⟩ := mem_map.mp hm
    exact disjoint_left.mp hc.2.2 (mem_coe.mpr (List.mem_cons_self ..)) (he ▸ head_mem hd)

theorem valid_pack {h : V} {X : State V} (ha : Above h (visits X)) (hv : Valid X.2) :
    Valid (pack h X) := by
  constructor
  · rw [pack,map_cons,nodup_cons]
    refine ⟨?_,hv.1⟩
    intro hm
    obtain ⟨c,hc,he⟩ := mem_map.mp hm
    exact (ha _ (mem_add.mpr (.inr (head_mem hc)))).ne he.symm
  · intro c hc
    rcases mem_cons.mp hc with rfl|hc
    · exact fun _ hx => ha _ (mem_add.mpr (.inl hx))
    · exact hv.2 _ hc

theorem min_decomp {S : Bag V} (hv : Valid S) (hne : S ≠ 0) :
    ∃ h X, S = pack h X ∧ Above h (visits X) := by
  obtain ⟨⟨h,t⟩,hc,hm⟩ := exists_min_image Prod.fst hne
  obtain ⟨T,rfl⟩ := exists_cons_of_mem hc
  obtain ⟨hh,hr,hv'⟩ := valid_cons hv
  refine ⟨h,(t,T),rfl,?_⟩
  intro x hx
  rcases mem_add.mp hx with hx|hx
  · exact hr x hx
  obtain ⟨c,hc',hx⟩ := mem_bind.mp hx
  have hl : h < c.1 := (hm c (mem_cons_of_mem hc')).lt_of_ne
    (fun e => hh (mem_map.mpr ⟨c,hc',e.symm⟩))
  exact hl.trans_le (rooted_min (hv'.2 _ hc') (mem_coe.mp hx))

theorem pack_unique {h k : V} {X Y : State V} (hx : Above h (visits X))
    (hy : Above k (visits Y)) (e : pack h X = pack k Y) : h = k ∧ X = Y := by
  have ha : (h,X.1) ∈ pack k Y := e ▸ mem_cons_self ..
  have hb : (k,Y.1) ∈ pack h X := e.symm ▸ mem_cons_self ..
  rcases mem_cons.mp ha with he|he
  · obtain ⟨rfl,ht⟩ := Prod.mk.inj he
    rw [pack,pack,ht] at e
    exact ⟨rfl,Prod.ext ht ((cons_inj_right _).mp e)⟩
  · have hkh : k < h := hy _ (mem_add.mpr (.inr (head_mem he)))
    rcases mem_cons.mp hb with hb|hb
    · exact (hkh.ne (Prod.mk.inj hb).1).elim
    · exact (hkh.not_ge (hx _ (mem_add.mpr (.inr (head_mem hb)))).le).elim

omit [LinearOrder V] in
/-- Rotate at any specified member, including a meeting away from the minimum. -/
theorem rotate_to {x : V} {l : List V} (hx : x ∈ l) :
    ∃ t, l.IsRotated (x :: t) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  exact ⟨b ++ a,List.isRotated_append⟩

omit [LinearOrder V] in
theorem rotate_unique {x : V} {a b : List V} (hn : (x :: a).Nodup)
    (hr : (x :: a).IsRotated (x :: b)) : a = b := by
  obtain ⟨i,hi,he⟩ := List.isRotated_iff_mod.mp hr
  rcases hi.eq_or_lt with h|h
  · rw [h,List.rotate_length] at he
    exact (List.cons.inj he).2
  have hm := List.head?_rotate h
  rw [he,List.head?_cons,List.getElem?_eq_getElem h] at hm
  have hz : 0 = i := hn.getElem_inj_iff (i := 0) (hi := by simp) (j := i) |>.mp (Option.some.inj hm)
  rw [← hz,List.rotate_zero] at he
  exact (List.cons.inj he).2

theorem canonical_cycle {x : V} {b : List V} (hn : (x :: b).Nodup) :
    ∃ c : Clow V, Rooted c ∧ (word c).IsRotated (x :: b) := by
  obtain ⟨h,hh,hmin⟩ := exists_min_image id
    (s := (↑(x :: b) : Multiset V)) (by simp)
  obtain ⟨t,hr⟩ := rotate_to (mem_coe.mp hh)
  refine ⟨(h,t),?_,hr.symm⟩
  have hnt := (List.nodup_cons.mp (hr.perm.nodup_iff.mp hn)).1
  intro z hz
  exact (hmin z (mem_coe.mpr (hr.mem_iff.mpr
    (List.mem_cons_of_mem _ (mem_coe.mp hz))))).lt_of_ne (fun e => hnt (by change h = z at e; exact e.symm ▸ mem_coe.mp hz))

theorem canonical_unique {a b : Clow V} (ha : Rooted a) (hb : Rooted b)
    (hn : (word a).Nodup) (hr : (word a).IsRotated (word b)) : a = b := by
  have he : a.1 = b.1 := le_antisymm
    (rooted_min ha (hr.mem_iff.mpr (List.mem_cons_self ..)))
    (rooted_min hb (hr.mem_iff.mp (List.mem_cons_self ..)))
  obtain ⟨x,s⟩ := a
  obtain ⟨y,t⟩ := b
  change x = y at he
  subst y
  exact Prod.ext rfl (rotate_unique hn hr)

end RhoFloor.Track71.MV
