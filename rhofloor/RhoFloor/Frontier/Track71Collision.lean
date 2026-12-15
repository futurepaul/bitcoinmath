module

public import RhoFloor.Frontier.Track71Clow

@[expose] public section

namespace RhoFloor.Track71.MV
open Multiset

variable {V : Type}

/-- Stop when the next letter belongs to the visited prefix or the reservoir. -/
def Hit (s : Multiset V) (p : List V) (v : V) :=
  ((p : Multiset V) + s).Nodup ∧ v ∈ (p : Multiset V) + s

theorem first_hit {s : Multiset V} {l : List V} (hs : s.Nodup)
    (h : ¬ ((l : Multiset V) + s).Nodup) :
    ∃ p v r, l = p ++ v :: r ∧ Hit s p v := by
  induction l generalizing s with
  | nil => simp [hs] at h
  | cons x l ih =>
    by_cases hx : x ∈ s
    · exact ⟨[],x,l,rfl,by simpa [Hit] using And.intro hs hx⟩
    have hh : ¬ ((l : Multiset V) + x ::ₘ s).Nodup := by
      rwa [add_cons,← cons_add,cons_coe]
    obtain ⟨p,v,r,rfl,hp⟩ := ih (nodup_cons.mpr ⟨hx,hs⟩) hh
    refine ⟨x :: p,v,r,rfl,?_⟩
    simpa only [Hit,add_cons,← cons_coe,cons_add] using hp

theorem hit_prefix {s : Multiset V} {p q a b : List V} {v w : V}
    (hp : Hit s p v) (hq : Hit s q w) (e : p ++ v :: a = q ++ w :: b) (h : p.length ≤ q.length) :
    p = q := by
  by_cases he : p.length = q.length
  · exact List.append_inj_left e he
  obtain (⟨t,rfl,ht⟩|⟨t,rfl,_⟩) := List.append_eq_append_iff.mp e
  · cases t with
    | nil => simp
    | cons x t =>
      cases ht
      have hh := hq.1
      rw [← coe_add,← cons_coe,add_cons,cons_add,nodup_cons] at hh
      exact (hh.1 (mem_add.mpr (Or.imp_left (fun h' => mem_add.mpr (.inl h'))
        (mem_add.mp hp.2)))).elim
  · simp only [List.length_append] at h he
    omega

theorem hit_unique {s : Multiset V} {p q a b : List V} {v w : V}
    (hp : Hit s p v) (hq : Hit s q w) (e : p ++ v :: a = q ++ w :: b) :
    p = q ∧ v = w ∧ a = b := by
  have he := (le_total p.length q.length).elim (hit_prefix hp hq e)
    (fun h => (hit_prefix hq hp e.symm h).symm)
  subst q
  exact ⟨rfl,List.cons.inj ((List.append_right_inj p).mp e)⟩

theorem first_occurrence {p q a b : List V} {v : V} (hp : v ∉ p) (hq : v ∉ q)
    (e : p ++ v :: a = q ++ v :: b) : p = q ∧ a = b := by
  rcases List.append_eq_append_iff.mp e with ⟨t,rfl,ht⟩ | ⟨t,rfl,ht⟩
  · cases t with
    | nil => simpa using (List.cons.inj ht).2
    | cons x t => cases ht; simp at hq
  · cases t with
    | nil => simpa using (List.cons.inj ht).2.symm
    | cons x t => cases ht; simp at hp

variable [LinearOrder V]

/-- A common description for both sides of the switch. The long side
visits v twice. On the short side the cycle through v is stored separately. -/
structure Pivot (V : Type) [LinearOrder V] where
  a : List V
  v : V
  b : List V
  r : List V
  c : Clow V
  S : Bag V
  root : Rooted c
  rot : (word c).IsRotated (v :: b)
  fresh : ((↑(a ++ v :: b) : Multiset V) + verts S).Nodup

namespace Pivot
variable (P : Pivot V)

def long : State V := ((P.a ++ P.v :: P.b) ++ P.v :: P.r,P.S)
def short : State V := (P.a ++ P.v :: P.r,P.c ::ₘ P.S)

theorem cycle_eq : (word P.c : Multiset V) = ↑(P.v :: P.b) := coe_eq_coe.mpr P.rot.perm

theorem before : P.v ∉ P.a := by
  have hn := (nodup_add.mp P.fresh).1
  exact fun h => (List.nodup_append.mp (coe_nodup.mp hn)).2.2 _ h _ (List.mem_cons_self ..) rfl

theorem away : P.v ∉ verts P.S :=
  disjoint_left.mp (nodup_add.mp P.fresh).2.2
    (mem_coe.mpr (List.mem_append.mpr (.inr (List.mem_cons_self ..))))

theorem long_hit : Hit (verts P.S) (P.a ++ P.v :: P.b) P.v :=
  ⟨P.fresh,mem_add.mpr (.inl (mem_coe.mpr (by simp)))⟩

theorem short_hit : Hit (verts (P.c ::ₘ P.S)) P.a P.v := by
  rw [Hit,verts_cons,P.cycle_eq,← add_assoc,coe_add]
  exact P.long_hit

theorem visits_eq : visits P.long = visits P.short := by
  simp only [visits,long,short,verts_cons,P.cycle_eq,← coe_add]
  ac_rfl

theorem bad : ¬ (visits P.long).Nodup := by
  simp only [visits,long,← coe_add,← cons_coe,add_cons,cons_add,nodup_cons]
  intro h
  exact h.1 (mem_cons_self ..)

theorem long_injective : Function.Injective (long (V := V)) := by
  rintro ⟨a,v,b,r,c,S,hc,hr,hf⟩ ⟨a',v',b',r',c',S',hc',hr',hf'⟩ e
  obtain ⟨e,rfl⟩ := Prod.mk.inj e
  let p : Pivot V := ⟨a,v,b,r,c,S,hc,hr,hf⟩
  let q : Pivot V := ⟨a',v',b',r',c',S,hc',hr',hf'⟩
  obtain ⟨he,hv,ht⟩ := hit_unique p.long_hit q.long_hit e
  change v = v' at hv
  change r = r' at ht
  subst v' r'
  obtain ⟨ha,hb⟩ := first_occurrence p.before q.before he
  change a = a' at ha
  change b = b' at hb
  subst a' b'
  have hn := (List.nodup_append.mp (coe_nodup.mp (nodup_add.mp hf).1)).2.1
  have h := canonical_unique hc hc' (hr.perm.nodup_iff.mpr hn) (hr.trans hr'.symm)
  subst c'
  rfl

theorem short_injective : Function.Injective (short (V := V)) := by
  intro p q e
  obtain ⟨he,hs⟩ := Prod.mk.inj e
  have hq := q.short_hit
  rw [← hs] at hq
  obtain ⟨ha,hv,ht⟩ := hit_unique p.short_hit hq he
  have hc : p.c = q.c ∧ p.S = q.S := by
    rcases cons_eq_cons.mp hs with h|⟨_,T,hh,_⟩
    · exact h
    · exfalso
      apply p.away
      rw [hh,verts_cons,q.cycle_eq,hv]
      exact mem_add.mpr (.inl (mem_coe.mpr (List.mem_cons_self ..)))
  have hrot := p.rot
  rw [hc.1,hv] at hrot
  have hn := (List.nodup_append.mp (coe_nodup.mp (nodup_add.mp q.fresh).1)).2.1
  have hb := rotate_unique hn (q.rot.symm.trans hrot)
  cases p
  cases q
  simp only at ha hv ht hc hb
  obtain ⟨rfl,rfl⟩ := hc
  cases ha
  cases hv
  cases ht
  cases hb
  rfl

theorem incompatible (Q : Pivot V) : P.long ≠ Q.short := by
  intro e
  obtain ⟨he,hs⟩ := Prod.mk.inj e
  have hq := Q.short_hit
  rw [← hs] at hq
  obtain ⟨_,hv,_⟩ := hit_unique P.long_hit hq he
  apply P.away
  rw [hs,verts_cons,Q.cycle_eq,hv]
  exact mem_add.mpr (.inl (mem_coe.mpr (List.mem_cons_self ..)))

end Pivot

end RhoFloor.Track71.MV
