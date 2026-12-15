module

public import RhoFloor.Frontier.Track71Collision

@[expose] public section

namespace RhoFloor.Track71.MV
open Multiset

variable {V : Type} [LinearOrder V] {X Y Z : State V} {S T U : Bag V}

/-- Scanning stops at a repeat in the active clow, or a vertex of a later clow. -/
def Switch (X Y : State V) : Prop :=
  ∃ P : Pivot V, (X = P.long ∧ Y = P.short) ∨ (X = P.short ∧ Y = P.long)

theorem switch_exists (hv : Valid X.2) (hs : (verts X.2).Nodup)
    (hx : ¬ (visits X).Nodup) : ∃ Y, Switch X Y := by
  obtain ⟨l,S⟩ := X
  obtain ⟨p,v,r,e,hn,hm⟩ := first_hit hs hx
  change l = p ++ v :: r at e
  subst l
  rcases mem_add.mp hm with hm|hm
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (mem_coe.mp hm)
    have h := (List.nodup_append.mp (coe_nodup.mp (nodup_add.mp hn).1)).2.1
    obtain ⟨c,hc,hr⟩ := canonical_cycle h
    let P : Pivot V := ⟨a,v,b,r,c,S,hc,hr,hn⟩
    exact ⟨P.short,P,.inl ⟨rfl,rfl⟩⟩
  · change v ∈ verts S at hm
    obtain ⟨c,hc,hv'⟩ := mem_bind.mp hm
    obtain ⟨b,hr⟩ := rotate_to (mem_coe.mp hv')
    have hc' := hv.2 c hc
    obtain ⟨T,rfl⟩ := exists_cons_of_mem hc
    change ((p : Multiset V) + verts (c ::ₘ T)).Nodup at hn
    rw [verts_cons,coe_eq_coe.mpr hr.perm,← add_assoc,coe_add] at hn
    let P : Pivot V := ⟨p,v,b,r,c,T,hc',hr,hn⟩
    exact ⟨P.long,P,.inr ⟨rfl,rfl⟩⟩

theorem Switch.symm (h : Switch X Y) : Switch Y X := by
  obtain ⟨p,h⟩ := h
  exact ⟨p,h.elim (fun e => .inr e.symm) fun e => .inl e.symm⟩

theorem Switch.unique (h : Switch X Y) (g : Switch X Z) : Y = Z := by
  rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    rcases g with ⟨q,⟨e,rfl⟩|⟨e,rfl⟩⟩
  · rw [Pivot.long_injective e]
  · exact (p.incompatible q e).elim
  · exact (q.incompatible p e.symm).elim
  · rw [Pivot.short_injective e]

theorem Switch.visits (h : Switch X Y) : MV.visits X = MV.visits Y := by
  rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact p.visits_eq
  · exact p.visits_eq.symm

theorem Switch.clean (h : Switch X Y) : (verts X.2).Nodup := by
  rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact (nodup_add.mp p.fresh).2.1
  · exact (nodup_add.mp p.short_hit.1).2.1

theorem Switch.bad (h : Switch X Y) : ¬ (MV.visits X).Nodup := by
  rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact p.bad
  · rw [← p.visits_eq]
    exact p.bad

theorem Switch.valid (h : Switch X Y) (hv : Valid X.2) : Valid Y.2 := by
  refine ⟨clean_heads h.symm.clean,?_⟩
  rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · intro c hc
    rcases mem_cons.mp hc with rfl|hc
    · exact p.root
    · exact hv.2 c hc
  · exact fun c hc => hv.2 c (mem_cons_of_mem hc)

/-- Remove identical smaller heads until the remaining suffix is clean.
At that unique last defective head perform the local switch. -/
inductive Exchange : Bag V → Bag V → Prop
  | act {h : V} {X Y : State V} : Above h (visits X) → Switch X Y →
      Exchange (pack h X) (pack h Y)
  | skip {h : V} {X Y : State V} : Above h (visits X) → X.1 = Y.1 → Exchange X.2 Y.2 →
      Exchange (pack h X) (pack h Y)

theorem exchange_exists (hv : Valid S) (hn : ¬ (verts S).Nodup) : ∃ T, Exchange S T := by
  induction S using Multiset.strongInductionOn with
  | _ S ih =>
    have hs : S ≠ 0 := by rintro rfl; simp [verts] at hn
    obtain ⟨h,X,rfl,ha⟩ := min_decomp hv hs
    have hv' := (valid_cons hv).2.2
    by_cases hc : (verts X.2).Nodup
    · have ht : ¬ (visits X).Nodup := by
        intro ht
        apply hn
        rw [verts_pack,nodup_cons]
        exact ⟨fun hh => lt_irrefl _ (ha _ hh),ht⟩
      obtain ⟨Y,hy⟩ := switch_exists hv' hc ht
      exact ⟨_,.act ha hy⟩
    · obtain ⟨U,hu⟩ := ih X.2 (lt_cons_self ..) hv' hc
      exact ⟨pack h (X.1,U),.skip ha rfl hu⟩

theorem Exchange.verts_eq (e : Exchange S T) : verts S = verts T := by
  induction e with
  | act _ h => rw [verts_pack,verts_pack,h.visits]
  | skip _ he _ ih => rw [verts_pack,verts_pack,visits,visits,he,ih]

theorem Exchange.symm (e : Exchange S T) : Exchange T S := by
  induction e with
  | act ha h => exact .act (h.visits ▸ ha) h.symm
  | @skip h X Y ha he g ih =>
    have hh : visits X = visits Y := by rw [visits,visits,he,g.verts_eq]
    exact .skip (hh ▸ ha) he.symm ih

theorem Exchange.bad (e : Exchange S T) : ¬ (verts S).Nodup := by
  intro hn
  induction e with
  | act _ h => rw [verts_pack] at hn; exact h.bad hn.of_cons
  | skip _ _ _ ih => rw [verts_pack] at hn; exact ih (nodup_add.mp hn.of_cons).2.1

theorem Exchange.valid (e : Exchange S T) (hv : Valid S) : Valid T := by
  induction e with
  | act ha h => exact valid_pack (h.visits ▸ ha) (h.valid (valid_cons hv).2.2)
  | @skip h X Y ha he g ih =>
    have hh : visits X = visits Y := by rw [visits,visits,he,g.verts_eq]
    exact valid_pack (hh ▸ ha) (ih (valid_cons hv).2.2)

theorem Exchange.unpack {h : V} (ha : Above h (visits X)) (e : Exchange (pack h X) T) :
    ∃ Y, T = pack h Y ∧ (Switch X Y ∨ (X.1 = Y.1 ∧ Exchange X.2 Y.2)) := by
  generalize hx : pack h X = W at e
  cases e with
  | act hb g =>
    obtain ⟨rfl,rfl⟩ := pack_unique ha hb hx
    exact ⟨_,rfl,.inl g⟩
  | skip hb he g =>
    obtain ⟨rfl,rfl⟩ := pack_unique ha hb hx
    exact ⟨_,rfl,.inr ⟨he,g⟩⟩

theorem Exchange.unique (e : Exchange S T) (f : Exchange S U) : T = U := by
  induction e generalizing U with
  | act ha h =>
    obtain ⟨Y,rfl,g|⟨_,g⟩⟩ := f.unpack ha
    · rw [h.unique g]
    · exact (g.bad h.clean).elim
  | skip ha he h ih =>
    obtain ⟨Y,rfl,g|⟨hf,g⟩⟩ := f.unpack ha
    · exact (h.bad g.clean).elim
    · exact congrArg _ (Prod.ext (he.symm.trans hf) (ih g))

theorem Exchange.count (e : Exchange S T) :
    T.card = S.card + 1 ∨ S.card = T.card + 1 := by
  induction e with
  | act _ h =>
    rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      simp [pack,Pivot.long,Pivot.short]
  | skip _ _ _ ih => simpa [pack] using ih

end RhoFloor.Track71.MV
