module

public import RhoFloor.Frontier.Track79Total
public import RhoFloor.Frontier.Track61WireProducts

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

/-! Each extension below returns an actual legal program, with previous wires retained. -/
namespace Compile
open Submodule
variable {V : Type} [AddCommGroup V] {I : Type}

abbrev haveWire (C : Circuit V) := wires C.gates

def start (V : Type) [AddCommGroup V] : Circuit V := ⟨[],trivial⟩

theorem batch (C : Circuit V) (s : Finset I) (f g : I → BoolFn V)
    (h : ∀ i ∈ s, f i ∈ haveWire C ∧ g i ∈ haveWire C) :
    ∃ D : Circuit V, D.mcSize = C.mcSize+s.card ∧ haveWire C ≤ haveWire D ∧
      ∀ i ∈ s, f i * g i ∈ haveWire D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C,by simp,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨D,hd,hle,hg⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨ha,hb⟩ := h i (mem_insert_self _ _)
    refine ⟨⟨(f i,g i)::D.gates,D.legal,hle ha,hle hb⟩,?_,hle.trans le_sup_left,?_⟩
    · rw [card_insert_of_notMem hi,← add_assoc,← hd]; rfl
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact mem_sup_left (hg j hj)

theorem all_gates (C : Circuit V) (s : Finset I) (f : I → BoolFn V)
    (h : ∀ i ∈ s, f i ∈ haveWire C) :
    ∃ D : Circuit V, D.mcSize = C.mcSize+(s.card-1) ∧ haveWire C ≤ haveWire D ∧
      (∏ i ∈ s, f i) ∈ haveWire D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C,by simp,le_rfl,by rw [prod_empty]; exact Track61.wire_one _⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    have ha := h i (mem_insert_self _ _)
    by_cases hs : s = ∅
    · subst s; exact ⟨C,by simp,le_rfl,by simpa using ha⟩
    obtain ⟨D,hd,hle,hp⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    refine ⟨⟨(f i,∏ j ∈ s, f j)::D.gates,D.legal,hle ha,hp⟩,?_,hle.trans le_sup_left,
      mem_sup_right (mem_span_singleton_self _)⟩
    change D.mcSize+1 = _
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    omega

variable {K : Type} [LinearOrder K]

structure Priority (C : Circuit V) (s : Finset I) (f : I → BoolFn V) (key : I → K)
    (p : V → Option I) : Prop where
  none : ∀ x, p x = none → ∀ i ∈ s, f i x = 0
  some : ∀ x i, p x = some i → i ∈ s ∧ f i x = 1 ∧ ∀ j ∈ s, f j x = 1 → key i ≤ key j
  read : ∀ u : I → Bit, (fun x => (p x).elim 0 u) ∈ haveWire C

theorem priority (C : Circuit V) (s : Finset I) (f : I → BoolFn V) (key : I → K)
    (h : ∀ i ∈ s, f i ∈ haveWire C) :
    ∃ (D : Circuit V) (p : V → Option I), D.mcSize = C.mcSize+(s.card-1) ∧
      haveWire C ≤ haveWire D ∧ Priority D s f key p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image s key hn
      let t := s.erase i
      obtain ⟨D,p,hd,hle,hp⟩ := ih t (erase_ssubset hi) fun j hj => h j (mem_of_mem_erase hj)
      let a : BoolFn V := fun x => (p x).elim 0 (fun _ => 1)
      let q (x : V) := (p x).or (if f i x = 1 then some i else none)
      have hc : ∃ E : Circuit V, E.mcSize = C.mcSize+(s.card-1) ∧ haveWire D ≤ haveWire E ∧
          (1+a)*f i ∈ haveWire E := by
        have ht : t.card+1 = s.card := card_erase_add_one hi
        by_cases he : t = ∅
        · have ha : a = 0 := by
            funext x; unfold a
            cases e : p x with
            | none => rfl
            | some j => have := (hp.some x j e).1; simp [he] at this
          refine ⟨D,by rw [he,card_empty] at ht hd; omega,le_rfl,?_⟩
          simpa [ha] using hle (h i hi)
        have ht' := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
        exact ⟨⟨(1+a,f i)::D.gates,D.legal,add_mem (Track61.wire_one _) (hp.read _),hle (h i hi)⟩,
          by change D.mcSize+1 = _; omega,le_sup_left,mem_sup_right (mem_span_singleton_self _)⟩
      obtain ⟨E,he,hde,hw⟩ := hc
      refine ⟨E,q,he,hle.trans hde,?_,?_,?_⟩
      · intro x hx j hj
        cases e : p x with
        | some k => simp [q,e] at hx
        | none =>
          by_cases hji : j = i
          · subst j; rcases bit_cases (f i x) with h'|h' <;> simp [q,e,h'] at *
          · exact hp.none x e j (mem_erase.mpr ⟨hji,hj⟩)
      · intro x j hj
        cases e : p x with
        | some k =>
          simp [q,e] at hj; subst k
          obtain ⟨hj,hf,hmin⟩ := hp.some x j e
          refine ⟨mem_of_mem_erase hj,hf,fun m hmem h1 => ?_⟩
          by_cases hmi : m = i
          · subst m; exact hm j (mem_of_mem_erase hj)
          exact hmin m (mem_erase.mpr ⟨hmi,hmem⟩) h1
        | none =>
          by_cases hx : f i x = 1
          · simp [q,e,hx] at hj; subst j
            refine ⟨hi,hx,fun m hmem h1 => ?_⟩
            by_cases hmi : m = i
            · rw [hmi]
            exact (zero_ne_one ((hp.none x e m (mem_erase.mpr ⟨hmi,hmem⟩)).symm.trans h1)).elim
          simp [q,e,hx] at hj
      · intro u
        have eq : (fun x => (q x).elim 0 u) = (fun x => (p x).elim 0 u) + u i • ((1+a)*f i) := by
          funext x
          cases e : p x <;> rcases bit_cases (f i x) with h'|h' <;> simp [q,a,e,h']
        rw [eq]
        exact add_mem (hde (hp.read u)) (smul_mem _ _ hw)
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨C,fun _ => none,by simp,le_rfl,by simp,by simp,fun _ => zero_mem _⟩

theorem choose_pivot [Fintype I] [Nonempty I] (C : Circuit V) (f : I → BoolFn V) (key : I → K)
    (h : ∀ i, f i ∈ haveWire C) :
    ∃ (D : Circuit V) (p : V → I), D.mcSize = C.mcSize+(Fintype.card I-2) ∧
      haveWire C ≤ haveWire D ∧ (∀ u : I → Bit, u ∘ p ∈ haveWire D) ∧
      ∀ x, (∀ i, f i x = 0) ∨ f (p x) x = 1 ∧ ∀ j, f j x = 1 → key (p x) ≤ key j := by
  classical
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ key univ_nonempty
  obtain ⟨D,p,hd,hle,hp⟩ := priority C (univ.erase i) f key fun j _ => h j
  refine ⟨D,fun x => (p x).getD i,?_,hle,fun u => ?_,fun x => ?_⟩
  · rw [hd,card_erase_of_mem hi,card_univ,Nat.sub_sub]
  · have e : u ∘ (fun x => (p x).getD i) =
        (fun x => (p x).elim 0 (fun j => u j + u i)) + u i • (1:BoolFn V) := by
      funext x; cases e : p x <;> simp [e,cancel₂]
    rw [e]; exact add_mem (hp.read _) (smul_mem _ _ (Track61.wire_one _))
  · cases e : p x with
    | none =>
      simp only [e,Option.getD_none]
      have h0 (j) (hj : j ≠ i) := hp.none x e j (mem_erase.mpr ⟨hj,mem_univ _⟩)
      rcases bit_cases (f i x) with hx|hx
      · exact Or.inl fun j => by by_cases hj : j = i; exact hj.symm ▸ hx; exact h0 j hj
      · refine Or.inr ⟨hx,fun j hj => ?_⟩
        by_cases hji : j = i
        · rw [hji]
        exact (zero_ne_one ((h0 j hji).symm.trans hj)).elim
    | some j =>
      have ht := hp.some x j e
      simp only [e,Option.getD_some]
      refine Or.inr ⟨ht.2.1,fun m hm => ?_⟩
      by_cases hmi : m = i
      · rw [hmi]; exact hmax j (mem_univ _)
      exact ht.2.2 m (mem_erase.mpr ⟨hmi,mem_univ _⟩) hm

end Compile

end
end RhoFloor.Track79
