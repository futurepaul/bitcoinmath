module

public import RhoFloor.Frontier.Track73CutData

@[expose] public section
namespace RhoFloor.Track73.Atlas
open Finset

def face (k : ℕ) (x : Four) :=
  (k.testBit 0 && x 0) ^^ (k.testBit 1 && x 1) ^^ (k.testBit 2 && x 2) ^^
    (k.testBit 3 && x 3) ^^ k.testBit 4

private theorem face_triple (k : ℕ) (x y z : Four) :
    face k (triple x y z) = (face k x ^^ face k y ^^ face k z) := by
  have he (a b c d e i j l n p q r s : Bool) :
      ((a ^^ b ^^ c) ^^ (d ^^ e ^^ i) ^^ (j ^^ l ^^ n) ^^ (p ^^ q ^^ r) ^^ s) =
      ((a ^^ d ^^ j ^^ p ^^ s) ^^ (b ^^ e ^^ l ^^ q ^^ s) ^^ (c ^^ i ^^ n ^^ r ^^ s)) := by
    revert a b c d e i j l n p q r s; decide +kernel
  have lin (b x y z : Bool) : (b && (x ^^ y ^^ z)) = ((b && x) ^^ (b && y) ^^ (b && z)) := by
    cases b <;> simp
  simp only [face,triple,lin]
  exact he ..

def consistent (f : Four → Bool) (x : Four) : List (ℕ × Bool) → Bool
  | [] => false
  | (k,b) :: l => if face k x then f x == b else consistent f x l

theorem chain_cut (f : Four → Bool) (l : List (ℕ × Bool))
    (S : Finset Four) (he : S.Nonempty) (hs : Flat S)
    (h : ∀ x ∈ S, consistent f x l = true) :
    ∃ b : Bool, ∃ A : Finset Four, A ⊂ S ∧ Flat A ∧ ∀ x ∈ S, f x = b → x ∈ A := by
  induction l with
  | nil =>
    obtain ⟨x,hx⟩ := he
    have := h x hx
    contradiction
  | cons t l ih =>
    obtain ⟨k,b⟩ := t
    by_cases e : ∃ x ∈ S, face k x = true
    · obtain ⟨x,hx,hex⟩ := e
      refine ⟨!b,S.filter (fun y => face k y = false),⟨filter_subset _ _,?_⟩,?_,?_⟩
      · intro hh
        have := (mem_filter.mp (hh hx)).2
        simp [hex] at this
      · intro a ha c hc d hd
        obtain ⟨sa,fa⟩ := mem_filter.mp ha
        obtain ⟨sc,fc⟩ := mem_filter.mp hc
        obtain ⟨sd,fd⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨hs _ sa _ sc _ sd,by rw [face_triple,fa,fc,fd];rfl⟩
      intro y hy hf
      refine mem_filter.mpr ⟨hy,?_⟩
      cases ee : face k y
      · rfl
      have := h y hy
      simp [consistent,ee,hf] at this
    apply ih
    intro x hx
    have hx' := Bool.eq_false_iff.mpr (fun h => e ⟨x,hx,h⟩)
    simpa [consistent,hx'] using h x hx

def passesCut (p : ℕ × List (ℕ × Bool)) :=
  decide (∀ x : Four, consistent (table p.1) x p.2 = true)

theorem positive : chains.all passesCut = true := by decide +kernel

theorem cut_sound (r : Row) (hr : r ∈ rows) (hu : uac r.rep = true) :
    UAC (table r.rep) := by
  have hh : rows.all (fun a => !uac a.rep || chains.any fun p => p.1 == a.rep) = true := by
    decide +kernel
  have he := List.all_eq_true.mp hh r hr
  simp only [hu,Bool.not_true,Bool.false_or,List.any_eq_true,beq_iff_eq] at he
  obtain ⟨⟨t,l⟩,hl,eq⟩ := he
  have hc : ∀ x, consistent (table t) x l = true :=
    of_decide_eq_true (List.all_eq_true.mp positive _ hl)
  change t = r.rep at eq
  rw [← eq]
  exact fun S hn hs => chain_cut _ l S hn hs (fun x _ => hc x)

def decode (x : ℕ) : Four := fun i => x.testBit i.val

def closeStep (s : Finset Four) (t : Step) : Finset Four :=
  let x := decode t.1
  let y := decode t.2.1
  let z := decode t.2.2
  if x ∈ s ∧ y ∈ s ∧ z ∈ s then insert (triple x y z) s else s

theorem close_sound (l : List Step) (s A : Finset Four) (ha : Flat A) (hs : s ⊆ A) :
    l.foldl closeStep s ⊆ A := by
  induction l generalizing s with
  | nil => exact hs
  | cons t l ih =>
    apply ih
    unfold closeStep
    dsimp only
    split
    · next h => exact insert_subset (ha _ (hs h.1) _ (hs h.2.1) _ (hs h.2.2)) hs
    exact hs

def Failure.flat (a : Failure) : Finset Four := univ.filter fun x => Atlas.face a.face x = false

def Failure.span (a : Failure) (b : Bool) :=
  (if b then a.right else a.left).foldl closeStep (a.flat.filter fun x => table a.t x = b)

def failureCheck (a : Failure) :=
  decide (a.flat.Nonempty ∧ a.flat ⊆ a.span false ∧ a.flat ⊆ a.span true)

theorem failure_sound (a : Failure) (h : failureCheck a = true) : ¬ UAC (table a.t) := by
  have hs : Flat a.flat := by
    intro x hx y hy z hz
    exact mem_filter.mpr ⟨mem_univ _,by
      rw [face_triple,(mem_filter.mp hx).2,(mem_filter.mp hy).2,(mem_filter.mp hz).2]; rfl⟩
  obtain ⟨hn,hl,hr⟩ := of_decide_eq_true h
  intro hu
  obtain ⟨b,A,hA,ha,hb⟩ := hu a.flat hn hs
  apply hA.2
  have e : a.flat ⊆ a.span b := by cases b; exact hl; exact hr
  exact e.trans (close_sound _ _ _ ha (fun x hx =>
    hb x (mem_filter.mp hx).1 (mem_filter.mp hx).2))

theorem negative : failures.all failureCheck = true := by decide +kernel

theorem uac_exact (r : Row) (hr : r ∈ rows) : uac r.rep = true ↔ UAC (table r.rep) := by
  refine ⟨cut_sound r hr,fun h => ?_⟩
  have hh : rows.all (fun a => uac a.rep || failures.any fun p => p.t == a.rep) = true := by
    decide +kernel
  have he := List.all_eq_true.mp hh r hr
  rcases Bool.or_eq_true_iff.mp he with hu | hf
  · exact hu
  obtain ⟨a,ha,eq⟩ := List.any_eq_true.mp hf
  rw [← eq_of_beq eq] at h
  exact (failure_sound a (List.all_eq_true.mp negative _ ha) h).elim
