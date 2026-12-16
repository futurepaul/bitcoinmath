module

public import RhoFloor.Frontier.Track96Law

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section
variable {I : Type} [AddCommGroup I] [DecidableEq I] {k : ℕ}

def shift (p : Pin I) := p.2-p.1
def Line (L : I → Fin k → Bit) (a b c : Pin I) :=
  shift a = shift b ∧ shift b = shift c ∧ Apart a b ∧ Apart b c ∧ Apart c a ∧
    L a.1 + L b.1 + L c.1 = 0

variable {L : I → Fin k → Bit} {a b c : Pin I}

omit [DecidableEq I] in
theorem matching (t : I) :
    Function.Bijective (fun i => i+t) ∧ ∀ p : Pin I, shift p = t ↔ p.2 = p.1+t := by
  refine ⟨(Equiv.addRight t).bijective,?_⟩
  intro p
  rw [shift,sub_eq_iff_eq_add,add_comm t]

omit [DecidableEq I] in
theorem cycle_line (h : Line L a b c) : Line L b c a := by
  obtain ⟨e,f,u,v,w,z⟩ := h
  exact ⟨f,(e.trans f).symm,v,w,u,by exact (show L b.1 + L c.1 + L a.1 = L a.1 + L b.1 + L c.1 by abel).trans z⟩

omit [DecidableEq I] in
theorem swap_line (h : Line L a b c) : Line L b a c := by
  obtain ⟨e,f,u,v,w,z⟩ := h
  exact ⟨e.symm,e.trans f,⟨u.1.symm,u.2.symm⟩,⟨w.1.symm,w.2.symm⟩,⟨v.1.symm,v.2.symm⟩,
    by rw [add_comm (L b.1),z]⟩

omit [DecidableEq I] in
theorem unique_third (inj : Function.Injective L) (h : Line L a b c)
    {d : Pin I} (hd : Line L a b d) : c = d := by
  have e := inj (add_left_cancel (h.2.2.2.2.2.trans hd.2.2.2.2.2.symm))
  have k := h.2.1.symm.trans hd.2.1
  unfold shift at k
  rw [e] at k
  exact Prod.ext e (sub_left_inj.mp k)

variable [Fintype I]

theorem within_matching {p q : Pin I} (h : shift p = shift q) :
    pair (.inr p) (.inr q) = if p = q then 1 else 0 := by
  split
  · subst q; exact pair_self _
  rename_i ne
  apply disjoint_pair
  unfold shift at h
  change Apart p q
  constructor
  · intro e; rw [e] at h; exact ne (Prod.ext e (sub_left_inj.mp h))
  intro e; rw [e] at h; exact ne (Prod.ext (sub_right_inj.mp h) e)

abbrev Signs (I : Type) := Finset (Pin I) → ℝ

def Request (L : I → Fin k → Bit) (τ : Signs I) (u v w : Wire I) (z : ℝ) :=
  ∃ a b c, u = .inr a ∧ v = .inr b ∧ Line L a b c ∧ z = τ {a,b,c}*pair (.inr c) w

def Order3 (R : Wire I → Wire I → Wire I → Prop) (u v w : Wire I) :=
  R u v w ∨ R v w u ∨ R w u v

def Forced (L : I → Fin k → Bit) (τ : Signs I) (u v w : Wire I) (z : ℝ) :=
  Order3 (fun i j k => Request L τ i j k z) u v w

variable {τ : Signs I} {u v w : Wire I} {x y : ℝ}

private theorem req_flip (h : Request L τ u v w x) : Request L τ v u w x := by
  obtain ⟨a,b,c,rfl,rfl,g,rfl⟩ := h
  exact ⟨b,a,c,rfl,rfl,swap_line g,by rw [insert_comm]⟩

private theorem req_overlap (inj : Function.Injective L)
    (h : Request L τ u v w x) (h' : Request L τ v w u y) : x = y := by
  obtain ⟨a,b,c,rfl,rfl,g,rfl⟩ := h
  obtain ⟨b',d,e,hb,rfl,t,rfl⟩ := h'
  cases hb
  rw [within_matching (g.2.1.symm.trans t.1),
    within_matching ((t.1.trans t.2.1).symm.trans g.1.symm)]
  by_cases eq : c = d
  · subst d
    have he := unique_third inj t (cycle_line g)
    subst e
    simp only [ite_true,mul_one]
    congr 1
    ext; simp; tauto
  have ne : e ≠ a := by
    rintro rfl
    exact eq (unique_third inj g (cycle_line (cycle_line t)))
  simp [eq,ne]

theorem compatible (inj : Function.Injective L) (h : Forced L τ u v w x)
    (h' : Forced L τ u v w y) : x = y := by
  have same {a b c : Wire I} (p : Request L τ a b c x) (q : Request L τ a b c y) : x = y := by
    obtain ⟨l,r,m,rfl,rfl,g,rfl⟩ := p
    obtain ⟨l',r',m',hl,hr,g',rfl⟩ := q
    cases hl
    cases hr
    rw [unique_third inj g g']
  rcases h with h|h|h <;> rcases h' with h'|h'|h' <;>
    first | exact same h h' | exact req_overlap inj h h' | exact (req_overlap inj h' h).symm

open scoped Classical in
def moment (L : I → Fin k → Bit) (τ : Signs I) (u v w : Wire I) :=
  if h : ∃ z, Forced L τ u v w z then h.choose else base u v w

theorem moment_spec (L : I → Fin k → Bit) (τ : Signs I) (u v w : Wire I) :
    Forced L τ u v w (moment L τ u v w) ∨
    (moment L τ u v w = base u v w ∧ ¬∃ z, Forced L τ u v w z) := by
  unfold moment
  split
  · rename_i h; exact Or.inl h.choose_spec
  exact Or.inr ⟨rfl,by assumption⟩

theorem force_value (inj : Function.Injective L) (h : Forced L τ u v w x) :
    moment L τ u v w = x := by
  rcases moment_spec L τ u v w with e|e
  · exact compatible inj e h
  exact (e.2 ⟨x,h⟩).elim

theorem xor_multiple (inj : Function.Injective L) (h : Line L a b c) (τ : Signs I) (w : Wire I) :
    moment L τ (.inr a) (.inr b) w = τ {a,b,c} * pair (.inr c) w :=
  force_value inj (Or.inl ⟨a,b,c,rfl,rfl,h,rfl⟩)

theorem symmetric_moment (inj : Function.Injective L) (τ : Signs I) (u v w : Wire I) :
    moment L τ u v w = moment L τ v w u ∧ moment L τ u v w = moment L τ v u w := by
  have cycle {x : ℝ} {i j k : Wire I} (h : Forced L τ i j k x) : Forced L τ j k i x := by
    unfold Forced Order3 at *
    tauto
  have flip {x : ℝ} {i j k : Wire I} (h : Forced L τ i j k x) : Forced L τ j i k x := by
    rcases h with h|h|h
    · exact Or.inl (req_flip h)
    · exact Or.inr (Or.inr (req_flip h))
    exact Or.inr (Or.inl (req_flip h))
  rcases moment_spec L τ u v w with h|⟨h,hn⟩
  · exact ⟨(force_value inj (cycle h)).symm,(force_value inj (flip h)).symm⟩
  constructor
  · rcases moment_spec L τ v w u with e|e
    · exact (hn ⟨_,cycle (cycle e)⟩).elim
    rw [h,e.1]
    unfold base
    congr 1
    funext z; ring
  rcases moment_spec L τ v u w with e|e
  · exact (hn ⟨_,flip e⟩).elim
  rw [h,e.1]
  unfold base
  congr 1
  funext z; ring
