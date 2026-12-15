module

public import RhoFloor.Frontier.Track67Mixed

/-! Binary observations and fiberwise subspaces. All polynomials are functions on the cube. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80
open RhoFloor.Track67 Submodule Module

abbrev Signal (n : ℕ) := Word (Cube n)
abbrev Bank (n : ℕ) := Space (Cube n)
abbrev X {n : ℕ} (i : Fin n) : Signal n := coords id i
abbrev A (n : ℕ) : Bank n := aff X
abbrev Q (n : ℕ) : Bank n := A n ^ 2

variable {n k j d : ℕ} {U V S T : Bank n} {a b f : Signal n}

theorem coordinate (i : Fin n) : X i ∈ A n := aff_mem _ _
theorem unitA : 1 ≤ A n := aff_one _
theorem aq : A n ≤ Q n := by simpa using pow_up (@unitA n) (show 1 ≤ 2 by decide)
theorem prodQ (ha : a ∈ A n) (hb : b ∈ A n) : a*b ∈ Q n := by
  rw [Q, sq]; exact mul_mem_mul ha hb

theorem const_mem (c : B) (ho : 1 ≤ S) : (fun _ => c : Signal n) ∈ S := by
  rcases bit c with rfl | rfl
  · exact zero_mem _
  · exact one_le.mp ho

def Same (V : Bank n) (x y : Cube n) := ∀ q ∈ V, q x = q y

theorem same_one (x y : Cube n) : Same 1 x y := by
  intro q h; rcases const_cases h with rfl|rfl <;> rfl

theorem same_plus {x y : Cube n} :
    Same (plus V a) x y ↔ Same V x y ∧ a x = a y := by
  constructor
  · exact fun h => ⟨fun _ hq => h _ (mem_sup_left hq), h _ (new_mem V a)⟩
  rintro ⟨h,ha⟩ q hq
  rcases cases_plus hq with hq|⟨p,hp,rfl⟩
  · exact h _ hq
  simp [h _ hp,ha]

/-- Local sections have ambient polynomial representatives on each nonempty fiber. -/
def flat (V S : Bank n) : Bank n where
  carrier := {f | ∀ x, ∃ p ∈ S, ∀ y, Same V x y → f y = p y}
  zero_mem' := fun _ => ⟨0,zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg x
    obtain ⟨p,hp,ep⟩ := hf x
    obtain ⟨q,hq,eq⟩ := hg x
    exact ⟨_,add_mem hp hq,fun y hy => congrArg₂ (· + ·) (ep y hy) (eq y hy)⟩
  smul_mem' := by
    intro c f hf x
    obtain ⟨p,hp,ep⟩ := hf x
    exact ⟨_,S.smul_mem c hp,fun y hy => congrArg (c • ·) (ep y hy)⟩

theorem global_flat : S ≤ flat V S := fun f hf _ => ⟨f,hf,fun _ _ => rfl⟩
theorem refine_flat (h : U ≤ V) : flat U S ≤ flat V S := by
  intro f hf x
  obtain ⟨p,hp,ep⟩ := hf x
  exact ⟨p,hp,fun y hy => ep y (fun q hq => hy q (h hq))⟩

theorem raise_flat (h : S ≤ T) : flat V S ≤ flat V T := by
  intro f hf x
  obtain ⟨p,hp,ep⟩ := hf x
  exact ⟨p,h hp,ep⟩

theorem frozen (h : a ∈ V) : a ∈ flat V 1 :=
  fun x => ⟨_,const_mem (a x) le_rfl,fun _ hy => (hy a h).symm⟩

theorem flat_mul (ha : a ∈ flat V S) (hb : b ∈ flat V T) : a*b ∈ flat V (S*T) := by
  intro x
  obtain ⟨p,hp,ep⟩ := ha x
  obtain ⟨q,hq,eq⟩ := hb x
  exact ⟨_,mul_mem_mul hp hq,fun y hy => congrArg₂ (· * ·) (ep y hy) (eq y hy)⟩

theorem flat_prod (ha : a ∈ flat V (A n)) (hb : b ∈ flat V (A n)) :
    a*b ∈ flat V (Q n) := by rw [Q,sq]; exact flat_mul ha hb

theorem flat_scale (ha : a ∈ flat V 1) (hb : b ∈ flat V S) : a*b ∈ flat V S := by
  simpa using flat_mul ha hb

theorem flat_one : flat 1 S = S := by
  refine le_antisymm (fun f hf => ?_) global_flat
  obtain ⟨p,hp,ep⟩ := hf 0
  rwa [show f = p from funext fun y => ep y (same_one 0 y)]

private theorem branch (hf : f ∈ flat (plus V a) S) (c : B) :
    ∃ p ∈ flat V S, ∀ y, a y = c → f y = p y := by
  classical
  let tag (x : Cube n) := fun q : V => q.val x
  have get (t : V → B) : ∃ p ∈ S, ∀ y, tag y = t → a y = c → f y = p y := by
    by_cases h : ∃ x, tag x = t ∧ a x = c
    · obtain ⟨x,ht,hx⟩ := h
      obtain ⟨p,hp,ep⟩ := hf x
      exact ⟨p,hp,fun y hy hcy => ep y (same_plus.mpr
        ⟨fun q hq => congrFun (ht.trans hy.symm) ⟨q,hq⟩,hx.trans hcy.symm⟩)⟩
    exact ⟨0,zero_mem _,fun y hy hc => (h ⟨y,hy,hc⟩).elim⟩
  choose p hp ep using get
  refine ⟨fun y => p (tag y) y,?_,fun y => ep _ y rfl⟩
  intro x
  refine ⟨_,hp (tag x),fun y hy => ?_⟩
  change p (tag y) y = _
  rw [show tag y = tag x from funext fun q => (hy _ q.property).symm]

theorem split_flat (hf : f ∈ flat (plus V a) S) :
    ∃ p ∈ flat V S, ∃ q ∈ flat V S, f = p + a*q := by
  obtain ⟨p,hp,ep⟩ := branch hf 0
  obtain ⟨q,hq,eq⟩ := branch hf 1
  refine ⟨p,hp,_,add_mem hp hq,?_⟩
  ext y
  rcases bit (a y) with h|h
  · simp [h,ep y h]
  · simp [h,eq y h,← add_assoc]

theorem descend (hf : f ∈ flat (plus V a) (A n ^ d)) (ha : a ∈ flat V (A n ^ j)) :
    f ∈ flat V (A n ^ (d+j)) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := split_flat hf
  refine add_mem (raise_flat (pow_up unitA (Nat.le_add_right ..)) hp) ?_
  rw [pow_add,mul_comm a]; exact flat_mul hq ha

inductive Kind | linear | sr | quad | tri
  deriving DecidableEq

def SR (f : Signal n) := ∃ u ∈ A n, ∃ v ∈ A n, ∃ l ∈ A n, f = u*v + l

def legal (V : Bank n) (a : Signal n) : Kind → Prop
  | .linear => a ∈ A n
  | .sr => SR a
  | .quad => a ∈ Q n
  | .tri => a ∈ flat V (Q n)

inductive Tests (t : Kind) : ℕ → Bank n → Prop
  | start : Tests t 0 1
  | step {k : ℕ} {V : Bank n} {a : Signal n} : Tests t k V → legal V a t → Tests t (k+1) (plus V a)

variable {t : Kind}

theorem sr_affine (ha : a ∈ A n) : SR a :=
  ⟨0,zero_mem _,0,zero_mem _,a,ha,by simp⟩
theorem sr_quad (h : SR a) : a ∈ Q n := by
  obtain ⟨u,hu,v,hv,l,hl,rfl⟩ := h
  exact add_mem (prodQ hu hv) (aq hl)

theorem legal_affine (ha : a ∈ A n) : legal V a t := by
  cases t
  · exact ha
  · exact sr_affine ha
  · exact aq ha
  · exact global_flat (aq ha)

theorem legal_flat (h : legal V a t) : a ∈ flat V (Q n) := by
  cases t
  · exact global_flat (aq h)
  · exact global_flat (sr_quad h)
  · exact global_flat h
  · exact h

theorem Tests.degree (h : Tests t k V) (hf : f ∈ flat V (A n ^ d)) :
    f ∈ A n ^ (d+2*k) := by
  induction h generalizing d with
  | start => simpa [flat_one] using hf
  | @step k V a _ ha ih =>
    rw [show d+2*(k+1) = d+2+2*k by omega]
    exact ih (descend hf (legal_flat ha))

theorem Tests.linear_degree (h : Tests .linear k V) (hf : f ∈ flat V (A n ^ d)) :
    f ∈ A n ^ (d+k) := by
  induction h generalizing d with
  | start => simpa [flat_one] using hf
  | @step k V a _ ha ih =>
    rw [show d+(k+1) = d+1+k by omega]
    exact ih (descend hf (j := 1) (global_flat (by rw [pow_one]; exact ha)))

end RhoFloor.Track80
