module

public import RhoFloor.Frontier.Track70Sharp

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

open Submodule
variable {W : Type} [AddCommGroup W]

def Budget (s : ℕ) (f : BoolFn W) :=
  ∃ C : Circuit W, C.mcSize ≤ s ∧ f ∈ wires C.gates

theorem one_iff (f : BoolFn W) : Budget 1 f ↔ OneGate f := by
  constructor
  · rintro ⟨⟨l,hl⟩,hs,hf⟩
    have h : l.length ≤ 1 := hs
    change f ∈ wires l at hf
    cases l with
    | nil => exact ⟨0,0,f,zero_mem _,zero_mem _,hf,by simp⟩
    | cons g l =>
      have hn : l = [] := by simpa using h
      subst l
      rw [wires] at hf
      rcases peel hf with h'|⟨e,he,rfl⟩
      · exact ⟨0,0,f,zero_mem _,zero_mem _,h',by simp⟩
      exact ⟨g.1,g.2,e,hl.2.1,hl.2.2,he,rfl⟩
  · rintro ⟨a,b,e,ha,hb,he,rfl⟩
    exact ⟨⟨[(a,b)],trivial,ha,hb⟩,le_rfl,add_mem (mem_sup_right
      (mem_span_singleton_self _)) (mem_sup_left he)⟩

abbrev Color := Bit × Bit
def det2 (a b : Color) := a.1*b.2+a.2*b.1

theorem det2_one : ∀ a b, det2 a b = 1 ↔ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by decide

def polar (f : BoolFn W) (x y : W) := f (x+y)+f x+f y+f 0

theorem polar_product {a b e : BoolFn W} (ha : a ∈ RM W 1) (hb : b ∈ RM W 1)
    (he : e ∈ RM W 1) (x y : W) :
    polar (a*b+e) x y = det2 (a x+a 0,b x+b 0) (a y+a 0,b y+b 0) := by
  simp only [polar,det2,Pi.add_apply,Pi.mul_apply,affine_step ha,affine_step hb,affine_step he]
  ring_nf
  simp [show (2:Bit) = 0 by decide]

variable {J : Type} [Fintype J] [DecidableEq J]
abbrev Word (J : Type) := J → Bit
def unitBit (i : J) : Word J := Pi.single i 1

def dot (a : Word J) (x : Word J) := ∑ i, a i * x i
omit [DecidableEq J] in
theorem dot_affine (a : Word J) : dot a ∈ RM (Word J) 1 := by
  intro y x
  simp [cube,dot,mul_add,sum_add_distrib]

@[simp] theorem dot_unit (a : Word J) (i : J) : dot a (unitBit i) = a i := by
  simp [dot,unitBit,Pi.single_apply]

def realize (c : J → Color) : BoolFn (Word J) :=
  dot (fun i => (c i).1) * dot (fun i => (c i).2) + dot (fun i => (c i).1*(c i).2)

omit [DecidableEq J] in
theorem realize_budget (c : J → Color) : Budget 1 (realize c) :=
  (one_iff _).mpr ⟨_,_,_,dot_affine _,dot_affine _,dot_affine _,rfl⟩

omit [DecidableEq J] in
@[simp] theorem realize_zero (c : J → Color) : realize c 0 = 0 := by simp [realize,dot]
@[simp] theorem realize_unit (c : J → Color) (i : J) : realize c (unitBit i) = 0 := by
  simp [realize]

theorem realize_pair (c : J → Color) (i j : J) :
    realize c (unitBit i + unitBit j) = det2 (c i) (c j) := by
  have h := polar_product (dot_affine fun i => (c i).1) (dot_affine fun i => (c i).2)
    (dot_affine fun i => (c i).1*(c i).2) (unitBit i) (unitBit j)
  change polar (realize c) _ _ = _ at h
  simp only [polar,realize_zero,realize_unit,dot_unit,add_zero] at h
  simpa [dot] using h

omit [Fintype J] in
theorem extract_colors {f : BoolFn (Word J)} (hf : Budget 1 f) :
    ∃ c : J → Color, ∀ i j, polar f (unitBit i) (unitBit j) = det2 (c i) (c j) := by
  obtain ⟨a,b,e,ha,hb,he,rfl⟩ := (one_iff _).mp hf
  exact ⟨fun i => (a (unitBit i)+a 0,b (unitBit i)+b 0),fun _ _ => polar_product ha hb he _ _⟩

namespace Buddy
abbrev Index (J : Type) := J ⊕ J
def matchesGraph (G : SimpleGraph J) (f : BoolFn (Word (Index J))) :=
  f 0 = 0 ∧ (∀ i, f (unitBit i) = 0) ∧
  (∀ i, f (unitBit (.inl i)+unitBit (.inr i)) = 1) ∧
  ∀ i j, G.Adj i j → f (unitBit (.inl i)+unitBit (.inl j)) = 1

def queries (G : SimpleGraph J) := Unit ⊕ Index J ⊕ J ⊕ G.edgeSet

omit [DecidableEq J] in
theorem sizes (G : SimpleGraph J) :
    Nat.card (Index J) = 2*Nat.card J ∧
    Nat.card (queries G) = 3*Nat.card J + Nat.card G.edgeSet + 1 := by
  simp only [queries,Index,Nat.card_sum,show Nat.card Unit = 1 by simp]
  omega

def palette : Fin 3 ≃ {v : Color // v ≠ 0} :=
  Fintype.equivOfCardEq (by decide)

def mate (v : Color) : Color := (v.2,v.1+v.2)
theorem mate_det : ∀ v, v ≠ 0 → det2 v (mate v) = 1 := by decide

theorem reduction (G : SimpleGraph J) :
    G.Colorable 3 ↔ ∃ f, Budget 1 f ∧ matchesGraph G f := by
  constructor
  · rintro ⟨C⟩
    let c (i : J) := (palette (C i)).val
    let d : Index J → Color := Sum.elim c (mate ∘ c)
    refine ⟨realize d,realize_budget _,realize_zero _,realize_unit _,fun i => ?_,fun i j h => ?_⟩
    · rw [realize_pair]
      exact mate_det _ (palette (C i)).property
    · rw [realize_pair,det2_one]
      exact ⟨(palette (C i)).property,(palette (C j)).property,
        fun e => C.valid h (palette.injective (Subtype.ext e))⟩
  · rintro ⟨f,hf,h0,h1,h2,h3⟩
    obtain ⟨c,hc⟩ := extract_colors hf
    have hp (i j : Index J) (h : f (unitBit i+unitBit j) = 1) :
        c i ≠ 0 ∧ c j ≠ 0 ∧ c i ≠ c j :=
      (det2_one _ _).mp (by rw [← hc,polar,h,h0,h1,h1]; simp)
    let d (i : J) : {v : Color // v ≠ 0} := ⟨c (.inl i),(hp _ _ (h2 i)).1⟩
    refine ⟨SimpleGraph.Coloring.mk (fun i => palette.symm (d i)) fun {i j} h e => ?_⟩
    exact (hp _ _ (h3 i j h)).2.2 (congrArg Subtype.val (palette.symm.injective e))
end Buddy

end
end RhoFloor.Track79
