module

public import RhoFloor.Frontier.Track79Cell

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

variable {V : Type} [AddCommGroup V] [Module Bit V]
open Submodule

def tags : (l : List (Gate V)) → V → Fin l.length → Bit
  | [], _ => Fin.elim0
  | g::l, x => Fin.cons (g.1 x) (tags l x)

def locus (l : List (Gate V)) (i : Fin l.length → Bit) := {x | tags l x = i}

omit [AddCommGroup V] [Module Bit V] in
theorem locus_cons (g : Gate V) (l : List (Gate V)) (i : Fin (g::l).length → Bit) (x : V) :
    x ∈ locus (g::l) i ↔ g.1 x = i 0 ∧ x ∈ locus l (Fin.tail i) := by
  change Fin.cons (g.1 x) (tags l x) = i ↔ _ ∧ tags l x = Fin.tail i
  constructor
  · intro h
    exact ⟨(congrFun h 0),funext fun j => congrFun h j.succ⟩
  · rintro ⟨h,h2⟩; rw [h,h2,Fin.cons_self_tail]

omit [Module Bit V] in
theorem freeze_all (l : List (Gate V)) (hl : Legal l) (i : Fin l.length → Bit) :
    (∀ x ∈ locus l i, ∀ y ∈ locus l i, ∀ z ∈ locus l i, x+(y+z) ∈ locus l i) ∧
    ∀ w ∈ wires l, ∃ u ∈ RM V 1, ∀ x ∈ locus l i, w x = u x := by
  induction l with
  | nil =>
    exact ⟨fun _ _ _ _ _ _ => funext fun j => Fin.elim0 j,fun w hw => ⟨w,hw,fun _ _ => rfl⟩⟩
  | cons g l ih =>
    obtain ⟨hf,hw⟩ := ih hl.1 (Fin.tail i)
    obtain ⟨u,hu,he⟩ := hw _ hl.2.1
    simp only [locus_cons]
    constructor
    · rintro x ⟨hx,ax⟩ y ⟨hy,ay⟩ z ⟨hz,az⟩
      have ht := hf _ ax _ ay _ az
      refine ⟨?_,ht⟩
      rw [he _ ht,affine_step hu,affine_step hu,← he _ ax,← he _ ay,← he _ az,hx,hy,hz,
        ← add_assoc (i 0) (i 0),twice,zero_add,twice,add_zero]
    intro w h
    rw [wires] at h
    rcases peel h with h|⟨a,ha,rfl⟩
    · obtain ⟨b,hb,hb'⟩ := hw w h
      exact ⟨b,hb,fun x hx => hb' x hx.2⟩
    obtain ⟨b,hb,hb'⟩ := hw a ha
    obtain ⟨v,hv,hv'⟩ := hw _ hl.2.2
    exact ⟨i 0 • v+b,add_mem (smul_mem _ _ hv) hb,fun x hx => by
      simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hx.1,hv' _ hx.2,hb' _ hx.2]⟩

variable [Fintype V]

open Classical in
def part {I : Type} (t : V → I) (i : I) := univ.filter fun x => t x = i

omit [AddCommGroup V] [Module Bit V] in
@[simp] theorem mem_part {I : Type} (t : V → I) (i : I) (x : V) :
    x ∈ part t i ↔ t x = i := by simp [part]

def QuadCell (f : BoolFn V) (S : Finset V) :=
  Flat S ∧ ∃ q ∈ RM V 2, ∀ x ∈ S, f x = q x

theorem partition_quad (C : Circuit V) {f : BoolFn V} (hf : f ∈ wires C.gates)
    (hs : 1 ≤ C.mcSize) :
    ∃ t : V → (Fin (C.mcSize-1) → Bit), ∀ i, QuadCell f (part t i) := by
  rcases C with ⟨_|⟨g,l⟩,hl⟩
  · simp [Circuit.mcSize] at hs
  refine ⟨tags l,fun i => ?_⟩
  obtain ⟨h,ha⟩ := freeze_all l hl.1 i
  have e (x : V) : x ∈ part (tags l) i ↔ x ∈ locus l i := mem_part _ _ _
  refine ⟨fun x hx y hy z hz => (e _).mpr (h x ((e x).mp hx) y ((e y).mp hy) z ((e z).mp hz)),?_⟩
  change f ∈ wires (g::l) at hf
  rw [wires] at hf
  rcases peel hf with h'|⟨w,hw,rfl⟩
  · obtain ⟨q,hq,he⟩ := ha f h'
    exact ⟨q,affine_low le_rfl hq,fun x hx => he x ((e x).mp hx)⟩
  obtain ⟨u,hu,eu⟩ := ha _ hl.2.1
  obtain ⟨v,hv,ev⟩ := ha _ hl.2.2
  obtain ⟨b,hb,eb⟩ := ha w hw
  refine ⟨u*v+b,add_mem (mul_low hu hv) (affine_low le_rfl hb),fun x hx => ?_⟩
  have hx' := (e x).mp hx
  simp only [Pi.add_apply,Pi.mul_apply,eu _ hx',ev _ hx',eb _ hx']

variable {I : Type} [Fintype I]

omit [AddCommGroup V] [Module Bit V] in
theorem total_fraction (t : V → I) [Nonempty V] : ∑ i, fraction (part t i) = 1 := by
  classical
  simp only [fraction,part,← sum_div,← Nat.cast_sum,card_filter]
  rw [sum_comm]
  simp [Fintype.card_ne_zero]

omit [AddCommGroup V] [Module Bit V] in
theorem heavy (t : V → I) [Nonempty V] :
    ∃ i, (Fintype.card I : ℚ)⁻¹ ≤ fraction (part t i) := by
  have : Nonempty I := Nonempty.map t inferInstance
  by_contra! hn
  have h := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hn i
  rw [total_fraction] at h
  simp [Fintype.card_ne_zero] at h

theorem mc_magic (C : Circuit V) {f : BoolFn V} (hf : f ∈ wires C.gates)
    (hs : 1 ≤ C.mcSize) : magic f ≤ 4 * ((C.mcSize-1 : ℕ) : ℝ) := by
  obtain ⟨t,ht⟩ := partition_quad C hf hs
  obtain ⟨i,hi⟩ := heavy t
  obtain ⟨h,q,hq,he⟩ := ht i
  have hm := (pow_le_pow_left₀ (by positivity) hi 4).trans (flat_magic h hq he)
  simp only [Fintype.card_fun,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2] at hm
  have hm' : (((2:ℝ)^(C.mcSize-1))⁻¹)^4 ≤ (fourth f : ℝ) := by
    push_cast at hm
    simpa using (Rat.cast_le (K := ℝ)).mpr hm
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hm'
  rw [Real.logb_pow,Real.logb_inv,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at hh
  unfold magic
  push_cast at hh
  linarith

end
end RhoFloor.Track79
