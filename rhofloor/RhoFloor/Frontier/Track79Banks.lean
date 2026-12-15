module

public import RhoFloor.Frontier.Track79Compiler

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Compile
open Submodule
variable {V : Type} [AddCommGroup V] {I K : Type}

theorem masked (C : Circuit V) (s : Finset I) (a b : I → BoolFn V)
    (h : ∀ i, a i ∈ haveWire C ∧ b i ∈ haveWire C) (hz : ∀ i ∉ s, a i * b i = 0) :
    ∃ D : Circuit V, D.mcSize = C.mcSize+s.card ∧ haveWire C ≤ haveWire D ∧
      ∀ i, a i * b i ∈ haveWire D := by
  obtain ⟨D,hd,hle,hw⟩ := batch C s a b fun i _ => h i
  refine ⟨D,hd,hle,fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact hw i hi
  · rw [hz i hi]; exact zero_mem _

theorem gather [Fintype I] (C : Circuit V) (s : Finset (I × K)) (p : V → I)
    (hp : ∀ f : I → Bit, f ∘ p ∈ haveWire C)
    (b : I → K → BoolFn V) (hb : ∀ i j, b i j ∈ haveWire C)
    (hz : ∀ x j, (p x,j) ∉ s → b (p x) j x = 0) :
    ∃ D : Circuit V, D.mcSize = C.mcSize+s.card ∧ haveWire C ≤ haveWire D ∧
      ∀ j, (fun x => b (p x) j x) ∈ haveWire D := by
  classical
  let a (q : I × K) := (fun i => if i = q.1 then (1:Bit) else 0) ∘ p
  let c (q : I × K) := b q.1 q.2
  have h (q : I × K) : a q ∈ haveWire C ∧ c q ∈ haveWire C := ⟨hp _,hb _ _⟩
  have he (q : I × K) (hq : q ∉ s) : a q * c q = 0 := by
    obtain ⟨i,j⟩ := q
    funext x
    by_cases hi : p x = i
    · subst i; simp [c,hz x j hq]
    · simp [a,hi]
  obtain ⟨D,hd,hle,hw⟩ := masked C s a c h he
  refine ⟨D,hd,hle,fun j => ?_⟩
  have eq : (fun x => b (p x) j x) = ∑ i, a (i,j) * c (i,j) := by
    funext x
    simp [a,c,ite_mul]
  rw [eq]
  exact Submodule.sum_mem _ (fun i _ => hw (i,j))

def Checks (f g : I → BoolFn V) (s : Finset I) : BoolFn V :=
  ∏ i ∈ s, (1+f i+g i)

omit [AddCommGroup V] in
theorem checks_exact (f g : I → BoolFn V) (s : Finset I) (x : V) :
    Checks f g s x = 1 ↔ ∀ i ∈ s, f i x = g i x := by
  rw [Checks,Finset.prod_apply]
  constructor
  · intro h i hi
    by_contra hn
    have he : (1+f i+g i) x = 0 := by
      rcases bit_cases (f i x) with a|a <;> rcases bit_cases (g i x) with b|b <;>
        simp [a,b] at hn ⊢
    exact one_ne_zero (h.symm.trans (prod_eq_zero hi he))
  · intro h
    apply prod_eq_one
    intro i hi
    simp [h i hi,cancel₂]

theorem check_budget (C : Circuit V) (s : Finset I) (f g : I → BoolFn V)
    (h : ∀ i, f i ∈ haveWire C ∧ g i ∈ haveWire C) :
    Budget (C.mcSize + (s.card-1)) (Checks f g s) := by
  obtain ⟨D,hd,_,hx⟩ := all_gates C s (fun i => 1+f i+g i) fun i _ =>
    add_mem (add_mem (Track61.wire_one _) (h i).1) (h i).2
  exact ⟨D,hd.le,hx⟩

theorem extend_checks (C : Circuit V) {f : BoolFn V} (hf : f ∈ haveWire C) (s : Finset I)
    (g : I → BoolFn V) (h : ∀ i, g i ∈ haveWire C) :
    Budget (C.mcSize+s.card) (f * ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on generalizing C f with
  | empty => simpa using (show Budget C.mcSize f from ⟨C,le_rfl,hf⟩)
  | @insert i s hi ih =>
    let D : Circuit V := ⟨(f,g i)::C.gates,C.legal,hf,h i⟩
    rw [prod_insert hi,← mul_assoc,card_insert_of_notMem hi,
      show C.mcSize+(s.card+1) = D.mcSize+s.card from by
        change _ = C.mcSize+1+s.card; omega]
    exact ih D (mem_sup_right (mem_span_singleton_self _)) (fun j => mem_sup_left (h j))

end Compile

open Classical in
def lamp {V : Type} (P : V → Prop) : BoolFn V := fun x => if P x then 1 else 0

theorem lamp_of_iff {V : Type} {P : V → Prop} {f : BoolFn V} (h : ∀ x, f x = 1 ↔ P x) :
    f = lamp P := by
  funext x
  unfold lamp
  split
  · exact (h x).mpr ‹_›
  · exact (bit_cases _).resolve_right (mt (h x).mp ‹_›)

theorem Budget.mono {V : Type} [AddCommGroup V] {f : BoolFn V} {s t : ℕ}
    (h : Budget s f) (he : s ≤ t) : Budget t f := by
  obtain ⟨C,hc,hf⟩ := h; exact ⟨C,hc.trans he,hf⟩

end
end RhoFloor.Track79
