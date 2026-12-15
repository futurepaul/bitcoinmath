module

public import RhoFloor.Frontier.Track79Triples

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

open Compile Submodule
variable [Fintype J]
abbrev Input (J : Type) := Form J 3
abbrev Choice (J : Type) := Input J → Edge J 3

omit [Fintype J] in
theorem tri_wire (i j l : J) : tri i j l ∈ haveWire (start (Input J)) :=
  read_entry (f := id) (by intro t y x; simp [cube]) _

theorem read_slice (C : Circuit (Input J)) (p : Choice J) (hc : haveWire (start _) ≤ haveWire C)
    (hp : ∀ u : Edge J 3 → Bit, u ∘ p ∈ haveWire C) (h : ∀ x, Pivot x (p x)) :
    ∃ D : Circuit (Input J), D.mcSize = C.mcSize + (increasing J).card ∧
      haveWire C ≤ haveWire D ∧ ∀ i j, (fun x => tri (chosen (p x) 0) i j x) ∈ haveWire D := by
  let a (x) := chosen (p x) 0
  let b (i : J) (q : J × J) : BoolFn (Input J) :=
    if q.1 < q.2 then tri i q.1 q.2 else 0
  have hb (i q) : b i q ∈ haveWire C := by
    unfold b; split
    · exact hc (tri_wire _ _ _)
    · exact zero_mem _
  have hz (x q) (he : (a x,q) ∉ increasing J) : b (a x) q x = 0 := by
    simp only [increasing,mem_filter,mem_univ,true_and] at he
    unfold b; split
    · exact slice_zero (h x) _ _ he ‹_›
    · rfl
  obtain ⟨D,hd,hle,hw⟩ := gather C _ a (fun g => hp fun s => g (chosen s 0)) b hb hz
  refine ⟨D,hd,hle,fun i j => ?_⟩
  rcases lt_trichotomy i j with hh|hh|hh
  · simpa [b,hh,a] using hw (i,j)
  · subst j
    have e (x : Input J) : tri (a x) i i x = 0 :=
      repeat_zero (by decide : (1:Fin 3) ≠ 2) rfl
    exact (show (fun x => tri (a x) i i x) = 0 from funext e).symm ▸ zero_mem _
  · have he (x : Input J) : tri (a x) i j x = tri (a x) j i x := tri_swap _ _ _ _
    change (fun x => tri (a x) i j x) ∈ _
    simp only [he]; simpa [b,hh] using hw (j,i)

variable {z : J} (hz : ∀ i, z ≤ i)

include hz in
theorem read_rows (C : Circuit (Input J)) (p : Choice J)
    (hp : ∀ u : Edge J 3 → Bit, u ∘ p ∈ haveWire C) (h : ∀ x, Pivot x (p x))
    (hw : ∀ i j, (fun x => tri (chosen (p x) 0) i j x) ∈ haveWire C) :
    ∃ D : Circuit (Input J), D.mcSize = C.mcSize + (rest z).offDiag.card + (rest z).offDiag.card ∧
      haveWire C ≤ haveWire D ∧ ∀ i, (fun x => second x (p x) i) ∈ haveWire D ∧
        (fun x => third x (p x) i) ∈ haveWire D := by
  let A i j x := tri (chosen (p x) 0) i j x
  have he (x : Input J) (i j : J) (hi : z < i) (hn : (i,j) ∉ (rest z).offDiag) :
      A i j x = 0 ∧ A j i x = 0 := by
    simp only [rest,mem_offDiag,mem_erase,mem_univ,and_true] at hn
    suffices A j i x = 0 from ⟨(tri_swap _ _ _ _).trans this,this⟩
    by_cases hj : j = z
    · subst j; exact slice_min (h x) hz _
    have eq : i = j := by simpa [hj,hi.ne'] using hn
    subst i; exact repeat_zero (by decide : (1:Fin 3) ≠ 2) rfl
  obtain ⟨D,hd,hcd,hu⟩ := gather C (rest z).offDiag (fun x => chosen (p x) 2)
    (fun g => hp fun s => g (chosen s 2)) (fun i j => A j i) (fun i j => hw j i)
    (fun x j hn => (he x _ j ((hz _).trans_lt (strict3 (p x)).2) hn).2)
  obtain ⟨E,he',hde,hv⟩ := gather D (rest z).offDiag (fun x => chosen (p x) 1)
    (fun g => hcd (hp fun s => g (chosen s 1))) A (fun i j => hcd (hw i j))
    (fun x j hn => (he x _ j ((hz _).trans_lt (strict3 (p x)).1) hn).1)
  exact ⟨E,by rw [he',hd],hcd.trans hde,fun i => ⟨hde (hu i),hv i⟩⟩

include hz in
theorem read_first (C : Circuit (Input J)) (p : Choice J) (hc : haveWire (start _) ≤ haveWire C)
    (hp : ∀ u : Edge J 3 → Bit, u ∘ p ∈ haveWire C) :
    ∃ D : Circuit (Input J), D.mcSize = C.mcSize + (incidences z).card ∧
      haveWire C ≤ haveWire D ∧ ∀ i, (fun x => first x (p x) i) ∈ haveWire D := by
  let q (s : Edge J 3) := (chosen s 1,chosen s 2)
  refine gather C _ (q ∘ p) (fun g => hp (g ∘ q)) (fun t i => tri i t.1 t.2)
    (fun _ _ => hc (tri_wire _ _ _)) ?_
  intro x i he
  by_cases h1 : i = chosen (p x) 1
  · exact repeat_zero (by decide : (0:Fin 3) ≠ 1) h1
  by_cases h2 : i = chosen (p x) 2
  · exact repeat_zero (by decide : (0:Fin 3) ≠ 2) h2
  have hj := (hz _).trans_lt (strict3 (p x)).1
  have hk := hj.trans (strict3 (p x)).2
  exact (he (by simp [q,incidences,rest,hj.ne',hk.ne',(strict3 (p x)).2,h1,h2])).elim

def minor2 (p : Choice J) (a b : J) (x : Input J) :=
  wedge (second x (p x)) (third x (p x)) a b

include hz in
theorem cross_bank (C : Circuit (Input J)) (p : Choice J) (h : ∀ x, Pivot x (p x))
    (hw : ∀ i, (fun x => second x (p x) i) ∈ haveWire C ∧ (fun x => third x (p x) i) ∈ haveWire C) :
    ∃ D : Circuit (Input J), D.mcSize = C.mcSize + (rest z).offDiag.card ∧
      haveWire C ≤ haveWire D ∧ ∀ i j, minor2 p i j ∈ haveWire D := by
  let u (i) (x) := second x (p x) i
  let v (i) (x) := third x (p x) i
  obtain ⟨D,hd,hle,hg⟩ := batch C (rest z).offDiag (fun t => u t.1) (fun t => v t.2)
    (fun _ _ => ⟨(hw _).1,(hw _).2⟩)
  have hw' (i j) (hne : i ≠ j) : u i * v j ∈ haveWire D := by
    have hu : u z = 0 := funext fun x => slice_min (h x) hz _
    have hv : v z = 0 := funext fun x => (tri_swap _ _ _ _).trans (slice_min (h x) hz _)
    by_cases hi : i = z
    · simp [hi,hu]
    by_cases hj : j = z
    · simp [hj,hv]
    exact hg (i,j) (by simp [rest,hi,hj,hne])
  refine ⟨D,hd,hle,fun i j => ?_⟩
  by_cases he : i = j
  · subst i; have he : minor2 p j j = 0 := funext fun _ => twice _
    rw [he]; exact zero_mem _
  exact add_mem (hw' i j he) (hw' j i (Ne.symm he))

end Grass

end
end RhoFloor.Track79
