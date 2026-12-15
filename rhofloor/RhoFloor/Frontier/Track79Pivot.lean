module

public import RhoFloor.Frontier.Track79Banks

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

open Compile Submodule
variable {V : Type} [AddCommGroup V]
def chosen (s : Edge J k) (i : Fin k) := enumeration s i

def Pivot [NeZero k] (p : Form J k) (s : Edge J k) :=
  p = 0 ∨ p s = 1 ∧ ∀ t, p t = 1 → chosen s 0 ≤ chosen t 0

def decoded (p : Form J k) (s : Edge J k) : Frame J k :=
  fun v i => entry p (update (enumeration s) i v)

@[simp] theorem entry_nil (t : Fin k → J) : entry 0 t = 0 := by simp [entry]

theorem pivot_correct [NeZero k] {p : Form J k} {s : Edge J k} (hp : Pivot p s) :
    Cone p ↔ plucker (decoded p s) = p := by
  refine ⟨fun h => ?_,fun e => ⟨_,e⟩⟩
  rcases hp with rfl|⟨hp,_⟩
  · have h0 : decoded (0 : Form J k) s = 0 := by funext v i; simp [decoded]
    rw [h0]; exact funext fun _ => det_zero
  obtain ⟨A,ha,hA⟩ := chart h ((entry_enum s p).trans hp)
  rw [← hA]
  exact congrArg plucker (funext fun v => funext fun i => recover ha v i)

theorem below_pivot [NeZero k] {p : Form J k} {s : Edge J k} (hp : Pivot p s)
    (t : Fin k → J) (i : Fin k) (hi : t i < chosen s 0) : entry p t = 0 := by
  rcases hp with rfl|⟨_,h⟩
  · exact entry_nil _
  rw [entry]
  split
  next ht =>
    apply (bit_cases _).resolve_right
    intro he
    have hv : t i ∈ (edgeOf t ht).val := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    obtain ⟨j,hj⟩ := (show t i ∈ Set.range (enumeration (edgeOf t ht)) by
      rw [enum_range]; exact hv)
    exact hi.not_ge ((h _ he).trans (((enumeration _).monotone (Fin.zero_le j)).trans_eq hj))
  · rfl

theorem repeat_zero {p : Form J k} {t : Fin k → J} {i j : Fin k} (h : i ≠ j)
    (e : t i = t j) : entry p t = 0 := by
  simp [entry,show ¬Injective t from fun ht => h (ht e)]

theorem perm_entry (p : Form J k) (t : Fin k → J) (σ : Equiv.Perm (Fin k)) :
    entry p (t ∘ σ) = entry p t := by
  by_cases ht : Injective t
  · simp only [entry,dite_eq_left (ht.comp σ.injective),dite_eq_left ht]
    congr 1
    apply Subtype.ext
    change univ.image (t ∘ σ) = univ.image t
    rw [← image_image,show univ.image σ = univ from by ext i; simp]
  have h : ¬ Injective (t ∘ σ) := by
    intro he; apply ht; intro i j e
    exact σ.symm.injective (he (by simp [e]))
  simp [entry,h,ht]

theorem read_entry {C : Circuit V} {f : V → Form J k}
    (h : ∀ t, (fun x => f x t) ∈ haveWire C) (t : Fin k → J) :
    (fun x => entry (f x) t) ∈ haveWire C := by
  unfold entry
  split
  · exact h _
  · exact zero_mem _

theorem smaller_pair (s : Edge J 2) : chosen s 0 < chosen s 1 :=
  (enumeration s).strictMono (by decide)

theorem enum2 (s : Edge J 2) : ![chosen s 0,chosen s 1] = (enumeration s : Fin 2 → J) := by
  funext i; fin_cases i <;> rfl

theorem edge_symm (p : Form J 2) (i j : J) : edge i j p = edge j i p := by
  rw [edge,edge,← perm_entry p ![j,i] (Equiv.swap 0 1)]
  congr 1; funext l; fin_cases l <;> rfl

theorem decoded_pair (p : Form J 2) (s : Edge J 2) (i : J) :
    decoded p s i = ![edge (chosen s 1) i p,edge (chosen s 0) i p] := by
  funext j
  fin_cases j
  · change entry _ _ = edge _ _ _
    rw [edge_symm]; congr 1; funext w; fin_cases w <;> rfl
  · change entry _ _ = edge _ _ _
    unfold edge; congr 1; funext w; fin_cases w <;> rfl

variable [Fintype J]

theorem pivot_circuit [NeZero k] (hn : k ≤ Fintype.card J) (C : Circuit V)
    (f : V → Form J k) (h : ∀ t, (fun x => f x t) ∈ haveWire C) :
    ∃ (D : Circuit V) (p : V → Edge J k),
      D.mcSize = C.mcSize + ((Fintype.card J).choose k - 2) ∧
      haveWire C ≤ haveWire D ∧ (∀ u : Edge J k → Bit, u ∘ p ∈ haveWire D) ∧
      ∀ x, Pivot (f x) (p x) := by
  have : Nonempty (Edge J k) := Fintype.card_pos_iff.mp
    (by rw [Fintype.card_finset_len]; exact Nat.choose_pos hn)
  obtain ⟨D,p,hd,hle,hp,hc⟩ := choose_pivot C (fun t x => f x t) (fun t => chosen t 0) h
  rw [Fintype.card_finset_len] at hd
  exact ⟨D,p,hd,hle,hp,fun x => (hc x).imp_left fun he => funext he⟩

omit [LinearOrder J] [Fintype J] in
theorem ordered_cost (s : Finset J) :
    (s.offDiag).card = 2*s.card.choose 2 := by
  have hh := Nat.choose_succ_right_eq s.card 1
  rw [Nat.choose_one_right] at hh
  change s.card.choose 2 * 2 = _ at hh
  rw [offDiag_card,mul_comm 2,hh,Nat.mul_sub,Nat.mul_one]

end Grass

end
end RhoFloor.Track79
