module

public import RhoFloor.Frontier.Track79Pivot

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

open Compile
variable [Fintype J]
def skip (z : J) := (univ : Finset J).offDiag.filter fun q => q.1 ≠ z

@[simp] theorem skip_mem (z i j : J) : (i,j) ∈ skip z ↔ i ≠ j ∧ i ≠ z := by simp [skip]

theorem skip_count (z : J) :
    (skip z).card + (Fintype.card J-1) = 2*(Fintype.card J).choose 2 := by
  have he : (univ : Finset J).offDiag.filter (fun q => ¬q.1 ≠ z) =
      {z} ×ˢ univ.erase z := by
    ext ⟨i,j⟩
    simp [and_comm]; grind
  have h := card_filter_add_card_filter_not (s := (univ : Finset J).offDiag) (fun q => q.1 ≠ z)
  rw [he,card_product,card_singleton,one_mul,card_erase_of_mem (mem_univ z),
    ordered_cost,card_univ] at h
  exact h

theorem two_cost (n m : ℕ) (hn : 3 ≤ n) (hm : m+(n-1) = 2*n.choose 2) :
    n.choose 2-2 + n.choose 2 + m + m + (n.choose 2-1) ≤ 7*n.choose 2-7 := by
  have h : 3 ≤ n.choose 2 := Nat.choose_le_choose 2 hn
  omega

theorem gr2_compile {V : Type} [AddCommGroup V] (f : V → Form J 2)
    (h : ∀ s, (fun x => f x s) ∈ RM V 1) (hn : 3 ≤ Fintype.card J) :
    Budget (7*(Fintype.card J).choose 2-7) (lamp fun x => Cone (f x)) := by
  obtain ⟨z,_,hz⟩ := exists_min_image (univ : Finset J) id
    (card_pos.mp (by rw [card_univ]; omega))
  have hz' (j : J) : z ≤ j := hz j (mem_univ _)
  obtain ⟨C,p,hc,hc',hp,hp'⟩ := pivot_circuit (by omega) (start V) f h
  let a (x) := chosen (p x) 0
  let b (x) := chosen (p x) 1
  let u (j) (x) := edge (a x) j (f x)
  let v (j) (x) := edge (b x) j (f x)
  let S := (univ ×ˢ univ : Finset (J × J)).filter fun q => q.1 < q.2
  have hr (i j : J) : (fun x => edge i j (f x)) ∈ haveWire C := hc' (read_entry (C := start V) h _)
  have hu (x : V) (j : J) (hj : (a x,j) ∉ S) : u j x = 0 := by
    have he : j ≤ a x := le_of_not_gt (fun h => hj (by simp [S,h]))
    rcases he.eq_or_lt with rfl|he
    · exact repeat_zero (by decide : (0:Fin 2) ≠ 1) (by rfl)
    exact below_pivot (hp' x) ![a x,j] 1 he
  obtain ⟨D,hd,hcd,hu'⟩ := gather C S a (fun g => hp fun t => g (chosen t 0))
    (fun i j x => edge i j (f x)) hr hu
  have hv (x : V) (j : J) (hj : (b x,j) ∉ skip z) : v j x = 0 := by
    have hb : b x ≠ z := ((hz' _).trans_lt (smaller_pair (p x))).ne'
    have e : b x = j := by simpa [hb] using hj
    exact repeat_zero (by decide : (0:Fin 2) ≠ 1) e
  obtain ⟨E,he,hde,hv'⟩ := gather D (skip z) b (fun g => hcd (hp fun t => g (chosen t 1)))
    (fun i j x => edge i j (f x)) (fun i j => hcd (hr i j)) hv
  let G (q : J × J) := u q.1 * v q.2
  obtain ⟨F,hf,hef,hg⟩ := batch E (skip z) (fun q => u q.1) (fun q => v q.2)
    (fun q _ => ⟨hde (hu' q.1),hv' q.2⟩)
  have hx (i j : J) (hij : i ≠ j) : G (i,j) ∈ haveWire F := by
    by_cases hi : i = z
    · subst i
      have hz0 : u z = 0 := funext fun x => hu x z (by simp [S,(hz' (a x)).not_gt])
      simp [G,hz0]
    exact hg _ ((skip_mem _ _ _).mpr ⟨hij,hi⟩)
  let g (s : Edge J 2) (x : V) := plucker (decoded (f x) (p x)) s
  have hw (s : Edge J 2) : g s ∈ haveWire F := by
    let i := chosen s 0
    let j := chosen s 1
    have hij : i < j := smaller_pair s
    have ee : g s = G (j,i) + G (i,j) := by
      funext x
      change plucker _ _ = _
      rw [← entry_enum s (plucker (decoded (f x) (p x))),← enum2 s]
      change edge i j _ = _
      rw [edge_minor,decoded_pair,decoded_pair]
      change v i x * u j x + u i x * v j x = u j x * v i x + u i x * v j x
      rw [mul_comm (v i x)]
    rw [ee]
    exact add_mem (hx _ _ hij.ne') (hx _ _ hij.ne)
  have hm := check_budget F univ (fun s x => f x s) g fun s =>
    ⟨hef (hde (hcd (hc' (h s)))),hw s⟩
  have eq : Checks (fun s x => f x s) g univ = lamp (fun x => Cone (f x)) := by
    apply lamp_of_iff
    intro x; rw [checks_exact,pivot_correct (hp' x)]
    simp [g,funext_iff,eq_comm]
  rw [eq,hf,he,hd,hc,card_univ,Fintype.card_finset_len,show S.card = (Fintype.card J).choose 2 by
    rw [← card_univ]; exact card_product_filter_lt] at hm
  exact hm.mono (by simpa [start,Circuit.mcSize] using two_cost _ _ hn (skip_count z))

theorem gr2_budget (hn : 3 ≤ Fintype.card J) :
    Budget (7*(Fintype.card J).choose 2-7) (lamp (Cone (J := J) (k := 2))) :=
  gr2_compile id (by intro s y x; simp [cube]) hn

end Grass

end
end RhoFloor.Track79
