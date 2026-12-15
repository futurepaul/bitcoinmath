module

public import RhoFloor.Frontier.Track79CubicCircuit

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

open Compile Submodule
variable [Fintype J]

theorem triple_bank {z : J} (hz : ∀ i, z ≤ i)
    (C : Circuit (Input J)) (p : Choice J) (h : ∀ x, Pivot x (p x))
    (hw : ∀ i, (fun x => first x (p x) i) ∈ haveWire C)
    (hm : ∀ i j, minor2 p i j ∈ haveWire C) :
    ∃ D : Circuit (Input J), D.mcSize = C.mcSize + (incidences z).card ∧
      haveWire C ≤ haveWire D ∧
      ∀ t, (fun x => plucker (decoded x (p x)) t) ∈ haveWire D := by
  let U (i) (x) := first x (p x) i
  obtain ⟨D,hd,hle,hg⟩ := batch C (incidences z) (fun t => minor2 p t.1.1 t.1.2) (fun t => U t.2)
    (fun _ _ => ⟨hm _ _,hw _⟩)
  have he (i j l : J) (hij : i < j) (hl : l ≠ i) (hl' : l ≠ j) :
      minor2 p i j * U l ∈ haveWire D := by
    have hj := (hz i).trans_lt hij
    by_cases hi : i = z
    · have he : minor2 p i j = 0 := by
        subst i; funext x
        have ha : second x (p x) z = 0 := slice_min (h x) hz _
        have hb : third x (p x) z = 0 := (tri_swap _ _ _ _).trans (slice_min (h x) hz _)
        simp [minor2,wedge,ha,hb]
      simp [he]
    exact hg ((i,j),l) (by simp [incidences,rest,hij,hi,hj.ne',hl,hl'])
  refine ⟨D,hd,hle,fun t => ?_⟩
  obtain ⟨h1,h2⟩ := strict3 t
  have h3 := h1.trans h2
  simp only [expand3]
  exact add_mem (add_mem (he _ _ _ h1 h3.ne' h2.ne') (he _ _ _ h3 h1.ne' h2.ne))
    (he _ _ _ h2 h1.ne h3.ne)

theorem gr3_budget (hn : 4 ≤ Fintype.card J) :
    Budget (9*(Fintype.card J).choose 3 + (3*(Fintype.card J)^2-Fintype.card J-28)/2)
      (lamp (Cone (J := J) (k := 3))) := by
  obtain ⟨z,_,hz⟩ := exists_min_image (univ : Finset J) id (card_pos.mp (by rw [card_univ]; omega))
  have hz' (i : J) : z ≤ i := hz i (mem_univ _)
  obtain ⟨C,p,hc,hsc,hp,h⟩ := pivot_circuit (k := 3) (J := J) (by omega)
    (start (Input J)) id (by intro t y x; simp [cube])
  change ∀ x, Pivot x (p x) at h
  obtain ⟨D,hd,hcd,ha⟩ := read_slice C p hsc hp h
  obtain ⟨E,he,hde,hu⟩ := read_rows hz' D p (fun u => hcd (hp u)) h ha
  obtain ⟨F,hf,hef,hw⟩ := read_first hz' E p (hsc.trans (hcd.trans hde)) (fun u => hde (hcd (hp u)))
  obtain ⟨G,hg,hfg,hm⟩ := cross_bank hz' F p h (fun i => ⟨hef (hu i).1,hef (hu i).2⟩)
  obtain ⟨H,hh,hgh,hr⟩ := triple_bank hz' G p h (fun i => hfg (hw i)) hm
  let f (s : Edge J 3) (x : Input J) := x s
  let g (s : Edge J 3) (x : Input J) := plucker (decoded x (p x)) s
  have hh' (t) : f t ∈ haveWire (start _) := by intro y x; simp [cube,f]
  have hb := check_budget H univ f g fun t =>
    ⟨hgh (hfg (hef (hde (hcd (hsc (hh' t)))))),hr t⟩
  have eq : Checks f g univ = lamp Cone := by
    apply lamp_of_iff
    intro x; rw [checks_exact,pivot_correct (h x)]
    simp [f,g,funext_iff,eq_comm]
  rw [eq,hh,hg,hf,he,hd,hc,card_univ,Fintype.card_finset_len,incidence_count,
    ordered_cost,rest,card_erase_of_mem (mem_univ _),card_univ] at hb
  exact hb.mono (by
    simpa only [start,Circuit.mcSize,List.length_nil,zero_add] using
      three_cost _ _ _ hn (increasing_count (J := J)) rfl)

theorem gr3_four : Budget 44 (lamp (Cone (J := Fin 4) (k := 3))) := by
  simpa using gr3_budget (J := Fin 4) (by decide)

end Grass

end
end RhoFloor.Track79
