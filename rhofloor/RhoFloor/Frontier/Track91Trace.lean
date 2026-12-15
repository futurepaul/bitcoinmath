module
public import RhoFloor.Frontier.Track91Borrow

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Track67 RhoFloor.Track84 Finset Module Submodule

variable {n : ℕ}

def frame (i : Lane n) (t : Fin 11) (x : Registers n) :=
  (borrowTrace (x i) (x (nextLane i))).getD t.val (false,0,0,0)

def live (W : Space (Registers n)) (i : Lane n) (t : Fin 11) :=
  plus (plus (plus W (fun x => (frame i t x).2.1)) (fun x => (frame i t x).2.2.1))
    (fun x => (frame i t x).2.2.2)

private theorem pure_wire (i : Lane n) (a : Cube 4 → B) :
    (fun x : Registers n => a (x i)) ∈ baseWords n :=
  bank_mem (V := fun _ => ⊤) (mem_univ i) (show a ∈ (⊤ : Space (Cube 4)) from mem_top)

private theorem controls_clean (i : Lane n) (t : Fin 11) :
    (fun x => (frame i t x).2.1) ∈ baseWords n ∧
    (fun x => (frame i t x).2.2.1) ∈ baseWords n := by
  have a := pure_wire i scratch
  have z := pure_wire i (fun x => x 2)
  have u := pure_wire (nextLane i) (fun x => x 0)
  have v := pure_wire (nextLane i) (fun x => x 1)
  have c := add_mem a u
  have d := add_mem z v
  have e := add_mem c u
  have g := add_mem d v
  have h := add_mem g v
  have l := add_mem h v
  have m := add_mem e a
  fin_cases t
  · exact ⟨a,z⟩
  · exact ⟨c,z⟩
  · exact ⟨c,d⟩
  · exact ⟨c,d⟩
  · exact ⟨e,d⟩
  · exact ⟨e,g⟩
  · exact ⟨e,g⟩
  · exact ⟨e,h⟩
  · exact ⟨e,h⟩
  · exact ⟨e,l⟩
  exact ⟨m,l⟩

private theorem target_frames (i : Lane n) (t : Fin 11) (x : Registers n) :
    (frame i t x).2.2.2 =
      if t.val < 3 then x i 3 else if t.val < 6 then stock (i,false) x else
      if t.val < 8 then stock (i,true) x else x i 3 + scratch (x i) * x i 2 := by
  unfold frame
  rw [← List.getD_map _ _ (fun p : Bool × B × B × B => p.2.2.2),
    (borrow_clean _ _).2.2.2]
  fin_cases t <;> rfl

theorem trace_class (i : Lane n) (t : Fin 11) (W : Space (Registers n)) (h : W ≤ baseWords n) :
    live W i t ≤ baseWords n ∨
      ∃ b, live W i t ≤ plus (baseWords n) (stock (i,b)) ∧ stock (i,b) ∈ live W i t := by
  obtain ⟨ha,hz⟩ := controls_clean i t
  have hq := plus_le (plus_le h ha) hz
  unfold live
  by_cases he : t.val < 3
  · left
    apply plus_le hq
    simp only [target_frames,he,ite_true]
    exact pure_wire i (fun x => x 3)
  by_cases hl : t.val < 6
  · right
    simp only [target_frames,he,hl,ite_false,ite_true]
    exact ⟨false,plus_le (hq.trans le_sup_left) (new_mem _ _),new_mem _ _⟩
  by_cases hu : t.val < 8
  · right
    simp only [target_frames,he,hl,hu,ite_false,ite_true]
    exact ⟨true,plus_le (hq.trans le_sup_left) (new_mem _ _),new_mem _ _⟩
  left
  apply plus_le hq
  simp only [target_frames,he,hl,hu,ite_false]
  exact pure_wire i (fun x => x 3 + scratch x * x 2)

def fullHistory (W : Lane n → Space (Registers n)) := ⨆ i, ⨆ t, live (W i) i t

private theorem stock_mem (W : Lane n → Space (Registers n)) (p : Lane n × Bool) :
    stock p ∈ live (W p.1) p.1 (if p.2 then 6 else 3) := by
  rcases p with ⟨i,b⟩
  have he : stock (i,b) = fun x => (frame i (if b then 6 else 3) x).2.2.2 := by
    funext x; rw [target_frames]; cases b <;> rfl
  rw [he]
  exact new_mem _ _

/-- Other lanes may be on either side of their own clean toggle. Their live
signals are separate. This statement includes all three moving wires at every gate. -/
theorem trace_dimensions (W : Lane n → Space (Registers n)) (hw : ∀ i, W i ≤ baseWords n) :
    (∀ i t, mu univ (live (W i) i t) ≤ 1) ∧
    (∀ i, mu univ (live (W i) i 6) = 1) ∧ mu univ (fullHistory W) = 2*(n+2) := by
  have mono {U V : Space (Registers n)} (h : U ≤ V) : mu univ U ≤ mu univ V :=
    finrank_mono (Submodule.map_mono h)
  have ht (i t) : mu univ (live (W i) i t) ≤ 1 := by
    rcases trace_class i t _ (hw i) with h|⟨b,h,_⟩
    · exact (unmixed_iff.mpr h).trans_le (Nat.zero_le _)
    exact (mono h).trans ((borrowing_peak n (baseWords n) le_rfl i).1 (i,b))
  refine ⟨ht,fun i => le_antisymm (ht i _) ?_,le_antisymm ?_ ?_⟩
  · have hm : plus ⊥ (stock (i,true)) ≤ live (W i) i 6 := plus_le bot_le (stock_mem W (i,true))
    exact (borrowing_peak n ⊥ bot_le i).2.1.ge.trans (mono hm)
  · apply le_trans _ (borrowing_history n (baseWords n) le_rfl).le
    apply mono
    apply iSup_le; intro i; apply iSup_le; intro t
    rcases trace_class i t _ (hw i) with h|⟨b,h,_⟩
    · exact h.trans le_sup_left
    exact h.trans (plus_le le_sup_left (mem_sup_right (lin_mem _ _)))
  have hl : ⊥ ⊔ lin (stock (n := n)) ≤ fullHistory W := by
    apply sup_le bot_le
    apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact (le_iSup₂ (f := fun i t => live (W i) i t) p.1 (if p.2 then 6 else 3)) (stock_mem W p)
  exact (borrowing_history n ⊥ bot_le).ge.trans (mono hl)

end RhoFloor.Track91
