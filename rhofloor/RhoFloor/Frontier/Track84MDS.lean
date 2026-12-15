module

public import RhoFloor.Frontier.Track84Dispatch

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {s b k : ℕ} {a : Fin s}

private def pulse (a : Fin s) (l : Bool) (p : Fin b × Fin s) : Word (Fin b × Domain a) :=
  Pi.single (p.1,Sum.inl (l,p.2)) 1

private theorem pulse_lane (p q : Fin b × Fin s) (r l : Bool) :
    lane (a := a) (fun i => pulse a l p (q.1,i)) r q.2 =
    if q = p ∧ r = l then 1 else 0 := by
  simp [lane,pulse,Pi.single_apply,Prod.ext_iff,and_assoc,and_comm]

private theorem pulse_both (p q : Fin b × Fin s) (r : Bool) :
    lane (a := a) (fun i => (pulse a false p + pulse a true p) (q.1,i)) r q.2 =
    if q = p then 1 else 0 := by
  cases r <;> simp [lane,pulse,Pi.single_apply,Prod.ext_iff]

theorem parity_many_forward (hb : 1 ≤ b) (a : Fin s) :
    Exact (copies b (parityMap a)) (b*s) := by
  have : NeZero b := ⟨by omega⟩
  have : NeZero s := ⟨by have := a.isLt; omega⟩
  refine ⟨copies_cost (parity_forward _),?_⟩
  rintro k ⟨P,p,hp⟩
  rw [← show Fintype.card (Fin b × Fin s) = b*s by simp]
  apply rectangles p (fun _ => 0) (fun j => pulse a false j + pulse a true j)
    (pulse a false) (pulse a true) (fun _ => zero_add _)
  intro i
  refine ⟨_,hp (aff_mem _ (i.1,Sum.inr i.2)),fun j => ?_⟩
  have h0 : lane (a := a) 0 false i.2 = 0 := by simp [lane]
  change lane (a := a) 0 false i.2 * _ + _ + (_ + _) = _
  simp only [coords,copies,parityMap,Sum.elim_inr]
  rw [h0,zero_mul,zero_add,pulse_both,pulse_both,pulse_lane,pulse_lane,pulse_lane,pulse_lane]
  by_cases h : j = i <;> simp [h,Ne.symm]

abbrev Row (a : Fin s) (b : ℕ) := Fin b × Bool × Controls a

def testBlock (a : Fin s) (d : Bool) (c : B) (p : Row a b) (j : Fin b) :=
  vertex a (if d && decide (j = p.1) then p.2.2.val else a) p.2.1 (if j = p.1 then c else 0)

def testMany (a : Fin s) (d : Bool) (c : B) (p : Row a b) : Word (Fin b × Target s) :=
  fun j => testBlock a d c p j.1 j.2

theorem test_square (p : Row a b) :
    testMany a false 0 p + testMany a false 1 p = testMany a true 0 p + testMany a true 1 p := by
  ext ⟨j,l|l⟩ <;> simp [testMany,testBlock,vertex]

theorem test_lane {G} (h : SectionOf (copies b (parityMap a)) G)
    (p q : Row a b) (d : Bool) (c : B) :
    lane (a := a) (fun j => G (testMany a d c p) (q.1,j)) q.2.1 q.2.2.val =
      hole (if d && decide (q.1 = p.1) then p.2.2.val else a)
        (if q.2.1 = p.2.1 then (if q.1 = p.1 then c else 0) else 0) q.2.2.val := by
  have get (j : Fin b) : ∃ x, parityMap a x = testBlock a d c p j :=
    (vertex_forced ..).1
  choose x hx using get
  have e : copies b (parityMap a) (fun j => x j.1 j.2) = testMany a d c p :=
    funext fun j => congrFun (hx j.1) j.2
  have he := h (fun j => x j.1 j.2)
  rw [e] at he
  have hj : parityMap a (fun j => G (testMany a d c p) (q.1,j)) = testBlock a d c p q.1 :=
    funext fun j => congrFun he (q.1,j)
  exact (vertex_forced ..).2 _ hj _ _

theorem parity_many_lower (hs : 2 ≤ s) (hb : 1 ≤ b) {G}
    (h : SectionOf (copies b (parityMap a)) G) (hc : Computes G k) :
    b*(2*s-2) ≤ k := by
  have : NeZero b := ⟨by omega⟩
  have hd : Fintype.card (Controls a) = s-1 := by
    unfold Controls; simp [Fintype.card_subtype_compl]
  have : Nonempty (Controls a) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P,p,hp⟩ := hc
  rw [← show Fintype.card (Row a b) = b*(2*s-2) by
    unfold Row
    rw [Fintype.card_prod,Fintype.card_prod,hd,Fintype.card_fin,Fintype.card_bool]
    congr 1; omega]
  apply rectangles p _ _ _ _ test_square
  intro q
  let read (z : Word (Fin b × Target s)) := lane (a := a) (fun j => G z (q.1,j)) q.2.1 q.2.2.val
  have hr : read ∈ P := by
    unfold read lane
    simp only [dite_eq_left q.2.2.property]
    exact add_mem (hp (aff_mem (coords G) (q.1,Sum.inl (q.2.1,q.2.2.val))))
      (hp (aff_mem (coords G) (q.1,Sum.inr (q.2.1,q.2.2))))
  refine ⟨read,hr,fun i => ?_⟩
  unfold read
  rw [test_lane h,test_lane h,test_lane h,test_lane h]
  by_cases h1 : q.1 = i.1
  · by_cases h2 : q.2.1 = i.2.1 <;> by_cases h3 : q.2.2 = i.2.2 <;>
      simp [hole,h1,h2,h3,q.2.2.property,i.2.2.property,Prod.ext_iff,Subtype.val_inj,eq_comm]
  simp [h1,Prod.ext_iff,Ne.symm h1]

theorem parity_many_exact (a : Fin s) (hs : 3 ≤ s) (hb : 1 ≤ b) :
    Exact (copies b (parityMap a)) (b*s) ∧
    (∃ G, SectionOf (copies b (parityMap a)) G ∧ Computes G (b*(2*s-2))) ∧
    ∀ G, SectionOf (copies b (parityMap a)) G → ∀ k, Computes G k → b*(2*s-2) ≤ k := by
  obtain ⟨G,hG,hc⟩ := parity_upper a
  exact ⟨parity_many_forward hb _,⟨_,copies_section hG,copies_cost hc⟩,
    fun _ h _ => parity_many_lower (by omega) hb h⟩

end RhoFloor.Track84
