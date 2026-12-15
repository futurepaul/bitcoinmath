module
public import RhoFloor.Frontier.Track91Spatial

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {k : ℕ}
def packed (l : List (Slot k)) := (l.map atom).sum
def active (x : Bits k) := (nz x).toList

theorem pack_active (x : Bits k) : packed (active x) = x ∧ (active x).length = (nz x).card := by
  refine ⟨?_,by simp [active]⟩
  unfold packed active
  rw [← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  funext p
  rw [Finset.sum_apply p (nz x) (fun q => atom q : Slot k → Slot k → ZMod 2)]
  change ∑ q ∈ nz x, Pi.single q (1 : ZMod 2) p = _
  rw [sum_pi_single p (fun _ => (1 : ZMod 2))]
  simp only [in_nz]
  exact (show ∀ z : ZMod 2, (if z ≠ 0 then 1 else 0) = z by decide) _

theorem pack_cons (p : Slot k) (l : List (Slot k)) : packed (p::l) = atom p + packed l := rfl

theorem beta_add (a b c : Bits k) : beta a (b+c) = beta a b + beta a c := by
  rw [beta,H_right,H_left,beta,beta]
  ac_rfl

theorem beta_swap (a b : Bits k) : beta a b = beta b a := add_comm _ _

theorem beta_self (a : Bits k) : beta a a = 0 := char_two _

theorem beta_zero (a : Bits k) : beta a 0 = 0 := by
  have h := beta_add a 0 0
  rw [add_zero,char_two] at h; exact h

def pairs : List (Slot k) → Image k
  | [] => 0
  | a::l => (l.map (fun b => beta (atom a) (atom b))).sum + pairs l

theorem pair_step (a : Slot k) (l : List (Slot k)) :
    pairs (a::l) = beta (atom a) (packed l) + pairs l := by
  rw [pairs]
  congr 1
  induction l with
  | nil => exact (beta_zero _).symm
  | cons b l ih => rw [pack_cons,beta_add,List.map_cons,List.sum_cons,ih]

theorem cross_terms (l : List (Slot k)) :
    S (packed l) = L (packed l) + pairs l := by
  induction l with
  | nil =>
    have hz : outerBits (0 : Bits k) 0 = 0 := by funext p; simp [outerBits,rows,cols]
    change S (0 : Bits k) = L 0 + 0
    rw [S,H,hz,add_zero]
  | cons a l ih =>
    rw [pack_cons,polarize,ih,single_correct,L_add,pair_step]
    ac_rfl

def masks : List (Slot k) → List (Bits k × Bits k)
  | [] => []
  | [_] => []
  | a::b::l => (atom a + packed l,atom b + packed l) :: masks l

theorem mask_step (a b z : Bits k) :
    beta (a+z) (b+z) = beta a (b+z) + beta b z := by
  rw [beta_swap,beta_add,beta_swap (b+z) a,beta_swap (b+z) z,beta_add z,
    beta_self,add_zero,beta_swap z b]

theorem odd_repair (l : List (Slot k)) :
    (masks l).length = l.length/2 ∧
    S (packed l) + ((masks l).map (fun p => beta p.1 p.2)).sum = L (packed l) := by
  have hh : (masks l).length = l.length/2 ∧
      ((masks l).map (fun p => beta p.1 p.2)).sum = pairs l := by
    induction l using List.twoStepInduction with
    | nil => simp [masks,pairs]
    | singleton a => simp [masks,pairs]
    | cons_cons a b l ih _ =>
      rw [masks,List.length_cons,List.length_cons,List.length_cons,ih.1,List.map_cons,
        List.sum_cons,ih.2,mask_step,pair_step,pair_step,pack_cons,add_assoc]
      exact ⟨by omega,add_assoc ..⟩
  exact ⟨hh.1,by rw [hh.2,cross_terms,add_assoc,char_two,add_zero]⟩

def firstMask : List (Slot k) → Bits k
  | [] => 0
  | a::_ => atom a

def oddMask : List (Slot k) → Bits k
  | [] => 0
  | [a] => atom a
  | a::_::l => atom a + oddMask l

theorem mask_two (l : List (Slot k)) (h : l.length ≤ 2) :
    S (packed l) + beta (firstMask l) (packed l) = L (packed l) := by
  suffices he : beta (firstMask l) (packed l) = pairs l by
    rw [he,cross_terms,add_assoc,char_two,add_zero]
  match l with
  | [] => exact beta_self _
  | [a] => simp [firstMask,packed,pairs,beta_self]
  | [a,b] => simp [firstMask,packed,pairs,beta_add,beta_self]
  | _::_::_::_ => simp at h

theorem mask_three (l : List (Slot k)) (h : l.length ≤ 3) :
    S (packed l) + beta (oddMask l) (packed l.tail) = L (packed l) := by
  suffices he : beta (oddMask l) (packed l.tail) = pairs l by
    rw [he,cross_terms,add_assoc,char_two,add_zero]
  match l with
  | [] => exact beta_self _
  | [a] => simp [oddMask,packed,pairs,beta_zero]
  | [a,b] => simp [oddMask,packed,pairs]
  | [a,b,c] => simp [oddMask,packed,pairs,mask_step]; rw [beta_add]
  | _::_::_::_::_ => simp at h; omega

theorem ball_two (x : Bits k) (h : (nz x).card ≤ 2) :
    S x + beta (firstMask (active x)) x = L x := by
  obtain ⟨he,hl⟩ := pack_active x
  simpa only [he] using mask_two (active x) (hl.trans_le h)

theorem ball_three (x : Bits k) (h : (nz x).card ≤ 3) :
    S x + beta (oddMask (active x)) (packed (active x).tail) = L x := by
  obtain ⟨he,hl⟩ := pack_active x
  simpa only [he] using mask_three (active x) (hl.trans_le h)

private theorem four (a b c d : Slot k) :
    let l := [a,b,c,d]
    S (packed l) + beta (oddMask l) (packed l.tail) = L (packed l) + beta (atom b) (atom d) := by
  dsimp only
  rw [cross_terms,add_assoc]
  congr 1
  have h (w x y z : Bits k) : beta (w+y) (x+(y+z)) =
      beta w (x+(y+z)) + (beta x y + beta y z) := by
    rw [beta_swap,beta_add,beta_swap _ w,beta_swap _ y,beta_add y,beta_add y,beta_self,
      zero_add,beta_swap y x]
  simp only [pair_step,pack_cons,oddMask,List.tail_cons,show packed ([] : List (Slot k)) = 0 from rfl,
    add_zero,h,beta_zero,show pairs ([] : List (Slot k)) = 0 from rfl,beta_add (atom b)]
  generalize beta (atom a) _ = A
  generalize beta (atom b) (atom c) = B
  generalize beta (atom b) (atom d) = C
  generalize beta (atom c) (atom d) = D
  calc
    _ = C + (A+A) + (B+B) + (D+D) := by ac_rfl
    _ = C := by rw [char_two,char_two,char_two,add_zero,add_zero,add_zero]

def fourSlots : List (Slot 1) :=
  [(false,0,0),(false,0,1),(false,0,fun _ => 2),(false,1,0)]

theorem fourth_failure :
    (nz (packed fourSlots)).card = 4 ∧ S (packed fourSlots) +
      beta (oddMask fourSlots) (packed fourSlots.tail) ≠ L (packed fourSlots) := by
  constructor
  · have h : nz (packed fourSlots) = fourSlots.toFinset := by
      ext p
      rw [in_nz]
      have h : fourSlots.Nodup := by
        decide
      unfold packed
      rw [← List.sum_toFinset _ h,Finset.sum_apply p fourSlots.toFinset (fun q => atom q : Slot 1 → Slot 1 → ZMod 2)]
      change (∑ q ∈ fourSlots.toFinset, Pi.single q (1 : ZMod 2) p) ≠ 0 ↔ _
      rw [sum_pi_single p (fun _ => (1 : ZMod 2))]
      split <;> simp_all
    rw [h,List.toFinset_card_of_nodup (by decide)]
    rfl
  unfold fourSlots
  rw [four]
  intro e
  have hz := add_left_cancel (e.trans (add_zero _).symm)
  rw [beta,H,H,single_outer,single_outer,ite_eq_left rfl,ite_eq_left rfl,← L_add,← L_zero] at hz
  have he := congrFun (L_injective hz) (false,0,0)
  simp [atom] at he

theorem rectangle_collision {u w v z : V3 k} (hu : u ≠ w) (hv : v ≠ z) :
    let a := atom (false,u,v) + atom (false,w,z)
    let b := atom (false,u,z) + atom (false,w,v)
    (nz a).card ≤ 2 ∧ (nz b).card ≤ 2 ∧ rows a = rows b ∧ cols a = cols b ∧ L a ≠ L b := by
  have h₂ (p q : Slot k) : (nz (atom p + atom q)).card ≤ 2 := by
    have h : nz (atom p + atom q) ⊆ {p,q} := by
      intro i hi
      by_contra hn
      simp at hn
      simp [in_nz,atom,hn] at hi
    exact (card_le_card h).trans (card_le_two)
  have hr (a b : Bits k) (t i) : rows (a+b) t i = rows a t i + rows b t i := by
    simp [rows,sum_add_distrib]
  have hc (a b : Bits k) (t i) : cols (a+b) t i = cols a t i + cols b t i := by
    simp [cols,sum_add_distrib]
  refine ⟨h₂ ..,h₂ ..,?_,?_,?_⟩
  · funext t i; rw [hr,hr,row_atom,row_atom,row_atom,row_atom]
  · funext t i; rw [hc,hc,col_atom,col_atom,col_atom,col_atom,add_comm]
  intro h
  have he := congrFun (L_injective h) (false,u,v)
  simp [atom,hu,hv] at he

theorem no_marginal_repair (u w v z : V3 k) (hu : u ≠ w) (hv : v ≠ z) :
    ¬ ∃ D : (Bool → V3 k → ZMod 2) → (Bool → V3 k → ZMod 2) → Image k,
      ∀ x : Bits k, (nz x).card ≤ 2 → S x + D (rows x) (cols x) = L x := by
  rintro ⟨D,h⟩
  obtain ⟨ha,hb,hr,hc,hn⟩ := rectangle_collision hu hv
  apply hn
  rw [← h _ ha,← h _ hb,hr,hc,S,S,H,H]
  unfold outerBits
  rw [hr,hc]

end RhoFloor.Track91
