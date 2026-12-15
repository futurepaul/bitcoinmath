module

public import RhoFloor.Frontier.Track84Cyclic

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {m t : ℕ}

def cuts (h : 2 ≤ t) (h' : t < m) (r : Fin t) : Fin m :=
  ⟨r.val*m/t, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.mul_comm m]; exact Nat.mul_lt_mul_of_pos_right r.isLt (by omega))⟩

def marks (h : 2 ≤ t) (h' : t < m) := univ.image (cuts h h')

def gap (m t : ℕ) := (m+t-1)/t

theorem marks_size (h : 2 ≤ t) (h' : t < m) : (marks h h').card = t := by
  have hm : StrictMono (cuts h h') := by
    intro a b hab
    change a.val*m/t < b.val*m/t
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have le := Nat.div_mul_le_self (a.val*m) t
    have hl := Nat.mul_le_mul_right m (show a.val+1 ≤ b.val from hab)
    rw [Nat.add_mul,Nat.one_mul] at hl
    rw [Nat.succ_mul]
    omega
  rw [marks,card_image_of_injective _ hm.injective,card_univ,Fintype.card_fin]

theorem prev_mark (h : 2 ≤ t) (h' : t < m) (i : Fin m) (hi : i ∉ marks h h') :
    ∃ b ∈ marks h h', b < i ∧ i.val < b.val + gap m t ∧
      ∀ j ∈ marks h h', j ≤ b ∨ i ≤ j := by
  have ht : 0 < t := by omega
  have hm : 0 < m := by omega
  let p := (i.val+1)*t-1
  have ip := Nat.mul_le_mul_right t (show i.val+1 ≤ m from i.isLt)
  have pos : 0 < (i.val+1)*t := Nat.mul_pos (Nat.succ_pos i.val) ht
  let r : Fin t := ⟨p/m,(Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.mul_comm]; unfold p; omega)⟩
  let b := cuts h h' r
  have hb : b ∈ marks h h' := mem_image_of_mem _ (mem_univ _)
  have he : b.val = (p/m)*m/t := rfl
  have hb' : b < i := by
    have ne : b ≠ i := fun e => hi (e ▸ hb)
    have hl : b.val < i.val+1 := by
      rw [he,Nat.div_lt_iff_lt_mul ht]
      have := Nat.div_mul_le_self p m
      unfold p at *
      omega
    omega
  refine ⟨b,hb,hb',?_,?_⟩
  · have he' := Nat.lt_mul_div_succ p hm
    have hu := Nat.lt_mul_div_succ ((p/m)*m) ht
    have hg := Nat.lt_mul_div_succ (m+t-1) ht
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m] at he'
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm t] at hu hg
    rw [he,gap]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le t)
    rw [Nat.add_mul]
    unfold p at *
    rw [Nat.add_mul,Nat.one_mul] at he' hu ⊢
    omega
  intro j hj
  obtain ⟨l,_,rfl⟩ := mem_image.mp hj
  by_cases hl : l.val ≤ p/m
  · exact Or.inl (show l.val*m/t ≤ (p/m)*m/t from
      Nat.div_le_div_right (Nat.mul_le_mul_right m hl))
  right
  change i.val ≤ l.val*m/t
  apply (Nat.le_div_iff_mul_le ht).mpr
  have he' := (Nat.div_lt_iff_lt_mul hm).mp (lt_of_not_ge hl)
  unfold p at he'
  rw [Nat.add_mul,Nat.one_mul] at he'
  omega



theorem dist_after {b i : Fin m} (h : b < i) :
    distance b i = m - i.val + b.val := by
  rw [distance,Fin.val_sub,Nat.mod_eq_of_lt (by omega)]

theorem dist_between {b i j : Fin m} (h : b < i) :
    distance b i < distance b j ↔ b < j ∧ j < i := by
  rw [dist_after h]
  rcases le_or_gt j b with hl|hl
  · rw [distance,Fin.sub_val_of_le hl]; omega
  rw [dist_after hl]; omega

def exposed (M : Finset (Fin m)) (b i : Fin m) :=
  Mᶜ \ (univ.filter (fun j => b < j ∧ j < i))

theorem exposed_size {M : Finset (Fin m)} {b i : Fin m} :
    m - M.card - (i.val-b.val-1) ≤ (exposed M b i).card := by
  have hh : (univ.filter (fun j : Fin m => b < j ∧ j < i)).card ≤ (Ioo b.val i.val).card :=
    card_le_card_of_injOn Fin.val (fun _ h => mem_Ioo.mpr (mem_filter.mp h).2)
      Fin.val_injective.injOn
  rw [Nat.card_Ioo] at hh
  have hl := card_le_card_sdiff_add_card (s := Mᶜ)
    (t := univ.filter (fun j : Fin m => b < j ∧ j < i))
  rw [card_compl,Fintype.card_fin] at hl
  unfold exposed
  omega

end RhoFloor.Track84
