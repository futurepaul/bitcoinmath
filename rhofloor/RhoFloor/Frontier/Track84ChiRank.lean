module

public import RhoFloor.Frontier.Track84Chi

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


attribute [local instance] Fin.instCommRing
variable {m : ℕ}

def segment (r : RingIx m) (k : ℕ) : Finset (RingIx m) :=
  insert r ((range k).image fun j => r+m+(j+1 : ℕ))

theorem segment_next (r : RingIx m) (k : ℕ) :
    segment r (k+1) = insert (r+m+(k+1 : ℕ)) (segment r k) := by
  rw [segment,range_add_one,image_insert,insert_comm,segment]

private theorem interval_val {j : ℕ} (h : j < m) :
    ((m : RingIx m) + (j+1 : ℕ)).val = m+(j+1) := by
  rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem segment_card (r : RingIx m) {k : ℕ} (hk : k ≤ m) :
    (segment r k).card = k+1 := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [segment_next,card_insert_of_notMem,ih (by omega)]
    intro h
    rcases mem_insert.mp h with he|he
    · rw [add_assoc,add_eq_left] at he
      have hh := interval_val (show k < m by omega)
      rw [he,Fin.val_zero] at hh
      omega
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    have h1 := mem_range.mp hj
    rw [add_right_inj] at he
    have hv := congrArg Fin.val he
    rw [Fin.val_natCast,Fin.val_natCast,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv
    omega

theorem segment_inj (hm : 1 ≤ m) : Function.Injective (fun r : RingIx m => segment r m) := by
  have last (r : RingIx m) : r+1 ∉ segment r m := by
    intro h
    rcases mem_insert.mp h with he|he
    · have hn := add_eq_left.mp he
      have : (1 : RingIx m).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
      rw [hn,Fin.val_zero] at this
      contradiction
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    rw [add_assoc,add_right_inj] at he
    have hh := interval_val (mem_range.mp hj)
    rw [he,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at hh
    omega
  intro r q e
  change segment r m = segment q m at e
  have h : r ∈ segment q m := e ▸ (show r ∈ segment r m from mem_insert_self ..)
  rcases mem_insert.mp h with h|h
  · exact h
  obtain ⟨j,hj,he⟩ := mem_image.mp h
  have hl := mem_range.mp hj
  apply (last r _).elim
  rw [e,← he,add_assoc,← Nat.cast_succ]
  by_cases h : j+1 < m
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr h))
  have h' : j+1 = m := by omega
  apply mem_insert.mpr
  left
  rw [h',Nat.cast_succ,add_assoc,← add_assoc (m : RingIx m),full_turn,add_zero]

def shifted (r : RingIx m) (y : RingBits m) (j : RingIx m) := y (r-1+j)

def trail (r : RingIx m) (k : ℕ) (y : RingBits m) :=
  scan (-1) (resets (shifted r y)) (shifted r y) (k+1)

theorem trail_back (r : RingIx m) :
    trail r m = coords (rowBack m) (r+m) := by
  funext y
  obtain ⟨x,rfl⟩ := (rowPerm m).surjective y
  change trail r m (rowChi m x) = rowBack m (rowPerm m x) (r+m)
  have h : shifted r (rowChi m x) = rowChi m (shifted r x) := by
    ext j
    simp [rowChi,shifted,add_assoc,sub_eq_add_neg]
  rw [trail,h,scan_chi _ _ le_rfl,show rowBack m (rowPerm m x) = x from (rowPerm m).left_inv x,
    shifted,Nat.cast_succ,show r-1+((m : RingIx m)+1) = r+m by ring]

theorem trail_top (r : RingIx m) (k : ℕ) :
    trail r k + mon (coords id) (segment r k) ∈ inputs (2*m+1) ^ k := by
  let v := coords (id : RingBits m → _)
  have hv (i) : v i ∈ inputs (2*m+1) := aff_mem _ _
  induction k with
  | zero =>
    have h : trail r 0 = mon v (segment r 0) := by
      ext y; simp [trail,scan,shifted,v,segment,coords]
    rw [h,double]; exact zero_mem _
  | succ k ih =>
    let j := r+(k+1 : ℕ)
    let t := r+m+(k+1 : ℕ)
    have h : trail r (k+1) = v j + (1+v t)*trail r k := by
      funext y
      rw [trail,scan]
      unfold trail
      simp only [resets,shifted,v,coords,id_eq,Pi.add_apply,Pi.one_apply,Pi.mul_apply,
        mul_neg_one,neg_neg,Nat.cast_succ,j,t]
      ring_nf
    have he : trail r (k+1) + mon v (segment r (k+1)) =
        v j + mon v (segment r k) + (1+v t)*(trail r k + mon v (segment r k)) := by
      rw [h,segment_next,mon_insert,mul_add,add_mul (1 : Word (RingBits m)) (v t)
        (mon v (segment r k)),one_mul,← add_assoc,add_right_comm (v j + _),
        add_assoc (v j) (mon v _),← add_assoc (mon v _) (mon v _),double,zero_add,add_right_comm]
    rw [he]
    apply add_mem
    · apply add_mem
      · exact pow_up (aff_one _) (show 1 ≤ k+1 by omega) (by rw [pow_one]; exact hv j)
      have hc : (segment r k).card ≤ k+1 := by
        apply (card_insert_le ..).trans
        exact Nat.add_le_add_right (card_image_le.trans (card_range _).le) _
      exact mon_mem _ hc
    rw [pow_succ']
    exact mul_mem_mul (add_mem (one_le.mp (aff_one _)) (hv t)) ih

theorem top_indicator {n : ℕ} (s t : Finset (Fin n)) (hc : s.card = t.card) :
    moment (mon (coords id) sᶜ) (mon (coords id) t) = if s = t then 1 else 0 := by
  let v := coords (id : Cube n → _)
  have he : mon v sᶜ * mon v t = mon v (sᶜ ∪ t) := by
    clear hc
    induction t using Finset.induction_on with
    | empty => simp [mon]
    | @insert i t hi ih =>
      rw [union_insert,mon_insert,mon_insert,mul_left_comm,ih]
  have h : moment (mon v sᶜ) (mon v t) = ∑ x, mon v (sᶜ ∪ t) x :=
    congrArg (fun w : Word (Cube n) => ∑ x, w x) he
  rw [h]
  split
  · rename_i e
    subst t
    rw [show sᶜ ∪ s = univ by ext; simp,sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [v,coords]
    intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    rw [mon_apply]
    exact prod_eq_zero (mem_univ i) ((bit _).resolve_right hi)
  rename_i hn
  have hl : sᶜ ∪ t ⊂ univ := by
    refine ⟨subset_univ _,fun hh => hn (eq_of_subset_of_card_le (fun j hj => ?_) hc.ge)⟩
    exact (mem_union.mp (hh (mem_univ j))).resolve_left (by simp [hj])
  simpa [v,coords] using missing_sum _ (show (sᶜ ∪ t).card < Fintype.card (Fin n) from
    (card_lt_card hl).trans_eq card_univ)

end RhoFloor.Track84
