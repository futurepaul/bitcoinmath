module

public import RhoFloor.Frontier.Track89Differential

@[expose] public section
namespace RhoFloor.Track89
open Finset
noncomputable section

variable {m n r : ℕ} {C A : Finset (Fin r)} {J : Finset (Label m n)}
    {p q : Chain m n r} {s : ℤ}

def cycleExact (m n : ℕ) (C : Finset (Fin r)) : Prop :=
  ∀ (J : Finset (Label m n)) (s : ℤ) (p : Chain m n r), s < C.card →
    low s p → localZero C (diff J p) →
    ∃ v, low (s-2) v ∧ ∀ i ∈ J, localZero C (shift i (p + diff J v))

theorem chain_twice (p : Chain m n r) : p+p = 0 := by
  funext e S
  exact CharTwo.add_self_eq_zero _

theorem shift_add (i : Label m n) (p q : Chain m n r) :
    shift i (p+q) = shift i p + shift i q := rfl

theorem d_restrict (h : ∀ i ∈ J, localZero C (shift i p)) : localZero C (diff J p) := by
  intro e S hs
  rw [d_apply]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro k _
  split
  · exact h i hi e _ (fun x hx => hs x (sdiff_subset hx))
  rfl

theorem face_both {k l : Fin r} (hp : localZero (C.erase l) p)
    (hq : localZero (C.erase k) (p+q)) : localZero ((C.erase k).erase l) q := by
  intro e S hS
  have h := hq e S (fun x hx => (mem_erase.mp (hS x hx)).2)
  have g : fits (C.erase l) S := fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp (hS x hx)).1,(mem_erase.mp (mem_erase.mp (hS x hx)).2).2⟩
  simpa only [Pi.add_apply,hp e S g,zero_add] using h

def projectColors (C : Finset (Fin r)) (p : Chain m n r) : Chain m n r := by
  classical
  exact fun e S => if fits C S then p e S else 0

theorem extend_face (h : low s p) (hA : ∀ k ∈ A, ∀ i ∈ J, localZero (C.erase k) (shift i p)) :
    ∃ v, low s v ∧ localZero C (diff J p + diff J v) ∧
      ∀ k ∈ A, localZero (univ.erase k) (diff J v) := by
  classical
  refine ⟨projectColors C p, ?_, ?_, ?_⟩
  · intro e S hs
    simp [projectColors,h e S hs]
  · rw [← d_add]
    apply d_local
    intro e S hs
    simp [projectColors,hs,CharTwo.add_self_eq_zero]
  intro k hk
  apply d_restrict
  intro i hi e S hs
  unfold shift projectColors
  split
  · rename_i hC
    exact hA k hk i hi e S (fun x hx => mem_erase.mpr ⟨(mem_erase.mp (hs x hx)).1,hC x hx⟩)
  rfl

theorem local_join {t : Chain m n r} (a : localZero C (p+q)) (b : localZero C (q+t)) :
    localZero C (p+t) := by
  have h := local_add a b
  rw [add_assoc,← add_assoc q,chain_twice,zero_add] at h
  exact h

def weightJ (J : Finset (Label m n)) (e : Marks m n) := ∑ i ∈ J, e i

theorem weight_step {i : Label m n} (hi : i ∈ J) (e : Marks m n) :
    weightJ J (e+mark i) = weightJ J e + 1 := by
  simp [weightJ,mark,Pi.single_apply,sum_add_distrib,hi]

private theorem trim (hp : low s p) (J : Finset (Label m n)) :
    ∃ v, low s v ∧ ∀ e S, diff J v e S =
      if weightJ J e = 0 then 0 else diff J p e S := by
  let v : Chain m n r := fun e S => if weightJ J e = 1 then 0 else p e S
  refine ⟨v,fun e S h => by simp [v,hp e S h],fun e S => ?_⟩
  rw [d_apply,d_apply]
  split
  · rename_i hz
    exact sum_eq_zero fun i hi => sum_eq_zero fun k _ => by simp [v,weight_step hi,hz]
  rename_i hz
  exact sum_congr rfl fun i hi => sum_congr rfl fun k _ => by simp [v,weight_step hi,hz]

theorem weight_exists {e : Marks m n} (he : weightJ J e ≠ 0) :
    ∃ i ∈ J, ∃ t, e = t + mark i := by
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero he
  refine ⟨i,hi,e-mark i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst j; simp [mark]; omega
  simp [mark,Pi.single_eq_of_ne hj]

/-- Relative lifting. Clean the previous faces recursively before adding a correction. -/
private theorem clean_faces (hsmall : ∀ B ⊆ C, cycleExact m n B)
    (hs : s+1 < C.card) (hp : low s p) (ha : A ⊆ C)
    (hz : ∀ k ∈ A, localZero (C.erase k) (diff J p)) :
    ∃ v, low s v ∧ localZero C (diff J p + diff J v) ∧
      ∀ k ∈ A, ∀ i ∈ J, localZero (C.erase k) (shift i v) := by
  induction A using Finset.induction_on generalizing C p s with
  | empty =>
    exact ⟨p,hp,by rw [chain_twice]; exact fun _ _ _ => rfl,by simp⟩
  | @insert k A hk ih =>
    have hkC := ha (mem_insert_self k A)
    have hA : A ⊆ C := (subset_insert _ _).trans ha
    have hB : A ⊆ C.erase k := fun l hl =>
      mem_erase.mpr ⟨fun e => hk (e ▸ hl),hA hl⟩
    obtain ⟨v,hv,he,ht⟩ := ih hsmall hs hp hA (fun l hl => hz l (mem_insert_of_mem hl))
    have hcycle := local_add (hz k (mem_insert_self ..)) (local_mono he (erase_subset k C))
    rw [← add_assoc,chain_twice,zero_add] at hcycle
    have hcard := card_erase_of_mem hkC
    by_cases hlt : s < (C.erase k).card
    · obtain ⟨z,hz',hzv⟩ := hsmall _ (erase_subset k C) J s v hlt hv hcycle
      obtain ⟨w,hw,hw'⟩ := trim hz' J
      have hwz (i) (hi : i ∈ J) : localZero (C.erase k) (shift i (v+diff J w)) := by
        intro e S h
        simpa only [shift,Pi.add_apply,hw',weight_step hi,Nat.add_one_ne_zero,ite_false]
          using (show shift i (v+diff J z) e S = 0 from hzv i hi e S h)
      have hprev (l) (hl : l ∈ A) : localZero ((C.erase k).erase l) (diff J w) := by
        intro e S hS
        by_cases he' : weightJ J e = 0
        · simp [hw',he']
        obtain ⟨i,hi,t,rfl⟩ := weight_exists he'
        exact face_both (q := shift i (diff J w)) (ht l hl i hi) (hwz i hi) t S hS
      obtain ⟨u,hu,huw,hzu⟩ := ih
        (fun B hB' => hsmall B (hB'.trans (erase_subset k C))) (by omega) hw hB hprev
      obtain ⟨t,htl,het,hzt⟩ := extend_face hu hzu
      have hep := local_join huw het
      refine ⟨v+diff J t,low_add hv (by simpa using d_low J htl),?_,?_⟩
      · rw [d_add,d_square,add_zero]; exact he
      intro l hl i hi
      rw [shift_add]
      rcases mem_insert.mp hl with rfl|hl
      · have hh := local_join (show localZero (C.erase l) (shift i v + shift i (diff J w)) from hwz i hi)
          (show localZero (C.erase l) (shift i (diff J w)+shift i (diff J t)) from
            fun e S h => hep (e+mark i) S h)
        exact hh
      exact local_add (ht l hl i hi) (fun e S h =>
        hzt l hl (e+mark i) S (fun x hx => mem_erase.mpr
          ⟨(mem_erase.mp (h x hx)).1,mem_univ _⟩))
    omega


theorem glue_faces (hsmall : ∀ B ⊂ C, cycleExact m n B)
    (hs : s < C.card) (hp : low s p)
    (h : ∀ k ∈ C, ∃ v, low (s-2) v ∧ localZero (C.erase k) (p + diff J v)) :
    ∃ v, low (s-2) v ∧ localZero C (p + diff J v) := by
  have lift (A : Finset (Fin r)) (ha : A ⊆ C) :
      ∃ v, low (s-2) v ∧ ∀ l ∈ A, localZero (C.erase l) (p + diff J v) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨0,fun _ _ _ => rfl,by simp⟩
    | @insert k A hk ih =>
      have hkC := ha (mem_insert_self k A)
      obtain ⟨v,hv,he⟩ := ih ((subset_insert _ _).trans ha)
      obtain ⟨w,hw,hwz⟩ := h k hkC
      have h0 : localZero (C.erase k) (p+diff J v+diff J (v+w)) := by
        rw [d_add,add_assoc,← add_assoc (diff J v),chain_twice,zero_add]
        exact hwz
      have h1 (l) (hl : l ∈ A) := face_both (he l hl) h0
      have hcard := card_erase_of_mem hkC
      have h2 : A ⊆ C.erase k := fun l hl =>
        mem_erase.mpr ⟨fun e => hk (e ▸ hl),ha (mem_insert_of_mem hl)⟩
      obtain ⟨z,hz,heq,hclean⟩ := clean_faces
        (fun B hB => hsmall B (lt_of_le_of_lt hB (erase_ssubset hkC)))
        (by omega) (low_add hv hw) h2 h1
      obtain ⟨u,hu,hzu,hprior⟩ := extend_face hz hclean
      refine ⟨v+u,low_add hv hu,fun l hl => ?_⟩
      rw [d_add,← add_assoc]
      rcases mem_insert.mp hl with rfl|hl
      · exact local_join h0 (local_join heq hzu)
      exact local_add (he l hl) (local_mono (hprior l hl) (erase_subset_erase _ (subset_univ C)))
  obtain ⟨v,hv,he⟩ := lift C (Subset.refl _)
  refine ⟨v,hv,fun e S hS => ?_⟩
  by_cases ht : s < S.card
  · exact low_add hp (by simpa using d_low J hv) e S ht
  have hlt : (S.image color).card < C.card := card_image_le.trans_lt (by omega)
  obtain ⟨k,hk,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact he k hk e S fun x hx => mem_erase.mpr
    ⟨fun e' => hout (mem_image.mpr ⟨x,hx,e'⟩),hS x hx⟩
