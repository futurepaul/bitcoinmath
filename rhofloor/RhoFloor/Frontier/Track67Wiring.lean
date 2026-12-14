module

public import RhoFloor.Frontier.Track67Circuit

/-!
# Binary elimination by actual NOT and CNOT gates

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open Function
variable {X I : Type} [DecidableEq I] {x y : Reg I X} {i : I} {f a : Word X}
    {s : Finset I} {V : Space X}

def bank (x : Reg I X) (s : Finset I) := aff (fun i : s => x i)
omit [DecidableEq I] in
theorem bank_one (x : Reg I X) (s) : 1 ≤ bank x s := aff_one _
omit [DecidableEq I] in
theorem bank_mem (x : Reg I X) (hi : i ∈ s) : x i ∈ bank x s :=
  aff_mem (fun i : s => x i) ⟨i,hi⟩
omit [DecidableEq I] in
theorem bank_le (h : 1 ≤ V) (hx : ∀ i ∈ s, x i ∈ V) : bank x s ≤ V :=
  aff_le h fun i => hx _ i.property
omit [DecidableEq I] in
theorem bank_mono {t : Finset I} (h : s ⊆ t) : bank x s ≤ bank x t :=
  bank_le (bank_one ..) fun _ hi => bank_mem _ (h hi)

omit [DecidableEq I] in
theorem bank_agree (h : ∀ i ∈ s, x i = y i) : bank x s = bank y s := by
  unfold bank; rw [show (fun i : s => x i) = (fun i : s => y i) from funext fun i => h i i.property]

omit [DecidableEq I] in
theorem bank_univ [Fintype I] (x : Reg I X) : bank x univ = aff x :=
  le_antisymm (bank_le (aff_one _) fun i _ => aff_mem x i)
    (aff_le (bank_one ..) fun i => bank_mem x (mem_univ i))

theorem bank_erase (x : Reg I X) (hi : i ∈ s) :
    bank x s = plus (bank x (s.erase i)) (x i) := by
  refine le_antisymm (bank_le ((bank_one ..).trans le_sup_left) ?_)
    (plus_le (bank_mono (erase_subset ..)) (bank_mem x hi))
  intro j hj
  by_cases he : j = i
  · subst j; exact new_mem _ _
  exact mem_sup_left (bank_mem _ (mem_erase.mpr ⟨he,hj⟩))

theorem updated_bank (x : Reg I X) (hi : i ∈ s) (f : Word X) :
    bank (update x i f) s = plus (bank x (s.erase i)) f := by
  rw [bank_erase _ hi,update_self,bank_agree (x := update x i f) (y := x)
    (s := s.erase i) (fun _ hj => update_of_ne (mem_erase.mp hj).1 _ _)]

theorem toggle {t : ℕ} (h : Gate x i a t) : Reach x (update x i (x i + a)) t :=
  (Path.step h (fun _ hj => update_of_ne hj _ _) (update_self ..)).reach

theorem free_add (hn : i ∉ s) (ha : a ∈ bank x s) :
    Reach x (update x i (x i + a)) 0 := by
  have combine (p q : Word X) (hp : Reach x (update x i (x i+p)) 0)
      (hq : ∀ z : Reg I X, (∀ j ∈ s, z j = x j) → Reach z (update z i (z i+q)) 0) :
      Reach x (update x i (x i+(p+q))) 0 := by
    have hh := hq (update x i (x i+p)) (fun j hj => update_of_ne (by rintro rfl; contradiction) _ _)
    simpa [add_assoc] using hp.thenFree hh
  have linpart (b : Word X) (hb : b ∈ lin (fun j : s => x j)) :
      ∀ z : Reg I X, (∀ j ∈ s, z j = x j) → Reach z (update z i (z i+b)) 0 := by
    unfold lin at hb
    induction hb using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j,rfl⟩ := hf
      intro z hz
      change Reach z (update z i (z i+x j)) 0
      rw [← hz j j.property]
      exact toggle (.cx _ (fun he => hn (he ▸ j.property)))
    | zero => intro z _; simpa using Reach.refl z
    | add p q _ _ hp hq =>
      intro z hz
      have he := hq (update z i (z i+p)) (fun j hj => (update_of_ne
        (show j ≠ i by rintro rfl; contradiction) _ _).trans (hz j hj))
      simpa [add_assoc] using (hp z hz).thenFree he
    | smul c p _ hp =>
      rcases bit c with rfl|rfl
      · intro z _; simpa using Reach.refl z
      · simpa using hp
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp ha
  refine combine _ _ ?_ (linpart q hq)
  rcases const_cases hp with rfl|rfl
  · simpa using Reach.refl x
  · exact toggle .neg

theorem pivot {t : Finset I} (hf : f ∈ bank x s) (hn : f ∉ bank x t) :
    ∃ i ∈ s, i ∉ t ∧ x i + f ∈ bank x (s.erase i) := by
  obtain ⟨z,hz,u,hu,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hu
  have he : ∃ i : s, i.val ∉ t ∧ c i = 1 := by
    by_contra! h
    apply hn
    apply add_mem (bank_one _ _ hz)
    apply sum_mem
    intro i _
    by_cases hi : i.val ∈ t
    · exact smul_mem _ _ (bank_mem _ hi)
    have hc := (bit (c i)).resolve_right (h i hi)
    rw [hc,zero_smul]; exact zero_mem _
  obtain ⟨i,hi,hc⟩ := he
  refine ⟨i.val,i.property,hi,?_⟩
  rw [← add_sum_erase _ _ (mem_univ i),hc,one_smul,add_left_comm,← add_assoc (x i.val),
    double,zero_add]
  apply add_mem (bank_one _ _ hz)
  apply sum_mem
  intro j hj
  exact smul_mem _ _ (bank_mem _ (mem_erase.mpr
    ⟨fun he => (mem_erase.mp hj).1 (Subtype.ext he),j.property⟩))

theorem replace (hi : i ∈ s) (h : x i + f ∈ bank x (s.erase i)) :
    Reach x (update x i f) 0 ∧ bank (update x i f) s = bank x s := by
  constructor
  · simpa [← add_assoc] using free_add (notMem_erase i s) h
  rw [updated_bank _ hi,bank_erase x hi]
  apply le_antisymm (plus_le le_sup_left _) (plus_le le_sup_left _)
  · have he := add_mem (new_mem (bank x (s.erase i)) (x i))
      (mem_sup_left (T := B ∙ x i) h)
    simpa [plus,← add_assoc] using he
  · have he := add_mem (mem_sup_left (T := B ∙ f) h) (new_mem (bank x (s.erase i)) f)
    simpa [plus,add_assoc] using he

theorem exchange_wires (x : Reg I X) (i j : I) : Reach x (x ∘ Equiv.swap i j) 0 := by
  by_cases h : i = j
  · subst j; simpa using Reach.refl x
  let y := update x i (x i + x j)
  let z := update y j (y j + y i)
  let w := update z i (z i + z j)
  have hy : Reach x y 0 := toggle (.cx j (Ne.symm h))
  have hz : Reach y z 0 := toggle (.cx i h)
  have hw : Reach z w 0 := toggle (.cx j (Ne.symm h))
  have he : w = x ∘ Equiv.swap i j := by
    funext l
    by_cases hi : l = i
    · subst l
      simp [w,z,y,h,(Ne.symm h),add_left_comm,add_assoc]
      rw [← add_assoc,add_right_comm,double,zero_add]
    by_cases hj : l = j
    · subst l; simp [w,z,y,h,(Ne.symm h),add_left_comm,add_assoc]
    simp [w,z,y,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [← he]; exact (hy.thenFree hz).thenFree hw

omit [DecidableEq I] in
theorem Reach.aff_eq [Fintype X] (h : Reach x y 0) : aff x = aff y := by
  obtain ⟨j,hj,W,⟨p⟩⟩ := h
  have hj' : j = 0 := by omega
  subst j
  exact (eq_of_le_of_finrank_le p.left p.bound).trans
    (eq_of_le_of_finrank_le p.right p.reverse.bound).symm

/-- Equal wire spans, with the constant adjoined, suffice for recoding at zero cost. -/
theorem rewire [Fintype I] [Fintype X] (h : aff x = aff y) : Reach x y 0 := by
  suffices ∀ s : Finset I, ∀ z, aff z = aff y → (∀ j ∉ s, z j = y j) → Reach z y 0 from
    this univ x h (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro z hz hs
    have next_step (i) (hi : i ∈ s) (w) (hw : Reach z w 0) (he : w i = y i)
        (ho : ∀ j ∉ s, w j = z j) : Reach z y 0 := by
      apply hw.thenFree
      apply ih _ (erase_ssubset hi) w (hw.aff_eq.symm.trans hz)
      intro j hj
      by_cases hji : j = i
      · subst j; exact he
      have hjs : j ∉ s := fun h => hj (mem_erase.mpr ⟨hji,h⟩)
      exact (ho _ hjs).trans (hs _ hjs)
    by_cases ex : ∃ i, y i ∉ bank z sᶜ
    · obtain ⟨i,hi⟩ := ex
      have his : i ∈ s := by
        by_contra hn
        exact hi (hs _ hn ▸ bank_mem z (mem_compl.mpr hn))
      obtain ⟨j,hj,hj',hp⟩ := pivot (s := univ) (by rw [bank_univ,hz]; exact aff_mem y i) hi
      have hjs := not_not.mp (mt mem_compl.mpr hj')
      have hw := (replace hj hp).1.thenFree (exchange_wires _ i j)
      apply next_step i his _ hw (by simp)
      intro l hl
      have hli : l ≠ i := by rintro rfl; contradiction
      have hlj : l ≠ j := by rintro rfl; contradiction
      simp [Equiv.swap_apply_of_ne_of_ne hli hlj,hlj]
    push Not at ex
    rcases s.eq_empty_or_nonempty with he|⟨i,hi⟩
    · rw [show z = y from funext fun j => hs _ (by simp [he])]; exact Reach.refl _
    have hle : aff z ≤ bank z sᶜ := hz.le.trans (aff_le (bank_one ..) ex)
    have hw := free_add (show i ∉ sᶜ by simpa using hi)
      (add_mem (hle (aff_mem z i)) (ex i))
    apply next_step i hi _ hw (by simp [← add_assoc])
    intro j hj
    exact update_of_ne (by rintro rfl; contradiction) _ _

end RhoFloor.Track67
