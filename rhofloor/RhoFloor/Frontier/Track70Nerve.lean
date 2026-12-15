module

public import RhoFloor.Frontier.Track70Reduction

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable {f g : BoolFn V}

def third (f : BoolFn V) (x y z w : V) :=
  diff (x+w) (diff (x+z) (diff (x+y) f)) x

omit [Module Bit V] in
theorem quad_third (hg : g ∈ RM V 2) (x y z w : V) : third g x y z w = 0 := by
  have he := rm_succ.mp (rm_succ.mp hg (x+y)) (x+z)
  have hh (u : V) : diff (x+z) (diff (x+y) g) u = diff (x+z) (diff (x+y) g) 0 :=
    he Fin.elim0 u
  rw [third,diff_apply,hh,hh x,sub_self]

/-- Nonempty affine sets in characteristic two are exactly those closed under
ternary sums. The four chosen points give the base and three step endpoints. -/
def Flat (f : BoolFn V) (s : Set V) : Prop :=
  s.Nonempty ∧ (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x+y+z ∈ s) ∧
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ w ∈ s, third f x y z w = 0

def nerve (f : BoolFn V) (F : Set (Set V)) : Prop :=
  (∀ s ∈ F, Flat f s) ∧ ∃ x, ∀ s ∈ F, x ∈ s

omit [Module Bit V] in
theorem nerve_down {F G : Set (Set V)} (h : nerve f F) (hle : G ⊆ F) : nerve f G := by
  obtain ⟨h, x, hx⟩ := h
  exact ⟨fun s hs => h s (hle hs),x,fun s hs => hx s (hle hs)⟩

omit [Module Bit V] in
theorem flat_add (hg : g ∈ RM V 2) (s : Set V) : Flat (f+g) s ↔ Flat f s := by
  have he (x y z w : V) : third (f+g) x y z w = third f x y z w := by
    have hh := quad_third hg x y z w
    unfold third at *
    rw [map_add,map_add,map_add,Pi.add_apply,hh,add_zero]
  simp only [Flat,he]

omit [Module Bit V] in
theorem nerve_quad (f : BoolFn V) (hg : g ∈ RM V 2) : nerve (f+g) = nerve f := by
  funext F
  simp only [nerve,flat_add hg]

omit [Module Bit V] in
theorem nerve_linear (f : BoolFn V) (hg : g ∈ RM V 1) : nerve (f+g) = nerve f :=
  nerve_quad f (affine_low le_rfl hg)

def affineChange (e : V ≃ₗ[Bit] V) (t : V) := e.toEquiv.trans (Equiv.addRight t)

theorem third_pull (e : V ≃ₗ[Bit] V) (t : V) (f : BoolFn V) (x y z w : V) :
    third (f ∘ affineChange e t) x y z w =
    third f (e x+t) (e y+t) (e z+t) (e w+t) := by
  have he (a b : V) : e a+t+(e b+t) = e (a+b) := by
    rw [map_add,add_add_add_comm,ZModModule.add_self,add_zero]
  have hd (a : V) (g : BoolFn V) :
      diff a (g ∘ affineChange e t) = (diff (e a) g) ∘ affineChange e t := by
    funext z
    simp [affineChange,add_right_comm (e z) t]
  rw [third,third,hd,hd,hd,he,he,he]
  rfl

theorem flat_agl (e : V ≃ₗ[Bit] V) (t : V) (f : BoolFn V) (s : Set V) :
    Flat (f ∘ affineChange e t) s ↔ Flat f (affineChange e t '' s) := by
  let E := affineChange e t
  have ht (x y z : V) : E x + E y + E z = E (x+y+z) := by
    change e x+t+(e y+t)+(e z+t) = e (x+y+z)+t
    rw [add_add_add_comm (e x) t (e y) t,ZModModule.add_self,add_zero,map_add,map_add,← add_assoc]
  have ht' (x y z w : V) :
      third (f ∘ E) x y z w = third f (E x) (E y) (E z) (E w) := third_pull e t f x y z w
  change Flat (f ∘ E) s ↔ Flat f (E '' s)
  simp only [Flat,Set.image_nonempty,Set.forall_mem_image,ht,ht']
  simp only [E.image_eq_preimage_symm,Set.mem_preimage,Equiv.symm_apply_apply]

theorem nerve_agl (e : V ≃ₗ[Bit] V) (t : V) (f : BoolFn V) (F : Set (Set V)) :
    nerve (f ∘ affineChange e t) F ↔ nerve f (Set.image (affineChange e t) '' F) := by
  simp only [nerve,Set.forall_mem_image,flat_agl]
  apply and_congr_right
  intro _
  let E := affineChange e t
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨E x,fun s hs => Set.mem_image_of_mem E (hx s hs)⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := E.surjective y
    exact ⟨x,fun s hs => by simpa only [E.image_eq_preimage_symm,Set.mem_preimage,Equiv.symm_apply_apply] using (show E x ∈ E '' s from hy hs)⟩

omit [Module Bit V] in
theorem cone (hf : f ∈ RM V 2) {F : Set (Set V)} (h : nerve f F) :
    nerve f (insert Set.univ F) := by
  obtain ⟨h,x,hx⟩ := h
  have hu : Flat f Set.univ := ⟨Set.univ_nonempty,by simp,by simp [quad_third hf]⟩
  exact ⟨by simpa using And.intro hu h,x,by simpa using hx⟩

section Realization
open Classical
variable [Fintype V]

abbrev realization (f : BoolFn V) := { w : Set V → ℝ //
  (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧ nerve f {s | w s ≠ 0} }

omit [Module Bit V] in
theorem contractible (hf : f ∈ RM V 2) : ContractibleSpace (realization f) := by
  let a : Set V → ℝ := fun s => if s = Set.univ then 1 else 0
  have ha : (∑ s, a s) = 1 := by simp [a]
  have hn : ∀ s, 0 ≤ a s := by intro s; unfold a; split <;> norm_num
  have hs : nerve f {s | a s ≠ 0} := by
    apply nerve_down (cone hf (F := ∅) ⟨by simp,0,by simp⟩)
    simp [a]
  let p : realization f := ⟨a,hn,ha,hs⟩
  let mix (z : unitInterval × realization f) (s : Set V) :=
    (1 - z.1.val) * z.2.val s + z.1.val * a s
  have hm (z : unitInterval × realization f) :
      (∀ s, 0 ≤ mix z s) ∧ (∑ s, mix z s) = 1 ∧ nerve f {s | mix z s ≠ 0} := by
    refine ⟨fun s => add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2) (z.2.property.1 s))
      (mul_nonneg z.1.property.1 (hn s)),?_,?_⟩
    · simp only [mix,sum_add_distrib,← mul_sum,z.2.property.2.1,ha]
      ring
    · apply nerve_down (cone hf z.2.property.2.2)
      intro s h
      by_contra hh
      simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not] at hh
      exact h (by simp [mix,hh.2,a,hh.1])
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨p,⟨⟨⟨fun z => ⟨mix z,hm z⟩,?_⟩,?_,?_⟩⟩⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro s
    unfold mix
    have ht : Continuous (fun z : unitInterval × realization f => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hw : Continuous (fun z : unitInterval × realization f => z.2.val s) :=
      (continuous_apply s).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ht).mul hw).add (ht.mul continuous_const)
  · intro x
    apply Subtype.ext
    funext s
    change mix (0,x) s = x.val s
    simp [mix]
  · intro x
    apply Subtype.ext
    funext s
    change mix (1,x) s = a s
    simp [mix]

end Realization

end
end RhoFloor.Track70
