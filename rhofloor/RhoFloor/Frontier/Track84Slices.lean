module

public import RhoFloor.Frontier.Track84Cost

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {I J K : Type}


abbrev SignalOn (I : Type) := Word (Word I)
abbrev Side (I J K : Type) := Word I → Word J → Word K

def across (I J : Type) : Side I J (I ⊕ J) := Sum.elim
def reverseSide (e : Side I J K) : Side J I K := fun y x => e x y

def slice (e : Side I J K) (f : SignalOn K) (y : Word J) : SignalOn I :=
  fun x => f (e x y)

def here (e : Side I J K) : SignalOn K →ₗ[B] SignalOn I :=
  LinearMap.funLeft B B (fun x => e x 0)

def Unmixed (e : Side I J K) : Space (Word K) where
  carrier := {f | ∀ y, slice e f y + slice e f 0 ∈ vars I}
  zero_mem' := fun _ => add_mem (zero_mem _) (zero_mem _)
  add_mem' := by
    intro f g hf hg y
    change (slice e f y + slice e g y) + (slice e f 0 + slice e g 0) ∈ _
    rw [add_add_add_comm]
    exact add_mem (hf y) (hg y)
  smul_mem' := by
    intro c f hf y
    change c • slice e f y + c • slice e f 0 ∈ _
    rw [← smul_add]; exact smul_mem _ _ (hf y)

def separated (e : Side I J K) := Unmixed e ⊓ Unmixed (reverseSide e)

def Regular (e : Side I J K) : Prop :=
  ∀ i, (∃ j, ∀ x y, e x y i = x j) ∨ (∃ j, ∀ x y, e x y i = y j)

variable {e : Side I J K} {a b : SignalOn K}

theorem flip_regular (h : Regular e) : Regular (reverseSide e) := by
  intro i
  rcases h i with ⟨j,hj⟩|⟨j,hj⟩
  · exact Or.inr ⟨j,fun _ _ => hj _ _⟩
  exact Or.inl ⟨j,fun _ _ => hj _ _⟩

theorem slice_aff (h : Regular e) (ha : a ∈ vars K) (y : Word J) :
    slice e a y ∈ vars I ∧ slice e a y + slice e a 0 ∈ (1 : Space (Word I)) := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp ha
  clear ha
  have step {f g : SignalOn K} (hf : slice e f y ∈ vars I ∧
      slice e f y + slice e f 0 ∈ (1 : Space (Word I)))
      (hg : slice e g y ∈ vars I ∧ slice e g y + slice e g 0 ∈ (1 : Space (Word I))) :
      slice e (f+g) y ∈ vars I ∧ slice e (f+g) y + slice e (f+g) 0 ∈ (1 : Space (Word I)) := by
    refine ⟨add_mem hf.1 hg.1,?_⟩
    change (slice e f y + slice e g y) + (slice e f 0 + slice e g 0) ∈ _
    rw [add_add_add_comm]
    exact add_mem hf.2 hg.2
  apply step
  · rcases const_cases hp with rfl|rfl
    · exact ⟨zero_mem _,zero_mem _⟩
    exact ⟨one_le.mp (aff_one _),add_mem (one_le.mp le_rfl) (one_le.mp le_rfl)⟩
  unfold lin at hq
  induction hq using Submodule.span_induction with
  | mem _ hq =>
    obtain ⟨i,rfl⟩ := hq
    rcases h i with ⟨j,hj⟩|⟨j,hj⟩
    · have he (v) : slice e (coords id i) v = coords id j := funext fun x => hj x v
      rw [he,he,double]; exact ⟨aff_mem _ _,zero_mem _⟩
    have he (v) : slice e (coords id i) v = fun _ => v j := funext fun x => hj x v
    rw [he,he]
    have hc (c : B) : (fun _ : Word I => c) ∈ (1 : Space (Word I)) := by
      rcases bit c with rfl|rfl
      · exact zero_mem _
      exact one_le.mp le_rfl
    exact ⟨mem_sup_left (hc _),add_mem (hc _) (hc _)⟩
  | zero => exact ⟨zero_mem _,zero_mem _⟩
  | add _ _ _ _ hf hg => exact step hf hg
  | smul c _ _ hf =>
    rcases bit c with rfl|rfl
    · rw [zero_smul]; exact ⟨zero_mem _,zero_mem _⟩
    rwa [one_smul]

theorem difference_aff (ha : a ∈ vars K) (x y : Word K) :
    a (x+y) = a x + a y + a 0 := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp ha
  clear ha
  have he : q (x+y) = q x + q y ∧ q 0 = 0 := by
    unfold lin at hq
    induction hq using Submodule.span_induction with
    | mem _ h => obtain ⟨i,rfl⟩ := h; exact ⟨rfl,rfl⟩
    | zero => simp
    | add _ _ _ _ h g => simp only [Pi.add_apply,h.1,g.1,h.2,g.2,add_zero,add_add_add_comm,and_self]
    | smul c _ _ h => simp [h.1,h.2,mul_add]
  rcases const_cases hp with rfl|rfl
  · simp [he.1,he.2]
  simp only [Pi.add_apply,Pi.one_apply,he.1,he.2]
  exact (show ∀ u v : B, 1+(u+v) = 1+u+(1+v)+(1+0) by decide) _ _

theorem affine_criterion [Fintype K] (h : ∀ x y, a (x+y) = a x + a y + a 0) :
    a ∈ vars K := by
  classical
  let L : Word K →ₗ[B] B :=
    { toFun := fun x => a x + a 0
      map_add' := fun x y => by rw [h,add_add_add_comm (a x),twice,add_assoc (a x+a y),twice]
      map_smul' := fun c x => by rcases bit c with rfl|rfl <;> simp }
  have hl : (⇑L : SignalOn K) ∈ lin (coords id) := by
    apply (mem_span_range_iff_exists_fun B).mpr
    refine ⟨fun i => L (Pi.single i 1),?_⟩
    ext x
    have hx : ∑ i, x i • (Pi.single i 1 : Word K) = x := by ext; simp [Pi.single_apply]
    have e := congrArg L hx
    rw [map_sum] at e
    simp only [map_smul,smul_eq_mul] at e
    simpa [coords,mul_comm] using e
  have hc : (fun _ : Word K => a 0) ∈ (1 : Space (Word K)) := by
    rcases bit (a 0) with h0|h0 <;> rw [h0]
    · exact zero_mem _
    exact one_le.mp le_rfl
  have he : a = (fun _ => a 0) + (⇑L : SignalOn K) := by ext; simp [L,add_left_comm]
  rw [he]
  exact add_mem (mem_sup_left hc) (mem_sup_right hl)

theorem quadratic_unmixed (h : Regular e) : vars K ^ 2 ≤ Unmixed e := by
  rw [sq]
  apply Submodule.mul_le.mpr
  intro a ha b hb y
  obtain ⟨u,hu⟩ := slice_aff h ha y
  obtain ⟨v,hv⟩ := slice_aff h hb y
  have he : slice e (a*b) y + slice e (a*b) 0 =
      (slice e a y + slice e a 0)*slice e b y + (slice e b y + slice e b 0)*slice e a 0 := by
    ext x
    exact (show ∀ a b c d : B, a*c+b*d = (a+b)*c+(c+d)*b by decide) _ _ _ _
  rw [he]
  have hc {p q : SignalOn I} (hp : p ∈ (1 : Space (Word I))) (hq : q ∈ vars I) :
      p*q ∈ vars I := by simpa using mul_mem_mul hp hq
  exact add_mem (hc hu v) (hc hv (slice_aff h ha 0).1)

end RhoFloor.Track84
