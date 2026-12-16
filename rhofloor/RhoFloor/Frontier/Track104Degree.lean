module
public import RhoFloor.Frontier.Track104Forest

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

-- Finite differences, with the product induction adapted from Track 102.
variable {V : Type} [AddCommGroup V]

def derivBit (f : V → Bit) (v x : V) := f (x+v) - f x

/-- A degree bound by iterated finite differences on the binary cube. -/
def Degree : ℕ → (V → Bit) → Prop :=
  Nat.rec (motive := fun _ => (V → Bit) → Prop) (fun f => ∀ x y, f x = f y)
    (fun _ prev f => ∀ v, prev (derivBit f v))

theorem degree_base (f : V → Bit) : Degree 0 f ↔ ∀ x y, f x = f y := Iff.rfl

theorem degree_step (d : ℕ) (f : V → Bit) :
    Degree (d+1) f ↔ ∀ v, Degree d (derivBit f v) := Iff.rfl

theorem degree_sum (d : ℕ) (f g : V → Bit) (hf : Degree d f) (hg : Degree d g) :
    Degree d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    rw [degree_base] at *
    intro x y
    rw [hf x y, hg x y]
  | succ d ih =>
    rw [degree_step] at *
    intro v
    convert ih _ _ (hf v) (hg v) using 1
    funext x
    unfold derivBit
    ring

theorem degree_shift (d : ℕ) (f : V → Bit) (hf : Degree d f) (w : V) :
    Degree d (fun x => f (x+w)) := by
  induction d generalizing f with
  | zero => rw [degree_base] at *; exact fun _ _ => hf _ _
  | succ d ih =>
    rw [degree_step] at *
    intro v
    convert ih _ (hf v) using 1
    funext x
    simp [derivBit,add_right_comm x v w]

theorem degree_scale (d : ℕ) (c : Bit) (f : V → Bit) (hf : Degree d f) :
    Degree d (fun x => c*f x) := by
  induction d generalizing f with
  | zero => rw [degree_base] at *; intro x y; rw [hf x y]
  | succ d ih =>
    rw [degree_step] at *
    intro v
    convert ih _ (hf v) using 1
    funext x
    simp [derivBit,mul_sub]

theorem degree_product (a b : ℕ) (f g : V → Bit) (hf : Degree a f) (hg : Degree b g) :
    Degree (a+b) (fun x => f x * g x) := by
  induction a generalizing f b g with
  | zero =>
    rw [degree_base] at hf
    rw [zero_add]
    convert degree_scale b (f 0) g hg using 1
    funext x
    rw [hf x 0]
  | succ a ia =>
    induction b generalizing g with
    | zero =>
      rw [degree_base] at hg
      have e : (fun x => f x * g x) = fun x => g 0 * f x := by
        funext x
        rw [hg x 0,mul_comm]
      rw [e]
      exact degree_scale _ _ _ hf
    | succ b ib =>
      rw [Nat.add_succ,degree_step]
      intro v
      have h₁ := ia _ _ _ ((by rw [degree_step] at hf; exact hf v) : Degree a (derivBit f v))
        (degree_shift _ _ hg v)
      rw [show a + (b+1) = a+1+b by omega] at h₁
      rw [degree_step] at hg
      convert degree_sum _ _ _ h₁ (ib _ (hg v)) using 1
      funext x
      unfold derivBit
      ring
theorem degree_const (d : ℕ) (c : Bit) : Degree d (fun _ : V => c) := by
  induction d generalizing c with
  | zero => rw [degree_base]; exact fun _ _ => rfl
  | succ d ih => rw [degree_step]; exact fun _ => ih (c-c)

theorem system_degree {I : Type} (s : Finset I) (d : ℕ) (g : I → V → Bit)
    (hg : ∀ i ∈ s, Degree d (g i)) :
    Degree (s.card*d) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact degree_const _ _
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card*d)]
    exact degree_product _ _ _ _ (hg i (mem_insert_self ..))
      (ih (fun j hj => hg j (mem_insert_of_mem hj)))


theorem raise_degree {s t : ℕ} {f : V → Bit} (h : Degree s f) (e : s ≤ t) : Degree t f := by
  induction s generalizing t f with
  | zero =>
    convert degree_const t (f 0) using 1
    exact funext fun x => (degree_base _).mp h x 0
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t => exact (degree_step ..).mpr fun v => ih ((degree_step ..).mp h v) (by omega)

variable [Module Bit V] {l : ℕ}

def weight (x : Bits l) := #{i | x i ≠ 0}

theorem sparse_add (x y : Bits l) : weight (x+y) ≤ weight x + weight y := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i
  simp only [mem_filter,mem_univ,Pi.add_apply,mem_union]
  by_cases e : x i = 0 <;> simp [e]

theorem ball_test (π : V →ₗ[Bit] Bits l) (onto : Function.Surjective π)
    (d : ℕ) (f : V → Bit) (deg : Degree d f)
    (vanish : ∀ x, weight (π x) ≤ d → f x = 0) : ∀ x, f x = 0 := by
  induction d generalizing f with
  | zero =>
    intro x
    rw [(degree_base _).mp deg x 0]
    exact vanish _ (by simp [weight])
  | succ d ih =>
    have shift (v : V) (hv : weight (π v) ≤ 1) (x : V) : f (x+v) = f x := by
      apply sub_eq_zero.mp
      apply ih _ ((degree_step ..).mp deg v) _ x
      intro y hy
      unfold derivBit
      rw [vanish y (by omega),vanish (y+v) (by
        rw [map_add]; exact (sparse_add _ _).trans (by omega)),sub_zero]
    intro x
    choose v e using fun i => onto (Pi.single i (π x i))
    have invariant (S : Finset (Fin l)) (y : V) : f (y+∑ i ∈ S, v i) = f y := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi sub =>
        have w : weight (π (v i)) ≤ 1 := by
          rw [e]
          apply le_trans (b := #({i} : Finset (Fin l))) _ (by simp)
          exact card_le_card (by intro j; by_cases t : j = i <;> simp [Pi.single_apply,t])
        rw [sum_insert hi,add_comm (v i),← add_assoc,shift _ w,sub]
    let z := ∑ i, v i
    have eq : π z = π x := by
      unfold z
      rw [map_sum]
      ext i
      simp [e,Pi.single_apply]
    have q := invariant univ (x-z)
    rw [show x-z + ∑ i, v i = x from sub_add_cancel ..] at q
    rw [q]
    apply vanish
    simp [weight,eq]

theorem decoded_forms {Y : Type} [AddCommGroup Y] [Module Bit Y] [FiniteDimensional Bit Y]
    (π : V →ₗ[Bit] Bits l) (onto : Function.Surjective π)
    (M : V →ₗ[Bit] Y) (x : V) :
    ∃ v, weight (π v) ≤ finrank Bit Y ∧ M v = M x := by
  obtain ⟨T,hT⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let a (i : Fin l) := M (T (Pi.single i 1))
  obtain ⟨J,b,hb,span,lin⟩ := exists_linearIndependent' Bit a
  let : Fintype J := Fintype.ofInjective b hb
  have mem : M (T (π x)) ∈ Submodule.span Bit (Set.range (a ∘ b)) := by
    rw [span,Submodule.mem_span_range_iff_exists_fun]
    refine ⟨π x,?_⟩
    have e : ∑ i, π x i • (Pi.single i 1 : Bits l) = π x := by
      ext; simp [Pi.single_apply]
    simpa [a] using congrArg (fun w => M (T w)) e
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Bit).mp mem
  let u := ∑ j, c j • (Pi.single (b j) 1 : Bits l)
  refine ⟨T u + (x-T (π x)),?_,?_⟩
  · have r (w) : π (T w) = w := LinearMap.congr_fun hT w
    rw [map_add,map_sub,r,r,sub_self,add_zero]
    apply le_trans _ lin.fintype_card_le_finrank
    apply le_trans _ (card_image_le (f := b) (s := univ) |>.trans_eq card_univ)
    apply card_le_card
    intro i hi
    by_contra ne
    exact (mem_filter.mp hi).2 (by
      simp only [u,Finset.sum_apply,Pi.smul_apply]
      apply sum_eq_zero
      intro j hj
      have h : i ≠ b j := fun e => ne (mem_image.mpr ⟨j,hj,e.symm⟩)
      simp [h])
  · have eq : M (T u) = M (T (π x)) := by simpa [u,a] using hc
    rw [map_add,map_sub,eq]; abel

theorem decoded_triples {S : Type} (π : V →ₗ[Bit] Bits l) (onto : Function.Surjective π)
    (G : S → V) (cover : ∀ y, weight (π y) ≤ 3 → ∃ x, G x = y) : Prescribes G := by
  intro M y
  obtain ⟨v,hv,e⟩ := decoded_forms π onto M y
  obtain ⟨x,rfl⟩ := cover v (by simpa [Three,Module.finrank_prod] using hv)
  exact ⟨x,e⟩

end RhoFloor.Track104
