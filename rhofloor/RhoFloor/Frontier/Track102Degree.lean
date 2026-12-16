module
public import RhoFloor.Frontier.Track102Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset Module
abbrev Bit := ZMod 2
abbrev Cube (n : ℕ) := Fin n → Bit

variable {V E : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup E] [Module Bit E]

def Quad (Q : V → E) : Prop :=
  ∃ B : V →ₗ[Bit] V →ₗ[Bit] E, ∀ x y, Q (x+y) - Q x - Q y + Q 0 = B x y

def derivBit (f : V → Bit) (v x : V) := f (x+v) - f x

/-- A degree bound by iterated finite differences on the binary cube. -/
def Degree : ℕ → (V → Bit) → Prop :=
  Nat.rec (motive := fun _ => (V → Bit) → Prop) (fun f => ∀ x y, f x = f y)
    (fun _ prev f => ∀ v, prev (derivBit f v))

omit [Module Bit V] in
theorem degree_base (f : V → Bit) : Degree 0 f ↔ ∀ x y, f x = f y := Iff.rfl

omit [Module Bit V] in
theorem degree_step (d : ℕ) (f : V → Bit) :
    Degree (d+1) f ↔ ∀ v, Degree d (derivBit f v) := Iff.rfl

omit [Module Bit V] in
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

omit [Module Bit V] in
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

omit [Module Bit V] in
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

omit [Module Bit V] in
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

theorem quad_coordinate {q : ℕ} (Q : V → Cube q) (h : Quad Q) (i : Fin q) (a : Bit) :
    Degree 2 (fun x => 1 + (Q x i - a)) := by
  obtain ⟨B,hB⟩ := h
  rw [degree_step]
  intro v
  rw [degree_step]
  intro w
  rw [degree_base]
  have step (x : V) : derivBit (fun z => 1 + (Q z i - a)) v x =
      B x v i + (Q v i - Q 0 i) := by
    rw [← hB]
    simp only [derivBit,Pi.add_apply,Pi.sub_apply]
    ring
  intro x y
  simp only [derivBit,show ∀ x, (1 + (Q (x+v) i - a)) - (1 + (Q x i - a)) =
    B x v i + (Q v i - Q 0 i) from step,map_add,LinearMap.add_apply,Pi.add_apply]
  ring

omit [Module Bit V] in
theorem degree_const (d : ℕ) (c : Bit) : Degree d (fun _ : V => c) := by
  induction d generalizing c with
  | zero => rw [degree_base]; exact fun _ _ => rfl
  | succ d ih => rw [degree_step]; exact fun _ => ih (c-c)

omit [Module Bit V] in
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

omit [Module Bit V] in
theorem cube_parity (n d : ℕ) (A : Cube n → V) (ha : ∀ x y, A (x+y) = A x + A y)
    (f : V → Bit) (hf : Degree d f) (small : d < n) : ∑ x, f (A x) = 0 := by
  induction n generalizing d f with
  | zero => omega
  | succ n ih =>
    let C := Fin.consEquiv (n := n) (fun _ => Bit)
    let Z := fun x : Cube n => C (0,x)
    let v := C (1,0)
    have add (x y : Cube n) : Z (x+y) = Z x + Z y := by
      funext i
      cases i using Fin.cases <;> simp [Z,C,Fin.consEquiv]
    have one (x : Cube n) : C (1,x) = Z x + v := by
      funext i
      cases i using Fin.cases <;> simp [Z,v,C,Fin.consEquiv]
    rw [← Equiv.sum_comp C (fun x => f (A x)),Fintype.sum_prod_type_right]
    have bits : (univ : Finset Bit) = {0,1} := by decide
    simp only [bits,sum_insert (by decide : (0:Bit) ∉ ({1} : Finset Bit)),sum_singleton,
      one,ha]
    cases d with
    | zero =>
      rw [degree_base] at hf
      exact sum_eq_zero (fun x _ => by rw [hf (A (C (0,x))) (A (Z x)+A v),CharTwo.add_self_eq_zero])
    | succ d =>
      rw [degree_step] at hf
      convert ih d (fun x => A (Z x)) (fun x y => by rw [add,ha]) _ (hf (A v)) (by omega) using 1
      apply sum_congr rfl
      intro x _
      rw [derivBit,sub_eq_add_neg,CharTwo.neg_eq,add_comm]

theorem second_solution {q : ℕ} (Q : V → Cube q) (hq : Quad Q)
    (x : V) (W : Submodule Bit V) [FiniteDimensional Bit V] (dim : 2*q < finrank Bit W) :
    ∃ u ∈ W, u ≠ 0 ∧ Q (x+u) = Q x := by
  let A := (finBasis Bit W).equivFun.symm
  let g := fun (i : Fin q) (y : V) => 1 + (Q y i - Q x i)
  have deg := system_degree univ 2 g (fun i _ => quad_coordinate Q hq i (Q x i))
  rw [card_univ,Fintype.card_fin,mul_comm] at deg
  have even := cube_parity _ _ (fun z => (A z : V)) (fun _ _ => by simp) _
    (degree_shift _ _ deg x) dim
  by_contra! only
  rw [sum_eq_single_of_mem 0 (mem_univ _)] at even
  · simp [g] at even
  intro z _ hz
  have ne : Q ((A z : V)+x) ≠ Q x := by
    rw [add_comm]
    exact only (A z) (A z).property (fun eq => hz (A.injective (by simpa using (Subtype.ext eq : A z = 0))))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact prod_eq_zero (mem_univ i) ((by decide : ∀ a b : Bit, a ≠ b → 1 + (a-b) = 0) _ _ hi)

end RhoFloor.Track102
