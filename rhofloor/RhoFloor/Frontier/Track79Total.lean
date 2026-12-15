module

public import RhoFloor.Frontier.Track79Signature

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

section
variable {I K : Type} [Fintype I] [DecidableEq I]

theorem free_vanish : Vanish (univ : Finset (Word I)) (Fintype.card I) := by
  intro l hl
  obtain ⟨i,_,hi⟩ := not_subset.mp (show ¬(univ : Finset I) ⊆ l.toFinset from fun h =>
    (lt_of_le_of_lt (List.toFinset_card_le _) hl).not_ge (by simpa using card_le_card h))
  simp only [mprod_eq]
  apply sum_involution (fun x _ => x + unitBit i)
  · intro x _
    have e : ∏ j ∈ l.toFinset, (x + unitBit i) j = ∏ j ∈ l.toFinset, x j := by
      apply prod_congr rfl
      intro j hj
      have hn : j ≠ i := fun e => hi (e ▸ hj)
      simp [unitBit,hn]
    rw [e,twice]
  · intro x _ _ h
    simpa [unitBit] using congrFun h i
  · intros; exact mem_univ _
  · intro x _; exact cancel₂ _ _

omit [Fintype I] [DecidableEq I] in
theorem split_prod (l : List (I ⊕ K)) :
    ∃ a : List I, ∃ b : List K, l.length = a.length + b.length ∧
      ∀ x y, mprod l (Sum.elim x y) = mprod a x * mprod b y := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp [mprod]⟩
  | cons i l ih =>
    obtain ⟨a,b,he,hh⟩ := ih
    unfold mprod at hh
    cases i with
    | inl i => exact ⟨i::a,b,by simp [he,add_right_comm],by simp [mprod,hh,mul_assoc]⟩
    | inr i => exact ⟨a,i::b,by simp [he,add_assoc],by simp [mprod,hh,mul_left_comm]⟩

omit [Fintype I] [DecidableEq I] in
theorem affine_coord (φ : Word I →ₗ[Bit] Word K) (j : K) : (fun p => φ p j) ∈ RM (Word I) 1 :=
  by intro y x; simp [cube]

end

variable [Fintype J]

open Classical in
def lowPoints (J : Type) [LinearOrder J] [Fintype J] : Finset (Word (Low J)) :=
  univ.filter fun w => Cone (fun t => w (.inl t))

open Classical in
def total (J : Type) [Fintype J] : Finset (Table J) :=
  univ.filter (Budget 1)

@[simp] theorem mem_low (w : Word (Low J)) :
    w ∈ lowPoints J ↔ Cone (fun t => w (.inl t)) := by simp [lowPoints]
omit [LinearOrder J] in
@[simp] theorem mem_total (f : Table J) :
    f ∈ total J ↔ Budget 1 f := by simp [total]

theorem low_sum (f : Word (Low J) → Bit) :
    ∑ w ∈ lowPoints J, f w = ∑ p ∈ points J 2, ∑ a : Word (Option J), f (Sum.elim p a) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun x _ => Sum.elim x.1 x.2)
  · intro x hx; exact (mem_low _).mpr ((mem_points _).mp (mem_product.mp hx).1)
  · intro x _ y _ he
    exact Prod.ext (funext fun i => congrFun he (.inl i)) (funext fun i => congrFun he (.inr i))
  · intro w hw
    exact ⟨(fun i => w (.inl i),fun i => w (.inr i)),
      mem_product.mpr ⟨(mem_points _).mpr ((mem_low _).mp hw),mem_univ _⟩,
      by funext i; cases i <;> rfl⟩
  · intros; rfl

theorem low_vanish (hn : 3 ≤ Fintype.card J) :
    Vanish (lowPoints J) (2*Fintype.card J+1) := by
  intro L hL
  obtain ⟨a,b,he,h⟩ := split_prod L
  rw [low_sum]
  simp only [h,← mul_sum,← sum_mul]
  by_cases ha : a.length < Fintype.card J
  · rw [cone_vanish (by decide) hn _ ha,zero_mul]
  · rw [free_vanish b (by rw [Fintype.card_option]; omega),mul_zero]

theorem sig_bij : Set.BijOn (signature (J := J)) ↑(total J) ↑(lowPoints J) := by
  refine ⟨fun f hf => (mem_low _).mpr (signature_cone ((mem_total _).mp hf)),?_,?_⟩
  · intro f hf g hg h
    rw [← ((membership _).mp ((mem_total _).mp hf)).2,h,
      ((membership _).mp ((mem_total _).mp hg)).2]
  · intro w hw
    obtain ⟨f,hf,he⟩ := lifting _ ((mem_low _).mp hw) (fun i => w (.inr i))
    exact ⟨f,(mem_total _).mpr hf,he.trans (by funext i; cases i <;> rfl)⟩

theorem total_vanish (hn : 3 ≤ Fintype.card J) :
    Vanish (total J) (2*Fintype.card J+1) := by
  apply vanish_map (low_vanish hn) interpolate (affine_coord _)
  refine sig_bij.symm ⟨fun w _ => interpolate_right w,?_⟩
  intro f hf; exact ((membership _).mp ((mem_total _).mp hf)).2

theorem low_witness (hn : 3 ≤ Fintype.card J) {d : ℕ} (h : Vanish (lowPoints J) d) :
    d ≤ 2*Fintype.card J+1 := by
  by_contra! hd
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne J
  obtain ⟨l,hl,ha,he⟩ := cycle_odd a b hab
  let t (f : BoolFn (Form J 2)) (x : Word (Low J)) := f (fun i => x (.inl i))
  let L := (univ : Finset (Option J)).toList
  have ht : ∀ g ∈ l.map t, g ∈ RM (Word (Low J)) 1 := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    intro y x
    exact ha _ hf (fun i j => y i (.inl j)) (fun j => x (.inl j))
  have hz := vanish_affine h (l.map t) ht (L.map Sum.inr)
    (by simp [L,hl]; omega)
  have hu (y : Word (Option J)) : mprod L y = if y = 1 then 1 else 0 := by
    rw [show L = univ.toList from rfl,mprod_list]
    split
    next hy => simp [hy]
    next hy =>
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
      exact prod_eq_zero (mem_univ j) ((bit_cases _).resolve_right hj)
  rw [low_sum] at hz
  have eq (p : Form J 2) (y : Word (Option J)) :
      mprod (L.map Sum.inr) (Sum.elim p y) = mprod L y := by simp [mprod,comp_def]
  simp only [eq,hu,List.map_map,comp_def,t,Sum.elim_inl,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,↓reduceIte] at hz
  exact one_ne_zero (he.symm.trans hz)

theorem mcsp_degree (hn : 3 ≤ Fintype.card J) :
    anfDegree (total J) = 2^Fintype.card J - 2*Fintype.card J - 1 := by
  have hu := anf_upper (total_vanish hn)
  have hl := low_witness hn (vanish_map (anf_vanish (S := total J)) signature
    (affine_coord _) sig_bij)
  simp only [Word,Fintype.card_fun,show Fintype.card Bit = 2 from ZMod.card 2] at hu hl
  omega

end Grass

end
end RhoFloor.Track79
