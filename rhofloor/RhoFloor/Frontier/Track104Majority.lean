module
public import RhoFloor.Frontier.Track104Cover
public import RhoFloor.Frontier.Track104Obstruction

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {V : Type} [AddCommGroup V]
-- The cube induction is adapted from Track 102.
theorem cube_parity (n d : ℕ) (A : Bits n → V) (ha : ∀ x y, A (x+y) = A x + A y)
    (f : V → Bit) (hf : Degree d f) (small : d < n) : ∑ x, f (A x) = 0 := by
  induction n generalizing d f with
  | zero => omega
  | succ n ih =>
    let C := Fin.consEquiv (n := n) (fun _ => Bit)
    let Z := fun x : Bits n => C (0,x)
    let v := C (1,0)
    have add (x y : Bits n) : Z (x+y) = Z x + Z y := by
      funext i
      cases i using Fin.cases <;> simp [Z,C,Fin.consEquiv]
    have one (x : Bits n) : C (1,x) = Z x + v := by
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


theorem orthogonal_size {I : Type} [Fintype I] (W : Submodule Bit (I → Bit))
    (h : ∀ x ∈ W, ∀ y ∈ W, ∑ i, x i*y i = 0) :
    2*finrank Bit W ≤ Fintype.card I := by
  let D : (I → Bit) →ₗ[Bit] Dual Bit (I → Bit) := dotProductBilin Bit Bit
  have onto : Function.Surjective D := by
    intro L
    refine ⟨fun i => L (Pi.single i 1),?_⟩
    apply LinearMap.ext
    intro x
    change ∑ i, L (Pi.single i 1)*x i = L x
    have e : (∑ i, x i • (Pi.single i 1 : I → Bit)) = x := by ext; simp [Pi.single_apply]
    simpa [mul_comm] using congrArg L e
  let A := W.subtype.dualMap.comp D
  have s : Function.Surjective A :=
    (LinearMap.dualMap_surjective_of_injective W.subtype_injective).comp onto
  have z : W ≤ A.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext y
    exact h x hx y y.property
  have a := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s,finrank_top,finrank_pi,
    ← (Module.finBasis Bit W).toDualEquiv.finrank_eq] at a
  have b := Submodule.finrank_mono z
  omega

variable {n d k : ℕ}

def restrictEval (n k : ℕ) (S : Finset (Bits n)) :
    (↥(smallSets n k) → Bit) →ₗ[Bit] (↥S → Bit) where
  toFun c x := evaluate _ c x.val
  map_add' a b := by ext x; simp [evaluate,add_mul,sum_add_distrib]
  map_smul' a b := by ext x; simp [evaluate,mul_sum,mul_assoc]

theorem eval_degree (c : ↥(smallSets n k) → Bit) : Degree k (evaluate _ c) := by
  have step (s : ↥(smallSets n k)) : Degree k (fun x : Bits n => c s * ∏ i ∈ s.val, x i) := by
    apply degree_scale
    apply raise_degree (system_degree s.val 1 (fun i (x : Bits n) => x i) ?_)
    · rw [mul_one]; exact (mem_filter.mp s.property).2
    intro i _
    rw [degree_step]
    intro v
    rw [degree_base]; intros; simp [derivBit]
  unfold evaluate
  generalize (univ : Finset ↥(smallSets n k)) = S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact degree_const ..
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact degree_sum _ _ _ (step i) ih

theorem support_rank (f : Bits n → Bit) (deg : Degree d f) (room : k+k+d < n) :
    let S := univ.filter fun x => f x = 1
    2*finrank Bit (restrictEval n k S).range ≤ #S := by
  intro S
  rw [← Fintype.card_coe]
  apply orthogonal_size
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  have even := cube_parity n _ id (fun _ _ => rfl) _
    (degree_product _ _ _ _ (degree_product _ _ _ _ (eval_degree a) (eval_degree b)) deg) room
  change ∑ x : ↥S, evaluate _ a x.val * evaluate _ b x.val = 0
  rw [← sum_subtype S (fun _ => Iff.rfl) (fun x => evaluate _ a x * evaluate _ b x)]
  unfold S
  rw [sum_filter]
  convert even using 1
  apply sum_congr rfl
  intro x _
  rcases (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) (f x) with e|e <;> simp [e]

theorem majority_bound (f : Bits n → Bit) (deg : Degree d f) (room : k+k+d < n) :
    let B := univ.filter fun x : Bits n => 2*weight x < n
    let S := univ.filter fun x => f x = 1
    2*#(smallSets n k) ≤ #B + #(B \ S) + #(S \ B) := by
  intro B S
  let R := restrictEval n k S
  let L := (restrictEval n k (B \ S)).domRestrict R.ker
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro c hc
    replace hc := LinearMap.mem_ker.mp hc
    change c = 0
    apply Subtype.ext
    change c.val = 0
    by_contra ne
    obtain ⟨x,hx⟩ := triangular _ _ ne
    apply hx
    apply ball_test (LinearMap.id (R := Bit)) Function.surjective_id k _ (eval_degree c.val) _ x
    intro y hy
    change weight y ≤ k at hy
    have mem : y ∈ B := mem_filter.mpr ⟨mem_univ _,by omega⟩
    by_cases e : y ∈ S
    · exact congrFun (LinearMap.mem_ker.mp c.property) ⟨y,e⟩
    exact congrFun hc ⟨y,mem_sdiff.mpr ⟨mem,e⟩⟩
  have a := LinearMap.finrank_le_finrank_of_injective inj
  have r := R.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_coe] at a r
  have t : 2*finrank Bit R.range ≤ #S := support_rank f deg room
  have e := card_sdiff_add_card_inter B S
  have u := card_sdiff_add_card_inter S B
  rw [inter_comm] at u
  omega

theorem joint_distance {X : Type} [Fintype X] (r s : X → Bit)
    (a : 7 * Fintype.card X < 16 * distance r 0)
    (b : 7 * Fintype.card X < 16 * distance s 0)
    (c : 7 * Fintype.card X < 16 * distance (r+s) 0) :
    21 * Fintype.card X < 32 * #{x | r x ≠ 0 ∨ s x ≠ 0} := by
  have point : ∀ x y : Bit, 2*(if x ≠ 0 ∨ y ≠ 0 then 1 else 0 : ℕ) =
      (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) + (if x+y ≠ 0 then 1 else 0) := by decide
  have eq : 2*#{x | r x ≠ 0 ∨ s x ≠ 0} = distance r 0 + distance s 0 + distance (r+s) 0 := by
    simp only [distance,card_filter,mul_sum,← sum_add_distrib,Pi.zero_apply,Pi.add_apply]
    exact sum_congr rfl fun x _ => point _ _
  omega

theorem full_adder : ∀ a b c : Bool,
    a.toNat + b.toNat + c.toNat =
    (xor (xor a b) c).toNat + 2*((a && b) || (xor a b && c)).toNat := by decide

theorem carry_bill (m initial reductions final ripple compare : ℕ)
    (inputs : initial ≤ m) (compress : reductions + final = initial)
    (add : ripple ≤ m+1) (cmp : compare ≤ m+1) :
    2*(5*reductions+5*ripple+3*compare)+12 ≤ 26*m+28 := by omega

end RhoFloor.Track104
