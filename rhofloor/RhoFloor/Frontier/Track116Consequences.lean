module
public import RhoFloor.Frontier.Track116Storage
public import RhoFloor.Frontier.Track116Histograms
public import RhoFloor.Frontier.Track116Static
public import RhoFloor.Frontier.Track112Prices

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

open Track105

-- The original mark tests remain available independently of the global
-- cell argument. Run congruence allows arbitrary later reconvergence.
theorem marked_pair : (type_of% @Track112.first_merger) ∧ (type_of% @Track112.no_large_merger) :=
  ⟨@Track112.first_merger,@Track112.no_large_merger⟩

theorem exact_schedule : (type_of% @Track112.charge_schedule) :=
  @Track112.charge_schedule

theorem promise_degree : (type_of% @Track112.extension_degree) :=
  @Track112.extension_degree

theorem cone_stops : (type_of% @Track112.cone_minimum) ∧ (type_of% @Track112.local_crossing) :=
  ⟨@Track112.cone_minimum,@Track112.local_crossing⟩

theorem full_record_axes {X : Type} [Fintype X] {b r : ℕ}
    (G : X → Cube b) (π : Cube b → Cube r)
    (F : Finset (Cube b)) (support : univ.image G = F)
    (A B : Finset (Fin r)) (dis : Disjoint A B) (first last : Cube r)
    (placeA : ∀ y, (∀ i ∈ A, y i = first i) → y ∈ F.image π)
    (placeB : ∀ y, (∀ i ∈ B, y i = last i) → y ∈ F.image π) :
    ∀ i, ∃ x y, π (G x)-π (G y) = Pi.single i 1 := by
  intro i
  obtain ⟨x,hx,y,hy,e⟩ := two_placements (F.image π) A B dis first last placeA placeB i
  rw [← support,image_image] at hx hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact ⟨u,v,e⟩

-- The final slot projects either pointer. Translation leaves the truth
-- code, output address and both prepared bank entries unchanged.
theorem bank_stabilizer {b s w : ℕ}
    (F : Finset (Cube b)) (shift : Dual s w → Cube b) (bit : Bool)
    (project : ∀ (i : Fin s) (j : Bool) (bank : Cube w → Bool), ∃ code, ∀ h : Dual s w,
      code + shift h ∈ F ↔ bank (h i j) = bit)
    (zero : shift 0 = 0) (h : Dual s w) (ne : h ≠ 0) :
    ¬stable F (shift h) := by
  obtain ⟨i,j,bank,initial,flip⟩ := break_bank h ne bit
  obtain ⟨code,hc⟩ := project i j bank
  have start := (hc 0).mpr initial
  rw [zero,add_zero] at start
  intro symm
  exact flip (by rw [zero_add]; exact (hc h).mp (symm code start))

theorem promise_patch {M : ℕ} (p : Row M) (next : Fin M) (chain : Bool) :
    let patched := Function.update p next (p next ^^ chain)
    (∀ i < next, patched i = p i) ∧ (patched next = p next ↔ chain = false) := by
  refine ⟨fun i hi => Function.update_of_ne hi.ne _ _,?_⟩
  simp only [Function.update_self]
  cases p next <;> cases chain <;> decide

theorem product_loss (C a b t l : ℕ) (record : a ≤ b) (rare : C^100*2^(51*l) ≤ 2^(100*b))
    (axis : 2^(b-a) ≤ C*2^t) : 51*l ≤ 100*(a+t) := by
  have h := Nat.mul_le_mul_right (2^(51*l)) (Nat.pow_le_pow_left axis 100)
  rw [mul_pow,← pow_mul,← pow_mul,mul_right_comm (C^100)] at h
  have le := h.trans (Nat.mul_le_mul_right _ rare)
  rw [← pow_add,← pow_add] at le
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  omega

theorem zero_relative {X : Type} [Fintype X] {D M : ℕ} (modular : Bool)
    (m l : ℕ) (pool : X → ℕ → Row M) (zero : ∀ x i, pool x 0 i = false)
    (width : 0 < D) (R : Finset (Fin D × X)) (e : ℕ)
    (tail : 2^e*D*(Fintype.card (Fin D × X)-#R) ≤ Fintype.card (Fin D × X)) :
    let p := prefixEvent (D := D) modular m l pool (fun _ => false)
    #{x ∈ R | p x} ≤ #{x | p x} ∧ 2^e*(#{x | p x}-#{x ∈ R | p x}) ≤ #{x | p x} := by
  intro p
  obtain ⟨a,b⟩ := retained_sum R p
  exact relative_error _ _ _ _ _ D a b width (zero_floor modular m l pool zero width) tail

theorem clock_product (n T c : ℕ) (clock : T ≤ 2^(c*n)) :
    2^n * 2^(1000000*n) * 2^(32*n+1) * 2^n * T ≤ 2^((1000034+c)*n+1) := by
  apply (Nat.mul_le_mul_left _ clock).trans
  simp only [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem label_precision {X I : Type} [Fintype X] [Fintype I] [DecidableEq X]
    (s : I → Finset X) (k : ℕ) (u : Finset X) (f : X → Bool) :
    mass s k u f ≤ Fintype.card I * (2*2^Fintype.card X) := by
  unfold mass
  rw [show Fintype.card I * (2 * 2^Fintype.card X) = ∑ _ : I, 2 * 2^Fintype.card X by simp]
  apply sum_le_sum
  intro i _
  split
  · rw [show 2 * 2^Fintype.card X = ∑ _ : Bool, 2^Fintype.card X by simp]
    apply sum_le_sum
    intro j _
    unfold weightOn
    split
    · exact Nat.pow_le_pow_right (by decide) (card_le_univ _)
    exact Nat.zero_le _
  exact Nat.zero_le _

end RhoFloor.Track116
