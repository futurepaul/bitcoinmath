module
public import RhoFloor.Frontier.Track116TwoSlot

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {s a D M : ℕ}

-- A path in the memoized search fixes the output and one complete
-- record per first visit. A second visit contributes no new constraint.
def cylinder (I : Finset (Fin s)) (x : Fin s → Fin D) :=
  univ.filter fun y : Fin s → Fin D => ∀ i ∈ I, y i = x i

theorem fresh_record (I : Finset (Fin s)) (x : Fin s → Fin D) (i : Fin s) (h : i ∉ I) :
    #(cylinder (insert i I) x)*D = #(cylinder I x) := by
  let e : (cylinder (insert i I) x) × Fin D ≃ cylinder I x :=
    { toFun := fun p => ⟨Function.update p.1.val i p.2,mem_filter.mpr ⟨mem_univ _,by
        intro j hj
        have ne : j ≠ i := fun e => h (e ▸ hj)
        rw [Function.update_of_ne ne]
        exact (mem_filter.mp p.1.property).2 j (mem_insert_of_mem hj)⟩⟩
      invFun := fun y => (⟨Function.update y.val i (x i),mem_filter.mpr ⟨mem_univ _,by
        intro j hj
        by_cases ji : j = i
        · simp [ji]
        rw [Function.update_of_ne ji]
        exact (mem_filter.mp y.property).2 j ((mem_insert.mp hj).resolve_left ji)⟩⟩,y.val i)
      left_inv := by
        intro p
        apply Prod.ext
        · apply Subtype.ext
          have k := (mem_filter.mp p.1.property).2 i (mem_insert_self ..)
          simp [← k]
        simp
      right_inv := by intro y; apply Subtype.ext; simp }
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e

theorem memo_weight (I : Finset (Fin s)) (x : Fin s → Fin D) :
    #(cylinder I x)*D^#I = D^s := by
  induction I using Finset.induction_on with
  | empty => simp [cylinder]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',← mul_assoc,fresh_record _ _ _ hi,ih]

theorem revisit (I : Finset (Fin s)) (x : Fin s → Fin D) (i : Fin s) (seen : i ∈ I) :
    cylinder (insert i I) x = cylinder I x := by rw [insert_eq_of_mem seen]

theorem search_clock (a H N : ℕ) (h : a*H ≤ N) (width : a ≤ N) (pos : 1 ≤ a) :
    2^a * (2^(2*a+4))^H ≤ 2^(7*N) := by
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right H pos])

variable {X : Type} [Fintype X]
theorem retained_sum (R : Finset X) (pass : X → Prop) :
    #{x ∈ R | pass x} ≤ #{x | pass x} ∧
    #{x | pass x} ≤ #{x ∈ R | pass x} + (Fintype.card X-#R) := by
  refine ⟨card_le_card (filter_subset_filter _ (subset_univ _)),?_⟩
  have sub : (univ.filter pass) ⊆ (R.filter pass) ∪ (univ \ R) := by
    intro x hx
    simp at hx
    by_cases h : x ∈ R <;> simp [h,hx]
  simpa [card_sdiff_of_subset (subset_univ R)] using (card_le_card sub).trans (card_union_le ..)

omit [Fintype X] in
theorem retained_partition {Y : Type} (leaves : Finset Y) (codes : Y → Finset X)
    (apart : (leaves : Set Y).PairwiseDisjoint codes) (good : X → Prop)
    (pass : Y → Prop) (exactTest : ∀ i ∈ leaves, ∀ x ∈ codes i, good x ↔ pass i) :
    #{x ∈ leaves.biUnion codes | good x} = ∑ i ∈ leaves.filter pass, #(codes i) := by
  have e : (leaves.biUnion codes).filter good = (leaves.filter pass).biUnion codes := by
    ext x
    simp only [mem_filter,mem_biUnion]
    grind
  rw [e,card_biUnion]
  intro i hi j hj ne; exact apart (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne

def prefixEvent (modular : Bool) (m l : ℕ) (pool : X → ℕ → Row M) (p : Row M)
    (code : Fin D × X) :=
  ∀ i : Fin M, i.val < l → pool code.2 (foldID modular m code.1.val) i = p i

theorem zero_floor (modular : Bool) (m l : ℕ) (pool : X → ℕ → Row M)
    (zero : ∀ x i, pool x 0 i = false) (width : 0 < D) :
    Fintype.card (Fin D × X) ≤
    D * #{code : Fin D × X | prefixEvent modular m l pool (fun _ => false) code} := by
  rw [Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  rw [← card_univ]
  apply card_le_card_of_injOn (fun x => (⟨0,width⟩,x)) _ (fun _ _ _ _ h => (Prod.mk.inj h).2)
  intro x _
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun i _ => ?_⟩
  simp [foldID,zero]

theorem relative_error (C L bad T R B : ℕ) (lower : L ≤ C)
    (additive : C ≤ L+bad) (pos : 0 < B) (heavy : T ≤ B*C) (tail : R*B*bad ≤ T) :
    L ≤ C ∧ R*(C-L) ≤ C := by
  refine ⟨lower,?_⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ B*(R*bad) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = R*B*bad := by ring
    _ ≤ _ := tail.trans heavy

theorem ratio_interval (x y l r ε : ℝ) (x₀ : 0 < x) (r₀ : 0 < r) (ε₀ : ε < 1)
    (hl : (1-ε)*x ≤ l) (hu : l ≤ x) (hr : (1-ε)*y ≤ r) (hy : r ≤ y) :
    (1-ε)*(x/y) ≤ l/r ∧ l/r ≤ (x/y)/(1-ε) := by
  have y₀ := r₀.trans_le hy
  have h : 0 < 1-ε := by linarith
  have l₀ := (mul_pos h x₀).trans_le hl
  rw [← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ y₀ r₀]
    exact mul_le_mul hl hy r₀.le l₀.le
  rw [le_div_iff₀ h,div_mul_eq_mul_div,div_le_div_iff₀ r₀ y₀]
  nlinarith [mul_le_mul hu hr (mul_pos h y₀).le x₀.le]

end RhoFloor.Track116
