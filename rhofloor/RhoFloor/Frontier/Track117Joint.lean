module
public import RhoFloor.Frontier.Track117Support

@[expose] public section
noncomputable section
namespace RhoFloor.Track117
open Finset
open scoped Classical

variable {W X I : Type}

/-- Misses of a fixed pair of large sets are counted before choosing the tests. -/
theorem pair_design [Fintype W] (k r : ℕ)
    (room : 4^(Fintype.card W) * (Fintype.card W ^ 2 - r^2)^k < (Fintype.card W ^ 2)^k) :
    ∃ test : Fin k → W × W, ∀ a b : Finset W, r ≤ a.card → r ≤ b.card →
      ∃ i, (test i).1 ∈ a ∧ (test i).2 ∈ b := by
  let bad := fun p : Finset W × Finset W =>
    if r ≤ p.1.card ∧ r ≤ p.2.card then
      univ.filter fun f : Fin k → W × W => ∀ i, f i ∉ p.1 ×ˢ p.2
    else ∅
  let L := Fintype.card W
  have small (p : Finset W × Finset W) : (bad p).card ≤ (L^2-r^2)^k := by
    unfold bad
    split
    next h =>
      let t := (univ : Finset (W × W)) \ (p.1 ×ˢ p.2)
      let pack := fun f : ↥(univ.filter fun f : Fin k → W × W => ∀ i, f i ∉ p.1 ×ˢ p.2) =>
        fun i : Fin k => (⟨f.val i,mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp f.property).2 i⟩⟩ : t)
      have inj : Function.Injective pack := fun _ _ e => Subtype.ext
        (funext fun i => congrArg Subtype.val (congrFun e i))
      have a := Fintype.card_le_of_injective _ inj
      simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at a
      apply a.trans
      apply Nat.pow_le_pow_left
      rw [show t = _ from rfl,card_sdiff_of_subset (subset_univ _),card_product,card_univ,Fintype.card_prod]
      simp only [L,sq]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul h.1 h.2) _
    simp
  have count : (univ.biUnion bad).card < (univ : Finset (Fin k → W × W)).card := by
    apply card_biUnion_le.trans_lt
    apply (sum_le_sum (fun i _ => small i)).trans_lt
    rw [sum_const,card_univ,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_prod,Fintype.card_finset,← mul_pow]
    simpa only [L,show (2:ℕ)*2 = 4 by decide,sq] using room
  obtain ⟨f,_,h⟩ := exists_mem_notMem_of_card_lt_card count
  refine ⟨f,fun a b ha hb => ?_⟩
  by_contra! fail
  apply h
  exact mem_biUnion.mpr ⟨(a,b),mem_univ _,by simpa [bad,ha,hb] using fail⟩

theorem linear_pair_budget (L r c : ℕ) (pos : 0 < L)
    (choice : 4*(L^2-r^2)^c < (L^2)^c) :
    4^L * (L^2-r^2)^(c*L) < (L^2)^(c*L) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_lt_pow_left choice pos.ne'

theorem xor_intersect {k r : ℕ} (test : Fin k → W × W)
    (hits : ∀ a b : Finset W, r ≤ a.card → r ≤ b.card →
      ∃ i, (test i).1 ∈ a ∧ (test i).2 ∈ b)
    (a b : Finset W) (ha : r ≤ a.card) (hb : r ≤ b.card) :
    (∃ w, w ∈ a ∧ w ∈ b) ∨
    ∃ i, (test i).1 ∈ a ∧ (test i).2 ∉ a ∧ (test i).1 ∉ b ∧ (test i).2 ∈ b := by
  by_cases h : ∃ w, w ∈ a ∧ w ∈ b
  · exact .inl h
  obtain ⟨i,l,r⟩ := hits a b ha hb
  exact .inr ⟨i,l,fun e => h ⟨_,e,r⟩,fun e => h ⟨_,l,e⟩,r⟩

-- If two differences occur in separate components then trimming a trace
-- to one of them produces a pair of disjoint feasible nonzero traces.
def Intersects (valid : (W → Bool) → Prop) :=
  ∀ a b, valid a → valid b → (∃ i, a i) → (∃ j, b j) → ∃ w, a w ∧ b w

theorem one_component (valid : (W → Bool) → Prop) (h : Intersects valid)
    (group : W → I) (d : W → Bool)
    (trim : ∀ i, valid (fun w => decide (group w = i) && d w)) (x y : W) (a : d x) (b : d y) :
    group x = group y := by
  obtain ⟨w,p,q⟩ := h _ _ (trim (group x)) (trim (group y))
    ⟨x,by simp [a]⟩ ⟨y,by simp [b]⟩
  simp at p q
  exact p.1.symm.trans q.1

theorem common_component [Nonempty I] (trace : X → W → Bool) (base : X)
    (group : W → I) (valid : (W → Bool) → Prop) (h : Intersects valid)
    (trim : ∀ x i, valid (fun w => decide (group w = i) && (trace x w != trace base w))) :
    ∃ i, ∀ x w, group w ≠ i → trace x w = trace base w := by
  by_cases e : ∃ x w, trace x w ≠ trace base w
  · obtain ⟨x,w,d⟩ := e
    refine ⟨group w,fun y u neq => ?_⟩
    by_contra a
    obtain ⟨v,p,q⟩ := h _ _ (trim y (group u)) (trim x (group w))
      ⟨u,by simp [a]⟩ ⟨w,by simp [d]⟩
    simp at p q
    exact neq (p.1.symm.trans q.1)
  push Not at e
  exact ⟨Classical.arbitrary _,fun x w _ => e x w⟩

theorem simultaneous_ci [Fintype X] [Fintype I] (mass : X → ℝ) (unit : ∑ x, mass x = 1)
    (event : I → X → ℝ) (base : X) (i : I)
    (fixed : ∀ j, j ≠ i → ∀ x, event j x = event j base) :
    (∑ x, mass x * ∏ j, event j x) = ∏ j, ∑ x, mass x * event j x := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have const (j) (hj : j ∈ univ.erase i) :
      ∑ x, mass x * event j x = event j base := by
    simp only [fixed j (mem_erase.mp hj).1,← sum_mul,unit,one_mul]
  rw [prod_congr rfl const,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_prod_erase _ (fun j => event j x) (mem_univ i),mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => fixed j (mem_erase.mp hj).1 x

theorem local_deletion {m : ℕ} (hm : 3 < m) (project : Vec m → Vec 3)
    (linear : ∀ x y, project (x-y) = project x - project y) :
    ∀ x, ∃ y ≠ (0 : Vec m), project y = project x := by
  have h : ¬Function.Injective project := by
    intro bad
    have e := Fintype.card_le_of_injective project bad
    simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card] at e
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hm).not_ge e
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,e,d⟩ := h
  intro z
  by_cases hz : z = 0
  · subst z
    exact ⟨x-y,sub_ne_zero.mpr d,by rw [linear,e,sub_self,← sub_self (0 : Vec m),linear,sub_self]⟩
  exact ⟨z,hz,rfl⟩

end RhoFloor.Track117
