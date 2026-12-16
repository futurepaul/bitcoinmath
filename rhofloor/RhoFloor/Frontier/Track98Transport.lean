module

public import RhoFloor.Frontier.Track98Coverage
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Finset Module Submodule Equiv
open scoped Classical

variable {n m c : ℕ} {K : Type} [Field K]

theorem conjunction {X I : Type} (S : Space X) (a : I → Word X) (ha : ∀ i, a i ∈ S)
    (s : Finset I) (ne : s.Nonempty) :
    Cheap S (s.card-1) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; simp; exact ⟨0,le_rfl,_,.start,ha i⟩
    obtain ⟨j,hj,W,p,t⟩ := ih h
    have := card_pos.mpr h
    exact ⟨j+1,by omega,_,.gate p (p.le (ha i)) t,new_mem _ _⟩

/-- Each defining affine equation is written with satisfying value one. -/
theorem transported (proper : m < n) (P : Perm (Cube n))
    (a b : Fin (n-m) → Word (Cube n))
    (input : ∀ i, a i ∈ inputs n) (output : ∀ i, b i ∈ aff (coords P))
    (carry : ∀ x, (∀ i, a i x = 1) ↔ ∀ i, b i x = 1)
    (inside : ∃ x, ∀ i, a i x = 1) (outside : ∃ y i, a i y = 0) :
    n-m-1+1 = n-m ∧ ¬ Separated P (n-m-1) (n-m-1) := by
  have ne : (univ : Finset (Fin (n-m))).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have e (v : Fin (n-m) → Word (Cube n)) (x : Cube n) :
      (∏ i, v i) x = if ∀ i, v i x = 1 then 1 else 0 := by
    rw [Finset.prod_apply]
    split
    · rename_i h; exact prod_eq_one (fun i _ => h i)
    rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) ((bit _).resolve_right hi)
  have eq : ∏ i, a i = ∏ i, b i := by funext x; simp only [e,carry]
  have A := conjunction _ a input _ ne
  have B' := conjunction _ b output _ ne
  rw [card_univ,Fintype.card_fin] at A B'
  refine ⟨by omega,fun sep => ?_⟩
  rw [← eq] at B'
  obtain ⟨z,hz⟩ := Submodule.mem_one.mp (sep _ A B')
  obtain ⟨x,hx⟩ := inside
  obtain ⟨y,i,hy⟩ := outside
  have l : z = (∏ i, a i) x := congrFun hz x
  have r : z = (∏ i, a i) y := congrFun hz y
  rw [e,ite_eq_left hx] at l
  rw [e,ite_eq_right (fun h => zero_ne_one (hy.symm.trans (h i)))] at r
  exact zero_ne_one (r.symm.trans l)

/-- The m scaled basis elements impose c*m homogeneous equations.
No independence between the equations is needed. -/
theorem scaling [Algebra B K] [FiniteDimensional B K] (width : finrank B K = n)
    (room : c*m < n) (β : Fin m → K) (H : K →ₗ[B] Cube c) :
    ∃ a : K, a ≠ 0 ∧ ∀ z ∈ span B (Set.range β), H (a*z) = 0 := by
  let T : K →ₗ[B] (Fin m → Cube c) :=
    { toFun := fun a i => H (a*β i)
      map_add' := by intros; ext; simp [add_mul]
      map_smul' := by intro b x; rcases bit b with rfl|rfl <;> ext <;> simp }
  have h : finrank B (Fin m → Cube c) < finrank B K := by
    rw [width,finrank_pi_fintype]
    simpa [Cube,Word,mul_comm] using room
  obtain ⟨a,ha,nz⟩ := (Submodule.ne_bot_iff T.ker).mp (LinearMap.ker_ne_bot_of_finrank_lt h)
  refine ⟨a,nz,fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact congrFun (LinearMap.mem_ker.mp ha) i
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,add_zero]
  | smul b x _ hx => rcases bit b with rfl|rfl <;> simp [hx]

theorem power_line (e : ℕ) (a z : K) (S : Subfield K) (hz : z ∈ S) :
    (a*z)^e ∈ (fun t => a^e*t) '' (S : Set K) :=
  ⟨z^e,S.pow_mem hz e,(mul_pow ..).symm⟩

theorem guarded {X : Type} (P D : Perm X) (V : Set X)
    (fixed : ∀ x ∈ V, D x = x) (inv : Function.Involutive D) :
    Function.Involutive (P.trans (D.trans P.symm)) ∧
    ∀ x, P x ∈ V → (P.trans (D.trans P.symm)) x = x := by
  constructor
  · intro x
    simp [inv (P x)]
  intro x hx
  simp [fixed _ hx]

theorem compose_invariant {X : Type} (P Q : Perm X) (V : Set X)
    (p : ∀ x, P x ∈ V ↔ x ∈ V) (q : ∀ x, Q x ∈ V ↔ x ∈ V) :
    ∀ x, Q (P x) ∈ V ↔ x ∈ V := fun x => (q _).trans (p x)

theorem triple_guard (m : ℕ) (pos : 0 < m) :
    2*m < 3*m ∧ m < 3*m ∧ 3*m-m-1 = 2*m-1 := by omega

theorem gold_apn [CharP K 2] (a x y : K) (ha : a ≠ 0) :
    (x+a)^3+x^3 = (y+a)^3+y^3 ↔ x = y ∨ x = y+a := by
  have der (z : K) : (z+a)^3+z^3 = a*z^2+a^2*z+a^3 := by
    rw [pow_succ,add_pow_char _ _ 2]
    linear_combination z^2 * CharTwo.add_self_eq_zero z
  rw [der,der,← sub_eq_zero]
  have e : a*x^2+a^2*x+a^3-(a*y^2+a^2*y+a^3) = a*(x-y)*(x-(y+a)) := by
    rw [show x-(y+a) = x+(y+a) by rw [CharTwo.sub_eq_add]]
    ring
  rw [e,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  simp [ha]

theorem inversion_odd [CharP K 2] [Fintype K] [DecidableEq K] (hn : 2 ≤ n)
    (card : Fintype.card K = 2^n) : Perm.sign (Equiv.inv K) = -1 := by
  have eq : (Equiv.inv K)^2 = 1 := by rw [sq]; ext; simp
  have h : Fintype.card (Function.fixedPoints (Equiv.inv K)) = 2 := by
    change Fintype.card {x : K // (Equiv.inv K) x = x} = 2
    rw [Fintype.card_subtype]
    have f : univ.filter (fun x : K => (Equiv.inv K) x = x) = {0,1} := by
      ext x
      simp [inv_eq_self₀,CharTwo.neg_eq]
      tauto
    rw [f]
    simp
  rw [Perm.sign_of_pow_two_eq_one eq,card,h]
  have l : Odd ((2^n-2)/2) := by
    rw [show n = n-2+2 by omega,pow_succ,pow_succ]
    have p : 0 < 2^(n-2) := by positivity
    exact ⟨2^(n-2)-1,by omega⟩
  exact l.neg_one_pow

end RhoFloor.Track98
