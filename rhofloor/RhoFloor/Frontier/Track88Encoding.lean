module

public import RhoFloor.Frontier.Track88Leaves

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module
variable {k m n : ℕ}

theorem chain_costs (k m p : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    let separate := (k-1)*m
    let shared := p+m
    (separate+(m-1),separate+(m-1)-1) = (k*m-1,k*m-2) ∧
    (separate,separate-m) = ((k-1)*m,(k-2)*m) ∧
    (shared+(m-1),shared+(m-1)-1) = (p+2*m-1,p+2*m-2) ∧
    (shared,shared-m) = (p+m,p) := by
  dsimp only
  rw [Nat.sub_mul,Nat.sub_mul]
  have := Nat.mul_le_mul_right m hk
  simp only [Prod.mk.injEq,one_mul]
  simp only [true_and]
  omega

def violation (x : Fin m → Cube k) : Cube m := fun j => if x j = 0 then 1 else 0

theorem disjoint_patterns (hk : 0 < k) : Function.Surjective (violation (k := k) (m := m)) := by
  intro y
  have ne : (1 : Cube k) ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0,hk⟩ : (1:F) = 0)
  refine ⟨fun j => if y j = 0 then 1 else 0,?_⟩
  funext j
  rcases bit (y j) with h|h <;> simp [violation,h,ne]

theorem sketch_floor (hk : 0 < k) (L : Cube m →ₗ[F] Cube n)
    (h : ∀ x : Fin m → Cube k, L (violation x) = 0 → violation x = 0) :
    finrank F (LinearMap.range L) = m ∧ m ≤ n := by
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v
    obtain ⟨x,rfl⟩ := disjoint_patterns hk v
    exact h x
  have e := LinearMap.finrank_range_of_inj hi
  have a := Submodule.finrank_le (LinearMap.range L)
  simp [Cube] at e a
  exact ⟨e,by omega⟩

theorem doubled_clauses (x : Cube 3) :
    (∑ p : Cube 3 × F, if x = p.1 then (1:ℕ) else 0) = 2 ∧
    (∑ p : Cube 3 × F, if x = p.1 then (1:F) else 0) = 0 := by
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  simp [F,ZMod.card]
  decide

def conjunction (x : Fin m → Cube k) : F := ∏ i, if x i = 0 then 0 else 1

theorem disjoint_odd (hk : 0 < k) : ∑ x : Fin m → Cube k, conjunction x = 1 := by
  have e : ∑ y : Cube k, (if y = 0 then (0:F) else 1) = 1 := by
    have a (y : Cube k) : (if y = 0 then (0:F) else 1) = 1 + if y = 0 then 1 else 0 := by
      split <;> simp
    simp_rw [a,sum_add_distrib]
    simp [show (2:F) = 0 by decide,hk.ne']
  unfold conjunction
  rw [← Fintype.prod_sum (κ := fun _ => Cube k) (fun _ y => if y = 0 then (0:F) else 1)]
  simp [e]

theorem disjoint_optimal (hk : 0 < k) (s h : ℕ) (e : Cube (k*m) ≃ (Fin m → Cube k))
    (hs : Chain _ s 1 (conjunction ∘ e)) (hh : Chain _ h 2 (conjunction ∘ e)) :
    k*m-1 ≤ s ∧ k*m-2 ≤ h := by
  have lower (d : ℕ) (hd : Deg d (conjunction ∘ e)) : k*m ≤ d := by
    by_contra! lt
    have a := parity_zero hd lt
    rw [show ∑ x, (conjunction ∘ e) x = ∑ y, conjunction y from Equiv.sum_comp e _,
      disjoint_odd hk] at a
    exact one_ne_zero a
  have := lower _ (chain_degree hs)
  have := lower _ (chain_degree hh)
  omega

theorem or_three_not_mq {I : Type} (q : I → Cube 3 → F) (hq : ∀ i, Deg 2 (q i)) :
    ¬ ∀ x, (∀ i, q i x = 0) ↔ x ≠ 0 := by
  intro h
  apply (h 0).mp _ rfl
  intro i
  have a := parity_zero (hq i) (by decide)
  rw [sum_eq_single 0] at a
  · exact a
  · exact fun x _ hx => (h x).mpr hx i
  · simp

theorem point_mq (x : Cube 3) : (∀ i, x i = 0) ↔ x = 0 :=
  ⟨fun h => funext h,fun h => by simp [h]⟩

end RhoFloor.Track88
