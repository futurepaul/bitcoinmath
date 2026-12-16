module
public import RhoFloor.Frontier.Track105Dual

@[expose] public section
namespace RhoFloor.Track105
open Finset Module

theorem tagged_identity : ∀ g z : Bit, (1+g)+(1+z)+(1+(g+z)) = 1 ∧ g*z*(g+z) = 0 := by
  unfold Bit; decide

theorem multiplexer : ∀ g z a b : Bit,
    g + a*(g+z) + b*z =
      if a = 0 then (if b = 0 then g else g+z) else (if b = 0 then z else 0) := by
  unfold Bit; decide

variable {X J G : Type}

/-- For a fixed assignment to the seed and trace, a derivation is a linear
combination of the gate equations used and the three all-false equations.
Coefficients are unrestricted, so variable multiplication is allowed. -/
theorem every_clause (gate : X → G → Bit) (u : X → J → Fin 3 → Bit)
    (valid : ∀ x g, gate x g = 0)
    (check : ∀ j, ∃ used : Finset G, ∀ x, ∃ (α : G → Bit) (β : Fin 3 → Bit),
      (∑ g ∈ used, α g * gate x g) + ∑ i, β i * (1+u x j i) = 1) :
    ∀ x j, ∃ i, u x j i = 0 := by
  intro x j
  obtain ⟨used,h⟩ := check j
  obtain ⟨α,β,eq⟩ := h x
  by_contra! allFalse
  have h1 : ∀ b : Bit, b ≠ 0 → b = 1 := by unfold Bit; decide
  simp [valid,fun i => h1 _ (allFalse i),show (1:Bit)+1 = 0 by decide] at eq

def repeatedClause (p j : Bool) (_i : Fin 3) := if j then !p else p

theorem omitted_clause :
    (∀ i, repeatedClause true false i = true) ∧
    (∀ i, repeatedClause true true i = false) ∧
    ¬ ∃ p, ∀ j, ∃ i, repeatedClause p j i = true := by
  unfold repeatedClause; decide

variable [Fintype X] [Fintype J]
open scoped Classical

def penalty (u : X → J → Fin 3 → Bit) (mass : X → ℝ) :=
  ∑ j, ∑ x, if ∀ i, u x j i = 1 then mass x else 0

def selectorError (u : X → J → Fin 3 → Bit) (mass : X → ℝ) (choice : X → J → Fin 3) :=
  ∑ j, ∑ x, if u x j (choice x j) = 1 then mass x else 0

theorem aggregate_selector (u : X → J → Fin 3 → Bit) (mass : X → ℝ)
    (nonneg : ∀ x, 0 ≤ mass x) (choice : X → J → Fin 3) :
    penalty u mass ≤ selectorError u mass choice := by
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro x _
  split_ifs with h e
  · exact le_rfl
  · exact (e (h _)).elim
  · exact nonneg x
  exact le_rfl

theorem selector_sound (u : X → J → Fin 3 → Bit) (mass : X → ℝ)
    (nonneg : ∀ x, 0 ≤ mass x) (choice : X → J → Fin 3)
    (accepted : selectorError u mass choice < 1/4) :
    penalty u mass < 1/4 ∧ ¬ (1/2 ≤ penalty u mass) := by
  have h := lt_of_le_of_lt (aggregate_selector u mass nonneg choice) accepted
  exact ⟨h,by linarith⟩

theorem per_clause_failure (L : ℕ) (many : 4 < L) :
    let u := fun x j : Fin L => fun _ : Fin 3 => if x = j then (1:Bit) else 0
    let mass := fun _ : Fin L => (1:ℝ)/L
    (∀ j, (∑ x, if u x j 0 = 1 then mass x else 0) = 1/(L:ℝ)) ∧
      1/(L:ℝ) < 1/4 ∧ selectorError u mass (fun _ _ => 0) = 1 ∧ penalty u mass = 1 := by
  have pos : (4:ℝ) < L := by exact_mod_cast many
  have ne : (L:ℝ) ≠ 0 := by linarith
  intro u mass
  have val (x j : Fin L) (i : Fin 3) : u x j i = 1 ↔ x = j := by simp [u]
  simp [penalty,selectorError,val,mass,ne,one_div]
  exact inv_strictAnti₀ (by norm_num) pos

/-- Prefix tables have no monotonicity assumption. The first transition can
use only one additional point indicator. -/
theorem first_crossing (cost : ℕ → ℕ) (N b step : ℕ) (zero : cost 0 ≤ b)
    (change : ∀ i < N, cost (i+1) ≤ cost i + step)
    (hard : b < cost N) :
    ∃ j ≤ N, b < cost j ∧ cost j ≤ b+step ∧ ∀ i < j, cost i ≤ b := by
  have ex : ∃ i, b < cost i := ⟨N,hard⟩
  let j := Nat.find ex
  have bound : j ≤ N := Nat.find_min' ex hard
  have hit : b < cost j := Nat.find_spec ex
  have early : ∀ i < j, cost i ≤ b := fun _ h => le_of_not_gt (Nat.find_min ex h)
  refine ⟨j,bound,hit,?_,early⟩
  have pos : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [h] at hit; omega)
  have h := change (j-1) (by omega)
  rw [Nat.sub_add_cancel pos] at h
  exact h.trans (Nat.add_le_add_right (early (j-1) (by omega)) _)

theorem amplification_boundary (n : ℕ) (pos : 1 ≤ n) (mc : ℕ → ℕ)
    (empty : mc 0 = 0) (point : ∀ i < 2^n, mc (i+1) ≤ mc i + (n-1))
    (hard : 3*n < mc (2^n)) :
    ∃ j ≤ 2^n, 3*n < mc j ∧ mc j ≤ 4*n-1 ∧ ∀ i < j, mc i ≤ 3*n := by
  obtain ⟨j,h,u,v,w⟩ := first_crossing mc _ _ _ (by omega) point hard
  exact ⟨j,h,u,by omega,w⟩

theorem scan_example :
    let cost := fun j : ℕ => if j = 0 ∨ j = 4 then 0 else if j = 2 ∨ j = 6 then 1 else 2
    (∀ i < 8, cost (i+1) ≤ cost i + 2) ∧
    cost 1 > 1 ∧ cost 2 ≤ 1 ∧ cost 8 > 1 := by
  decide

theorem direct_copies (n k : ℕ) (width : 1 ≤ n) (copies : 1 ≤ k) :
    k*(4*n-1)+(k-1) = 4*(k*n)-1 := by
  have h : 4*n-1+1 = 4*n := by omega
  have m := congrArg (fun x => k*x) h
  simp only [mul_add,mul_one] at m
  rw [mul_left_comm k 4] at m
  omega

theorem tagged_verified (g z : X → Bit) (mass : X → ℝ) :
    let u := fun x (_j : Unit) (i : Fin 3) =>
      if i = 0 then g x else if i = 1 then z x else g x+z x
    (∀ x, ∑ i, (1 + u x () i) = (1:Bit)) ∧ penalty u mass = 0 := by
  intro u
  constructor
  · intro x
    simpa [u,Fin.sum_univ_three] using (tagged_identity (g x) (z x)).1
  unfold penalty
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro x _
  apply ite_eq_right
  intro all
  have h := (tagged_identity (g x) (z x)).2
  have h₀ : g x = 1 := all 0
  have h₁ : z x = 1 := all 1
  have h₂ : g x + z x = 1 := all 2
  rw [h₂,h₁,h₀,one_mul,one_mul] at h
  exact one_ne_zero h

/-- The scan returns index zero on noncrossing lengths. -/
theorem total_scan (n : ℕ) (pos : 1 ≤ n) (mc : ℕ → ℕ)
    (empty : mc 0 = 0) (point : ∀ i < 2^n, mc (i+1) ≤ mc i + (n-1)) :
    ∃ j ≤ 2^n, mc j ≤ 4*n-1 ∧ (3*n < mc (2^n) → 3*n < mc j) ∧
      (∀ i < j, mc i ≤ 3*n) ∧
      ((j = 0 ∧ ∀ i ≤ 2^n, mc i ≤ 3*n) ∨ 3*n < mc j) := by
  by_cases any : ∃ i ≤ 2^n, 3*n < mc i
  · obtain ⟨i,le,big⟩ := any
    have step : ∀ k < i, mc (k+1) ≤ mc k + (n-1) :=
      fun k h => point k (h.trans_le le)
    obtain ⟨j,h,a,b,c⟩ := first_crossing mc i (3*n) (n-1) (by omega) step big
    exact ⟨j,h.trans le,by omega,fun _ => a,c,Or.inr a⟩
  push Not at any
  exact ⟨0,Nat.zero_le _,by omega,by intro h; exact (h.not_ge (any _ le_rfl)).elim,
    by simp,Or.inl ⟨rfl,any⟩⟩

end RhoFloor.Track105
