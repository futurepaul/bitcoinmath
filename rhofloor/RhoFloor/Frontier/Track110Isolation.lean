module
public import RhoFloor.Frontier.Track110Coding

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

variable {n : ℕ} {J : Type}

theorem short_code (V : Finset (Fin n)) (S : Finset (Fin n → Bool)) (L : ℕ) (pos : 0 < L)
    (sep : distinguishes V S) (A : (Fin n → Bool) → Fin n → Finset (Fin n))
    (locality : ∀ x ∈ S, ∀ i ∈ V, i ∈ A x i ∧ (A x i).card ≤ L ∧ A x i ⊆ V ∧
      ∀ y ∈ S, (∀ j ∈ A x i, j ≠ i → x j = y j) → x i = y i) :
    (S.card:ℝ) ≤ (2:ℝ)^((1-1/(L:ℝ))*V.card) := by
  let u := fun (x : Fin n → Bool) (π : Equiv.Perm (Fin n)) =>
    (#{i ∈ V | lastAt π (A x i) i} : ℝ)
  rw [show (1-1/(L:ℝ))*V.card = V.card-(V.card:ℝ)/L by ring]
  apply coding_mean S u
  · intro x hx
    have h (i) (hi : i ∈ V) : Fintype.card (Equiv.Perm (Fin n)) ≤
        L * #{π : Equiv.Perm (Fin n) | lastAt π (A x i) i} :=
      (last_count _ _ (locality _ hx _ hi).1).trans
        (Nat.mul_le_mul_right _ (locality _ hx _ hi).2.1)
    have e := sum_le_sum h
    rw [sum_const,smul_eq_mul,← mul_sum] at e
    simp_rw [card_filter] at e
    rw [sum_comm,mul_comm L] at e
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold u
    simp_rw [card_filter]
    exact_mod_cast e
  intro π
  have h := coding V S π (fun x i => lastAt π (A x i) i) sep
  unfold u
  simp only [Real.rpow_natCast]
  apply h
  intro x hx i hi last y hy same
  apply (locality x hx i hi).2.2.2 _ hy
  exact fun j hj ne => same j ((locality x hx i hi).2.2.1 hj)
    ((last j hj).lt_of_ne (fun e => ne (π.injective e)))

def critical (C : Finset (Fin n)) (pol x : Fin n → Bool) (i : Fin n) :=
  i ∈ C ∧ ∀ j ∈ C, (x j = pol j ↔ j = i)

def isolated (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
    (V : Finset (Fin n)) (T : Finset J) (S : Finset (Fin n → Bool)) :=
  (∀ x ∈ S, ∀ y ∈ S, ∀ j, j ∉ V → x j = y j) ∧ (∀ x ∈ S, ∀ c ∈ T, ∃ i ∈ C c, x i = p c i) ∧
    ∀ x ∈ S, ∀ i ∈ V, ∃ c ∈ T, critical (C c) (p c) x i

theorem narrow (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
    (V : Finset (Fin n)) (T : Finset J) (S : Finset (Fin n → Bool))
    (L : ℕ) (pos : 0 < L) (sol : isolated C p V T S)
    (short : ∀ c ∈ T, (C c ∩ V).card ≤ L) :
    (S.card:ℝ) ≤ (2:ℝ)^((1-1/(L:ℝ))*V.card) := by
  have localA : ∀ x i, ∃ A : Finset (Fin n), x ∈ S → i ∈ V →
      i ∈ A ∧ A.card ≤ L ∧ A ⊆ V ∧ ∀ y ∈ S, (∀ j ∈ A, j ≠ i → x j = y j) → x i = y i := by
    intro x i
    by_cases h : x ∈ S ∧ i ∈ V
    · obtain ⟨c,hc,hi,e⟩ := sol.2.2 _ h.1 _ h.2
      refine ⟨C c ∩ V,fun _ _ => ⟨mem_inter.mpr ⟨hi,h.2⟩,short _ hc,inter_subset_right,?_⟩⟩
      intro y hy same
      obtain ⟨j,hj,truth⟩ := sol.2.1 _ hy _ hc
      by_cases eq : j = i
      · subst j; exact ((e _ hi).mpr rfl).trans truth.symm
      by_cases inside : j ∈ V
      · exact (eq ((e j hj).mp ((same j (mem_inter.mpr ⟨hj,inside⟩) eq).trans truth))).elim
      -- Use the critical clause of the current solution in a reduced family.
      exact (eq ((e j hj).mp ((sol.1 _ h.1 _ hy j inside).trans truth))).elim
    exact ⟨∅,fun hx hi => (h ⟨hx,hi⟩).elim⟩
  choose A ha using localA
  refine short_code V S L pos ?_ A (fun x hx i hi => ha x i hx hi)
  intro x hx y hy eq
  funext i
  by_cases h : i ∈ V
  · exact eq _ h
  exact sol.1 _ hx _ hy _ h

def baseCost (L : ℕ) : ℝ := 1-1/(L:ℝ)
def extraCost (L : ℕ) : ℝ := (1+L:ℝ)*2^((1:ℝ)-L)

theorem long_discount (L d : ℕ) (hl : 2 ≤ L) (hd : L < d) :
    (d:ℝ) ≤ (2:ℝ)^(baseCost L*d)*extraCost L := by
  have hL : (2:ℝ) ≤ L := by exact_mod_cast hl
  have lo : (1:ℝ)/2 ≤ baseCost L := by
    unfold baseCost
    have := (div_le_iff₀ (by linarith : (0:ℝ) < L)).mpr
      (show (1:ℝ) ≤ 1/2*L by linarith)
    linarith
  have step : (4:ℝ)/3 ≤ 2^(baseCost L) := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [sq ((2:ℝ)^_),← Real.rpow_add (by norm_num)]
    exact le_trans (by norm_num : (4/3:ℝ)^2 ≤ 2^((1:ℝ)))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  induction d,hd using Nat.le_induction with
  | base =>
    rw [extraCost,← mul_assoc,mul_comm ((2:ℝ)^_),mul_assoc,← Real.rpow_add (by norm_num)]
    push_cast
    rw [add_comm (L:ℝ) 1]
    apply le_mul_of_one_le_right (by positivity)
    apply Real.one_le_rpow (by norm_num)
    have e : baseCost L*L = L-1 := by unfold baseCost; field_simp
    linarith
  | succ d hd ih =>
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.rpow_add (by norm_num),mul_right_comm]
    have three : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    exact (show (d:ℝ)+1 ≤ d*(4/3) by linarith).trans (mul_le_mul ih step (by norm_num) (by
      unfold extraCost; positivity))

end
end RhoFloor.Track110
