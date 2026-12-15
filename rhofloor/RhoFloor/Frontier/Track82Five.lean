module
public import RhoFloor.Frontier.Track82Raw

/-! A symmetric bilinear decomposition for the unreduced five-bit product. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Track72 Polynomial Finset Submodule

private def forms (p : B[X]) : Fin 13 → B :=
  ![p.coeff 0,
    p.coeff 1,
    p.coeff 0 + p.coeff 1,
    p.coeff 2,
    p.coeff 0 + p.coeff 2,
    p.coeff 3,
    p.coeff 0 + p.coeff 2 + p.coeff 3,
    p.coeff 4,
    p.coeff 2 + p.coeff 4,
    p.coeff 1 + p.coeff 2 + p.coeff 4,
    p.coeff 3 + p.coeff 4,
    p.coeff 0 + p.coeff 1 + p.coeff 3 + p.coeff 4,
    p.coeff 0 + p.coeff 1 + p.coeff 2 + p.coeff 3 + p.coeff 4]

private theorem ready {A : Type} {S : Space A} {p : A → B[X]}
    (h : PolyWord S p) (i : Fin 13) : (fun x => forms (p x) i) ∈ S := by
  fin_cases i
  · exact (h.get 0)
  · exact (h.get 1)
  · exact (add_mem (h.get 0) (h.get 1))
  · exact (h.get 2)
  · exact (add_mem (h.get 0) (h.get 2))
  · exact (h.get 3)
  · exact (add_mem (add_mem (h.get 0) (h.get 2)) (h.get 3))
  · exact (h.get 4)
  · exact (add_mem (h.get 2) (h.get 4))
  · exact (add_mem (add_mem (h.get 1) (h.get 2)) (h.get 4))
  · exact (add_mem (h.get 3) (h.get 4))
  · exact (add_mem (add_mem (add_mem (h.get 0) (h.get 1)) (h.get 3)) (h.get 4))
  · exact (add_mem (add_mem (add_mem (add_mem (h.get 0) (h.get 1)) (h.get 2)) (h.get 3)) (h.get 4))

private theorem even2 : (2 : B) = 0 := by decide
private theorem even4 : (4 : B) = 0 := by decide
private theorem even6 : (6 : B) = 0 := by decide
private theorem odd3 : (3 : B) = 1 := by decide
private theorem odd5 : (5 : B) = 1 := by decide
attribute [local simp] even2 even4 even6 odd3 odd5

private theorem diagonal0 (p q : B[X]) (_dp : p.natDegree < 5) (_dq : q.natDegree < 5) :
    (p*q).coeff 0 =
      forms p 0 * forms q 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [forms]

private theorem diagonal1 (p q : B[X]) (_dp : p.natDegree < 5) (_dq : q.natDegree < 5) :
    (p*q).coeff 1 =
      forms p 0 * forms q 0 +
      forms p 1 * forms q 1 +
      forms p 2 * forms q 2 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,forms]; ring_nf; simp

private theorem diagonal2 (p q : B[X]) (_dp : p.natDegree < 5) (_dq : q.natDegree < 5) :
    (p*q).coeff 2 =
      forms p 0 * forms q 0 +
      forms p 1 * forms q 1 +
      forms p 3 * forms q 3 +
      forms p 4 * forms q 4 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,forms]; ring_nf; simp

private theorem diagonal3 (p q : B[X]) (_dp : p.natDegree < 5) (_dq : q.natDegree < 5) :
    (p*q).coeff 3 =
      forms p 0 * forms q 0 +
      forms p 3 * forms q 3 +
      forms p 5 * forms q 5 +
      forms p 6 * forms q 6 +
      forms p 7 * forms q 7 +
      forms p 8 * forms q 8 +
      forms p 11 * forms q 11 +
      forms p 12 * forms q 12 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,forms]; ring_nf; simp

private theorem diagonal4 (p q : B[X]) (_dp : p.natDegree < 5) (_dq : q.natDegree < 5) :
    (p*q).coeff 4 =
      forms p 0 * forms q 0 +
      forms p 1 * forms q 1 +
      forms p 2 * forms q 2 +
      forms p 5 * forms q 5 +
      forms p 6 * forms q 6 +
      forms p 7 * forms q 7 +
      forms p 9 * forms q 9 +
      forms p 10 * forms q 10 +
      forms p 12 * forms q 12 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,forms]; ring_nf; simp

private theorem diagonal5 (p q : B[X]) (dp : p.natDegree < 5) (dq : q.natDegree < 5) :
    (p*q).coeff 5 =
      forms p 0 * forms q 0 +
      forms p 1 * forms q 1 +
      forms p 3 * forms q 3 +
      forms p 4 * forms q 4 +
      forms p 7 * forms q 7 +
      forms p 9 * forms q 9 +
      forms p 11 * forms q 11 +
      forms p 12 * forms q 12 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hp5 : p.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq5 : q.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [sum_range_succ,forms,hp5,hq5]; ring_nf; simp

private theorem diagonal6 (p q : B[X]) (dp : p.natDegree < 5) (dq : q.natDegree < 5) :
    (p*q).coeff 6 =
      forms p 3 * forms q 3 +
      forms p 5 * forms q 5 +
      forms p 7 * forms q 7 +
      forms p 8 * forms q 8 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hp5 : p.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq5 : q.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp6 : p.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq6 : q.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [sum_range_succ,forms,hp5,hq5,hp6,hq6]; ring_nf; simp

private theorem diagonal7 (p q : B[X]) (dp : p.natDegree < 5) (dq : q.natDegree < 5) :
    (p*q).coeff 7 =
      forms p 5 * forms q 5 +
      forms p 7 * forms q 7 +
      forms p 10 * forms q 10 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hp5 : p.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq5 : q.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp6 : p.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq6 : q.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp7 : p.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq7 : q.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [sum_range_succ,forms,hp5,hq5,hp6,hq6,hp7,hq7]; ring_nf; simp

private theorem diagonal8 (p q : B[X]) (dp : p.natDegree < 5) (dq : q.natDegree < 5) :
    (p*q).coeff 8 =
      forms p 7 * forms q 7 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hp5 : p.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq5 : q.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp6 : p.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq6 : q.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp7 : p.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq7 : q.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hp8 : p.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hq8 : q.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [sum_range_succ,forms,hp5,hq5,hp6,hq6,hp7,hq7,hp8,hq8]

theorem raw_five : Raw 5 13 := by
  intro A S _ p q hp hq dp dq
  obtain ⟨T,t,ht⟩ := parallel _ _ (ready hp) (ready hq)
  rw [Fintype.card_fin] at t
  refine ⟨_,t,?_⟩
  have he (x) : p x*q x = ∑ i ∈ range 9, C ((p x*q x).coeff i) * X^i :=
    as_sum_range_C_mul_X_pow' _ (natDegree_mul_le.trans_lt (by have := dp x; have := dq x; omega))
  have hc (i : ℕ) (hi : i ∈ range 9) : (fun x => (p x*q x).coeff i) ∈ T := by
    rw [mem_range] at hi
    interval_cases i
    · simp_rw [fun x => diagonal0 _ _ (dp x) (dq x)]
      exact (ht 0)
    · simp_rw [fun x => diagonal1 _ _ (dp x) (dq x)]
      exact (add_mem (add_mem (ht 0) (ht 1)) (ht 2))
    · simp_rw [fun x => diagonal2 _ _ (dp x) (dq x)]
      exact (add_mem (add_mem (add_mem (ht 0) (ht 1)) (ht 3)) (ht 4))
    · simp_rw [fun x => diagonal3 _ _ (dp x) (dq x)]
      exact (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (ht 0) (ht 3)) (ht 5)) (ht 6)) (ht 7)) (ht 8)) (ht 11)) (ht 12))
    · simp_rw [fun x => diagonal4 _ _ (dp x) (dq x)]
      exact (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (ht 0) (ht 1)) (ht 2)) (ht 5)) (ht 6)) (ht 7)) (ht 9)) (ht 10)) (ht 12))
    · simp_rw [fun x => diagonal5 _ _ (dp x) (dq x)]
      exact (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (ht 0) (ht 1)) (ht 3)) (ht 4)) (ht 7)) (ht 9)) (ht 11)) (ht 12))
    · simp_rw [fun x => diagonal6 _ _ (dp x) (dq x)]
      exact (add_mem (add_mem (add_mem (ht 3) (ht 5)) (ht 7)) (ht 8))
    · simp_rw [fun x => diagonal7 _ _ (dp x) (dq x)]
      exact (add_mem (add_mem (ht 5) (ht 7)) (ht 10))
    · simp_rw [fun x => diagonal8 _ _ (dp x) (dq x)]
      exact (ht 7)
  intro g
  rw [funext he]
  simp only [map_sum]
  exact sigSum _ (a := fun i x => g (C ((p x*q x).coeff i) * X^i))
    (fun i hi => PolyWord.term (bit_signal (hc i hi)) _ _)

end RhoFloor.Track82
