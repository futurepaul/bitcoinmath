module
public import RhoFloor.Frontier.Track105Readout

@[expose] public section
namespace RhoFloor.Track105
open Finset Module

/-- Ordered choices are encoded by listing the 48 added variables in order.
A fixed union has at most 48! orders. -/
theorem tensor_image {I U : Type} [Fintype I] [Fintype U]
    (k : ℕ) (many : k^24 ≤ Fintype.card I) (target : I → U)
    (order : I → Equiv.Perm (Fin 48))
    (recovers : Function.Injective (fun i => (target i,order i))) :
    k^24 ≤ Fintype.card U * Nat.factorial 48 := by
  have h := Fintype.card_le_of_injective _ recovers
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin] at h
  exact many.trans h

theorem squared_bias {I : Type} [Fintype I] [Nonempty I]
    (b : I → ℝ) :
    ((∑ i, b i) / Fintype.card I)^2 ≤ (∑ i, (b i)^2) / Fintype.card I := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) b
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [div_pow,sq (Fintype.card I:ℝ),← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact h

theorem biased_slice {I : Type} [Fintype I] (b : I → ℝ) (q : ℝ)
    (hi : ∀ i, b i ≤ 1) (pos : 0 ≤ q)
    (mass : 2*q*Fintype.card I < ∑ i, b i) :
    q*Fintype.card I < (#{i | q < b i} : ℝ) := by
  have e := sum_le_sum (s := univ) (f := b) (g := fun i => q + if q < b i then 1 else 0)
    (by intro i _; split <;> linarith [hi i])
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,sum_boole] at e
  linarith

/-- A v-biased tensor of arity d+2 is encoded recursively by a basis,
v+1 unrestricted slices and codes for the remaining biased slices. -/
theorem tensor_codes (m : ℕ) (hm : 0 < m) (count : ℕ → ℕ → ℕ)
    (matrix : ∀ v, count 0 v ≤ 2^(2*v*m))
    (slices : ∀ d v, count (d+1) v ≤
      2^(m^2+(v+1)*m^(d+2)) * (count d (v+1))^m) (d v : ℕ) :
    count d v ≤ 2^((d+2)*(v+d+2)*m^(d+1)) := by
  induction d generalizing v with
  | zero =>
    apply (matrix v).trans
    apply Nat.pow_le_pow_right (by decide)
    simp
    nlinarith
  | succ d ih =>
    apply (slices d v).trans
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ih (v+1)) m))
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have e : m^2 ≤ m^(d+2) := Nat.pow_le_pow_right hm (by omega)
    rw [mul_assoc (_*_) (m^(d+1)) m,← pow_succ]
    change _ ≤ (d+1+2)*(v+(d+1)+2)*m^(d+2)
    nlinarith [Nat.mul_le_mul_right (m^(d+2)) (show v+2 ≤ v+d+3 by omega)]

theorem tensor_readout {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (m v D M t : ℕ) (low : Finset I) (a : I → ℝ) (p : ℝ)
    (inversion : p ≤ (∑ i, a i) / Fintype.card I)
    (hi : ∀ i, a i ≤ 1) (lo : ∀ i ∉ low, a i ≤ 1/2^(t*M))
    (codes : (low.card : ℝ)*2^D ≤ 2^(v+24*(v+24)*m^23)*Fintype.card I) :
    p ≤ 2^(v+24*(v+24)*m^23)/2^D + 1/2^(t*M) := by
  refine fourier_split low a p _ _ inversion hi lo (by positivity) ?_
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by positivity)).mpr codes

/-- A flat and a prescribed target specify one forbidden quotient value. -/
theorem simultaneous_avoidance {C A T : Type} [DecidableEq C] [DecidableEq T]
    (pool failed : Finset C) (tests : Finset A) (q : C → A → T)
    (target : A → T) (m : A → ℕ)
    (point : ∀ a ∈ tests, #{c ∈ pool \ failed | q c a = target a} ≤ m a)
    (small : failed.card + ∑ a ∈ tests, m a < pool.card) :
    ∃ c ∈ pool, c ∉ failed ∧ ∀ a ∈ tests, q c a ≠ target a := by
  let bad := fun a => (pool \ failed).filter (fun c => q c a = target a)
  have le : (failed ∪ tests.biUnion bad).card < pool.card :=
    lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum point)) _)) small
  obtain ⟨c,hc,ok⟩ := exists_mem_notMem_of_card_lt_card le
  rw [mem_union,not_or] at ok
  exact ⟨c,hc,ok.1,fun a ha eq => ok.2 (mem_biUnion.mpr
    ⟨a,ha,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,ok.1⟩,eq⟩⟩)⟩

theorem all_flat_degree {C A T : Type} [DecidableEq C] [DecidableEq T]
    (pool failed : Finset C) (tests : Finset A) (q : C → A → T)
    (target : A → T) (m D : A → ℕ) (cost : C → ℕ) (degree : C → A → ℕ) (η : ℝ) (n : ℕ)
    (bill : ∀ c ∈ pool, (cost c:ℝ) ≤ (1+η)*n)
    (projection : ∀ c ∈ pool, ∀ a ∈ tests, degree c a < 2*D a+2 → q c a = target a)
    (point : ∀ a ∈ tests, #{c ∈ pool \ failed | q c a = target a} ≤ m a)
    (small : failed.card + ∑ a ∈ tests, m a < pool.card) :
    ∃ c ∈ pool, (cost c:ℝ) ≤ (1+η)*n ∧ ∀ a ∈ tests, 2*D a+2 ≤ degree c a := by
  obtain ⟨c,hc,_,ok⟩ := simultaneous_avoidance pool failed tests q target m point small
  exact ⟨c,hc,bill c hc,fun a ha => le_of_not_gt fun h => ok a ha (projection c hc a ha h)⟩

theorem matching_example :
    (∑ _i : Fin 24, (2:ℕ)) = 48 ∧
    ∀ i j : Fin 24, i ≠ j →
      Disjoint ({2*i.val,2*i.val+1} : Finset ℕ) {2*j.val,2*j.val+1} := by
  refine ⟨by simp,?_⟩
  intro i j ne
  simp; omega

end RhoFloor.Track105
