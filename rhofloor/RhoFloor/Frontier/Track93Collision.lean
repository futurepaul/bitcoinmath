module

public import RhoFloor.Frontier.Track93Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n : ℕ} {I : Type}

theorem prefix_rank (m : ℕ) (w z : ℕ → ℝ) (A : Finset ℕ) (c : ℝ)
    (pos : ∀ i, 0 ≤ w i) (dec : Antitone w)
    (bound : ∀ j ≤ m, ∑ i ∈ range j, z i ≤ c * ((range j ∩ A).card:ℝ)) :
    ∑ i ∈ range m, w i * z i ≤ c * ∑ i ∈ range m ∩ A, w i := by
  let g (i : ℕ) := if i ∈ A then c else 0
  have p (j) (hj : j ≤ m) : ∑ i ∈ range j, z i ≤ ∑ i ∈ range j, g i := by
    simpa [g,← sum_filter,filter_mem_eq_inter,mul_comm] using bound j hj
  have step : ∑ i ∈ range m, w i • z i ≤ ∑ i ∈ range m, w i • g i := by
    rw [sum_range_by_parts w z,sum_range_by_parts w g]
    apply sub_le_sub
    · exact mul_le_mul_of_nonneg_left (p _ le_rfl) (pos _)
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact mul_le_mul_of_nonpos_left (p (i+1) (by omega)) (sub_nonpos.mpr (dec (Nat.le_succ _)))
  simpa [g,smul_eq_mul,mul_ite,← sum_filter,filter_mem_eq_inter,mul_comm,← sum_mul,← mul_sum]
    using step

theorem binary_test (v : I → Cube n) (hv : LinearIndependent B v) :
    ∃ φ : Cube n →ₗ[B] B, ∀ i, φ (v i) = 1 := by
  classical
  let t := (Finsupp.linearCombination B (fun _ : I => (1:B))).comp hv.repr
  obtain ⟨φ,e⟩ := t.exists_extend
  refine ⟨φ,fun i => ?_⟩
  let y : span B (Set.range v) := ⟨v i,subset_span (Set.mem_range_self i)⟩
  have h := LinearMap.congr_fun e y
  change φ (v i) = Finsupp.linearCombination B (fun _ : I => (1:B)) (hv.repr y) at h
  rwa [hv.repr_eq_single i y rfl,Finsupp.linearCombination_single,one_smul] at h

variable [Fintype I]

theorem functional_bound (p : I → ℝ) (hp : prob p) (x : I → Cube n)
    (A : Finset (Cube n)) (ind : LinearIndependent B (fun a : A => (a : Cube n))) :
    ∃ q : ℝ, (avg p fun i => avg p fun j => if x i+x j ∈ A then 1 else 0) ≤
      2*q*(1-q) ∧ 2*q*(1-q) ≤ 1/2 := by
  obtain ⟨φ,test⟩ := binary_test _ ind
  let b (i) : ℝ := if φ (x i) = 1 then 1 else 0
  let q := avg p b
  refine ⟨q,?_,by nlinarith [sq_nonneg (q-1/2)]⟩
  have h (i j) : (if x i+x j ∈ A then (1:ℝ) else 0) ≤ b i + b j - 2*b i*b j := by
    have imp (hm : x i+x j ∈ A) : φ (x i)+φ (x j) = 1 := by
      rw [← map_add]; exact test ⟨_,hm⟩
    unfold b
    rcases bit (φ (x i)) with a|a <;> rcases bit (φ (x j)) with c|c <;>
      split <;> norm_num [a,c] <;> rename_i he <;> have h := imp he <;> simp [a,c] at h
  apply (avg_mono hp fun i => avg_mono hp (h i)).trans
  have inner (i) : (avg p fun j => b i + b j - 2*b i*b j) = b i + q - 2*b i*q := by
    simp only [avg,q,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [← sum_mul,hp.2,one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [inner]
  have e : (avg p fun i => b i + q - 2*b i*q) = q + q - 2*q*q := by
    unfold avg
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [← sum_mul,hp.2,one_mul,show ∑ i, p i * b i = q from rfl]
    congr 1
    change _ = 2*(∑ i, p i * b i)*q
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]; exact le_of_eq (by ring)

end RhoFloor.Track93
