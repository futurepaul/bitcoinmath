module

public import RhoFloor.Frontier.Track93Collision

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n : ℕ}

theorem greedy_rank (D : Finset (Cube n)) (w z : Cube n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (pos : ∀ v ∈ D, 0 ≤ w v)
    (condition : ∀ F ⊆ D, ∑ v ∈ F, z v ≤ c * brank F) :
    ∃ A ⊆ D, LinearIndepOn B id (A : Set (Cube n)) ∧ brank D ≤ A.card ∧
      ∑ v ∈ D, w v * z v ≤ c * ∑ v ∈ A, w v := by
  induction D using Finset.strongInductionOn generalizing w with
  | _ D ih =>
    by_cases h : D.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,Subset.refl _,by simp [linearIndepOn_empty],by simp [brank],by simp⟩
    obtain ⟨i,hi,minimal⟩ := exists_min_image D w h
    let E := D.erase i
    let u (j) := w j-w i
    have p (j) (hj : j ∈ D) : 0 ≤ u j := sub_nonneg.mpr (minimal j hj)
    obtain ⟨A,sub,ind,size,bd⟩ := ih E (erase_ssubset hi) u
      (fun j hj => p j (mem_of_mem_erase hj)) (fun F le => condition F (le.trans (erase_subset _ _)))
    obtain ⟨C,ac,cd,ic,sc⟩ : ∃ C : Finset (Cube n), A ⊆ C ∧ C ⊆ D ∧
        LinearIndepOn B id (C : Set (Cube n)) ∧ brank D ≤ C.card := by
      have eq : D = insert i E := (insert_erase hi).symm
      have ad := sub.trans (erase_subset _ _)
      by_cases span : i ∈ Submodule.span B (E : Set (Cube n))
      · refine ⟨A,Subset.refl _,ad,ind,?_⟩
        unfold brank
        rw [eq,coe_insert,span_insert_eq_span span]; exact size
      have ne : i ∉ Submodule.span B (A : Set (Cube n)) :=
        fun he => span (span_mono (show (A : Set (Cube n)) ⊆ E from sub) he)
      refine ⟨insert i A,subset_insert _ _,insert_subset hi ad,?_,?_⟩
      · rw [coe_insert]; exact ind.id_insert ne
      rw [card_insert_of_notMem (show i ∉ A from fun h => ne (subset_span h))]
      unfold brank
      rw [eq,coe_insert,span_insert,sup_comm]
      exact (dim_plus _ _).trans (Nat.add_le_add size le_rfl)
    have sum : ∑ j ∈ D, u j * z j ≤ c * ∑ j ∈ C, u j := by
      rw [← sum_erase_add _ _ hi,show u i = 0 from sub_self _,zero_mul,add_zero]
      exact bd.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ac
        (fun j hj _ => p j (cd hj))) hc)
    have total := (condition D (Subset.refl _)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sc) hc)
    simp only [u,sub_mul,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at sum
    exact ⟨C,cd,ic,sc,by linarith only [sum,mul_le_mul_of_nonneg_left total (pos i hi)]⟩

variable {I : Type} [Fintype I]

def mass (p : I → ℝ) (f : I → Cube n) (v : Cube n) :=
  ∑ i with f i = v, p i

theorem aggregate (p : I → ℝ) (f : I → Cube n) (g : Cube n → ℝ) (D : Finset (Cube n))
    (cover : ∀ i, f i ∈ D ∨ g (f i) = 0) :
    avg p (fun i => g (f i)) = ∑ v ∈ D, mass p f v * g v := by
  rw [avg,← sum_fiberwise univ f (fun i => p i*g (f i))]
  rw [sum_subset (subset_univ D) (f := fun v => mass p f v * g v) (by
    intro v _ hv
    by_cases h : g v = 0
    · rw [h,mul_zero]
    have e : (univ.filter fun i => f i = v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have a := cover i
      rw [(mem_filter.mp hi).2] at a
      exact h (a.resolve_left hv)
    simp [mass,e])]
  apply sum_congr rfl; intro v _
  rw [mass,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem original_collision (p : I → ℝ) (hp : prob p) (x : I → Cube n)
    (z : Cube n → ℝ) (c : ℝ) (hc : 0 ≤ c) (hz : z 0 = 0)
    (condition : ∀ F ⊆ (dirs x univ).erase 0, ∑ v ∈ F, z v ≤ c * brank F) :
    energy (fun i j => z (x i+x j)) p ≤ c/2 := by
  let D := (dirs x univ).erase 0
  let prob₂ (ij : I × I) := p ij.1*p ij.2
  let diff (ij : I × I) := x ij.1+x ij.2
  have e (f : Cube n → ℝ) (hf : f 0 = 0) :
      energy (fun i j => f (x i+x j)) p = ∑ v ∈ D, mass prob₂ diff v * f v := by
    rw [← aggregate prob₂ diff f D (by
      intro ij
      by_cases h : diff ij = 0
      · exact Or.inr (h ▸ hf)
      exact Or.inl (mem_erase.mpr ⟨h,dir_mem x (mem_univ _) (mem_univ _)⟩))]
    simp [energy,avg,Fintype.sum_prod_type,prob₂,diff,mul_sum,mul_assoc]
  obtain ⟨A,sub,ind,_,bound⟩ := greedy_rank D (mass prob₂ diff) z c hc
    (fun _ _ => sum_nonneg fun ij _ => mul_nonneg (hp.1 ij.1) (hp.1 ij.2)) condition
  have ne : (0:Cube n) ∉ A := fun h => (mem_erase.mp (sub h)).1 rfl
  have eq : (∑ v ∈ A, mass prob₂ diff v) =
      energy (fun i j => if x i+x j ∈ A then 1 else 0) p := by
    rw [e (fun v => if v ∈ A then 1 else 0) (by simp [ne])]
    simp [mul_ite,inter_eq_right.mpr sub]
  obtain ⟨q,le,half⟩ := functional_bound p hp x A ind
  rw [e z hz]
  rw [eq] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left (le.trans half) hc).trans_eq (by ring))

end RhoFloor.Track93
