module

public import RhoFloor.Frontier.Track82Asymmetric

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Submodule Module

variable {n s d : ℕ}

private theorem delta_sum (x y : Cube n) :
    (∑ t : Finset (Fin n), (∏ i ∈ t, y i) * ∏ i ∈ tᶜ, (1+x i)) =
      if x = y then 1 else 0 := by
  have h := Finset.prod_add (s := (univ : Finset (Fin n))) (fun i => y i) (fun i => 1+x i)
  rw [powerset_univ] at h
  refine h.symm.trans ?_
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    exact prod_eq_one (fun i _ => (show ∀ a : B, a + (1+a) = 1 by decide) _)
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) ((show ∀ a b : B, a ≠ b → b+(1+a) = 0 by decide) _ _ hi)

theorem expansion (f : Word (Cube n)) :
    f = ∑ t : Finset (Fin n), (∑ x, f x * ∏ i ∈ tᶜ, (1+x i)) • Mono t := by
  funext y
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Mono,mon_apply,coords,id_eq,sum_mul]
  rw [sum_comm]
  have swap (x : Cube n) (t : Finset (Fin n)) :
      f x * (∏ i ∈ tᶜ, (1+x i)) * (∏ i ∈ t, y i) =
      f x * ((∏ i ∈ t, y i) * ∏ i ∈ tᶜ, (1+x i)) := by ring
  simp only [swap,← mul_sum,delta_sum]
  simp

theorem inverse_degree (F : Equiv.Perm (Cube n)) (hc : MC F ≤ s) :
    aff (coords F.symm) ≤ inputs n ^ (s+1) := by
  obtain ⟨P,p,hp⟩ := MC_spec F
  apply aff_le (by simpa using pow_up (aff_one (coords (id : Cube n → Cube n))) (Nat.zero_le (s+1)))
  intro i
  rw [expansion (coords F.symm i)]
  apply sum_mem
  intro t _
  by_cases h : t.card ≤ s+1
  · exact smul_mem _ _ (mon_mem _ h)
  have z : (∑ x, coords F.symm i x * ∏ j ∈ tᶜ, (1+x j)) = 0 := by
    rw [← Equiv.sum_comp F (fun x => coords F.symm i x * ∏ j ∈ tᶜ, (1+x j))]
    let v : Fin n → Word (Cube n) := fun j x => 1+F x j
    have hv : aff v ≤ P := aff_le ((aff_one _).trans hp)
      (fun j => hp (add_mem (one_le.mp (aff_one _)) (aff_mem _ j)))
    have hw := p.power (aff_one _) tᶜ.card (pow_mono hv _ (mon_mem v (s := tᶜ) le_rfl))
    have ht := t.card_le_univ
    rw [Fintype.card_fin] at ht
    have hl := low_moment (k := 1) (a := coords (id : Cube n → Cube n) i)
      (by rw [pow_one]; exact aff_mem _ i) hw (by rw [card_compl,Fintype.card_fin]; omega)
    simpa [moment,coords,v] using hl
  rw [z,zero_smul]
  exact zero_mem _

theorem inverse_joint_rank (F : Equiv.Perm (Cube n)) (hc : MC F ≤ s) :
    dim (inputs n ⊔ aff (coords F.symm)) ≤ n+1+s := by
  have hc' := Cost.pull (F := id) (MC_spec F) F.symm
  have he : ⇑F ∘ ⇑F.symm = id := by funext x; simp
  rw [Function.id_comp,he] at hc'
  obtain ⟨P,p,hp⟩ := hc'
  have h := (finrank_mono (sup_le hp p.le)).trans p.cost
  rw [aff_dim F.symm.surjective,Fintype.card_fin] at h
  exact h.trans (Nat.add_le_add_left hc _)

end RhoFloor.Track87
