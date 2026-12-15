module

public import RhoFloor.Frontier.Track84Ceilings

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {b n r d e δ : ℕ} {C : Submodule B (Fin b → Cube r)}

def Survives {b : ℕ} (f : Word (Cube n)) (d e : ℕ) :=
  ∀ (s : Finset (Fin b)) (_ : s.card ≤ e) (L : Fin b → Word (Cube n)),
    (∀ i ∈ s, L i ∈ lin (coords id)) → LinearIndependent B (fun i : ↥s => L i.val) →
    (∏ i ∈ s, L i)*f ∉ vars (Fin n) ^ (d+s.card-1)

theorem mask_drop (L h : Fin b → Word (Cube n)) (s : Finset (Fin b))
    (hl : ∀ i ∈ s, L i ∈ lin (coords id))
    (hh : ∀ i ∉ s, h i = 0) (hk : ∀ i ∈ s, L i * h i ∈ vars (Fin n)^d) :
    (∏ i ∈ s, L i)*(∑ i, h i) ∈ vars (Fin n) ^ (d+s.card-1) := by
  rw [Finset.mul_sum]
  apply sum_mem
  intro i _
  by_cases hi : i ∈ s
  · have hprod (u : Finset (Fin b)) (hu : u ⊆ s) : (∏ j ∈ u, L j) ∈ vars (Fin n) ^ u.card := by
      induction u using Finset.induction_on with
      | empty => rw [prod_empty,card_empty,pow_zero]; exact one_le.mp le_rfl
      | @insert j u hj ih =>
        rw [prod_insert hj,card_insert_of_notMem hj,pow_succ']
        exact mul_mem_mul (mem_sup_right (hl j (hu (mem_insert_self ..))))
          (ih (Subset.trans (subset_insert ..) hu))
    have hcard := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    rw [← prod_erase_mul _ _ hi,mul_assoc,show d+s.card-1 = (s.erase i).card+d by
      rw [card_erase_of_mem hi]; omega,pow_add]
    exact mul_mem_mul (hprod _ (erase_subset ..)) (hk i hi)
  rw [hh _ hi,mul_zero]
  exact zero_mem _

theorem mask_ceiling (hc : Distance C δ) (hr : 2 ≤ r)
    (H : Fin b → Cube r → Word (Cube n)) (hz : ∀ i, H i 0 = 0)
    (hs : ∀ x ∈ C, x ≠ 0 → Survives (b := b) (∑ i, H i (x i)) d e)
    (hk : ∀ x ∈ C, x ≠ 0 → ∃ L : Fin b → Word (Cube n),
      (∀ i, x i ≠ 0 → L i ∈ lin (coords id)) ∧
      LinearIndependent B (fun i : ↥(univ.filter (fun i => x i ≠ 0)) => L i.val) ∧
      ∀ i, x i ≠ 0 → L i * H i (x i) ∈ vars (Fin n)^d) :
    e < δ ∧ finrank B C + d + e - 1 ≤ b*r+d := by
  obtain ⟨x,hx,hne,hw⟩ := hc.2
  obtain ⟨L,hl,hi,he⟩ := hk x hx hne
  have h : e < δ := by
    by_contra! h
    let s := univ.filter (fun i => x i ≠ 0)
    have hL (i) (h : i ∈ s) := hl i (mem_filter.mp h).2
    exact hs _ hx hne s (hw.le.trans h) L hL hi
      (mask_drop L (fun i => H i (x i)) s hL (fun i h => by
        have hv : x i = 0 := by simpa [s] using h
        rw [hv,hz]) (fun i h => he _ (mem_filter.mp h).2))
  exact ⟨h,(exterior_ceiling hc hr h.le).2⟩

end RhoFloor.Track84
