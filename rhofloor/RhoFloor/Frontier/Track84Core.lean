module

public import RhoFloor.Frontier.Track84Glue

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

open RhoFloor.Track80
variable {n m k s : ℕ} {U W Y D P : Bank n} {F : Cube n → Cube m}

variable {j : ℕ} {G : Cube m → Cube n}

theorem core_width (h : Computes F s) :
    ∃ G j k, SectionOf F G ∧ Factor G j k ∧ j ≤ 3*s ∧ k ≤ 3*s ∧
    (Function.Surjective F → j ≤ 2*s ∧ k + m ≤ n + s) := by
  obtain ⟨P,p,hf⟩ := h
  obtain ⟨U,W,ho,hu,huw,hw,hflat,hp,du,dw⟩ := operand_space p
  let Y := aff (coords F)
  have he : 1 ≤ Y ⊓ W := le_inf (aff_one _) (ho.trans huw)
  obtain ⟨D,hd,hD,eD,dD⟩ := relative_complement Y W
  obtain ⟨E,hez,hE,eE,dE⟩ := relative_complement 1 (Y ⊓ W)
  rw [inf_eq_left.mpr he,dim_one] at dE
  rw [sup_eq_right.mpr he] at eE
  obtain ⟨G,hG,hg⟩ := glue_core hu huw hflat (hf.trans hp) hd eD hD eE.symm
  refine ⟨G,dim E,dim D,hG,hg,by omega,by omega,fun hs => ?_⟩
  have h1 := observable_bound hs ho hflat hE hez
  have h2 : dim (Y ⊔ W) ≤ dim P := finrank_mono (sup_le hf hw)
  have h3 := p.cost
  have h4 : dim Y = m+1 := by rw [aff_dim hs,Fintype.card_fin]
  have h5 : dim (Y ⊔ W) + dim (Y ⊓ W) = dim Y + dim W := finrank_sup_add_finrank_inf_eq ..
  have h6 : dim (vars (Fin n)) = n+1 := dim_A
  omega

theorem factor_extract (h : Factor G j k) :
    ∃ (T : Cube m → Cube j) (H : Cube j → Cube k), aff (coords T) ≤ A m ∧
    aff (coords G) ≤ A m ⊔ aff (coords (H ∘ T)) := by
  obtain ⟨L,T,H,R,hl,ht,hr,e⟩ := h
  refine ⟨T,H,ht,aff_le (unitA.trans le_sup_left) ?_⟩
  intro i
  have hh : coords R i ∘ H ∘ T ∈ aff (coords (H ∘ T)) := by
    rw [show aff (coords (H ∘ T)) = (A k).map (LinearMap.funLeft B B (H ∘ T))
      from (subst_aff X _).symm]
    exact ⟨_,mem_sup_right (hr (lin_mem (coords R) i)),rfl⟩
  rw [show coords G i = coords L i + (coords R i ∘ H ∘ T) by
    funext x; exact congrFun (e x) i]
  exact add_mem (mem_sup_left (hl (aff_mem _ _))) (mem_sup_right hh)

theorem factor_cost (h : Factor G j k) :
    ∃ H : Cube j → Cube k, ∀ t, Computes H t → Computes G t := by
  obtain ⟨T,H,ht,he⟩ := factor_extract h
  refine ⟨H,?_⟩
  intro t hc
  have e : Cost (aff (coords T)) (aff (coords (H ∘ T))) t := cost_subst (v := coords id) hc T
  obtain ⟨P,p,hp⟩ := e
  have q := chain .start p ht
  rw [zero_add] at q
  exact ⟨_,q,he.trans (sup_le_sup_left hp _)⟩

theorem factor_degree (h : Factor G j k) (hs : 1 ≤ s) (hj : j ≤ s) :
    aff (coords G) ≤ A m ^ (s) := by
  obtain ⟨T,H,ht,he⟩ := factor_extract h
  refine he.trans (sup_le ?_ (aff_le ?_ ?_))
  · exact (show A m ≤ A m ^ 1 by rw [pow_one]).trans (pow_up unitA hs)
  · exact one_le_pow₀ unitA
  intro i
  have hg : coords H i ∈ A j ^ j := by
    rw [← flat_one (S := A j ^ j)]
    exact interpolate (by rw [dim_A,dim_one]; omega) unitA _
  exact (pow_up unitA hj) (restrict_power T unitA (fun l => ht (aff_mem _ l)) hg)

theorem universal_core (h : Computes F s) (hs : 1 ≤ s) :
    ∃ G j k, SectionOf F G ∧ Factor G j k ∧ j ≤ 3*s ∧ k ≤ 3*s ∧
      (Function.Surjective F → j ≤ 2*s ∧ k + m ≤ n + s) ∧
      aff (coords G) ≤ A m ^ (3*s) ∧
      ∃ H : Cube j → Cube k, ∀ t, Computes H t → Computes G t := by
  obtain ⟨G,j,k,hG,hf,hj,hk,he⟩ := core_width h
  exact ⟨G,j,k,hG,hf,hj,hk,he,factor_degree hf (by omega) hj,factor_cost hf⟩

theorem bijective_core (F : Equiv.Perm (Cube n)) (h : Computes F s) (hs : 1 ≤ s) :
    ∃ j k, Factor F.symm j k ∧ j ≤ 2*s ∧ j ≤ 3*s-1 ∧ k ≤ s ∧
      aff (coords F.symm) ≤ A n ^ (2*s) := by
  obtain ⟨G,j,k,hG,hf,_,_,he⟩ := core_width h
  obtain ⟨hj,hk⟩ := he F.surjective
  have eq : G = ⇑F.symm := funext fun y => by
    obtain ⟨x,rfl⟩ := F.surjective y
    exact (F.injective (hG x)).trans (F.symm_apply_apply x).symm
  rw [eq] at hf
  exact ⟨j,k,hf,hj,by omega,by omega,factor_degree hf (by omega) hj⟩

end RhoFloor.Track84
