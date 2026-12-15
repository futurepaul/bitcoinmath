module

public import RhoFloor.Frontier.Track84Garbage

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {n g t : ℕ} {F : Equiv.Perm (Cube n)} {G : Cube n → Cube g}

theorem dirty_lower (h : Dirty F G t) : MC F ≤ t := by
  classical
  obtain ⟨r,j,hj,W,⟨p⟩⟩ := h
  obtain ⟨a,ha,pa⟩ := p.program
  have hw := p.right
  rw [aux_span] at hw
  rw [aux_start] at pa
  exact Nat.find_min' (cost_exists _) ⟨_,pad pa (ha.trans hj),le_sup_left.trans hw⟩

theorem dirty_optimum (F : Equiv.Perm (Cube n)) :
    (∃ G : Cube n → Cube (MC F), Dirty F G (MC F)) ∧
    ∀ g t (G : Cube n → Cube g), Dirty F G t → MC F ≤ t := by
  obtain ⟨G,h⟩ := dirty_compile (F := F) (MC_spec F)
  exact ⟨⟨G,0,h⟩,fun _ _ _ => dirty_lower⟩

theorem saved_affine (F : Equiv.Perm (Cube n)) (h : aff (coords G) ≤ inputs n) :
    Computes (G ∘ F.symm) (MC F.symm) ∧ MC F.symm ≤ Tclean F := by
  obtain ⟨P,p,hp⟩ := MC_spec F.symm
  have hg := Submodule.map_mono (f := LinearMap.funLeft B B (⇑F.symm)) h
  rw [inputs,subst_aff,subst_aff] at hg
  exact ⟨⟨_,p,hg.trans hp⟩,(le_max_right _ _).trans (bennett F).1⟩

end RhoFloor.Track84
