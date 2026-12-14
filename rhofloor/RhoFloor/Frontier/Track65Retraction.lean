module
public import RhoFloor.Frontier.Track65Area
public import RhoFloor.Frontier.Track56SlpDehnRetraction

@[expose] public section
namespace RhoFloor.Track65
open Track59
noncomputable section

def squareSet : Set F₄ := {w | ∃ i j, w = square i j}
def emptyDefs : Definitions F2xF2Gen 0 := fun i => Fin.elim0 i
def includeBase : F₄ →* FreeGroup (F2xF2Gen ⊕ Fin 0) := FreeGroup.map Sum.inl

/-- Forget depth annotations and retain every register, including all shared operands. -/
lemma project_run {q : ℕ} {S : Track56.Bank F2xF2Gen} {W : Set F₄}
    (h : Track56.Run (Track56.ProofOp squareSet W) ∅ q S) :
    ∃ u T, Steps (f2xF2ExtRelators emptyDefs) Inv.inv (· * ·) (fun g x => g*x*g⁻¹) q u T ∧
      ∀ x d, (x,d) ∈ S → includeBase x ∈ T := by
  induction h with
  | nil => exact ⟨[],∅,.start,by simp⟩
  | @snoc n S a _ op ih =>
    obtain ⟨u,T,hT,hmem⟩ := ih
    have step : ∃ v, Steps (f2xF2ExtRelators emptyDefs) Inv.inv (· * ·)
        (fun g x => g*x*g⁻¹) (n+1) v (insert (includeBase a.1) T) := by
      cases op with
      | rel hr =>
        obtain ⟨i,j,rfl⟩ := hr
        exact ⟨_,hT.base (.inl ⟨i,j,rfl⟩)⟩
      | inv hx =>
        simp only [map_inv]
        exact ⟨_,hT.flip (hmem _ _ hx)⟩
      | mul hx hy =>
        simp only [map_mul]
        exact ⟨_,hT.plus (hmem _ _ hx) (hmem _ _ hy)⟩
      | @shift g x d _ hx =>
        simp only [Track56.conjW,map_mul,map_inv]
        exact ⟨_,hT.shift (includeBase g) (hmem _ _ hx)⟩
    obtain ⟨v,hv⟩ := step
    refine ⟨v,_,hv,fun x d hx => ?_⟩
    rcases hx with rfl|hx
    · exact Set.mem_insert ..
    · exact Set.mem_insert_of_mem _ (hmem _ _ hx)

theorem track56_extension_lb {s : ℕ} (D : Track56.Definitions F2xF2Gen s)
    (n : ℕ) (hn : 2 ≤ n)
    (P : Track56.ProofDag _ (Track56.extRelators squareSet D))
    (hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2CommTargetWord n (2*n-3))) :
    evalAbelian (f2xF2CommTargetWord n (2*n-3)) = 0 ∧ n+1 ≤ P.proofSize := by
  obtain ⟨Q,hQ,hs,_⟩ := Track56.slpDehn_ext_retraction_invariance D P
  rw [hP,Track56.retract_inl] at hQ
  obtain ⟨u,T,hT,hm⟩ := project_run Q.proofCode
  rcases Q.output with h|⟨h,_⟩
  · let R : ProofDag _ (f2xF2ExtRelators emptyDefs) :=
      ⟨Q.proofSize,u,T,includeBase Q.evalProof,hT,hm _ _ h⟩
    have hr := f2xF2_commRelator_proofDag_lb_homSlp_zero emptyDefs n hn R (congrArg includeBase hQ)
    exact ⟨hr.1,hr.2.trans hs⟩
  · have he : f2xF2CommTargetWord n (2*n-3) = 1 := hQ.symm.trans h
    obtain ⟨i,j,_,_,hne⟩ := target_diag (by omega : 0 < 2*n-3) (⟨0,by omega⟩ : Fin n)
    rw [he] at hne
    exact (hne (by simp)).elim

end
end RhoFloor.Track65
