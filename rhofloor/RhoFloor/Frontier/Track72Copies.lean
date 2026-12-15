module

public import RhoFloor.Frontier.Track72Lookup

/-! Direct sums on independent blocks, with the same coordinates for the
forward and inverse clean circuits. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

def splitBlocks (k n : ℕ) : Cube (k*n) ≃ (Fin k → Cube n) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl B)).trans (Equiv.curry _ _ _)

def copies (k : ℕ) (F : Cube n → Cube m) (x : Cube (k*n)) : Cube (k*m) :=
  (splitBlocks k m).symm (fun i => F (splitBlocks k n x i))

def permCopies (k : ℕ) (F : Equiv.Perm (Cube n)) : Equiv.Perm (Cube (k*n)) :=
  ((splitBlocks k n).trans (Equiv.piCongrRight (fun _ => F))).trans (splitBlocks k n).symm

theorem perm_forward (F : Equiv.Perm (Cube n)) : ⇑(permCopies k F) = copies k F := rfl
theorem perm_reverse (F : Equiv.Perm (Cube n)) :
    ⇑(permCopies k F).symm = copies k F.symm := rfl

def rows (k n : ℕ) : Rows (Cube (k*n)) (Cube n) := fun i x =>
  if hi : i < k then splitBlocks k n x ⟨i,hi⟩ else 0

theorem inputs_ready : Ready id k (rows k n) (inputs (k*n)) := by
  intro i hi j
  simp only [rows,dite_eq_left hi]
  exact aff_mem (coords id) (finProdFinEquiv (⟨i,hi⟩,j))

theorem copies_cost {F : Cube n → Cube m}
    (h : Build (inputs (k*n)) j (Ready F k (rows k n))) :
    Cost (inputs (k*n)) (aff (coords (copies k F))) j := by
  obtain ⟨P,p,hp⟩ := h
  refine ⟨_,p,aff_le ((aff_one _).trans p.le) (fun i => ?_)⟩
  obtain ⟨⟨a,c⟩,rfl⟩ := finProdFinEquiv.surjective i
  have h₁ := hp a a.isLt c
  simp only [rows,dite_eq_left a.isLt,Fin.eta] at h₁
  convert h₁ using 1
  funext x
  exact congrFun (congrFun ((splitBlocks k m).apply_symm_apply
    (fun i => F (splitBlocks k n x i))) a) c

theorem batch_cost (F : Cube n → Cube m) :
    Cost (inputs (2^n*n)) (aff (coords (copies (2^n) F))) (gates n m) :=
  copies_cost (lookup _ _ (aff_one _) inputs_ready)

theorem single_cost (F : Cube n → Cube m) :
    ∃ j, Cost (inputs n) (aff (coords F)) j := by
  have hr : Ready id (2^n) (fun _ => id) (inputs n) := fun _ _ i => aff_mem (coords id) i
  obtain ⟨P,p,hp⟩ := lookup F _ (aff_one _) hr
  exact ⟨_,_,p,aff_le ((aff_one _).trans p.le) (hp 0 (by positivity))⟩

open scoped Classical in
def mc (F : Cube n → Cube m) := Nat.find (single_cost F)

theorem mc_spec (F : Cube n → Cube m) : Cost (inputs n) (aff (coords F)) (mc F) := by
  classical
  exact Nat.find_spec (single_cost F)

theorem mc_le {F : Cube n → Cube m} (h : Cost (inputs n) (aff (coords F)) j) : mc F ≤ j := by
  classical
  exact Nat.find_min' (single_cost F) h

theorem square_mc (F : Cube n → Cube n) : mc F = MC F := by
  classical
  exact le_antisymm (mc_le (MC_spec F)) (Nat.find_min' (cost_exists F) (mc_spec F))

theorem clean_batch (F : Equiv.Perm (Cube n)) :
    Tclean (permCopies (2^n) F) ≤ 4 * gates n n := by
  obtain ⟨C,hc,ht⟩ := cleanup (F := permCopies (2^n) F) (batch_cost F) (batch_cost F.symm)
  classical
  exact (Nat.find_min' (clean_exists _) ⟨C,hc,rfl⟩).trans (by omega)

theorem precomp {Y : Type} (p : Program S j P) (e : Y → X) :
    Program (S.map (LinearMap.funLeft B B e)) j (P.map (LinearMap.funLeft B B e)) := by
  induction p with
  | start => exact .start
  | @gate j P a b _ ha hb ih =>
    rw [plus,Submodule.map_sup,map_span,Set.image_singleton]
    exact .gate ih (show a ∘ e ∈ P.map (LinearMap.funLeft B B e) from ⟨_,ha,rfl⟩)
      (show b ∘ e ∈ P.map (LinearMap.funLeft B B e) from ⟨_,hb,rfl⟩)

theorem map_aff {Y : Type} (v : I → Word X) (e : Y → X) :
    (aff v).map (LinearMap.funLeft B B e) = aff (fun i => v i ∘ e) := by
  rw [aff,lin,Submodule.map_sup,one_eq_span,map_span,map_span,Set.image_singleton,
    ← Set.range_comp,aff,one_eq_span]
  rfl

theorem replay (F : Cube n → Cube m) (u : X → Cube n) (hu : Seen id u S) (ho : 1 ≤ S) :
    Build S (mc F) (Seen F u) := by
  obtain ⟨P,p,hp⟩ := mc_spec F
  have g := (precomp p u).enlarge S
  rw [inputs,map_aff,sup_eq_left.mpr (aff_le (v := fun i => coords id i ∘ u) ho hu)] at g
  exact ⟨_,g,fun i => mem_sup_right ⟨_,hp (aff_mem (coords F) i),rfl⟩⟩

theorem copies_le (k : ℕ) (F : Cube n → Cube m) : mc (copies k F) ≤ k * mc F := by
  apply mc_le
  apply copies_cost
  apply many _ _ _ (fun i => Seen F (rows k n i))
  · exact fun _ _ _ h a => a.up h
  exact fun _ hi _ l => replay _ _ ((inputs_ready _ hi).up l) ((aff_one _).trans l)

theorem identity_clean (k n : ℕ) :
    Tclean (permCopies k (Equiv.refl (Cube n))) = 0 := by
  classical
  have he : permCopies k (Equiv.refl (Cube n)) = Equiv.refl _ := by
    ext x : 1
    exact (splitBlocks k n).symm_apply_apply x
  rw [he]
  let C : CleanToffoliCircuit (k*n) := ⟨0,0,_,_,.skip _⟩
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (clean_exists _) ⟨C,rfl,rfl⟩)

end RhoFloor.Track72
