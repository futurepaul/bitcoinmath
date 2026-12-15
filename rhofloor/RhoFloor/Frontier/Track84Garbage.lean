module

public import RhoFloor.Frontier.Track84Cost

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {n g r k t : ℕ} {F : Equiv.Perm (Cube n)}

def withAux (F : Cube n → Cube n) (G : Cube n → Cube g) (r : ℕ) :
    Reg (Fin n ⊕ Fin g ⊕ Fin r) (Cube n) :=
  Sum.elim (coords F) (Sum.elim (coords G) (fun _ => 0))

def Dirty (F : Equiv.Perm (Cube n)) (G : Cube n → Cube g) (t : ℕ) :=
  ∃ r, Reach (withAux id (0 : Cube n → Cube g) r) (withAux F G r) t

theorem aux_span (F : Cube n → Cube n) (G : Cube n → Cube g) (r : ℕ) :
    aff (withAux F G r) = aff (coords F) ⊔ aff (coords G) := by
  refine le_antisymm (aff_le ((aff_one _).trans le_sup_left) ?_)
    (sup_le (aff_le (aff_one _) (fun i => aff_mem (withAux F G r) (.inl i)))
      (aff_le (aff_one _) (fun i => aff_mem (withAux F G r) (.inr (.inl i)))))
  rintro (i|i|i)
  · exact mem_sup_left (aff_mem _ i)
  · exact mem_sup_right (aff_mem _ i)
  · exact zero_mem _

theorem aux_start (n g r : ℕ) :
    aff (withAux id (0 : Cube n → Cube g) r) = inputs n := by
  rw [aux_span]; exact sup_eq_left.mpr (aff_le (aff_one _) (fun _ => zero_mem _))

private theorem complete {X : Type} [Fintype X] {S P : Space X}
    (ho : 1 ≤ S) (hs : S ≤ P) (hd : dim P ≤ dim S + k) :
    ∃ u : X → Cube k, S ⊔ aff (coords u) = P := by
  induction k generalizing S with
  | zero =>
    exact ⟨0,(sup_eq_left.mpr (aff_le ho (fun _ => zero_mem _))).trans
      (eq_of_le_of_finrank_le hs hd)⟩
  | succ k ih =>
    by_cases h : S = P
    · exact ⟨0,(sup_eq_left.mpr (aff_le ho (fun _ => zero_mem _))).trans h⟩
    obtain ⟨f,hf,hn⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hs h)
    obtain ⟨u,hu⟩ := ih (S := plus S f) (ho.trans le_sup_left) (plus_le hs hf) (by rw [dim_new hn]; omega)
    let v (x : X) : Cube (k+1) := Fin.cons (f x) (u x)
    refine ⟨v,?_⟩
    rw [← hu]
    refine le_antisymm (sup_le (le_trans le_sup_left le_sup_left)
      (aff_le (ho.trans (le_trans le_sup_left le_sup_left)) ?_))
      (sup_le (plus_le le_sup_left (mem_sup_right (aff_mem (coords v) 0)))
        (aff_le (ho.trans le_sup_left) (fun i => mem_sup_right (aff_mem (coords v) i.succ))))
    intro i
    cases i using Fin.cases with
    | zero => exact mem_sup_left (new_mem _ _)
    | succ i => exact mem_sup_right (aff_mem (coords u) i)

theorem dirty_compile (h : Computes F k) :
    ∃ G : Cube n → Cube k, Reach (withAux id 0 0) (withAux F G 0) k := by
  obtain ⟨P,p,hp⟩ := h
  have hd := p.cost
  rw [vars,aff_dim Function.surjective_id,Fintype.card_fin] at hd
  obtain ⟨G,hG⟩ := complete (k := k) (aff_one _) hp (by rwa [aff_dim F.surjective,Fintype.card_fin])
  refine ⟨G,p.grow (aff_one _) ?_ _ _ (aux_start ..) ((aux_span ..).trans hG)⟩
  simpa using hd.trans (show n+1+k ≤ n+k+1 by omega)

theorem cost_subst {X Y I J : Type} {v : I → Word X} {w : J → Word X}
    (h : Cost (aff v) (aff w) k) (e : Y → X) :
    Cost (aff (fun i => v i ∘ e)) (aff (fun i => w i ∘ e)) k := by
  obtain ⟨P,hp,hw⟩ := h
  rw [← subst_aff,← subst_aff]
  exact ⟨_,precompose hp e,Submodule.map_mono hw⟩

theorem dirty_trade {G : Cube n → Cube g} (h : Dirty F G t)
    (hg : Computes (G ∘ F.symm) k) :
    Computes (G ∘ F.symm) (Tclean F + t) ∧
    Tclean F ≤ t + 2*k ∧
    (aff (coords G) ≤ inputs n → Computes (G ∘ F.symm) (Tclean F)) := by
  classical
  obtain ⟨r,j,hj,W,⟨p⟩⟩ := h
  obtain ⟨a,ha,pa⟩ := p.program
  have hw := p.right
  rw [aux_span] at hw
  rw [aux_start] at pa
  have back : Cost (aff (coords F)) (inputs n) (Tclean F) := by
    obtain ⟨C,hc,ht⟩ := Tclean_spec F
    obtain ⟨⟨_,_,u⟩,⟨_,hl,v⟩⟩ := CleanToffoliCircuit.ends hc
    exact ⟨_,pad v (hl.trans ht.le),u.le⟩
  have pullback {i} (q : Cost (aff (coords F)) (aff (coords G)) i) :
      Computes (G ∘ F.symm) i := by
    have e : Cost (aff (coords (⇑F ∘ ⇑F.symm))) (aff (coords (G ∘ F.symm))) i :=
      cost_subst q F.symm
    rw [show (⇑F ∘ ⇑F.symm) = id from funext F.apply_symm_apply] at e
    exact e
  refine ⟨pullback (series back ⟨_,pad pa (ha.trans hj),le_trans le_sup_right hw⟩),?_,?_⟩
  · let s := n + g + r + t + k + 3
    have hd : dim (aff (coords F)) = n+1 := by rw [aff_dim F.surjective,Fintype.card_fin]
    have hi : dim (inputs n) = n+1 := by rw [inputs,aff_dim Function.surjective_id,Fintype.card_fin]
    have hu := pa.cost
    have eq : dim (aff (coords F) ⊔ aff (coords G)) ≤ dim W := finrank_mono hw
    have hw' : dim (aff (coords F) ⊔ aff (coords G)) ≤ n+1+t :=
      eq.trans (hu.trans (by omega))
    have hc : Fintype.card (Wires n s) = n+s := by simp [Wires]
    have hm := p.simulate (I := Wires n s) (by rw [aux_start,aux_span,hc]; unfold s; omega)
    rw [aux_start,aux_span] at hm
    have e : Cost (aff (coords F)) (aff (coords ((G ∘ F.symm) ∘ ⇑F))) k :=
      cost_subst (v := coords id) hg F
    rw [Function.comp_assoc,
      show (⇑F.symm ∘ ⇑F) = id from funext F.symm_apply_apply,Function.comp_id] at e
    have mv := (hm.seq (e.copy (I := Wires n s) (aff_one _) (by unfold s at *; omega)).rev
      ((aff_one _).trans le_sup_left) (by unfold s at *; omega))
    obtain ⟨C,hC,ht,_⟩ := from_clean (mv _ _ (clean_span _) (clean_span _))
    exact (Nat.find_min' (clean_exists _) ⟨C,hC,rfl⟩).trans (ht.trans (by omega))
  intro haff
  obtain ⟨_,q,hh⟩ := back
  exact pullback ⟨_,q,haff.trans hh⟩

theorem order_three (h : F ^ 3 = 1) :
    MC F.symm ≤ 2 * MC F ∧ Tclean F ≤ 6 * MC F := by
  classical
  have e : (⇑F ∘ ⇑F) = ⇑F.symm := by
    funext x
    apply F.injective
    rw [F.apply_symm_apply]
    exact Equiv.congr_fun h x
  have p := (MC_spec F).pull F
  rw [Function.id_comp,e] at p
  have b : MC F.symm ≤ MC F + MC F := Nat.find_min' (cost_exists _) (series (MC_spec F) p)
  have := bennett F
  omega

theorem uniform_three (n : ℕ) : uniformPerm n ^ 3 = 1 ∧
    MC (uniformPerm n).symm ≤ 2 * MC (uniformPerm n) ∧
    Tclean (uniformPerm n) ≤ 6 * MC (uniformPerm n) := by
  suffices h : uniformPerm n ^ 3 = 1 from ⟨h,order_three h⟩
  unfold uniformPerm
  split
  · rename_i hn
    let L := uniform_layout hn
    let T := prescription n (4*(n/512))
    change L.perm T ^ 3 = 1
    ext x j
    rw [pow_succ,sq,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
    by_cases hx : x ∈ Set.range L.encode
    · obtain ⟨⟨a,p,z,i⟩,rfl⟩ := hx
      change L.perm T (L.perm T (L.perm T (L.point a p z.val i))) j = L.point a p z.val i j
      have hr : ∀ b i, Layout.rot b (Layout.rot b (Layout.rot b i)) = i := by decide
      rw [Layout.perm_on,Layout.perm_on,Layout.perm_on,hr]
    rw [Layout.perm_off _ _ hx,Layout.perm_off _ _ hx,Layout.perm_off _ _ hx]
  rw [one_pow]

end RhoFloor.Track84
