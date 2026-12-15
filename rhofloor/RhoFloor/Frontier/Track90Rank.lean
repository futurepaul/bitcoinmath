module

public import RhoFloor.Frontier.Track90Window

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {n s q D : ℕ}

def wireList (u : Network n s) (p : Fin s × Fin 2) := u p.1 p.2

private theorem wire_rank (u : Network n s) (h : Function.Surjective (adjusted u)) :
    dim (aff (wireList u) ⊔ lin (node u)) = 2*s+1+s := by
  let f (x : Cube n) (p : Fin s × Fin 2) := u p.1 p.2 x
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := h (fun i b => y (i,b))
    exact ⟨x,funext fun p => congrFun (congrFun hx p.1) p.2⟩
  let g (x : Cube n) (i : Fin s) := node u i x
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := h (fun i => ![y i,1])
    refine ⟨x,funext fun i => ?_⟩
    change adjusted u x i 0 * adjusted u x i 1 = _
    rw [hx]; simp
  have ha : dim (aff (wireList u)) = 2*s+1 := (aff_dim hf).trans (by simp [mul_comm])
  have hb : dim (lin (node u)) = s :=
    (finrank_span_eq_card (coord_indep hg)).trans (Fintype.card_fin _)
  have hd : Disjoint (aff (wireList u)) (lin (node u)) := by
    apply Submodule.disjoint_def.mpr
    intro w hw hw'
    obtain ⟨a,ha,l,hl,ew⟩ := mem_sup.mp hw
    obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hl
    obtain ⟨d,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hw'
    have ea : a = 0 := by
      obtain ⟨x,hx⟩ := hf 0
      have hz (i b) : u i b x = 0 := congrFun hx (i,b)
      rcases const_cases ha with ha|ha
      · exact ha
      simpa [ha,Finset.sum_apply,wireList,hz,node] using congrFun ew x
    have ec (p : Fin s × Fin 2) : c p = 0 := by
      obtain ⟨x,hx⟩ := hf (Pi.single p 1)
      have hz (i b) : u i b x = (Pi.single p 1 : Word (Fin s × Fin 2)) (i,b) := congrFun hx (i,b)
      have hnode (i) : node u i x = 0 := by
        unfold node
        rw [Pi.mul_apply,hz,hz]
        by_cases he : (i,(0:Fin 2)) = p
        · simp [← he]
        simp [Pi.single_apply,he]
      simpa [ea,Finset.sum_apply,wireList,hz,hnode,Pi.single_apply] using congrFun ew x
    rw [← ew]
    simp [ec,ea]
  have he := finrank_sup_add_finrank_inf_eq (aff (wireList u)) (lin (node u))
  rw [hd.eq_bot,finrank_bot,add_zero] at he
  exact he.trans (by rw [show finrank B ↥(aff (wireList u)) = 2*s+1 from ha,
    show finrank B ↥(lin (node u)) = s from hb])

/-- Full operand independence forces all the gates to be independent
modulo input affine functions, even for a nonminimal forward program. -/
theorem independent_inverse {F : Equiv.Perm (Cube n)} {u : Network n s} {W : Space (Cube n)}
    (ht : traceOK u W) (hp : Program (inputs n) s W) (hy : outputs F ≤ W)
    (hu : Function.Surjective (adjusted u)) : MC F.symm ≤ s := by
  let E := aff (wireList u) ⊔ lin (node u)
  let A := linearInputs n
  let R := A ⊓ E
  have hw : E ≤ W := sup_le (aff_le ((aff_one _).trans hp.le) (fun _ => ht.2.1 _ _)) ht.1
  have he : E ≤ seenBy (adjusted u) := by
    have hw' (i b) : u i b ∈ seenBy (adjusted u) := fun _ _ e => congrFun (congrFun e i) b
    refine sup_le (aff_le (seen_one _) (fun p => hw' p.1 p.2)) (span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact seen_mul (hw' _ _) (hw' _ _)
  have hr : dim R ≤ 2*s := by
    have hR := observes_surj (Equiv.refl _) (show R ≤ A from inf_le_left)
    have fac : Function.FactorsThrough (observes R) (adjusted u) := by
      intro x y e
      ext i
      exact he (show basisRows R i ∈ E from (finBasis B R i).property.2) e
    obtain ⟨f,hf⟩ := (Function.factorsThrough_iff _).mp fac
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨x,rfl⟩ := hR y
      exact ⟨_,congrFun hf.symm x⟩
    have hc := Fintype.card_le_of_surjective f hs
    rw [cube_card,Fintype.card_fun,cube_card,Fintype.card_fin,← pow_mul] at hc
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  have ha : dim A = n :=
    (finrank_span_eq_card (coord_indep Function.surjective_id)).trans (Fintype.card_fin _)
  have hub := hp.cost
  have hi : dim (inputs n) = n+1 := by rw [inputs,aff_dim Function.surjective_id,Fintype.card_fin]
  have ho : dim (outputs F) = n+1 := by rw [outputs,aff_dim F.surjective,Fintype.card_fin]
  have he' : dim E = 2*s+1+s := wire_rank u hu
  have hd : dim (A ⊔ E) + dim R = dim A + dim E := finrank_sup_add_finrank_inf_eq _ _
  have hb : dim (A ⊔ E) ≤ dim W := finrank_mono (sup_le (le_trans le_sup_right hp.le) hw)
  obtain ⟨_,_,P,hP,hW⟩ := acyclic_inverse ht hy hu (by omega)
  exact inverse_cost ⟨_,hP,hp.le.trans hW⟩

theorem direct_rank_window {F : Equiv.Perm (Cube n)} {f : Signal n} {u : Network n s}
    {W U : Space (Cube n)} (ht : traceOK u W) (hp : Program (inputs n) s W)
    (hy : outputs F ≤ W) (hu : directSpan u W U) (hf : f ∈ inputs n)
    (hd : 2 ≤ D) (hq : 1 ≤ q) (hqn : q ≤ n) (pass : derivativePass F f D q)
    (large : s+1 < D+q) (escape : 2*s < MC F.symm) :
    s+4 ≤ dim U ∧ dim U ≤ 2*s-1 ∧ 5 ≤ s := by
  have hF : lin (coords F) ≤ linearInputs n ⊔ seenBy (observes U) :=
    le_trans (show lin (coords F) ≤ outputs F from le_sup_right)
      (hy.trans (hu.2.2.2.1.trans (sup_le_sup_left (sup_le (seen_one _) hu.2.2.2.2) _)))
  obtain ⟨V,hv,he,_,hi⟩ := common_quotient F U hu.1 hF
  have := essential_bound hv (hi hf) hd hq hqn pass
  rcases hu.2.1.eq_or_lt with e|e
  · have := independent_inverse ht hp hy (independent_pairs hu e)
    omega
  omega

end RhoFloor.Track90
