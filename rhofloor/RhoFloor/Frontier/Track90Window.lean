module

public import RhoFloor.Frontier.Track90Small

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {n D q : ℕ}

def translateOutput (F : Equiv.Perm (Cube n)) (v x : Cube n) := F.symm (F x + v)

def outputDifference (F : Equiv.Perm (Cube n)) (v : Cube n) (w : Signal n) :=
  w ∘ translateOutput F v + w

def fixes (F : Equiv.Perm (Cube n)) (v : Cube n) (M : Space (Cube n)) : Prop :=
  ∀ w ∈ M, ∀ x, w (translateOutput F v x) = w x

/-- A necessary derivative test. Even allowing every product in the
prefix mask algebra to witness a large derivative must work. -/
def derivativePass (F : Equiv.Perm (Cube n)) (f : Signal n) (D q : ℕ) : Prop :=
  ∀ M : Space (Cube n), M ≤ lin (coords F) → dim M = q-1 →
    ∀ K : Space (Fin n), n-(D+q+1) ≤ dim K → (∀ v ∈ K, fixes F v M) →
      ∃ v ∈ K, ∃ b ∈ (1 ⊔ M)^(q-1), outputDifference F v (f*b) ∉ (outputs F)^(D+q-3)

private theorem response {F : Equiv.Perm (Cube n)} {w : Signal n} (hw : w ∈ outputs F) :
    ∃ L : Cube n →ₗ[B] B, ∀ (v x : Cube n), w (translateOutput F v x) = w x + L v := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp hw
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hb
  let L : Cube n →ₗ[B] B := ∑ i, c i • LinearMap.proj i
  refine ⟨L,fun v x => ?_⟩
  have ea : a (translateOutput F v x) = a x := by rcases const_cases ha with rfl|rfl <;> rfl
  rw [Pi.add_apply,Pi.add_apply,ea]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,coords,L,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,translateOutput,Equiv.apply_symm_apply,
    smul_add,sum_add_distrib,add_assoc]

private theorem fixed_kernel (F : Equiv.Perm (Cube n)) (U : Space (Cube n))
    (hu : U ≤ lin (coords F)) :
    ∃ K : Space (Fin n), n ≤ dim U + dim K ∧ ∀ v ∈ K, fixes F v U := by
  choose L hL using fun i => response (F := F)
    (mem_sup_right (hu (show basisRows U i ∈ U from (finBasis B U i).property)))
  let T : Cube n →ₗ[B] Cube (dim U) := LinearMap.pi L
  have ht : finrank B ↥T.range ≤ dim U := (Submodule.finrank_le T.range).trans (by simp [Cube,Word])
  have hd : finrank B ↥T.range + dim T.ker = n := by
    exact T.finrank_range_add_finrank_ker.trans (by simp [Cube,Word])
  refine ⟨T.ker,by omega,?_⟩
  intro v hv w hw x
  apply observed U hw
  ext i
  have he : L i v = 0 := congrFun (show T v = 0 from hv) i
  exact (hL i v x).trans (by rw [he,add_zero];rfl)

private theorem fixed_power (F : Equiv.Perm (Cube n)) {v : Cube n} {M : Space (Cube n)}
    (h : fixes F v M) (j : ℕ) : fixes F v ((1 ⊔ M)^j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    intro w hw x
    rcases const_cases hw with rfl|rfl <;> rfl
  | succ j ih =>
    rw [pow_succ]
    intro w hw x
    refine Submodule.mul_induction_on hw ?_ ?_
    · intro a ha b hb
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_sup.mp hb
      have he : c (translateOutput F v x) = c x := by rcases const_cases hc with rfl|rfl <;> rfl
      rw [Pi.mul_apply,Pi.mul_apply,ih a ha,Pi.add_apply,Pi.add_apply,he,h d hd]
    exact fun _ _ he he' => congrArg₂ (·+·) he he'

theorem essential_bound {F : Equiv.Perm (Cube n)} {V : Space (Cube n)} {f : Signal n}
    (hv : V ≤ lin (coords F)) (hf : f ∈ outputs F ⊔ seenBy (observes V))
    (hd : 2 ≤ D) (hq : 1 ≤ q) (hqn : q ≤ n) (pass : derivativePass F f D q) :
    D+q+2 ≤ dim V := by
  by_contra! hn
  have hy : dim (lin (coords F)) = n :=
    (finrank_span_eq_card (coord_indep F.surjective)).trans (Fintype.card_fin _)
  have aux : ∃ U M : Space (Cube n), V ≤ U ∧ M ≤ U ∧ U ≤ lin (coords F) ∧
      dim M = q-1 ∧ dim U ≤ D+q+1 := by
    rcases le_total (q-1) (dim V) with h|h
    · obtain ⟨M,_,hm,he⟩ := extend_masks ⊥ V bot_le (by simp [dim]) h
      exact ⟨V,M,le_rfl,hm,hv,he,by omega⟩
    obtain ⟨M,hm,hu,he⟩ := extend_masks V _ hv h (by omega)
    exact ⟨M,M,hm,le_rfl,hu,he,by omega⟩
  obtain ⟨U,M,hv',hm,hu,he,hd'⟩ := aux
  obtain ⟨K,hk,hs⟩ := fixed_kernel F U hu
  obtain ⟨v,hvk,b,hb,hl⟩ := pass M (hm.trans hu) he K (by omega)
    (fun v hv w hw => hs v hv w (hm hw))
  have eb := fixed_power F (v := v) (M := M) (fun w hw => hs _ hvk w (hm hw)) (q-1) b hb
  obtain ⟨a,ha,g,hg,rfl⟩ := mem_sup.mp hf
  obtain ⟨L,hL⟩ := response ha
  have eg (x) : g (translateOutput F v x) = g x := by
    apply hg
    ext i
    exact hs _ hvk _ (hv' (show basisRows V i ∈ V from (finBasis B V i).property)) x
  have eq : outputDifference F v ((a+g)*b) = L v • b := by
    ext x
    simp only [outputDifference,Pi.add_apply,Function.comp_apply,Pi.mul_apply,hL,eg,eb,Pi.smul_apply,
      smul_eq_mul]
    rw [add_right_comm (a x) (L v),add_mul,add_comm ((a x + g x) * b x),add_assoc,twice,add_zero]
  apply hl
  rw [eq]
  exact smul_mem _ _ (pow_up (aff_one _) (show q-1 ≤ D+q-3 by omega)
    (pow_mono (sup_le_sup_left (hm.trans hu) 1) _ hb))

theorem escape_window {F : Equiv.Perm (Cube n)} {f : Signal n} (hf : f ∈ inputs n)
    (hd : 2 ≤ D) (hq : 1 ≤ q) (hqn : q ≤ n) (pass : derivativePass F f D q)
    (large : MC F + 1 < D+q) (escape : 2 * MC F < MC F.symm) :
    5 ≤ MC F ∧ ∃ V : Space (Cube n), V ≤ lin (coords F) ∧
      inputs n ≤ outputs F ⊔ seenBy (observes V) ∧
      MC F + 4 ≤ dim V ∧ dim V ≤ 2 * MC F - 1 := by
  rcases inverse_alternative F with h|⟨V,hv,hdv,hi⟩
  · omega
  have := essential_bound hv (hi hf) hd hq hqn pass
  exact ⟨by omega,V,hv,hi,by omega,by omega⟩

end RhoFloor.Track90
