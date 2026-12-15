module

public import RhoFloor.Frontier.Track90Directions

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {X I J : Type} {n s : ℕ}

def seenBy (p : X → I) : Space X where
  carrier := {w | Function.FactorsThrough w p}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun ha hb _ _ e => congrArg₂ (·+·) (ha e) (hb e)
  smul_mem' := fun c _ ha _ _ e => congrArg (c • ·) (ha e)

def observes [Fintype X] (U : Space X) (x : X) : Cube (dim U) := fun i => basisRows U i x

theorem seen_one (p : X → I) : 1 ≤ seenBy p :=
  one_le.mpr (fun _ _ _ => rfl)

theorem seen_mul {p : X → I} {a b : Word X} (ha : a ∈ seenBy p) (hb : b ∈ seenBy p) :
    a*b ∈ seenBy p := fun _ _ e => congrArg₂ (·*·) (ha e) (hb e)

theorem observed [Fintype X] (U : Space X) : U ≤ seenBy (observes U) := by
  conv => lhs; rw [← basisRows_lin U]
  refine span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact fun _ _ e => congrFun e i

private theorem factors [Fintype X] {p : X → I} {U : Space X} (h : U ≤ seenBy p) :
    ∃ e, observes U = e ∘ p := by
  apply (Function.factorsThrough_iff _).mp
  intro x y he
  ext i
  exact h (show basisRows U i ∈ U from (finBasis B U i).property) he

theorem complement_in [Fintype X] (U L : Space X) (h : U ≤ L) :
    ∃ V : Space X, U ⊔ V = L ∧ dim U + dim V = dim L := by
  suffices aux : ∀ j : ℕ, ∀ P : Space X, P ≤ L → dim L ≤ dim P + j →
      ∃ V : Space X, P ⊔ V = L ∧ dim P + dim V = dim L from aux (dim L) U h (by omega)
  intro j
  induction j with
  | zero =>
    intro P hp hd
    rw [eq_of_le_of_finrank_le hp (show dim L ≤ dim P by omega)]
    exact ⟨⊥,by simp,by simp [dim]⟩
  | succ j ih =>
    intro P hp hd
    by_cases hh : L ≤ P
    · rw [le_antisymm hp hh]; exact ⟨⊥,by simp,by simp [dim]⟩
    obtain ⟨x,hx,hn⟩ := Set.not_subset.mp hh
    obtain ⟨V,he,hv⟩ := ih (plus P x) (plus_le hp hx) (by rw [dim_new hn]; omega)
    rw [dim_new hn] at hv
    have eq : P ⊔ plus V x = L := by rw [plus,← sup_assoc,sup_right_comm]; exact he
    have hlow := cut_bound (P := P) (Q := plus V x) bot_le bot_le
    rw [eq] at hlow
    have := dim_plus V x
    exact ⟨_,eq,by omega⟩

theorem observes_surj {U : Space (Cube n)} (F : Equiv.Perm (Cube n))
    (hu : U ≤ lin (coords F)) : Function.Surjective (observes U) := by
  obtain ⟨V,hv,hd⟩ := complement_in _ _ hu
  let f := fun x => (observes U x, observes V x)
  have hi : Function.Injective f := by
    intro x y h
    have ha : observes U x = observes U y := congrArg Prod.fst h
    have hb : observes V x = observes V y := congrArg Prod.snd h
    apply F.injective
    ext i
    have hh := lin_mem (coords F) i
    rw [← hv] at hh
    obtain ⟨a,hu,b,hv,e⟩ := mem_sup.mp hh
    change coords F i x = coords F i y
    rw [← e]
    exact congrArg₂ (·+·) (observed U hu ha) (observed V hv hb)
  have hcard : Fintype.card (Cube n) = Fintype.card (Cube (dim U) × Cube (dim V)) := by
    change dim U + dim V = finrank B (span B (Set.range (coords F))) at hd
    rw [finrank_span_eq_card (coord_indep F.surjective),Fintype.card_fin] at hd
    rw [Fintype.card_prod,cube_card,cube_card,cube_card,← pow_add,hd]
  intro y
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hcard⟩).2 (y,0)
  exact ⟨x,congrArg Prod.fst hx⟩

theorem common_quotient (F : Equiv.Perm (Cube n)) (U : Space (Cube n))
    (hu : U ≤ linearInputs n)
    (hf : lin (coords F) ≤ linearInputs n ⊔ seenBy (observes U)) :
    ∃ V : Space (Cube n), V ≤ lin (coords F) ∧ dim V = dim U ∧
      seenBy (observes V) = seenBy (observes U) ∧
      inputs n ≤ outputs F ⊔ seenBy (observes V) := by
  let Y := lin (coords F)
  let A := linearInputs n
  let D := seenBy (observes U)
  let V := Y ⊓ D
  have he : dim Y = dim A := (finrank_span_eq_card (coord_indep F.surjective)).trans
    (finrank_span_eq_card (coord_indep (Function.surjective_id (α := Cube n)))).symm
  have hsub : Y ⊔ D ≤ A ⊔ D := sup_le hf le_sup_right
  have hlow : dim U ≤ dim V := by
    have h := cut_bound (P := A) (Q := D) hu (observed U)
    have he' : dim (Y ⊔ D) + dim V = dim Y + dim D := finrank_sup_add_finrank_inf_eq _ _
    have : dim (Y ⊔ D) ≤ dim (A ⊔ D) := finrank_mono hsub
    change dim (A ⊔ D) + dim U ≤ dim A + dim D at h
    omega
  obtain ⟨e,heq⟩ := factors (show V ≤ D from inf_le_right)
  have hs : Function.Surjective e := by
    intro v
    obtain ⟨x,rfl⟩ := observes_surj F (show V ≤ Y from inf_le_left) v
    exact ⟨_,congrFun heq.symm x⟩
  have hc := Fintype.card_le_of_surjective e hs
  rw [cube_card,cube_card,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  have hd := le_antisymm hc hlow
  have hi := ((Fintype.bijective_iff_surjective_and_card e).mpr ⟨hs,by rw [cube_card,cube_card,hd]⟩).1
  have eq : seenBy (observes V) = D := by
    rw [heq]
    exact le_antisymm (fun _ h _ _ he => h (congrArg e he)) (fun _ h _ _ he => h (hi he))
  refine ⟨V,inf_le_left,hd,eq,?_⟩
  rw [eq]
  have h' : Y ⊔ D = A ⊔ D := eq_of_le_of_finrank_le hsub (by
    have h := cut_bound (P := A) (Q := D) hu (observed U)
    change dim (A ⊔ D) + dim U ≤ dim A + dim D at h
    have he' : dim (Y ⊔ D) + dim V = dim Y + dim D := finrank_sup_add_finrank_inf_eq _ _
    change dim (A ⊔ D) ≤ dim (Y ⊔ D)
    omega)
  refine sup_le (le_trans (aff_one _) le_sup_left) ?_
  exact le_trans (show A ≤ Y ⊔ D by rw [h']; exact le_sup_left) (sup_le_sup_right le_sup_right _)

def directSpan (u : Network n s) (W U : Space (Cube n)) :=
  U ≤ linearInputs n ∧ dim U ≤ 2*s ∧ U ≤ seenBy (adjusted u) ∧
    W ≤ linearInputs n ⊔ (1 ⊔ lin (node u)) ∧ lin (node u) ≤ seenBy (observes U)

theorem extract_network {W : Space (Cube n)} (hp : Program (inputs n) s W) :
    ∃ (u : Network n s) (U : Space (Cube n)), traceOK u W ∧ directSpan u W U := by
  classical
  induction hp with
  | start =>
    let u : Network n 0 := fun i => Fin.elim0 i
    have he : lin (node u) = ⊥ := by simp [lin]
    refine ⟨u,⊥,⟨by rw [he]; exact bot_le,fun i => Fin.elim0 i,?_⟩,bot_le,by simp [dim],
      bot_le,by simp [he,inputs,aff,linearInputs,sup_comm],by rw [he]; exact bot_le⟩
    intro c hc x _
    let A := LinearMap.proj (R := B) (φ := fun _ : Cube n => B) (x + shift c)
    let D := LinearMap.proj (R := B) (φ := fun _ : Cube n => B) x + c
    have h : inputs n ≤ LinearMap.ker (A-D) := by
      apply aff_le
      · apply one_le.mpr
        change (1 : Signal n) (x + shift c) - ((1 : Signal n) x + c 1) = 0
        simp [hc]
      intro i
      change (x i + c (coords id i)) - (x i + c (coords id i)) = 0
      exact sub_self _
    exact fun w hw => sub_eq_zero.mp (h hw)
  | @gate j P a b hp ha hb ih =>
    obtain ⟨v,V,⟨hv,hvp,hstep⟩,hV,hd,hf,hw,hg⟩ := ih
    obtain ⟨l,hl,r,hr,ea⟩ := mem_sup.mp (hw ha)
    obtain ⟨m,hm,t,ht,eb⟩ := mem_sup.mp (hw hb)
    let U := plus (plus V l) m
    let u : Network n (j+1) := Fin.cons ![a,b] v
    have e0 : node u 0 = a*b := rfl
    have es (i) : node u i.succ = node v i := by simp [node,u]
    have hnew : lin (node v) ≤ lin (node u) := by
      refine span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      rw [← es]; exact lin_mem _ _
    have hse : seenBy (adjusted v) ≤ seenBy (adjusted u) := by
      intro w h x y e
      apply h
      ext i k
      simpa [adjusted,u] using congrFun (congrFun e i.succ) k
    have sn : 1 ⊔ lin (node v) ≤ seenBy (adjusted u) := by
      refine sup_le (seen_one _) (le_trans ?_ hse)
      refine span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact seen_mul (a := v i 0) (b := v i 1) (fun _ _ e => congrFun (congrFun e i) _)
        (fun _ _ e => congrFun (congrFun e i) _)
    have hVU : V ≤ U := le_trans le_sup_left le_sup_left
    have hgd : 1 ⊔ lin (node v) ≤ seenBy (observes U) := by
      refine sup_le (seen_one _) (hg.trans ?_)
      obtain ⟨f,e⟩ := factors (hVU.trans (observed U))
      rw [e]
      exact fun _ h _ _ he => h (congrArg f he)
    refine ⟨u,U,⟨?_,?_,?_⟩,plus_le (plus_le hV hl) hm,?_,?_,?_,?_⟩
    · refine span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact new_mem _ _
      | succ i => rw [es]; exact mem_sup_left (hv (lin_mem _ i))
    · intro i k
      apply mem_sup_left
      cases i using Fin.cases with
      | zero => fin_cases k
                · exact ha
                · exact hb
      | succ i => simpa [u] using hvp i k
    · intro c hc x hx
      have he := hstep c hc x (fun i => by simpa [u,node] using hx i.succ)
      have hprod : (a*b) (x + shift c) = (a*b) x + c (a*b) := by
        rw [Pi.mul_apply,he _ ha,he _ hb]; exact hx 0
      intro w hw
      rcases cases_plus hw with h|⟨z,hz,rfl⟩
      · exact he _ h
      rw [Pi.add_apply,Pi.add_apply,map_add,hprod,he _ hz,add_add_add_comm]
    · have := dim_plus V l
      have := dim_plus (plus V l) m
      unfold U
      omega
    · have sa : a ∈ seenBy (adjusted u) := fun _ _ e => congrFun (congrFun e 0) 0
      have sb : b ∈ seenBy (adjusted u) := fun _ _ e => congrFun (congrFun e 0) 1
      rw [← ea] at sa
      rw [← eb] at sb
      exact plus_le (plus_le (hf.trans hse) (by simpa [add_assoc] using add_mem sa (sn hr)))
        (by simpa [add_assoc] using add_mem sb (sn ht))
    · exact plus_le (hw.trans (sup_le_sup_left (sup_le_sup_left hnew _) _))
        (mem_sup_right (mem_sup_right (e0 ▸ lin_mem (node u) 0)))
    · refine span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero =>
        rw [e0,← ea,← eb]
        exact seen_mul (add_mem (observed U (mem_sup_left (new_mem _ _))) (hgd hr))
          (add_mem (observed U (new_mem _ _)) (hgd ht))
      | succ i => rw [es]; exact hgd (mem_sup_right (lin_mem _ i))

theorem independent_pairs {W U : Space (Cube n)} {u : Network n s}
    (h : directSpan u W U) (hd : dim U = 2*s) : Function.Surjective (adjusted u) := by
  obtain ⟨e,he⟩ := factors h.2.2.1
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨x,rfl⟩ := observes_surj (Equiv.refl _) h.1 y
    exact ⟨_,congrFun he.symm x⟩
  have hb := (Fintype.bijective_iff_surjective_and_card e).mpr ⟨hs,by
    rw [Fintype.card_fun,cube_card,cube_card,Fintype.card_fin,hd,pow_mul]⟩
  intro v
  obtain ⟨x,hx⟩ := observes_surj (Equiv.refl _) h.1 (e v)
  exact ⟨x,hb.1 ((congrFun he.symm x).trans hx)⟩

end RhoFloor.Track90
