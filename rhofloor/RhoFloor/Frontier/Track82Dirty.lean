module

public import RhoFloor.Frontier.Track82Hops

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open scoped Classical
variable {I X : Type} {S U V T : Space X} {c a b : Word X}

def diff (σ : X → X) : Word X →ₗ[B] Word X := LinearMap.funLeft B B σ + LinearMap.id

theorem diff_apply (σ : X → X) (f : Word X) (x : X) :
    diff σ f x = f (σ x) + f x := rfl

def Rigid (S : Space X) (c : Word X) :=
  ∀ σ : X → X, (∀ f ∈ S, diff σ f ∈ (1 : Space X)) → diff σ c ∈ S → diff σ c = 0

theorem fixed_bank {x : Reg I X} {s : Finset I} (σ : X → X)
    (h : ∀ j ∈ s, x j ∘ σ = x j) (a : Word X) (ha : a ∈ Track67.bank x s) :
    diff σ a = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp ha
  obtain ⟨d,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hv
  have hu' (z) : u (σ z) = u z := by rcases const_cases hu with rfl|rfl <;> rfl
  have he (i : s) (z) : x i (σ z) = x i z := congrFun (h _ i.property) _
  funext z
  simp only [diff_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,hu',he,twice,Pi.zero_apply]

theorem const_delta (σ : X → X) (h : ∀ f ∈ S, diff σ f ∈ (1 : Space X))
    (hc : Rigid S c) (ha : a ∈ plus S c) (hd : diff σ a ∈ S) (ho : 1 ≤ S) :
    diff σ a ∈ (1 : Space X) := by
  rcases cases_plus ha with h'|⟨y,hy,rfl⟩
  · exact h _ h'
  rw [map_add] at hd ⊢
  have hv : diff σ c ∈ S := by simpa [← add_assoc] using add_mem (ho (h _ hy)) hd
  rw [hc σ h hv,add_zero]; exact h _ hy

theorem change_product (σ : X → X) (hu : U ≤ S^2) (ho : 1 ≤ S)
    (hc : Rigid S c) (h : ∀ f ∈ S, diff σ f ∈ (1 : Space X))
    (g : ∀ f ∈ U, diff σ f = 0 → f ∈ S)
    (ha : a ∈ U) (hb : b ∈ U) (da : diff σ a = 1)
    (db : diff σ b = 0 ∨ diff σ b = 1)
    (he : ∃ z ∈ U, a*b+z ∈ plus S c)
    (hz : ∀ z ∈ U, diff σ z ∈ (1 : Space X)) :
    a*b ∈ S^2 := by
  obtain ⟨z,hz',he⟩ := he
  have step (y : Word X) (hy : y ∈ S) (hd : diff σ (a*b) = y) : y ∈ (1 : Space X) := by
    have hd' := const_delta σ h hc he (by rw [map_add,hd]; exact add_mem hy (ho (hz _ hz'))) ho
    rw [map_add,hd] at hd'
    simpa [add_assoc] using add_mem hd' (hz _ hz')
  have ea (x) : a (σ x) = a x+1 := by
    have h' : a (σ x)+a x = 1 := congrFun da x
    rw [← h',← add_assoc,add_comm (a x),add_assoc,twice,add_zero]
  rcases db with db|db
  · have hy : b ∈ (1 : Space X) := by
      apply step _ (g _ hb db)
      funext x
      have h' : b (σ x) = b x := CharTwo.add_eq_zero.mp (congrFun db x)
      rw [diff_apply,Pi.mul_apply,Pi.mul_apply,ea,h']
      exact (show ∀ x y : B, (x+1)*y+x*y = y by decide) _ _
    rcases const_cases hy with rfl|rfl <;> simp [hu ha]
  · have he' : a+b ∈ S := g _ (add_mem ha hb) (by rw [map_add,da,db,double])
    have hy : 1+(a+b) ∈ (1 : Space X) := by
      apply step _ (add_mem (one_le.mp ho) he')
      funext x
      have eb : b (σ x) = b x+1 := by
        have h' : b (σ x)+b x = 1 := congrFun db x
        rw [← h',← add_assoc,add_comm (b x),add_assoc,twice,add_zero]
      simp only [diff_apply,Pi.mul_apply,ea,eb,Pi.add_apply,Pi.one_apply]
      exact (show ∀ x y : B, (x+1)*(y+1)+x*y = 1+(x+y) by decide) _ _
    have hh : a*b = a*(1+(a+b)) := by rw [mul_add,mul_add,mul_one,idem,← add_assoc,double,zero_add]
    rw [hh]
    rcases const_cases hy with hv|hv <;> rw [hv] <;> simp [hu ha]

theorem exchange_extra (h : V ≤ plus T a) (hb : b ∈ V) (hn : b ∉ T) :
    V ≤ plus T b := by
  obtain ⟨u,hu,e⟩ := (cases_plus (h hb)).resolve_left hn
  refine h.trans (plus_le le_sup_left ?_)
  have he : a = u+b := by rw [e,← add_assoc,double,zero_add]
  rw [he]
  exact add_mem (mem_sup_left hu) (new_mem _ _)

variable [Fintype I]

theorem middle_product (ho : 1 ≤ S) (ht : T ≤ plus S c) (hn : ¬T ≤ S^2)
    (hu : U ≤ S^2) (q : Hop I U V) (r : Hop I V T) :
    ∃ a ∈ U, ∃ b ∈ U, a ∉ S ∧ a*b ∉ S^2 ∧ ∃ z ∈ U, a*b+z ∈ plus S c := by
  have hv := last_hop ht ho hn r
  obtain ⟨a,b,ha,hb,ha',hb',hle,_⟩ := q.ends
  have hne : a*b ∉ S^2 := fun h => hv (hle.trans (plus_le hu h))
  have aux (x y : Word X) (hx : x ∈ U) (_hy : y ∈ U) (hx' : x ∈ V)
      (hs : x ∉ S) (he : x*y = a*b) : ∃ z ∈ U, x*y+z ∈ plus S c := by
    obtain ⟨_,_,_,_,_,_,_,h⟩ := r.ends
    have hvt := exchange_extra h hx' (fun h' => hs ((one_extra ht ho hn).2 _ h' (hu hx)))
    obtain ⟨v,hv',hvs⟩ := Set.not_subset.mp hv
    obtain ⟨z,hz,ez⟩ := (cases_plus (hle hv')).resolve_left (fun h' => hvs (hu h'))
    rcases cases_plus (hvt hv') with h'|⟨w,hw,ew⟩
    · exact ⟨z,hz,by rw [he,add_comm,← ez]; exact ht h'⟩
    · refine ⟨z+x,add_mem hz hx,?_⟩
      rw [he,← add_assoc,add_comm (a*b),← ez,ew,add_assoc,double,add_zero]
      exact ht hw
  by_cases hh : a ∈ S
  · have h' : b ∉ S := fun he => hne (by rw [sq]; exact mul_mem_mul hh he)
    exact ⟨_,hb,_,ha,h',by rw [mul_comm]; exact hne,aux b a hb ha hb' h' (mul_comm ..)⟩
  exact ⟨_,ha,_,hb,hh,hne,aux a b ha hb ha' hh rfl⟩

variable [Fintype X] [Nonempty X]

theorem first_shift (p : Hop I S U) (hne : ¬U ≤ S)
    (hc : Fintype.card X = Fintype.card (Word I))
    (sep : ∀ x y : X, (∀ f ∈ S, f x = f y) → x = y) :
    ∃ σ : X → X, (∀ f ∈ S, diff σ f ∈ (1 : Space X)) ∧
      (∀ f ∈ U, diff σ f ∈ (1 : Space X)) ∧ ∀ f ∈ U, diff σ f = 0 → f ∈ S := by
  rcases p with rfl|⟨x,i,a,b,rfl,ha,hb,rfl⟩
  · exact (hne le_rfl).elim
  let z (y : X) (j) := x j y
  have inj : Function.Injective z := by
    intro u v he
    apply sep
    intro f hf
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sup.mp hf
    obtain ⟨d,rfl⟩ := (mem_span_range_iff_exists_fun B).mp hq
    have hp' : p u = p v := by rcases const_cases hp with rfl|rfl <;> rfl
    have h (j) : x j u = x j v := congrFun he j
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,h,hp']
  let e := Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card z).mpr ⟨inj,hc⟩)
  let σ (u : X) := e.symm (e u + Pi.single i 1)
  have he (u j) : x j (σ u) = x j u + (Pi.single i (1:B) : Word I) j :=
    congrFun (e.apply_symm_apply (e u + Pi.single i 1)) j
  let R := Track67.bank x (univ.erase i)
  have fix (f) (hf : f ∈ R) := fixed_bank (x := x) (s := univ.erase i) σ
    (fun j hj => funext fun u => by simp [he,(mem_erase.mp hj).1]) f hf
  have tog : diff σ (x i) = 1 := by
    funext y
    rw [diff_apply,he,Pi.single_eq_same,add_right_comm,twice,zero_add]; rfl
  have prod : diff σ (a*b) = 0 := by
    funext y
    have h (u : Word X) (hu : u ∈ R) : u (σ y) = u y :=
      CharTwo.add_eq_zero.mp (congrFun (fix _ hu) y)
    simp [diff_apply,h a ha,h b hb]
  have both (u) (hu : diff σ u = 1) (f) (hf : f ∈ plus R u) :
      diff σ f = 1 ∨ f ∈ R ∧ diff σ f = 0 := by
    rcases cases_plus hf with h|⟨y,hy,rfl⟩
    · exact .inr ⟨h,fix _ h⟩
    exact .inl (by rw [map_add,fix _ hy,hu,zero_add])
  have into (u) (hu : diff σ u = 1) (f) (hf : f ∈ plus R u) :
      diff σ f ∈ (1 : Space X) := by
    rcases both u hu f hf with h|⟨_,h⟩ <;> simp [h,one_le.mp]
  have h : diff σ (x i+a*b) = 1 := by rw [map_add,tog,prod,add_zero]
  rw [← bank_univ x,bank_erase x (mem_univ i)]
  refine ⟨σ,into _ tog,into _ h,fun f hf hd => ?_⟩
  exact mem_sup_left ((both _ h _ hf).resolve_left (by rw [hd]; exact zero_ne_one)).1

theorem dirty_four {t : ℕ} (ho : 1 ≤ S) (ht : T ≤ plus S c) (hn : ¬T ≤ S^2)
    (hc : Fintype.card X = Fintype.card (Word I))
    (sep : ∀ x y : X, (∀ f ∈ S, f x = f y) → x = y)
    (rigid : Rigid S c) (path : Walk I S t T) : 4 ≤ t := by
  suffices ∀ U V, Hop I S U → Hop I U V → Hop I V T → False by
    by_contra! h
    cases path.pad (show t ≤ 3 by omega) with
    | snoc p r =>
      cases p with
      | snoc p q =>
        cases p with
        | snoc p y => cases p; exact this _ _ y q r
  intro U V p q r
  obtain ⟨a,ha,b,hb,hn',hbad,he⟩ := middle_product ho ht hn (p.quadratic ho) q r
  obtain ⟨σ,h,g,fix⟩ := first_shift p (fun he => hn' (he ha)) hc sep
  have da := (const_cases (g a ha)).resolve_left (fun h => hn' (fix _ ha h))
  exact hbad (change_product σ (p.quadratic ho) ho rigid h fix ha hb da
    (const_cases (g b hb)) he g)

end RhoFloor.Track82
