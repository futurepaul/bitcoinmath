module

public import RhoFloor.Frontier.Track67Cleanup
public import RhoFloor.Frontier.Track90Selector

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {X : Type} [Fintype X] {s q n : ℕ}

theorem extend_masks (P Y : Space X) (h : P ≤ Y) (h₁ : dim P ≤ q) (h₂ : q ≤ dim Y) :
    ∃ M : Space X, P ≤ M ∧ M ≤ Y ∧ dim M = q := by
  induction q,h₁ using Nat.le_induction with
  | base => exact ⟨P,le_rfl,h,rfl⟩
  | succ j _ ih =>
    obtain ⟨M,hp,hm,hd⟩ := ih (by omega)
    have hn : ¬ Y ≤ M := fun he => (show dim Y ≤ dim M from finrank_mono he).not_gt (by omega)
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
    exact ⟨plus M x,hp.trans le_sup_left,plus_le hm hx,(dim_new hx').trans (by rw [hd])⟩

abbrev PairSpace (s : ℕ) := Fin s → Cube 2

private theorem select_lines (A : PairSpace s →ₗ[B] Word X)
    (Y H : Space X) (hy : Y ≤ H) (ha : LinearMap.range A ≤ H)
    (hs : dim H ≤ dim Y+s) (hq : threshold q ≤ s) (hqn : q ≤ dim Y) :
    ∃ M T : Space X, M ≤ Y ∧ dim M = q ∧ M ≤ T ∧ T ≤ H ∧ dim T ≤ s ∧
      ∀ i : Fin s, ∃ v : Cube 2, v ≠ 0 ∧ A (Pi.single i v) ∈ T := by
  classical
  let K := Y.comap A
  have hk : s ≤ finrank B K := by
    let C := Y.mkQ.comp A
    have eq : LinearMap.ker C = K := by
      ext x; exact Submodule.Quotient.mk_eq_zero _
    have dimP : finrank B (PairSpace s) = s*2 := by
      rw [finrank_pi_fintype]; simp [Cube,Word]
    have ht : finrank B ↥(LinearMap.range C) ≤ s := by
      have hC : LinearMap.range C ≤ H.map Y.mkQ := by
        rw [LinearMap.range_comp]; exact Submodule.map_mono ha
      apply (finrank_mono hC).trans
      let f := Y.mkQ.comp H.subtype
      have hker : finrank B Y ≤ finrank B ↥(LinearMap.ker f) := by
        let g := (inclusion hy).codRestrict (LinearMap.ker f)
          (fun y => (Submodule.Quotient.mk_eq_zero _).mpr y.property)
        exact LinearMap.finrank_le_finrank_of_injective (f := g)
          (fun _ _ e => inclusion_injective hy (congrArg Subtype.val e))
      have he := f.finrank_range_add_finrank_ker
      rw [show LinearMap.range f = H.map Y.mkQ by rw [LinearMap.range_comp,range_subtype]] at he
      unfold dim at hs
      omega
    have he := C.finrank_range_add_finrank_ker
    rw [eq,dimP] at he
    omega
  let p (i : Fin s) := (LinearMap.proj i : PairSpace s →ₗ[B] Cube 2).comp K.subtype
  obtain ⟨W,hw,hp⟩ := paired_selector p hk hq
  have extLine (i) : ∃ R : Space (Fin 2), W.map (p i) ≤ R ∧ dim R = 1 := by
    obtain ⟨R,hu,_,hr⟩ := extend_masks _ ⊤ le_top (hp i) (by simp [dim,Word])
    exact ⟨R,hu,hr⟩
  choose R hR hr using extLine
  let U := Submodule.pi Set.univ (fun i => R i)
  have hu : finrank B U ≤ s := by
    let g : U →ₗ[B] ((i : Fin s) → R i) := LinearMap.pi fun i =>
      ((LinearMap.proj i).comp U.subtype).codRestrict (R i)
        (fun x => mem_pi.mp x.property i (Set.mem_univ _))
    have inj : Function.Injective g := fun x y e => Subtype.ext
      (funext fun i => congrArg Subtype.val (congrFun e i))
    apply (LinearMap.finrank_le_finrank_of_injective inj).trans
    rw [finrank_pi_fintype]
    unfold dim at hr
    simp [hr]
  let F := A.comp K.subtype
  have hF : W.map F ≤ Y := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨M,hm,hmy,hd⟩ := extend_masks _ _ hF ((finrank_map_le F W).trans hw.le) hqn
  let g := (A.comp U.subtype).coprod M.subtype
  have bound : finrank B ↥(LinearMap.range g) ≤ s := by
    let iW := (K.subtype.comp W.subtype).codRestrict U (by
      intro x
      exact mem_pi.mpr (fun i _ => hR i ⟨x.val,x.property,rfl⟩))
    let mW := (F.comp W.subtype).codRestrict M (fun x => hm ⟨x.val,x.property,rfl⟩)
    let J := (iW.prod mW).codRestrict (LinearMap.ker g)
      (fun x => Track67.double (F x.val))
    have hj : Function.Injective J := fun x y e => Subtype.ext (Subtype.ext
      (congrArg (fun t : LinearMap.ker g => t.val.1.val) e))
    have h := LinearMap.finrank_le_finrank_of_injective hj
    have he := g.finrank_range_add_finrank_ker
    rw [finrank_prod] at he
    unfold dim at hd
    omega
  have ge : LinearMap.range g = U.map A ⊔ M := by
    rw [LinearMap.range_coprod,LinearMap.range_comp,range_subtype,range_subtype]
  rw [ge] at bound
  refine ⟨M,U.map A ⊔ M,hmy,hd,le_sup_right,
    sup_le (by rintro _ ⟨p,_,rfl⟩; exact ha ⟨p,rfl⟩) (hmy.trans hy),bound,?_⟩
  intro i
  have hn : R i ≠ ⊥ := by intro he; have := hr i; rw [he] at this; simp [dim] at this
  obtain ⟨v,hv,hnv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨v,hnv,mem_sup_left (mem_map.mpr ⟨_,?_,rfl⟩)⟩
  apply Submodule.mem_pi.mpr
  intro j _
  by_cases e : j = i
  · subst j; simpa using hv
  simp [e]

theorem degree_cap (T H : Space X) (h : T ≤ H) (hd : dim T ≤ s) (j : ℕ) :
    (1 ⊔ T)^j ≤ (1 ⊔ H)^s := by
  have he : aff (basisRows T) = 1 ⊔ T := by rw [aff,basisRows_lin]
  rw [← he]
  intro x hx
  refine degree_induction hx (zero_mem _) (fun _ _ => add_mem) ?_
  intro S _
  refine pow_mono (show aff (basisRows T) ≤ 1 ⊔ H by rw [he]; exact sup_le_sup_left h _) s
    (mon_mem _ ?_)
  exact (card_le_univ _).trans (by simpa using hd)

abbrev operand (A : PairSpace s →ₗ[B] Word X) (i : Fin s) (j : Fin 2) :=
  A (Pi.single i (Pi.single j 1))

def graphProduct (A : PairSpace s →ₗ[B] Word X) (r : Fin s → Word X) :=
  ∏ i, (operand A i 0 * operand A i 1 + r i)

omit [Fintype X] in
private theorem chosen_factor (A : PairSpace s →ₗ[B] Word X) (H T : Space X)
    (ha : LinearMap.range A ≤ H) (i : Fin s) (r : Word X) (hr : r ∈ 1 ⊔ H)
    (chosen : ∃ v : Cube 2, v ≠ 0 ∧ A (Pi.single i v) ∈ T) :
    operand A i 0 * operand A i 1 + r ∈ (1 ⊔ H) * (1 ⊔ T) := by
  have low (x : Word X) (hx : x ∈ 1 ⊔ H) : x ∈ (1 ⊔ H) * (1 ⊔ T) := by
    simpa using mul_mem_mul hx (show (1 : Word X) ∈ 1 ⊔ T from one_le.mp le_sup_left)
  have hm (j) : operand A i j ∈ 1 ⊔ H := mem_sup_right (ha ⟨_,rfl⟩)
  apply add_mem _ (low _ hr)
  obtain ⟨v,hv,ht⟩ := chosen
  have casesV : ∀ v : Cube 2, v ≠ 0 → v = Pi.single 0 1 ∨ v = Pi.single 1 1 ∨
      v = Pi.single 0 1 + Pi.single 1 1 := by decide +kernel
  rcases casesV v hv with h|h|h <;> rw [h] at ht
  · rw [mul_comm (operand A i 0)]
    exact Submodule.mul_mem_mul (hm _) (mem_sup_right ht)
  · exact mul_mem_mul (hm _) (mem_sup_right ht)
  rw [Pi.single_add,map_add] at ht
  have e : operand A i 0 + operand A i 1 ∈ T := ht
  have hh := mul_mem_mul (hm 0) (show operand A i 0 + operand A i 1 ∈ 1 ⊔ T from mem_sup_right e)
  rw [mul_add,idem] at hh
  simpa [← add_assoc] using add_mem (low _ (hm 0)) hh

omit [Fintype X] in
private theorem product_mem {I : Type} (f : I → Word X) (P : Space X)
    (hf : ∀ i, f i ∈ P) (S : Finset I) : ∏ i ∈ S, f i ∈ P^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [card_empty,pow_zero,prod_empty]; exact one_le.mp le_rfl
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact mul_mem_mul (hf _) ih

theorem graph_restriction (A : PairSpace s →ₗ[B] Word X) (r : Fin s → Word X)
    (Y H : Space X) (hy : Y ≤ H) (ha : LinearMap.range A ≤ H)
    (hr : ∀ i, r i ∈ 1 ⊔ H) (hs : dim H ≤ dim Y+s)
    (hq : threshold q ≤ s) (hqn : q ≤ dim Y) :
    ∃ M : Space X, M ≤ Y ∧ dim M = q ∧
      ∀ b ∈ (1 ⊔ M)^q, graphProduct A r * b ∈ (1 ⊔ H)^(2*s) := by
  obtain ⟨M,T,hmy,hm,hmt,ht,hd,hline⟩ := select_lines A Y H hy ha hs hq hqn
  refine ⟨M,hmy,hm,fun b hb => ?_⟩
  have h := product_mem _ _ (fun i => chosen_factor A H T ha i _ (hr i) (hline i)) univ
  rw [card_univ,Fintype.card_fin,mul_pow] at h
  have h' := mul_mem_mul h (pow_mono (sup_le_sup_left hmt 1) _ hb)
  rw [mul_assoc _ ((1 ⊔ T)^s : Space X),← pow_add] at h'
  rw [two_mul,pow_add]
  exact (mul_le.mpr fun _ hx _ hy => mul_mem_mul hx (degree_cap T H ht hd _ hy)) h'

/-- Dual test for the degree-D top against q independent masks. The
remaining n-D-q coordinates complete the product to a volume test. -/
def bladePass (Y : Space X) (P L : Word X) (n D q : ℕ) : Prop :=
  D+q ≤ n ∧ ∀ M : Space X, M ≤ Y → dim M = q →
    ∃ b ∈ (1 ⊔ M)^q, ∃ t ∈ (1 ⊔ Y)^(n-D-q), ∑ x, (L * (P * b) * t) x ≠ 0

def linearInputs (n : ℕ) := lin (coords (id : Cube n → Cube n))

theorem track51_barrier {D : ℕ} (A : PairSpace s →ₗ[B] Word (Cube (n+s)))
    (r : Fin s → Word (Cube (n+s))) (Y : Space (Cube (n+s)))
    (L : Word (Cube (n+s))) (hy : Y ≤ linearInputs (n+s)) (hd : dim Y = n)
    (ha : LinearMap.range A ≤ linearInputs (n+s)) (hr : ∀ i, r i ∈ inputs (n+s))
    (hl : L ∈ inputs (n+s)) (hq : threshold q ≤ s) (large : s+1 < D+q) :
    ¬ bladePass Y (graphProduct A r) L n D q := by
  rintro ⟨he,h⟩
  have hs : dim (linearInputs (n+s)) ≤ dim Y+s := by
    rw [hd]
    exact (lin_dim _).trans (Fintype.card_fin _).le
  obtain ⟨M,hmy,hm,hg⟩ := graph_restriction A r Y _ hy ha hr hs hq (show q ≤ dim Y by omega)
  obtain ⟨b,hb,t,ht,hn⟩ := h M hmy hm
  apply hn
  apply low_sum (d := 1+2*s+(n-D-q)) _ (by rw [Fintype.card_fin]; omega)
  rw [pow_add,pow_add,pow_one]
  exact mul_mem_mul (mul_mem_mul hl (hg b hb)) (pow_mono (sup_le_sup_left hy 1) _ ht)

omit [Fintype X] in
private theorem leading_product (H U : Space X) (hu : U ≤ H)
    (p r : Fin s → Word X) (hp : ∀ i, p i ∈ (1 ⊔ U)^2)
    (hr : ∀ i, r i ∈ 1 ⊔ H) (S : Finset (Fin s)) :
    (∏ i ∈ S, (p i + r i)) ∈ (1 ⊔ U)^(2*S.card) ⊔ (1 ⊔ H)^(2*S.card-1) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,card_empty,mul_zero,pow_zero]
    exact mem_sup_left (one_le.mp le_rfl)
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    obtain ⟨x,hx,y,hy,e⟩ := mem_sup.mp ih
    by_cases hs : S.card = 0
    · rw [card_eq_zero.mp hs,prod_empty,card_empty,mul_one]
      exact add_mem (mem_sup_left (hp _)) (mem_sup_right (by simpa using hr i))
    rw [← e,add_mul,mul_add (p i)]
    have hm : (1 ⊔ U : Space X) ≤ 1 ⊔ H := sup_le_sup_left hu _
    have hxy : x+y ∈ (1 ⊔ H)^(2*S.card) :=
      add_mem (pow_mono hm _ hx) (pow_up le_sup_left (Nat.sub_le _ _) hy)
    apply add_mem
    · apply add_mem
      · apply mem_sup_left
        rw [show 2*(S.card+1) = 2+2*S.card by omega,pow_add]
        exact mul_mem_mul (hp _) hx
      · apply mem_sup_right
        rw [show 2*(S.card+1)-1 = 2+(2*S.card-1) by omega,pow_add]
        exact mul_mem_mul (pow_mono hm _ (hp _) ) hy
    apply mem_sup_right
    rw [show 2*(S.card+1)-1 = 2*S.card+1 by omega,pow_succ']
    exact mul_mem_mul (hr i) hxy

/-- A graph with one preimage per output has zero sum against every
output polynomial of degree less than n. The top coefficient matrix
is tested by vanishing of all its two by two minors. -/
theorem inverse_top_rank_one (hs : 0 < s) (hn : s+1 ≤ n)
    (A : PairSpace s →ₗ[B] Word (Cube (n+s))) (r : Fin s → Word (Cube (n+s)))
    (Y : Space (Cube (n+s))) (hy : Y ≤ linearInputs (n+s))
    (ha : LinearMap.range A ≤ linearInputs (n+s)) (hr : ∀ i, r i ∈ inputs (n+s))
    (fiber : ∀ t ∈ (1 ⊔ Y)^(n-1), moment (graphProduct A r) t = 0)
    (a b : Word (Cube (n+s))) (ha' : a ∈ linearInputs (n+s)) (hb' : b ∈ linearInputs (n+s))
    (f g : Word (Cube (n+s))) (hf : f ∈ (1 ⊔ Y)^(n-s-1)) (hg : g ∈ (1 ⊔ Y)^(n-s-1)) :
    moment (graphProduct A r * f) a * moment (graphProduct A r * g) b =
    moment (graphProduct A r * f) b * moment (graphProduct A r * g) a := by
  let H := linearInputs (n+s)
  let U := LinearMap.range A
  let W := U ⊔ Y
  let P := graphProduct A r
  have hW : W ≤ H := sup_le ha hy
  have du : dim U ≤ 2*s := by
    refine A.finrank_range_le.trans ?_
    rw [finrank_pi_fintype]
    simp [Cube,Word,mul_comm]
  have dH : dim H ≤ n+s := (lin_dim _).trans (Fintype.card_fin _).le
  have hp : P ∈ (1 ⊔ U)^(2*s) ⊔ inputs (n+s)^(2*s-1) := by
    have hh := leading_product H U ha (fun i => operand A i 0 * operand A i 1) r
      (fun i => by
        rw [sq]
        exact mul_mem_mul (mem_sup_right (show operand A i 0 ∈ U from ⟨_,rfl⟩))
          (mem_sup_right (show operand A i 1 ∈ U from ⟨_,rfl⟩))) hr univ
    rw [card_univ,Fintype.card_fin] at hh
    exact hh
  obtain ⟨p,hp',z,hz,ep⟩ := mem_sup.mp hp
  have kill (t : Word (Cube (n+s))) (ht : t ∈ (1 ⊔ Y)^(n-s-1)) (l : Word (Cube (n+s)))
      (hl : l ∈ H) (h : l ∈ W ∨ dim W + 1 < n+s) : moment (P*t) l = 0 := by
    have low : moment (z*t) l = 0 := by
      apply low_sum (f := z*t*l) (d := (2*s-1)+(n-s-1)+1) _ (by rw [Fintype.card_fin]; omega)
      rw [pow_succ,pow_add]
      exact mul_mem_mul (mul_mem_mul hz (pow_mono (sup_le_sup_left hy 1) _ ht)) (mem_sup_right hl)
    have lead (hw : dim W+1 < n+s) : moment (p*t) l = 0 := by
      apply low_sum (f := p*t*l) (d := dim W+1) _ (by rw [Fintype.card_fin]; exact hw)
      rw [pow_succ]
      apply Submodule.mul_mem_mul _ (mem_sup_right hl)
      apply degree_cap W H hW le_rfl (2*s+(n-s-1))
      rw [pow_add]
      exact mul_mem_mul (pow_mono (sup_le_sup_left (show U ≤ W from le_sup_left) 1) _ hp')
        (pow_mono (sup_le_sup_left (show Y ≤ W from le_sup_right) 1) _ ht)
    have eq (v : Word (Cube (n+s))) : moment (P*t) v = moment (p*t) v + moment (z*t) v := by
      rw [← ep,add_mul]; simp [moment,add_mul,sum_add_distrib]
    rcases h with h|h
    · obtain ⟨u,hu,y,hy',rfl⟩ := mem_sup.mp h
      rw [map_add]
      have e : moment (P*t) y = 0 := by
        have tt := fiber (t*y) (pow_up le_sup_left (show n-s-1+1 ≤ n-1 by omega)
          (by rw [pow_succ]; exact mul_mem_mul ht (mem_sup_right hy')))
        simpa [moment,P,mul_assoc] using tt
      rw [e,add_zero,eq]
      have e' : moment (z*t) u = 0 := by
        apply low_sum (f := z*t*u) (d := (2*s-1)+(n-s-1)+1) _ (by rw [Fintype.card_fin]; omega)
        rw [pow_succ,pow_add]
        exact mul_mem_mul (mul_mem_mul hz (pow_mono (sup_le_sup_left hy 1) _ ht)) (mem_sup_right (ha hu))
      rw [e',add_zero]
      change ∑ x, ((p*t)*u) x = 0
      rw [mul_right_comm]
      apply low_sum (d := 2*s+(n-s-1)) _ (by rw [Fintype.card_fin];omega)
      rw [pow_add]
      refine Submodule.mul_mem_mul (degree_cap U H ha du (2*s+1) ?_)
        (pow_mono (sup_le_sup_left hy 1) _ ht)
      rw [pow_succ]
      exact mul_mem_mul hp' (mem_sup_right hu)
    rw [eq,low,lead h,add_zero]
  change moment (P*f) a * moment (P*g) b = moment (P*f) b * moment (P*g) a
  by_cases h : a ∈ W ∨ dim W+1 < n+s
  · rw [kill _ hf _ ha' h,kill _ hg _ ha' h,zero_mul,mul_zero]
  have he : plus W a = H := eq_of_le_of_finrank_le (plus_le hW ha') (by
    change dim H ≤ dim (plus W a)
    rw [dim_new (not_or.mp h).1]; omega)
  rcases cases_plus (show b ∈ plus W a by rw [he]; exact hb') with hb|⟨x,hx,rfl⟩
  · rw [kill _ hf _ hb' (.inl hb),kill _ hg _ hb' (.inl hb),zero_mul,mul_zero]
  rw [map_add,map_add,kill _ hf _ (hW hx) (.inl hx),kill _ hg _ (hW hx) (.inl hx),zero_add,zero_add]

end RhoFloor.Track90
