module

public import RhoFloor.Frontier.Track54TopDownShapeGlue

/-! Multiplication modulo the wires and the Boolean annihilator barrier. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track54
open Module Submodule
variable {n s : ℕ}

lemma idem (x : BFun n) : x*x = x := by
  funext i
  exact (show ∀ a : F, a*a = a by decide) _

/-- Representatives of W modulo constants chosen to vanish at zero. -/
def reduced (W : Space n) : Space n := W ⊓ LinearMap.ker (LinearMap.proj (0 : Vec n))

def wireBlade (W : Space n) : (reduced W) [⋀^Fin 2]→ₗ[F] (BFun n ⧸ W) where
  toFun x := W.mkQ ((x 0).val * (x 1).val)
  map_update_add' := by
    intro _ x i a b
    fin_cases i <;> simp [add_mul,mul_add]
  map_update_smul' := by
    intro _ x i a b
    fin_cases i <;> simp
  map_eq_zero_of_eq' := by
    intro x i j e h
    have he : x 0 = x 1 := by fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    rw [he,idem,mkQ_apply,Quotient.mk_eq_zero]
    exact (x 1).property.1

def wireMulModW (W : Space n) := exteriorPower.alternatingMapLinearEquiv (wireBlade W)

abbrev nullity (W : Space n) := finrank F (LinearMap.ker (wireMulModW W))

theorem wire_range (W : Space n) (ho : 1 ∈ W) :
    LinearMap.range (wireMulModW W) = (W*W).map W.mkQ := by
  apply le_antisymm
  · rw [← Submodule.map_top,← exteriorPower.ιMulti_span F 2 (reduced W),map_le_iff_le_comap,
      span_le, Set.range_subset_iff]
    intro v
    change wireMulModW W (exteriorPower.ιMulti F 2 v) ∈ (W*W : Space n).map W.mkQ
    rw [wireMulModW,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact ⟨_,Submodule.mul_mem_mul (v 0).property.1 (v 1).property.1,rfl⟩
  · rw [map_le_iff_le_comap,Submodule.mul_le]
    intro x hx y hy
    let r (x : BFun n) (hx : x ∈ W) : reduced W :=
      ⟨x - x 0 • (1 : BFun n), W.sub_mem hx (W.smul_mem _ ho), by
        simp [LinearMap.mem_ker]⟩
    refine ⟨exteriorPower.ιMulti F 2 ![r x hx,r y hy], ?_⟩
    rw [wireMulModW,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change W.mkQ ((x - x 0 • (1 : BFun n)) * (y - y 0 • (1 : BFun n))) = W.mkQ (x*y)
    have hq : ∀ z ∈ W, W.mkQ z = 0 := fun _ hz => (Quotient.mk_eq_zero _).mpr hz
    simp [-mkQ_apply,sub_mul,mul_sub,hq _ hx,hq _ hy,hq _ ho]

lemma rank_restrict {M : Type} [AddCommGroup M] [Module F M] (W : Space n)
    (f : BFun n →ₗ[F] M) :
    finrank F (W.map f) + finrank F (W ⊓ LinearMap.ker f : Space n) = finrank F W := by
  have h := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← finrank_map_subtype_eq,
    map_comap_eq,range_subtype] at h
  exact h

theorem nullity_identity (W : Space n) (ho : 1 ∈ W) :
    nullity W + finrank F (W*W : Space n) = (finrank F W).choose 2 + 1 := by
  have r := rank_restrict W (LinearMap.proj (0 : Vec n) : BFun n →ₗ[F] F)
  have htop : W.map (LinearMap.proj (0 : Vec n)) = (⊤ : Submodule F F) := by
    apply eq_top_iff.mpr
    intro t _
    exact ⟨_,W.smul_mem t ho,by simp⟩
  rw [htop,finrank_top,Module.finrank_self] at r
  change 1 + finrank F (reduced W) = _ at r
  have hle : W ≤ W*W := fun x hx => by simpa using Submodule.mul_mem_mul hx ho
  have h := rank_restrict (W*W) W.mkQ
  rw [ker_mkQ,inf_eq_right.mpr hle,← wire_range W ho] at h
  have t := (wireMulModW W).finrank_range_add_finrank_ker
  rw [exteriorPower.finrank_eq] at t
  unfold nullity
  rw [← r,add_comm 1,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  omega

/-- Growth of the product space when adjoining one wire. -/
def absorb (W : Space n) (z : BFun n) :=
  W ⊓ LinearMap.ker ((W*W : Space n).mkQ.comp (LinearMap.mulLeft F z))

lemma product_growth (W : Space n) (ho : 1 ∈ W) (z : BFun n) :
    finrank F (extend W z * extend W z : Space n) + finrank F (absorb W z) =
      finrank F (W*W : Space n) + finrank F W := by
  let V := extend W z
  let Q : Space n := W*W
  have hw : W ≤ V := le_sup_left
  have hq : Q ≤ V*V := Submodule.mul_le.mpr fun _ hx _ hy => mul_mem_mul (hw hx) (hw hy)
  have he : (V*V : Space n).map Q.mkQ = W.map (Q.mkQ.comp (LinearMap.mulLeft F z)) := by
    apply le_antisymm
    · rw [map_le_iff_le_comap]
      have hl : (F ∙ z) * W ≤
          (W.map (Q.mkQ.comp (LinearMap.mulLeft F z))).comap Q.mkQ := by
        intro t ht
        obtain ⟨x,hx,rfl⟩ := mem_span_singleton_mul.mp ht
        exact ⟨x,hx,rfl⟩
      have hzz : (F ∙ z) * (F ∙ z) ≤ (F ∙ z) * W := by
        rw [span_mul_span]
        simp only [Set.singleton_mul_singleton,idem,span_singleton_le_iff_mem]
        exact mem_span_singleton_mul.mpr ⟨1,ho,mul_one z⟩
      unfold V extend
      rw [Submodule.sup_mul,Submodule.mul_sup,Submodule.mul_sup]
      refine sup_le (sup_le ?_ (by rw [mul_comm]; exact hl)) (sup_le hl (hzz.trans hl))
      intro t ht
      rw [mem_comap,show Q.mkQ t = 0 from (Quotient.mk_eq_zero _).mpr ht]
      exact zero_mem _
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,mul_mem_mul (extend_mem W z) (hw hx),rfl⟩
  have h := rank_restrict (V*V) Q.mkQ
  rw [ker_mkQ,inf_eq_right.mpr hq,he] at h
  change finrank F (V*V : Space n) + _ = finrank F Q + _
  rw [← h,← rank_restrict W (Q.mkQ.comp (LinearMap.mulLeft F z))]
  unfold absorb
  dsimp [Q]
  omega

lemma absorption_three (W : Space n) (ho : 1 ∈ W) {u v : BFun n}
    (hu : u ∈ W) (hv : v ∈ W) (hz : u*v ∉ W) : 3 ≤ finrank F (absorb W (u*v)) := by
  have hu' : u ∉ F ∙ (1 : BFun n) := by
    intro h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    exact hz (by simpa [smul_mul_assoc] using W.smul_mem c hv)
  have hv' : v ∉ extend (F ∙ (1 : BFun n)) u := by
    intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hy
    exact hz (by simpa [mul_add,mul_smul_comm,idem] using W.add_mem (W.smul_mem c hu) (W.smul_mem d hu))
  have h : extend (extend (F ∙ (1 : BFun n)) u) v ≤ absorb W (u*v) := by
    simp only [extend,sup_le_iff,span_singleton_le_iff_mem,absorb,mem_inf,LinearMap.mem_ker,
      LinearMap.comp_apply,LinearMap.mulLeft_apply,mkQ_apply,Quotient.mk_eq_zero]
    have he : u*v*u = u*v := by rw [mul_right_comm,idem]
    have he' : u*v*v = u*v := by rw [mul_assoc,idem]
    simp [he,he',ho,hu,hv,Submodule.mul_mem_mul hu hv]
  have hs := finrank_mono h
  rw [extend,finrank_sup_span_singleton hv',extend,finrank_sup_span_singleton hu',
    finrank_span_singleton (by exact one_ne_zero)] at hs
  exact hs

theorem wire_extension_nullity (W : Space n) (ho : 1 ∈ W) (z : BFun n) (hz : z ∉ W) :
    nullity (extend W z) = nullity W + finrank F (absorb W z) := by
  have h := nullity_identity (extend W z) ((le_sup_left : W ≤ extend W z) ho)
  have d : finrank F (extend W z) = finrank F W + 1 := finrank_sup_span_singleton hz
  rw [d,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl] at h
  have hg := product_growth W ho z
  have := nullity_identity W ho
  omega

inductive QuadraticFlag (W : Space n) : ℕ → Space n → Prop where
  | base : QuadraticFlag W 0 W
  | step {i V u v} : QuadraticFlag W i V → u ∈ V → v ∈ V → u*v ∉ V →
      QuadraticFlag W (i+1) (extend V (u*v))

theorem wire_algebra_mul_kernel_ge_three_mul_s {W V : Space n} (ho : 1 ∈ W)
    (h : QuadraticFlag W s V) :
    3*s ≤ finrank F (LinearMap.ker (wireMulModW V)) := by
  suffices 1 ∈ V ∧ 3*s ≤ nullity V from this.2
  induction h with
  | base => exact ⟨ho,by simp⟩
  | @step i V u v _ hu hv hz ih =>
    refine ⟨(le_sup_left : V ≤ extend V _) ih.1,?_⟩
    rw [wire_extension_nullity V ih.1 _ hz]
    have := absorption_three V ih.1 hu hv hz
    omega

def Nonredundant : ∀ {s}, MCProgram n s → Prop
  | 0,.empty => True
  | _+1,.gate p l => Nonredundant p ∧
      (l.lhs.eval ∘ p.allWires) * (l.rhs.eval ∘ p.allWires) ∉ wireSpace p

lemma flag_of_program (p : MCProgram n s) (hp : Nonredundant p) :
    QuadraticFlag (affineSubspace n) s (wireSpace p) := by
  induction p with
  | empty => exact .base
  | gate p l ih =>
    rw [wireSpace_gate]
    rw [Nonredundant] at hp
    exact .step (ih hp.1) ⟨l.lhs,rfl⟩ ⟨l.rhs,rfl⟩ hp.2

theorem wire_kernel_mcCircuit {m : ℕ} (C : MCCircuit n m) (h : Nonredundant C.program) :
    3*C.mcSize ≤ finrank F (LinearMap.ker (wireMulModW (wireSpace C.program))) :=
  wire_algebra_mul_kernel_ge_three_mul_s (W := affineSubspace n) ⟨⟨1,0⟩,by funext x; simp [MCAffine.eval]⟩
    (flag_of_program C.program h)

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Mask n)
def mono (A : Mask n) : BFun n := fun x => if ∀ i ∈ A, x i = 1 then 1 else 0

theorem mono_mul (A B : Mask n) : mono A * mono B = mono (A ∪ B) := by
  funext x
  simp only [mono,Pi.mul_apply,Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem mono_independent : LinearIndependent F (mono (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let x : Vec n := fun i => if i ∈ A then 1 else 0
    have he := congrFun hg x
    rw [Finset.sum_apply,Finset.sum_eq_single A] at he
    · simpa [mono,x] using he
    · intro B _ h
      by_cases hba : B ⊆ A
      · rw [ih B (Finset.ssubset_iff_subset_ne.mpr ⟨hba,h⟩), zero_smul,Pi.zero_apply]
      · have hb : ¬ ∀ i ∈ B, x i = 1 := by simpa [x,Finset.subset_iff] using hba
        simp [mono,hb]
    · simp

def monSpace (S : Family n) : Space n := span F (mono '' (S : Set (Mask n)))

theorem mon_dim (S : Family n) : finrank F (monSpace S) = S.card := by
  have h := finrank_span_eq_card
    (mono_independent.comp (fun x : ↥S => x.val) Subtype.val_injective)
  have he : Set.range (fun x : ↥S => x.val) = (S : Set (Mask n)) := by ext; simp
  rw [Set.range_comp,he,Fintype.card_coe] at h
  exact h

def unions (S : Family n) := Finset.image₂ (· ∪ ·) S S

theorem mon_square (S : Family n) : monSpace S * monSpace S = monSpace (unions S) := by
  unfold monSpace
  rw [span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,Finset.mem_image₂.mpr ⟨a,ha,b,hb,rfl⟩,(mono_mul a b).symm⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp hc
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,mono_mul a b⟩

lemma mon_one {S : Family n} (h : ∅ ∈ S) : 1 ∈ monSpace S :=
  subset_span ⟨∅,h,by ext; simp [mono]⟩

lemma mon_nullity {S : Family n} (h : ∅ ∈ S) :
    nullity (monSpace S) + (unions S).card = S.card.choose 2 + 1 := by
  have t := nullity_identity _ (mon_one h)
  rw [mon_square, mon_dim,mon_dim] at t
  exact t

lemma mon_new {S : Family n} {z : Mask n} (hz : z ∉ S) : mono z ∉ monSpace S :=
  mono_independent.notMem_span_image hz

lemma mon_insert (S : Family n) (z : Mask n) :
    monSpace (insert z S) = extend (monSpace S) (mono z) := by
  simp [monSpace,extend,Submodule.span_insert,sup_comm]

/-- At a laminar insertion the only new products are with non-contained wires. -/
lemma laminar_step (S : Family n) (z : Mask n) (ho : ∅ ∈ S) (hz : z ∉ S)
    (hz2 : z ∈ unions S) (lam : ∀ t ∈ S, t ⊆ z ∨ Disjoint t z) :
    nullity (monSpace (insert z S)) =
      nullity (monSpace S) + (S.filter fun t => t ⊆ z).card := by
  let D := S.filter fun t => ¬ t ⊆ z
  let f := fun t => z ∪ t
  have hd (t) (h : t ∈ D) : Disjoint t z :=
    (lam t (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2
  have inj : Set.InjOn f D := by
    intro x hx y hy e
    have h1 := Finset.disjoint_left.mp (hd x hx)
    have h2 := Finset.disjoint_left.mp (hd y hy)
    ext i
    have h : i ∈ z ∪ x ↔ i ∈ z ∪ y := by rw [show z ∪ x = z ∪ y from e]
    simp only [Finset.mem_union] at h
    exact ⟨fun hi => (h.mp (.inr hi)).resolve_left (h1 hi),
      fun hi => (h.mpr (.inr hi)).resolve_left (h2 hi)⟩
  have dis : Disjoint (unions S) (D.image f) := by
    rw [Finset.disjoint_left]
    intro t ht h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_image₂.mp ht
    have hsub : z ⊆ a ∪ b := he.symm ▸ (show z ⊆ f x from Finset.subset_union_left)
    have hsub' : x ⊆ a ∪ b := he.symm ▸ (show x ⊆ f x from Finset.subset_union_right)
    have hn : ¬ x ⊆ z := (Finset.mem_filter.mp hx).2
    rcases lam a ha with ha'|ha' <;> rcases lam b hb with hb'|hb'
    · exact hn (hsub'.trans (Finset.union_subset ha' hb'))
    · exact hz ((Finset.Subset.antisymm ha' fun i hi =>
        (Finset.mem_union.mp (hsub hi)).resolve_right (Finset.disjoint_right.mp hb' hi)) ▸ ha)
    · exact hz ((Finset.Subset.antisymm hb' fun i hi =>
        (Finset.mem_union.mp (hsub hi)).resolve_left (Finset.disjoint_right.mp ha' hi)) ▸ hb)
    · have hez : z = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        (Finset.disjoint_right.mp hb' hi)
          ((Finset.mem_union.mp (hsub hi)).resolve_left (Finset.disjoint_right.mp ha' hi))
      exact hz (hez.symm ▸ ho)
  have one (t) (ht : t ∈ S) : z ∪ t ∈ unions S ∪ D.image f := by
    by_cases h : t ⊆ z
    · rw [Finset.union_eq_left.mpr h]
      exact Finset.mem_union_left _ hz2
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩,rfl⟩)
  have e : unions (insert z S) = unions S ∪ D.image f := by
    ext t
    constructor
    · intro ht
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_image₂.mp ht
      rcases Finset.mem_insert.mp hx with rfl|hxx <;> rcases Finset.mem_insert.mp hy with rfl|hyy
      · simpa using Finset.mem_union_left (D.image f) hz2
      · exact one _ hyy
      · rw [Finset.union_comm x y]; exact one _ hxx
      · exact Finset.mem_union_left _ (Finset.mem_image₂.mpr ⟨_,hxx,_,hyy,rfl⟩)
    · intro ht
      rcases Finset.mem_union.mp ht with ht|ht
      · obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_image₂.mp ht
        exact Finset.mem_image₂.mpr ⟨x,by simp [hx],y,by simp [hy],rfl⟩
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_image₂.mpr ⟨z,by simp,x,Finset.mem_insert_of_mem (Finset.mem_filter.mp hx).1,rfl⟩
  have hu := mon_nullity (S := insert z S) (by simp [ho])
  rw [e,Finset.card_union_of_disjoint dis,Finset.card_image_of_injOn inj,
    Finset.card_insert_of_notMem hz,Nat.choose_succ_succ,Nat.choose_one_right,
    show Nat.succ 1 = 2 from rfl] at hu
  have := mon_nullity ho
  have hc : (S.filter fun t => t ⊆ z).card + D.card = S.card := Finset.card_filter_add_card_filter_not ..
  omega

def singles (n : ℕ) : Family n := insert ∅ (Finset.univ.image fun i => {i})

lemma mem_singles {t : Mask n} : t ∈ singles n ↔ t = ∅ ∨ ∃ i, {i} = t := by
  simp [singles]

lemma singles_affine (n : ℕ) : monSpace (singles n) = affineSubspace n := by
  have e (i : Fin n) : mono {i} = (fun x => x i) := by
    funext x
    simp [mono]
    exact (show ∀ t : F, (if t = 1 then (1:F) else 0) = t by decide) _
  apply le_antisymm
  · rw [monSpace,span_le]
    rintro _ ⟨t,ht,rfl⟩
    rcases mem_singles.mp ht with rfl|⟨i,rfl⟩
    · exact ⟨⟨1,0⟩,by funext x; simp [MCAffine.eval,mono]⟩
    · rw [e]
      exact ⟨⟨0,fun j => if j=i then 1 else 0⟩, by
        funext x
        change (0:F) + ∑ j, (if j=i then (1:F) else 0) * x j = x i
        simp⟩
  · rintro _ ⟨a,rfl⟩
    have h (i : Fin n) : mono {i} ∈ monSpace (singles n) :=
      subset_span ⟨{i},mem_singles.mpr (.inr ⟨i,rfl⟩),rfl⟩
    have hm := (monSpace (singles n)).add_mem
      ((monSpace (singles n)).smul_mem a.const (mon_one (by simp [singles])))
      (sum_mem (t := Finset.univ) fun i _ => (monSpace (singles n)).smul_mem (a.mask i) (h i))
    convert hm using 1
    funext x
    simp [MCAffine.eval,e,MCProgram.allWires]

lemma singles_filter (z : Mask n) :
    ((singles n).filter fun t => t ⊆ z).card = z.card+1 := by
  have e : ((singles n).filter fun t => t ⊆ z) = insert ∅ (z.image fun i => {i}) := by
    ext t
    rw [Finset.mem_filter,mem_singles,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro ⟨rfl|⟨i,rfl⟩,h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i,by simpa using h,rfl⟩
    · rintro (rfl|⟨i,h,rfl⟩)
      · exact ⟨.inl rfl,by simp⟩
      · exact ⟨.inr ⟨i,rfl⟩,by simpa using h⟩
  rw [e,Finset.card_insert_of_notMem (by simp),Finset.card_image_of_injective]
  exact fun i j h => by simpa using h

lemma singles_nullity (n : ℕ) : nullity (monSpace (singles n)) = 0 := by
  have h := mon_nullity (S := singles n) (by simp [singles])
  have hc : (singles n).card = n+1 := by simpa using singles_filter (Finset.univ : Mask n)
  let T := Finset.univ.powersetCard 2 (α := Fin n)
  have hd : Disjoint (singles n) T := by
    rw [Finset.disjoint_left]
    intro t ht hT
    have he := (Finset.mem_powersetCard.mp hT).2
    rcases mem_singles.mp ht with rfl|⟨i,rfl⟩ <;> simp at he
  have hle : singles n ∪ T ⊆ unions (singles n) := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht|ht
    · exact Finset.mem_image₂.mpr ⟨t,ht,t,ht,by simp⟩
    · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
      exact Finset.mem_image₂.mpr ⟨{i},by simp [singles],{j},by simp [singles],by simp⟩
  have hh := Finset.card_le_card hle
  rw [Finset.card_union_of_disjoint hd,hc,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at hh
  rw [hc,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl] at h
  omega

def stages (G : ℕ → Mask n) (s : ℕ) := singles n ∪ (Finset.range s).image G

lemma stages_succ (G : ℕ → Mask n) (i : ℕ) :
    stages G (i+1) = insert (G i) (stages G i) := by
  simp [stages,Finset.range_add_one,Finset.union_insert]

lemma stages_step (G : ℕ → Mask n) (i : ℕ) (hc : 2 ≤ (G i).card)
    (he : ∀ j < i, G j ≠ G i)
    (hl : ∀ j < i, G j ⊆ G i ∨ Disjoint (G j) (G i))
    (hp : G i ∈ unions (stages G i)) :
    nullity (monSpace (stages G (i+1))) = nullity (monSpace (stages G i)) +
      ((stages G i).filter fun t => t ⊆ G i).card := by
  rw [stages_succ]
  apply laminar_step _ _ (by simp [stages,singles]) _ hp
  · intro t ht
    rcases Finset.mem_union.mp ht with ht|ht
    · rcases mem_singles.mp ht with rfl|⟨k,rfl⟩
      · exact .inl (by simp)
      · by_cases h : k ∈ G i <;> simp [h]
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      exact hl j (Finset.mem_range.mp hj)
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · rcases mem_singles.mp h with h|⟨k,h⟩
      · simp [h] at hc
      · rw [← h] at hc; simp at hc
    · obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp h
      exact he j (Finset.mem_range.mp hj) ej

theorem wire_kernel_disjoint_exact (G : ℕ → Mask n) (s : ℕ)
    (hc : ∀ i < s, (G i).card = 2) (hd : ∀ i < s, ∀ j < i, Disjoint (G j) (G i)) :
    nullity (monSpace (stages G s)) = 3*s := by
  induction s with
  | zero => simpa [stages] using singles_nullity n
  | succ i ih =>
    have h := hc i (by omega)
    have h' := hd i (by omega)
    have hn (j) (hj : j < i) : ¬ G j ⊆ G i := by
      intro he
      have he' : G j = ∅ := disjoint_self.mp ((h' j hj).mono_right he)
      simpa [he'] using hc j (by omega)
    have hp : G i ∈ unions (stages G i) := by
      obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp h
      exact Finset.mem_image₂.mpr ⟨{a},by simp [stages,singles],{b},by simp [stages,singles],by simp [e]⟩
    have hf : ((stages G i).filter fun t => t ⊆ G i) = ((singles n).filter fun t => t ⊆ G i) := by
      ext t
      simp only [stages,Finset.mem_filter,Finset.mem_union,Finset.mem_image,Finset.mem_range]
      grind
    rw [stages_step G i h.ge (fun j hj e => hn j hj e.le) (fun j hj => .inr (h' j hj)) hp,
      hf,singles_filter,h,ih (fun j hj => hc j (by omega)) (fun j hj => hd j (by omega))]
    omega

theorem wire_kernel_chain_exact (G : ℕ → Mask n) (s : ℕ)
    (hc : ∀ i < s, (G i).card = i+2) (hl : ∀ i < s, ∀ j < i, G j ⊆ G i) :
    nullity (monSpace (stages G s)) = s*(s+2) := by
  induction s with
  | zero => simpa [stages] using singles_nullity n
  | succ i ih =>
    have hi := hc i (by omega)
    have hl' := hl i (by omega)
    have hne : Set.InjOn G (Finset.range (i+1)) := by
      intro j hj k hk e
      have he := congrArg Finset.card e
      rw [hc j (Finset.mem_range.mp hj),hc k (Finset.mem_range.mp hk)] at he
      omega
    have hp : G i ∈ unions (stages G i) := by
      by_cases hii : i = 0
      · obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp (by simpa [hii] using hi : (G i).card = 2)
        exact Finset.mem_image₂.mpr ⟨{a},by simp [stages,singles],{b},by simp [stages,singles],by simp [e]⟩
      · have hlt : i-1 < i := by omega
        have hd : (G i \ G (i-1)).card = 1 := by
          rw [Finset.card_sdiff_of_subset (hl' _ hlt),hi,hc (i-1) (by omega)]
          omega
        obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hd
        exact Finset.mem_image₂.mpr ⟨{a},by simp [stages,singles],G (i-1),
          Finset.mem_union_right _ (Finset.mem_image_of_mem G (Finset.mem_range.mpr hlt)),
          by rw [← ha, Finset.sdiff_union_of_subset (hl' _ hlt)]⟩
    have hf : ((stages G i).filter fun t => t ⊆ G i).card = (i+2+1) + i := by
      have he : ((Finset.range i).image G |>.filter fun t => t ⊆ G i) = (Finset.range i).image G :=
        Finset.filter_true_of_mem fun _ ht => by
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
          exact hl' _ (Finset.mem_range.mp hj)
      have hd : Disjoint ((singles n).filter fun t => t ⊆ G i) ((Finset.range i).image G) := by
        rw [Finset.disjoint_left]
        intro t ht h
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have hh := hc j ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self _))
        rcases mem_singles.mp (Finset.mem_filter.mp ht).1 with e|⟨k,e⟩
        · simp [e] at hh
        · rw [← e] at hh; simp at hh
      rw [stages, Finset.filter_union,he,Finset.card_union_of_disjoint hd,singles_filter,hi,
        Finset.card_image_of_injOn (hne.mono (by simp)),Finset.card_range]
    have hdiff (j) (hj : j < i) : G j ≠ G i := fun he =>
      (ne_of_lt hj) (hne (by simp; omega) (by simp) he)
    rw [stages_step G i (by omega) hdiff (fun j hj => .inl (hl' j hj)) hp,hf,
      ih (fun j hj => hc j (by omega)) (fun j hj => hl j (by omega))]
    ring

def b3Masks : Family 6 :=
  {∅,{0},{1},{2},{3},{4},{5},{0,1},{0,2},{1,2},{0,1,2}}

def f1Tail : Family 6 := {{0,4},{2,5},{2,3,4},{1,3},{0,1,5}}

def f1 : BFun 6 := mono Finset.univ + ∑ t ∈ f1Tail, mono t

theorem wire_kernel_b3_inflation_counterexample :
    let W := monSpace b3Masks
    let V := extend W f1
    finrank F V = (6+1)+5 ∧ 21 ≤ nullity V ∧ 3*5 < 21 ∧ f1 ∉ W*W := by
  dsimp only
  have ho : ∅ ∈ b3Masks := by decide
  have hn : (Finset.univ : Mask 6) ∉ unions b3Masks ∪ f1Tail := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨x,hx,y,hy,e⟩ := Finset.mem_image₂.mp h
      exact (show ∀ x ∈ b3Masks, ∀ y ∈ b3Masks, x ∪ y ≠ Finset.univ by decide +kernel) x hx y hy e
    · exact (by decide : (Finset.univ : Mask 6) ∉ f1Tail) h
  have hh : f1 ∉ monSpace b3Masks * monSpace b3Masks := by
    rw [mon_square]
    intro h
    let S := unions b3Masks ∪ f1Tail
    have hle : monSpace (unions b3Masks) ≤ monSpace S :=
      span_mono (Set.image_mono (show (unions b3Masks : Set (Mask 6)) ⊆ S from
        fun _ hx => Finset.mem_union_left _ hx))
    have ht : ∑ t ∈ f1Tail, mono t ∈ monSpace S :=
      sum_mem fun t ht => subset_span ⟨t,Finset.mem_union_right _ ht,rfl⟩
    exact mon_new hn (by simpa [f1] using (monSpace S).sub_mem (hle h) ht)
  have hw := mon_one ho
  have hf : f1 ∉ monSpace b3Masks := fun h => hh (by simpa using mul_mem_mul h hw)
  have hN := mon_nullity ho
  have hc : b3Masks.card = 11 := by decide
  have hp : (unions b3Masks).card = 35 := by decide +kernel
  rw [hc,hp,show Nat.choose 11 2 = 55 by decide] at hN
  refine ⟨?_,?_,by decide,hh⟩
  · rw [extend,finrank_sup_span_singleton hf,mon_dim,hc]
  · rw [wire_extension_nullity _ hw _ hf]
    omega

section ReedMuller
open Cslib.Circuits RhoFloor.CircuitDefs RhoFloor.NaturalProofs

/-- Square-free ANF in Shannon form, R + x₀ Q. Degree zero is constant.
At zero variables the index may overestimate the degree. -/
inductive BoolPoly : ℕ → ℕ → Type where
  | const {N D} (b : Bool) : BoolPoly N D
  | split {N D} (R : BoolPoly N (D+1)) (Q : BoolPoly N D) : BoolPoly (N+1) (D+1)

variable {N D : ℕ}

def evalPoly : {N D : ℕ} → BoolPoly N D → (Fin N → Bool) → Bool
  | _,_,.const b,_ => b
  | _,_,.split R Q,x => xor (evalPoly R (Fin.tail x)) (x 0 && evalPoly Q (Fin.tail x))

def weight (f : (Fin N → Bool) → Bool) : ℕ := ∑ x, if f x then 1 else 0

lemma weight_split (R : BoolPoly N (D+1)) (Q : BoolPoly N D) :
    weight (evalPoly (.split R Q)) =
      ∑ x, ((if evalPoly R x then 1 else 0) +
        (if xor (evalPoly R x) (evalPoly Q x) then 1 else 0)) := by
  unfold weight
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => Bool)),Fintype.sum_prod_type,
    Fintype.sum_bool,Finset.sum_add_distrib,add_comm]
  simp [Fin.consEquiv,evalPoly]

theorem reed_muller_min_weight (P : BoolPoly N D) (hne : ∃ x, evalPoly P x = true) :
    2^N ≤ 2^D * weight (evalPoly P) := by
  induction P with
  | @const N D b =>
    obtain ⟨x,hx⟩ := hne
    change b = true at hx
    subst b
    simp [weight,evalPoly]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | @split N D R Q ihR ihQ =>
    rw [weight_split]
    by_cases hn : ∃ x, evalPoly Q x = true
    · have h : weight (evalPoly Q) ≤ ∑ x, ((if evalPoly R x then 1 else 0) +
          (if xor (evalPoly R x) (evalPoly Q x) then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        cases evalPoly R x <;> cases evalPoly Q x <;> decide
      rw [pow_succ',pow_succ',mul_assoc]
      exact Nat.mul_le_mul_left _ ((ihQ hn).trans (Nat.mul_le_mul_left _ h))
    · push Not at hn
      obtain ⟨x,hx⟩ := hne
      have hr : evalPoly R (Fin.tail x) = true := by simpa [evalPoly,hn] using hx
      have h := ihR ⟨_,hr⟩
      simp only [hn,Bool.xor_false,Finset.sum_add_distrib,mul_add]
      rw [pow_succ,mul_two]
      exact Nat.add_le_add h h

def andGate : BoolCircuit 2 1 :=
  ⟨.gate .empty ⟨.and,fun i => .input i⟩,fun _ => .gate 0⟩

def xorGate : BoolCircuit 2 1 :=
  ⟨.gate (.gate (.gate (.gate .empty ⟨.or,fun i => .input i⟩)
    ⟨.and,fun i => .input i⟩) ⟨.not,fun _ => .gate 1⟩)
      ⟨.and,![.gate 0,.gate 2]⟩,fun _ => .gate 3⟩

def polyCircuit : {N D : ℕ} → BoolPoly N D → BoolCircuit N 1
  | _,_,.const b => ⟨.gate .empty ⟨.const b,Fin.elim0⟩,fun _ => .gate 0⟩
  | _,_,.split R Q => xorGate.comp (((polyCircuit R).mapInputs Fin.succ).append
      (andGate.comp ((Circuit.wiring Boolean.signature (fun _ : Fin 1 => 0)).append
        ((polyCircuit Q).mapInputs Fin.succ))))

theorem polyCircuit_eval (P : BoolPoly N D) (x : Fin N → Bool) :
    evalBool (polyCircuit P) x 0 = evalPoly P x := by
  have hxor (x : Fin 2 → Bool) : evalBool xorGate x 0 = xor (x 0) (x 1) := by
    change ((x 0 || x 1) && !(x 0 && x 1)) = _
    cases x 0 <;> cases x 1 <;> decide
  have hand (x : Fin 2 → Bool) : evalBool andGate x 0 = (x 0 && x 1) := by rfl
  have happ (x y : Fin 1 → Bool) :
      Fin.append x y (0 : Fin 2) = x 0 ∧ Fin.append x y (1 : Fin 2) = y 0 := by decide +revert
  unfold evalBool at *
  induction P with
  | const => rfl
  | split R Q ihR ihQ =>
    simp only [polyCircuit,Circuit.eval_comp,Circuit.eval_append,Circuit.eval_mapInputs,hxor,
      hand,Circuit.eval_wiring,(happ _ _).1,(happ _ _).2,ihR,ihQ]
    rfl

def polyEvalCircuitSize (N D : ℕ) := 6 * (N+1)^D

theorem polyCircuit_size (P : BoolPoly N D) : (polyCircuit P).size ≤ polyEvalCircuitSize N D := by
  suffices (polyCircuit P).size + 5 ≤ polyEvalCircuitSize N D by omega
  unfold polyEvalCircuitSize
  induction P with
  | @const N D b =>
    change 6 ≤ 6*(N+1)^D
    simpa only [mul_one] using Nat.mul_le_mul_left 6 (show 1 ≤ (N+1)^D by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  | @split N D R Q ihR ihQ =>
    change (polyCircuit R).size + (0 + (polyCircuit Q).size + 1) + 4 + 5 ≤ _
    have h : (N+2)^(D+1) ≥ (N+1)^(D+1) + (N+1)^D := by
      rw [pow_succ, pow_succ]
      convert Nat.mul_le_mul_right (N+2) (Nat.pow_le_pow_left (show N+1 ≤ N+2 by omega) D) using 1
    change _ ≤ 6*(N+2)^(D+1)
    omega

theorem annihilator_of_circuit_range_is_natural_proof (P : BoolPoly (2^n) D)
    (hne : ∃ x, evalPoly P x = true)
    (vanish : ∀ f : TruthTable n, ComputableInSize s f → evalPoly P (packTruthTable f) = false) :
    IsNaturalProperty (fun f => evalPoly P (packTruthTable f) = true)
      1 (2^D) (polyEvalCircuitSize (2^n) D) s := by
  classical
  refine ⟨?_,⟨polyCircuit P,polyCircuit_size P,fun f => iff_of_eq (congrArg (· = true) (polyCircuit_eval _ _))⟩,?_⟩
  · let e : TruthTable n ≃ (Fin (2^n) → Bool) :=
      Equiv.arrowCongr (finPowEquivBits n).symm (Equiv.refl Bool)
    have h := reed_muller_min_weight P hne
    unfold weight at h
    rw [← Equiv.sum_comp e] at h
    change 2^(2^n) ≤ 2^D * ∑ f : TruthTable n,
      if evalPoly P (packTruthTable f) then 1 else 0 at h
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at h
    unfold IsLarge
    rw [one_mul, Fintype.card_congr e]
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    convert h using 3
    congr 1
  · intro f hf
    simp [vanish f hf]

end ReedMuller

section Small
/-- Packed truth tables in little-endian order (input x is the low bit). -/
abbrev Byte3 := Fin 256
def P3_anf (f : Byte3) : Bool :=
  let t := f.val.testBit
  let a := xor (t 0) (t 1)
  let b := xor (t 0) (t 2)
  let c := xor (t 0) (t 4)
  let d := xor (xor a (t 2)) (t 3)
  let e := xor (xor a (t 4)) (t 5)
  let g := xor (xor b (t 4)) (t 6)
  let h := xor (xor d (xor (t 4) (t 5))) (xor (t 6) (t 7))
  (h && ((a && b) ^^ (a && c) ^^ (b && c))) ^^ (d && e && g) ^^
    (d && e && (b ^^ c)) ^^ (d && g && (a ^^ c)) ^^ (e && g && (a ^^ b))

abbrev Row := Bool × Bool

/-- The two rows are the outer binary gate's truth table. The four selectors
are the inner gate's outputs on the four ordered pairs. -/
def twoGates (a b c d : Row) : Prop :=
  ∃ u v : Row, (∃ i : Bool, (if i then u else v) = a) ∧
    (∃ j : Bool, (if j then u else v) = b) ∧ (∃ k : Bool, (if k then u else v) = c) ∧
    (∃ l : Bool, (if l then u else v) = d)

def fits (a b c d : Row) : Bool :=
  let ok := fun x => (b == a || b == x) && (c == a || c == x) && (d == a || d == x)
  ok b || ok c || ok d

lemma fits_iff (a b c d : Row) : fits a b c d = true ↔ twoGates a b c d := by
  have aux (a b c d : Row) : twoGates a b c d ↔
      ∃ u v : Row, (a = u ∨ a = v) ∧ (b = u ∨ b = v) ∧ (c = u ∨ c = v) ∧ (d = u ∨ d = v) := by
    unfold twoGates
    apply exists_congr; intro u
    apply exists_congr; intro v
    simp only [Bool.exists_bool, Bool.false_eq_true, ↓reduceIte]
    grind
  rw [aux]
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨a,b,.inl rfl,by grind⟩
    · exact ⟨a,c,.inl rfl,by grind⟩
    · exact ⟨a,d,.inl rfl,by grind⟩
  · grind

def pairRow (f : Byte3) (i j : ℕ) : Row := (f.val.testBit i,f.val.testBit j)

def rowSplits (R : Row → Row → Row → Row → Prop) (f : Byte3) :=
  let t := pairRow f
  R (t 0 1) (t 2 3) (t 4 5) (t 6 7) ∨ R (t 0 2) (t 1 3) (t 4 6) (t 5 7) ∨
  R (t 0 4) (t 1 5) (t 2 6) (t 3 7)

def B2Size3Le2 := rowSplits twoGates

def fits3 (f : Byte3) : Bool :=
  let t := pairRow f
  fits (t 0 1) (t 2 3) (t 4 5) (t 6 7) || fits (t 0 2) (t 1 3) (t 4 6) (t 5 7) ||
  fits (t 0 4) (t 1 5) (t 2 6) (t 3 7)

theorem exact_deg3_hypersurface_b2_size_le_2_n3 (f : Byte3) :
    P3_anf f = false ↔ B2Size3Le2 f := by
  have h : ∀ f : Byte3, P3_anf f = false ↔ fits3 f = true := by decide +kernel
  rw [h]
  simp only [fits3,Bool.or_eq_true,fits_iff,B2Size3Le2,rowSplits,or_assoc]

theorem P3_exact_weight : (Finset.univ.filter fun f => P3_anf f = true).card = 104 := by
  decide +kernel

end Small
end RhoFloor.Frontier.Track54
