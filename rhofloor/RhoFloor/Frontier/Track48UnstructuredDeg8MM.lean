module

public import RhoFloor.Frontier.Track48SquareFreeQIdeal

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track48

open scoped BigOperators Matrix
open Module Submodule AlternatingMap
open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track30 RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36 RhoFloor.Frontier.Track39 RhoFloor.Frontier.Track42
open RhoFloor.Frontier.Track44

noncomputable section

local notation "F" => ZMod 2
local notation "dim" => Module.finrank F
variable {E : Type*} [AddCommGroup E] [Module F E]
variable [FiniteDimensional F E]

/- We lift the two kinds of generators of the homogeneous relation module
to exact Boolean identities. The diagonal lift includes a lower-degree tail. -/

variable {r n p k : ℕ}
def onSpace (W : Submodule F E) (p : ℕ) (f : E → F) :=
  IsDegLe p (fun w : W => f w.val)

def prodSum {n : ℕ} (A B : Fin n → E → F) : E → F :=
  fun x => ∑ i, A i x * B i x

omit [FiniteDimensional F E] in
private lemma on_mono {W V : Submodule F E} {p : ℕ} {f : E → F}
    (h : V ≤ W) (hf : onSpace W p f) : onSpace V p f :=
  isDegLe_comp_add (Submodule.inclusion h) (fun _ _ => rfl) hf

omit [FiniteDimensional F E] in
private lemma lower {p : ℕ} {f : E → F} (h : IsDegLe (p+1) f)
    (hz : topFormOn _ _ h = 0) : IsDegLe p f := by
  intro v x
  rw [f2DerivIter_base_indep h]
  exact congrArg (fun A : AltFormOn E (p+1) => A v) hz

omit [FiniteDimensional F E] in
private lemma lift_cut {p : ℕ} {f : E → F} {W : Submodule F E} (h : onSpace W (p+1) f)
    {r : ℕ} (hr : sliceRank (topFormOn (p+1) _ h) ≤ r) :
    ∃ K : Submodule F E, K ≤ W ∧ dim W - dim K ≤ r ∧ onSpace K p f := by
  obtain ⟨U,hU,hu⟩ := sliceRank_spec (by omega) (topFormOn (p+1) _ h)
  let K := U.map W.subtype
  let e := Submodule.equivMapOfInjective W.subtype W.subtype_injective U
  have hk : K ≤ W := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨K,hk,by rw [← e.finrank_eq]; omega,lower (on_mono hk h) ?_⟩
  ext v
  have hv := congrArg (fun a : AltFormOn U (p+1) => a (e.symm ∘ v)) hu
  change f2DerivIter v (fun w : K => f (K.subtype w)) 0 = 0
  rw [f2DerivIter_comp_linear,_root_.map_zero]
  change f2DerivIter (fun i => (e.symm (v i)).val) (fun w : W => f (W.subtype w)) 0 = 0 at hv
  rw [f2DerivIter_comp_linear,_root_.map_zero] at hv
  have hh : ∀ i, W.subtype (e.symm (v i)).val = K.subtype (v i) := fun i =>
    congrArg Subtype.val (e.apply_symm_apply (v i))
  simp_rw [hh] at hv
  exact hv

def pair48 (q : Fin r → E → F) (I : QSet r 2) (x : E) := ∏ i ∈ I.val, q i x

def sum48 (q : Fin r → E → F) (a : QSet r 2 → E → F) (x : E) :=
  ∑ I, a I x * pair48 q I x

def qForm (q : Fin r → E → F) (hq : ∀ i, IsDegLe 2 (q i)) (i : Fin r) :=
  altFormToAlt2 (topFormOn 2 _ (hq i))

omit [FiniteDimensional F E] [Module F E] in
lemma degPair48 {q : Fin r → E → F} (hq : ∀ i, IsDegLe 2 (q i)) (I : QSet r 2) :
    IsDegLe 4 (pair48 q I) := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp I.property
  have hh : pair48 q I = q i * q j := by ext; simp [pair48,he,hij]
  rw [hh]
  exact isDegLe_mul (hq i) (hq j)

omit [FiniteDimensional F E] [Module F E] in
private lemma degSum48 {q : Fin r → E → F} (hq : ∀ i, IsDegLe 2 (q i))
    {a : QSet r 2 → E → F} (ha : ∀ i, IsDegLe p (a i)) : IsDegLe (p+4) (sum48 q a) :=
  isDegLe_sum _ _ (fun i _ => isDegLe_mul (ha i) (degPair48 hq i))

section Coordinates
variable {N : ℕ}

local notation "X" => (Fin N → F)

private def symbol48 (f : X → F) (h : IsDegLe k f) := toExtAlg (topFormOn _ _ h)

private lemma sym_add {f g : X → F} (hf : IsDegLe k f) (hg : IsDegLe k g) :
    symbol48 (f+g) (isDegLe_add hf hg) = symbol48 f hf + symbol48 g hg := by
  unfold symbol48
  rw [← toExtAlg_add]
  congr 1
  ext v
  rw [topFormOn_apply,f2DerivIter_add]; rfl

private lemma sym_mul {f g : X → F} (hf : IsDegLe k f) (hg : IsDegLe p g) :
    symbol48 (fun x => f x * g x) (isDegLe_mul hf hg) = symbol48 f hf * symbol48 g hg := by
  unfold symbol48
  rw [← toExtAlg_wedgeAlt]
  congr 1
  ext v
  exact f2DerivIter_mul_eq_wedgeAlt hf hg v 0

private lemma sym_zero {f : X → F} (hf : IsDegLe k f) {d : ℕ} (hd : d < k)
    (h : IsDegLe d f) : symbol48 f hf = 0 := by
  have he : topFormOn _ _ hf = 0 := AlternatingMap.ext fun v =>
    f2DerivIter_eq_zero_of_isDegLe_lt h hd v 0
  unfold symbol48; rw [he]; ext; simp [toExtAlg]

private lemma sym_vanish {f : X → F} (hf : IsDegLe k f) (hz : symbol48 f hf = 0) :
    topFormOn _ _ hf = 0 := by
  have h := congrArg (ofExtAlg k) hz
  unfold symbol48 at h
  rw [ofExtAlg_toExtAlg] at h
  simpa [ofExtAlg] using h

private lemma pair_symbol {q : Fin r → X → F} (hq : ∀ i, IsDegLe 2 (q i)) (I : QSet r 2) :
    symbol48 _ (degPair48 hq I) = ∏ i ∈ I.val, quadSymbol (qForm q hq) i := by
  obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp I.property
  have hh : pair48 q I = q i * q j := by ext; simp [pair48,he,hij]
  have aux (f : X → F) (hf : IsDegLe 4 f) (h : f = q i * q j) :
      symbol48 f hf = symbol48 _ (hq i) * symbol48 _ (hq j) := by
    subst f; exact sym_mul (hq i) (hq j)
  rw [aux _ _ hh,he]
  simp [quadSymbol,qForm,form2_ext,hij,symbol48]

private lemma syz48 {q : Fin r → X → F} (hq : ∀ i, IsDegLe 2 (q i))
    {a : QSet r 2 → X → F} (ha : ∀ I, IsDegLe p (a I))
    (hd : IsDegLe (p+3) (sum48 q a)) :
    qfoldWedge (quadSymbol (qForm q hq)) (fun I => symbol48 _ (ha I)) = 0 := by
  have he : ∑ I, wedgeAlt (topFormOn _ _ (ha I)) (topFormOn _ _ (degPair48 hq I)) = 0 := by
    ext v
    have hh := hd v 0
    unfold sum48 at hh
    rw [f2DerivIter_sum] at hh
    rw [altFormOn_sum_apply]
    change _ = (0 : F)
    rw [← hh]
    exact Finset.sum_congr rfl fun i _ => (f2DerivIter_mul_eq_wedgeAlt (ha i) (degPair48 hq i) v 0).symm
  have hh := congrArg toExtAlg he
  rw [toExtAlg_sum,show toExtAlg (0 : AltFormOn X (p+4)) = 0 by ext; simp [toExtAlg]] at hh
  rw [← hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toExtAlg_wedgeAlt,← pair_symbol hq]; rfl

private def Lifts48 (q : Fin r → X → F) (k : ℕ) (C : QSet r 2 → ExtAlg N) : Prop :=
  ∃ a : QSet r 2 → X → F, ∃ h : ∀ i, IsDegLe k (a i),
    (∀ i, symbol48 _ (h i) = C i) ∧ ∀ x, sum48 q a x = 0

private lemma lift_zero (q : Fin r → X → F) (k : ℕ) : Lifts48 q k 0 := by
  refine ⟨0,fun i => isDegLe_const _ _,?_,by simp [sum48]⟩
  intro i; unfold symbol48
  have ht : ∀ (h : IsDegLe k (0 : X → F)), topFormOn _ _ h = 0 := by
    intro h
    have e : (0 : X → F) = 0 + 0 := by simp
    ext v
    have h0 := congrArg (fun f => f2DerivIter v f 0) e
    simp only [f2DerivIter_add,Pi.add_apply,zmod2_add_self] at h0
    exact h0
  change toExtAlg (topFormOn k (0 : X → F) _) = 0
  rw [ht]; ext; simp [toExtAlg]

private lemma lift_add {q : Fin r → X → F} {A B : QSet r 2 → ExtAlg N}
    (ha : Lifts48 q k A) (hb : Lifts48 q k B) : Lifts48 q k (A+B) := by
  obtain ⟨a,da,ea,h⟩ := ha
  obtain ⟨b,db,eb,h'⟩ := hb
  refine ⟨fun i => a i + b i,fun i => isDegLe_add (da i) (db i),fun i => ?_,fun x => ?_⟩
  · rw [sym_add (da i) (db i),ea,eb]; rfl
  · simpa only [sum48,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_zero] using
      congrArg₂ (· + ·) (h x) (h' x)

private lemma lift_single {f : X → F} (hf : IsDegLe k f) (I : QSet r 2) :
    ∃ h : ∀ J, IsDegLe k ((Pi.single I f : QSet r 2 → X → F) J),
      ∀ J, symbol48 _ (h J) = (Pi.single I (symbol48 f hf) : QSet r 2 → ExtAlg N) J := by
  have hd (J) : IsDegLe k ((Pi.single I f : QSet r 2 → X → F) J) := by
    by_cases e : J = I
    · simpa [e]
    rw [Pi.single_eq_of_ne e]; exact isDegLe_const _ _
  refine ⟨hd,fun J => ?_⟩
  by_cases e : J = I
  · subst J; simp
  have hz (g : X → F) (hg : IsDegLe k g) (he : g = 0) : symbol48 g hg = 0 := by
    subst g
    unfold symbol48
    have ht : topFormOn _ _ hg = 0 := by
      ext v
      have hh := f2DerivIter_add v (0 : X → F) 0
      rw [zero_add,mod2_add_self] at hh
      exact congrFun hh 0
    rw [ht]; ext; simp [toExtAlg]
  have he : (Pi.single I (symbol48 f hf) : QSet r 2 → ExtAlg N) J = 0 := Pi.single_eq_of_ne e _
  rw [he]; exact hz _ _ (Pi.single_eq_of_ne e _)

private lemma alpha_lift
    {α : ExtAlg N} (hα : ExtAlg.IsHomog k α) :
    ∃ f : X → F, ∃ hf : IsDegLe k f, symbol48 f hf = α := by
  obtain ⟨f,hf,he⟩ := exists_isDegLe_with_topFormOn k (ofExtAlg k α)
  exact ⟨f,hf,by unfold symbol48; rw [he,toExtAlg_ofExtAlg hα]⟩

omit [AddCommGroup E] [FiniteDimensional F E] [Module F E] in
private lemma sum_single48 (q : Fin r → E → F) (I : QSet r 2) (f : E → F) (x : E) :
    sum48 q (Pi.single I f) x = f x * pair48 q I x := by
  unfold sum48
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ _),Pi.single_eq_same]
  intro J _ hJ
  simp [Pi.single_eq_of_ne hJ]

private lemma lift_triv {q : Fin r → X → F} (hq : ∀ i, IsDegLe 2 (q i))
    {C : QSet r 2 → ExtAlg N} (h : C ∈ trivQFoldSubmodule 2 p (quadSymbol (qForm q hq))) :
    Lifts48 q p C := by
  by_cases hp : p < 2
  · simp only [trivQFoldSubmodule,hp,↓reduceIte,Submodule.mem_bot] at h
    rw [h]; exact lift_zero _ _
  obtain ⟨k,rfl⟩ : ∃ k, p = k+2 := ⟨p-2,by omega⟩
  simp only [trivQFoldSubmodule,hp,↓reduceIte,Nat.add_sub_cancel] at h
  have eq (i) : quadSymbol (qForm q hq) i = symbol48 _ (hq i) := by
    simp [quadSymbol,qForm,form2_ext,symbol48]
  refine Submodule.span_induction ?_ (lift_zero _ _) (fun _ _ _ _ => lift_add) ?_ h
  · rintro _ (⟨I,i,hi,α,hα,rfl⟩ | ⟨J,hJ,u,v,hu,hv,α,hα,rfl⟩)
    · obtain ⟨f,hf,ef⟩ := alpha_lift hα
      have df := isDegLe_mono (show k ≤ k+2 by omega) hf
      have dg := isDegLe_add (isDegLe_mul hf (hq i)) df
      obtain ⟨hd,he⟩ := lift_single dg I
      refine ⟨_,hd,fun a => ?_,fun x => ?_⟩
      · rw [he,sym_add (isDegLe_mul hf (hq i)) df,sym_mul hf (hq i),
          sym_zero df (show k < k+2 by omega) hf,add_zero,ef,eq]
      · rw [sum_single48,Pi.add_apply]
        unfold pair48
        rw [← Finset.mul_prod_erase I.val (fun j => q j x) hi]
        rcases zmod2_eq_zero_or_one (q i x) with h0|h0 <;> simp [h0,zmod2_add_self]
    · obtain ⟨f,hf,ef⟩ := alpha_lift hα
      let I (i) (hi : i ∈ J) : QSet r 2 := ⟨J.erase i,by rw [Finset.card_erase_of_mem hi,hJ]⟩
      let a (i) (hi : i ∈ J) : QSet r 2 → X → F := Pi.single (I i hi) (f*q i)
      have hh (i) (hi : i ∈ J) : ∃ d : ∀ t, IsDegLe (k+2) (a i hi t),
          ∀ t, symbol48 _ (d t) =
            (Pi.single (I i hi) (α * quadSymbol (qForm q hq) i) : QSet r 2 → ExtAlg N) t := by
        obtain ⟨d,e⟩ := lift_single (isDegLe_mul hf (hq i)) (I i hi)
        refine ⟨d,fun t => ?_⟩
        refine (e t).trans ?_
        rw [sym_mul hf (hq i),ef,eq]
      obtain ⟨du,eu⟩ := hh u hu
      obtain ⟨dv,ev⟩ := hh v hv
      refine ⟨fun t => a u hu t + a v hv t,fun t => isDegLe_add (du t) (dv t),fun t => ?_,fun x => ?_⟩
      · rw [sym_add (du t) (dv t),eu,ev]; rfl
      · have one (i) (hi : i ∈ J) : sum48 q (a i hi) x = f x * ∏ j ∈ J, q j x := by
          unfold a
          rw [sum_single48,Pi.mul_apply,mul_assoc]
          exact congrArg (f x * ·) (Finset.mul_prod_erase J (fun j => q j x) hi)
        simp only [sum48,Pi.add_apply,add_mul,Finset.sum_add_distrib]
        exact (congrArg₂ (· + ·) (one u hu) (one v hv)).trans (zmod2_add_self _)
  · intro c a _ ha
    rcases zmod2_eq_zero_or_one c with rfl|rfl
    · rw [zero_smul]; exact lift_zero _ _
    · rwa [one_smul]

private lemma straight {q : Fin r → X → F} (hq : ∀ i, IsDegLe 2 (q i))
    (hr : RegularQ (qForm q hq) (2*(2+p-1)*r+2))
    {a : QSet r 2 → X → F} (ha : ∀ i, IsDegLe p (a i))
    (hd : IsDegLe (p+3) (sum48 q a)) :
    ∃ b : QSet r 2 → X → F, ∃ hb : ∀ i, IsDegLe p (b i), (∀ i, topFormOn _ _ (isDegLe_add (ha i)
      (hb i)) = 0) ∧ sum48 q b = 0 := by
  have ht := exterior_qfold_koszul_rigidity_ext_fin (2+p) (q:=2) (m:=p) (by decide)
    le_rfl (qForm q hq) hr _ (fun _ => toExtAlg_isHomog _) (syz48 hq ha hd)
  obtain ⟨b,hb,he,hz⟩ := lift_triv hq ht
  refine ⟨b,hb,fun i => sym_vanish _ ?_,funext hz⟩
  rw [sym_add (ha i) (hb i),he]; exact mod2_add_self _

end Coordinates

section Transport

variable {Y : Type*} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

omit [FiniteDimensional F E] [FiniteDimensional F Y] in
private lemma regular_equiv {Q : Fin r → Alt2FormOn E} (h : RegularQ Q k) (e : E ≃ₗ[F] Y) :
    RegularQ (fun i => pullAlt2 e.symm.toLinearMap (Q i)) k := by
  intro c hc
  let eDual : (E →ₗ[F] F) ≃ₗ[F] (Y →ₗ[F] F) :=
    { toFun := fun φ => φ.comp e.symm.toLinearMap
      invFun := fun ψ => ψ.comp e.toLinearMap
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
      left_inv := fun φ => LinearMap.ext fun x => by simp
      right_inv := fun ψ => LinearMap.ext fun y => by simp }
  have hrg : (LinearMap.range (∑ i, c i • (Q i).bilin)).map eDual.toLinearMap =
      LinearMap.range (∑ i, c i • (pullAlt2 e.symm.toLinearMap (Q i)).bilin) := by
    ext ψ; simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, LinearMap.ext fun y => by simp [eDual, pullAlt2]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(∑ i, c i • (Q i).bilin) (e.symm x), ⟨e.symm x, rfl⟩,
        LinearMap.ext fun y => by simp [eDual, pullAlt2]⟩
  rw [← hrg,eDual.finrank_map_eq]; exact h c hc

omit [FiniteDimensional F Y] in
private lemma regular_map {q : Fin r → E → F} {hq : ∀ i, IsDegLe 2 (q i)}
    (h : RegularQ (qForm q hq) k) (L : Y →ₗ[F] E) (hi : Function.Injective L)
    (hd : p + 2*(dim E - dim Y) ≤ k) :
    RegularQ (qForm (fun i => q i ∘ L)
      (fun i => isDegLe_comp_add L L.map_add (hq i))) p := by
  let e := LinearEquiv.ofInjective L hi
  rw [e.finrank_eq] at hd
  have ht := regular_equiv (h.restrict _ hd) e.symm
  intro c hc
  refine (ht c hc).trans (le_of_eq ?_)
  apply congrArg (fun B : Y →ₗ[F] Y →ₗ[F] F => dim (LinearMap.range B))
  ext x y
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change c i • f2DerivIter ![L x,L y] (q i) 0 = c i • f2DerivIter ![x,y] (q i ∘ L) 0
  change _ = c i • f2DerivIter ![x,y] (fun z => q i (L z)) 0
  rw [f2DerivIter_comp_linear,_root_.map_zero]
  congr 2
  funext j; fin_cases j <;> rfl

def res48 (q : Fin r → E → F) (W : Submodule F E) (i : Fin r) (x : W) := q i x.val

def PairRep (W : Submodule F E) (q : Fin r → E → F) (p : ℕ) (f : E → F) : Prop :=
  ∃ a : QSet r 2 → W → F, (∀ i, IsDegLe p (a i)) ∧ ∀ x : W, f x.val = sum48 (res48 q W) a x

variable {q : Fin r → E → F} {W V : Submodule F E} {f g : E → F}

omit [FiniteDimensional F E] in
lemma PairRep.mono (h : PairRep W q p f) (hv : V ≤ W) : PairRep V q p f := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨fun i => a i ∘ inclusion hv,fun i => isDegLe_comp_add (inclusion hv)
    (fun _ _ => rfl) (ha i),fun x => he (inclusion hv x)⟩

omit [FiniteDimensional F E] in
lemma PairRep.add (h : PairRep W q p f) (h' : PairRep W q p g) : PairRep W q p (f+g) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := h'
  exact ⟨a+b,fun i => isDegLe_add (ha i) (hb i),fun x => by
    simp only [Pi.add_apply,he x,hb' x,sum48,add_mul,Finset.sum_add_distrib]⟩

omit [FiniteDimensional F E] in
private lemma rep_zero (W : Submodule F E) (q : Fin r → E → F) (p : ℕ) : PairRep W q p 0 :=
  ⟨0,fun _ => isDegLe_const _ _,by simp [sum48]⟩

omit [FiniteDimensional F E] in
private lemma rep_mul (h : PairRep W q 0 f) (hg : onSpace W p g) : PairRep W q p (f*g) := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨fun i x => g x.val * a i x,fun i => isDegLe_mul hg (ha i),fun x => ?_⟩
  simp only [Pi.mul_apply,he x,sum48,mul_comm _ (g x.val),Finset.mul_sum,mul_assoc]

omit [FiniteDimensional F E] in
private lemma rep_congr (h : PairRep W q p f) (he : ∀ x : W, g x.val = f x.val) :
    PairRep W q p g := by
  obtain ⟨a,ha,hh⟩ := h
  exact ⟨a,ha,fun x => (he x).trans (hh x)⟩

def HighPool (W : Submodule F E) (q : Fin r → E → F) (k : ℕ) :=
  ∃ hq : ∀ i, onSpace W 2 (q i), RegularQ (qForm (res48 q W) hq) k

lemma HighPool.mono (h : HighPool W q k) (hv : V ≤ W) (hd : p + 2*(dim W-dim V) ≤ k) :
    HighPool V q p := by
  obtain ⟨hq,hr⟩ := h
  exact ⟨fun i => on_mono hv (hq i),regular_map hr (inclusion hv) (inclusion_injective hv) hd⟩

private lemma rep_straight (h : PairRep W q p f) (hr : HighPool W q (2*(2+p-1)*r+2))
    (hd : onSpace W (p+3) f) : ∃ a : QSet r 2 → W → F, ∃ _ha : ∀ i, IsDegLe p (a i),
    (∀ x : W, f x.val = sum48 (res48 q W) a x) ∧
    (∀ i, ∀ v : Fin p → W, f2DerivIter v (a i) 0 = 0) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨hq,hr⟩ := hr
  let e := (Module.finBasis F W).equivFun
  let L := e.symm.toLinearMap
  have hl := regular_map hr L e.symm.injective
    (p:=2*(2+p-1)*r+2) (by rw [e.finrank_eq]; simp)
  have hsum : sum48 (fun i => res48 q W i ∘ L) (fun i => a i ∘ L) =
      fun x => f (L x).val := funext fun x => (he (L x)).symm
  obtain ⟨b,hb,hz,hb'⟩ := straight _ hl (a:=fun i => a i ∘ L)
    (fun i => isDegLe_comp_add L L.map_add (ha i))
    (by rw [hsum]; exact isDegLe_comp_add L L.map_add hd)
  let d := fun i => (a i ∘ L) + b i
  refine ⟨fun i => d i ∘ e.toLinearMap,fun i => isDegLe_comp_add e.toLinearMap e.map_add
    (isDegLe_add (isDegLe_comp_add L L.map_add (ha i)) (hb i)),fun x => ?_,fun i v => ?_⟩
  · have hs := congrFun hb' (e x)
    simp only [sum48,Pi.zero_apply,L,Function.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,pair48] at hs
    simp only [he x,sum48,d,Function.comp_apply,Pi.add_apply,add_mul,Finset.sum_add_distrib,L,
      LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,pair48,hs,add_zero]
  · change f2DerivIter v (fun x => d i (e.toLinearMap x)) 0 = 0
    rw [f2DerivIter_comp_linear,_root_.map_zero]
    exact congrArg (fun A : AltFormOn _ p => A (fun j => e (v j))) (hz i)

lemma PairRep.drop (h : PairRep W q (p+1) f) (hr : HighPool W q (2*(2+(p+1)-1)*r+2))
    (hd : onSpace W (p+4) f) : PairRep W q p f := by
  obtain ⟨a,ha,he,hz⟩ := rep_straight h hr hd
  exact ⟨a,fun i => lower (ha i) (AlternatingMap.ext (hz i)),he⟩

lemma PairRep.vanish (h : PairRep W q 0 f) (hr : HighPool W q (2*r+2))
    (hd : onSpace W 3 f) (x : W) : f x.val = 0 := by
  obtain ⟨a,ha,he,hz⟩ := rep_straight h hr hd
  rw [he]; refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _
  exact (f2DerivIter_base_indep (ha i) Fin.elim0 x).trans (hz i _)

end Transport

private def doubleSpace (Q : Fin r → AltFormOn E 2) : Submodule F (AltFormOn E 5) :=
  span F {f | ∃ i j, ∃ (H : AltFormOn E 1), f = wedgeAlt (Q i) (wedgeAlt (Q j) H)}

omit [FiniteDimensional F E] in
private lemma kill1 (A : AltFormOn E 2) (x : E) (B : AltFormOn E 2)
    (w : Fin 3 → E) (h : ∀ j, A ![x,w j] = 0) :
    wedgeAlt (A.curryLeft x) B w = 0 := by
  rw [wedgeAlt_apply]
  refine Finset.sum_eq_zero fun S _ => mul_eq_zero_of_left ?_ _
  let f := S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2
  change A (Matrix.vecCons x (fun i => w (f i))) = 0
  rw [show (fun i => w (f i)) = ![w (f 0)] by funext i; fin_cases i; rfl]
  exact h _

private lemma cut23_mod (A : AltFormOn E 2) (B : AltFormOn E 3) (x y : E) (w : Fin 3 → E)
    (ha : ∀ i, A ![x,w i] = 0) (hb : ∀ i, A ![y,w i] = 0) :
    wedgeAlt A B (Matrix.vecCons x (Matrix.vecCons y w)) = A ![x,y] * B w +
      wedgeAlt A ((B.curryLeft x).curryLeft y) w := by
  have h₁ := wedge_deriv A B x (Matrix.vecCons y w)
  change _ = wedgeAlt (A.curryLeft x) B (Matrix.vecCons y w) + _ at h₁
  rw [h₁, wedge_deriv (A.curryLeft x) B, wedge_deriv A (B.curryLeft x)]
  have hz₁ := kill1 A x (B.curryLeft y) w ha
  have hz₂ := kill1 A y (B.curryLeft x) w hb
  change wedgeAlt ((A.curryLeft x).curryLeft y) B (w ∘ finCongr (Nat.zero_add 3)) +
    wedgeAlt (A.curryLeft x) (B.curryLeft y) w +
    (wedgeAlt (A.curryLeft y) (B.curryLeft x) w + wedgeAlt A ((B.curryLeft x).curryLeft y) w) = _
  rw [hz₁,hz₂,add_zero,zero_add (_ : F),wedge_const]
  rfl

private def poolCuts (Q : Fin r → AltFormOn E 2) (x y : E) (p : Fin r × Fin 2) : E →ₗ[F] F :=
  (altFormToAlt2 (Q p.1)).bilin (![x,y] p.2)

private lemma double_mod (Q : Fin r → AltFormOn E 2) (x y : E)
    {f : AltFormOn E 5} (hf : f ∈ doubleSpace Q) :
    ∃ L : Fin r → AltFormOn E 1, ∀ w : Fin 3 → E, (∀ p j, poolCuts Q x y p (w j) = 0) →
      f (Matrix.vecCons x (Matrix.vecCons y w)) = ∑ i, wedgeAlt (Q i) (L i) w := by
  unfold doubleSpace at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i,j,H,rfl⟩
    let A := Q i
    let B := Q j
    let D := wedgeAlt B H
    let U := (D.curryLeft x).curryLeft y
    let V := A ![x,y] • H
    refine ⟨Pi.single i U + Pi.single j V, fun w hw => ?_⟩
    have single (a : Fin r) (l : AltFormOn E 1) :
        ∑ t, wedgeAlt (Q t) ((Pi.single a l : Fin r → AltFormOn E 1) t) w = wedgeAlt (Q a) l w := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),Pi.single_eq_same]
      intro t _ hn
      rw [Pi.single_eq_of_ne hn,wedgeAlt_apply]; simp
    change wedgeAlt A D _ = _
    rw [cut23_mod A D x y w (hw (i,0)) (hw (i,1))]
    simp only [Pi.add_apply,wedgeAlt_add_right,add_apply,Finset.sum_add_distrib,single,V,
      wedgeAlt_smul_right,smul_apply,smul_eq_mul]
    exact add_comm _ _
  · refine ⟨0,fun w _ => Eq.symm (Finset.sum_eq_zero fun i _ => ?_)⟩
    change wedgeAlt (Q i) (0 : AltFormOn E 1) w = 0
    rw [wedgeAlt_apply (q:=1)]; simp
  · rintro a b _ _ ⟨L,hL⟩ ⟨M,hM⟩
    exact ⟨L+M,fun w hw => by
      simp only [add_apply,hL w hw,hM w hw,Pi.add_apply,wedgeAlt_add_right,Finset.sum_add_distrib]⟩
  · rintro c a _ ⟨L,hL⟩
    exact ⟨c • L,fun w hw => by
      simp only [smul_apply,hL w hw,Pi.smul_apply,wedgeAlt_smul_right,Finset.smul_sum]⟩

private lemma pair_mod_bound (Q : Fin r → AltFormOn E 2)
    (A : Fin n → AltFormOn E 2) (B : Fin n → AltFormOn E 3) (h : ∑ i, wedgeAlt (A i) (B i) ∈ doubleSpace Q)
    (v : Fin 2 → E) :
    sliceRank (combine B (fun i => A i v)) ≤ 6*n + 4*r := by
  obtain ⟨L,hL⟩ := double_mod Q (v 0) (v 1) h
  have he (i) : ∃ l : E →ₗ[F] F, ∀ x, L i ![x] = l x := by
    obtain ⟨g,hg,hg'⟩ := exists_isDegLe_with_topFormOn _ (L i)
    obtain ⟨l,c,hc⟩ := (isDegLe_one_iff_affine _).mp hg
    have eq : g = fun x => l x + c := funext hc
    subst g
    rw [← hg',topFormOn_one_eq_linear]
    exact ⟨l,fun _ => rfl⟩
  choose l hl using he
  let cuts := Sum.elim (fun p : Fin n × Fin 3 => pairCuts (A p.1) (B p.1) (v 0) (v 1) p.2)
    (Sum.elim (poolCuts Q (v 0) (v 1)) l)
  obtain ⟨W,hW,hw⟩ := common_cuts cuts
  refine sliceRank_le ⟨W,by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hW; omega,?_⟩
  ext t
  let w := W.subtype ∘ t
  have hh := hL w (fun p j => hw (.inr (.inl p)) (t j))
  have hz : ∀ i, wedgeAlt (Q i) (L i) w = 0 := by
    intro i
    rw [wedgeAlt_apply]
    refine Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _ ?_
    let e := S.valᶜ.orderEmbOfFin
      (card_compl_of_card_eq (p:=2) (q:=1) (Finset.mem_powersetCard.mp S.property).2)
    change L i (fun j => w (e j)) = 0
    rw [show (fun j => w (e j)) = ![w (e 0)] by funext j; fin_cases j; rfl,hl]
    exact hw (.inr (.inr i)) (t (e 0))
  rw [Finset.sum_eq_zero (fun i _ => hz i),altFormOn_sum_apply] at hh
  change combine B (fun i => A i v) w = 0
  rw [combine_apply,← hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := cut23_eval (A i) (B i) (v 0) (v 1) w
    (fun j => hw (.inl (i,0)) (t j)) (fun j => hw (.inl (i,1)) (t j)) (fun j => hw (.inl (i,2)) (t j))
  rw [show ![v 0,v 1] = v by funext j; fin_cases j <;> rfl] at hv
  exact hv.symm


omit [FiniteDimensional F E] in
private lemma syzygy2 (A B : Fin n → E → F) (hA : ∀ i, IsDegLe 2 (A i))
    (hB : ∀ i, IsDegLe 3 (B i)) (q : Fin r → E → F) (hq : ∀ i, IsDegLe 2 (q i))
    (a : QSet r 2 → E → F) (ha : ∀ i, IsDegLe 1 (a i))
    (h : IsDegLe 4 (prodSum A B + sum48 q a)) :
    ∑ i, wedgeAlt (topFormOn 2 _ (hA i)) (topFormOn 3 _ (hB i)) ∈
      doubleSpace (fun i => topFormOn 2 _ (hq i)) := by
  have aux (I : QSet r 2) : ∃ t ∈ doubleSpace (fun i => topFormOn 2 _ (hq i)),
      ∀ v, f2DerivIter v (fun x => a I x * pair48 q I x) 0 = t v := by
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp I.property
    refine ⟨wedgeAlt (topFormOn 2 _ (hq i)) (wedgeAlt (topFormOn 2 _ (hq j))
      (topFormOn _ _ (ha I))),subset_span ⟨i,j,_,rfl⟩,fun v => ?_⟩
    rw [show (fun x => a I x * pair48 q I x) = (fun x => q i x * (q j x * a I x)) by
      funext x; simp [pair48,he,hij]; ring]
    have htop : topFormOn _ _ (isDegLe_mul (hq j) (ha I)) =
        wedgeAlt (topFormOn 2 _ (hq j)) (topFormOn _ _ (ha I)) :=
      AlternatingMap.ext fun w => f2DerivIter_mul_eq_wedgeAlt (hq j) (ha I) w 0
    rw [← htop]
    exact f2DerivIter_mul_eq_wedgeAlt (hq i) (isDegLe_mul (hq j) (ha I)) v 0
  choose t ht he using aux
  suffices ∑ i, wedgeAlt (topFormOn 2 _ (hA i)) (topFormOn 3 _ (hB i)) = ∑ I, t I from
    this.symm ▸ Submodule.sum_mem _ (fun I _ => ht I)
  ext v
  have hh := h v 0
  unfold prodSum sum48 at hh
  rw [f2DerivIter_add,Pi.add_apply,f2DerivIter_sum,f2DerivIter_sum] at hh
  rw [altFormOn_sum_apply,altFormOn_sum_apply]
  have hz : ∀ x y : F, x+y=0 → x=y := by decide
  refine (Finset.sum_congr rfl fun i _ =>
    (f2DerivIter_mul_eq_wedgeAlt (hA i) (hB i) v 0).symm).trans ?_
  exact (hz _ _ hh).trans (Finset.sum_congr rfl fun i _ => he i v)

omit [FiniteDimensional F E] in
private lemma syzygy3 (A B : Fin n → E → F) (hA : ∀ i, IsDegLe 3 (A i))
    (hB : ∀ i, IsDegLe 3 (B i)) (q : Fin r → E → F) (hq : ∀ i, IsDegLe 2 (q i))
    (a : QSet r 2 → E → F) (ha : ∀ i, IsDegLe 2 (a i))
    (h : IsDegLe 5 (prodSum A B + sum48 q a)) :
    ∑ i, wedgeAlt (topFormOn 3 _ (hA i)) (topFormOn 3 _ (hB i)) ∈
      tripleSpace (fun i => topFormOn 2 _ (hq i)) := by
  have aux (I : QSet r 2) : ∃ t ∈ tripleSpace (fun i => topFormOn 2 _ (hq i)),
      ∀ v, f2DerivIter v (fun x => a I x * pair48 q I x) 0 = t v := by
    obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp I.property
    refine ⟨wedgeAlt (topFormOn 2 _ (hq i)) (wedgeAlt (topFormOn 2 _ (hq j))
      (topFormOn _ _ (ha I))),subset_span ⟨i,j,_,rfl⟩,fun v => ?_⟩
    rw [show (fun x => a I x * pair48 q I x) = (fun x => q i x * (q j x * a I x)) by
      funext x; simp [pair48,he,hij]; ring]
    have htop : topFormOn _ _ (isDegLe_mul (hq j) (ha I)) =
        wedgeAlt (topFormOn 2 _ (hq j)) (topFormOn _ _ (ha I)) :=
      AlternatingMap.ext fun w => f2DerivIter_mul_eq_wedgeAlt (hq j) (ha I) w 0
    rw [← htop]
    exact f2DerivIter_mul_eq_wedgeAlt (hq i) (isDegLe_mul (hq j) (ha I)) v 0
  choose t ht he using aux
  suffices ∑ i, wedgeAlt (topFormOn 3 _ (hA i)) (topFormOn 3 _ (hB i)) = ∑ I, t I from
    this.symm ▸ Submodule.sum_mem _ (fun I _ => ht I)
  ext v
  have hh := h v 0
  unfold prodSum sum48 at hh
  rw [f2DerivIter_add,Pi.add_apply,f2DerivIter_sum,f2DerivIter_sum] at hh
  rw [altFormOn_sum_apply,altFormOn_sum_apply]
  have hz : ∀ x y : F, x+y=0 → x=y := by decide
  refine (Finset.sum_congr rfl fun i _ =>
    (f2DerivIter_mul_eq_wedgeAlt (hA i) (hB i) v 0).symm).trans ?_
  exact (hz _ _ hh).trans (Finset.sum_congr rfl fun i _ => he i v)
private def mix {n : ℕ} (a b : Fin n → F) (A B : Fin n → E → F) : E → F :=
  fun x => (∑ i, a i * B i x) + ∑ i, b i * A i x

omit [FiniteDimensional F E] in
private lemma mix_rank {n q : ℕ} (A B : Fin n → E → F)
    (hA : ∀ i, IsDegLe q (A i)) (hB : ∀ i, IsDegLe q (B i))
    (a b : Fin n → F) :
    ∃ h : IsDegLe q (mix a b A B), topFormOn q _ h =
      combine (fun i => topFormOn q _ (hB i)) a + combine (fun i => topFormOn q _ (hA i)) b := by
  refine ⟨isDegLe_add (isDegLe_sum Finset.univ _ (fun i _ => isDegLe_smul (a i) (hB i)))
    (isDegLe_sum Finset.univ _ (fun i _ => isDegLe_smul (b i) (hA i))), ?_⟩
  ext v
  rw [add_apply,combine_apply,combine_apply]
  change f2DerivIter v ((fun x => ∑ i, a i * B i x) + (fun x => ∑ i, b i * A i x)) 0 = _
  rw [f2DerivIter_add,Pi.add_apply,f2DerivIter_sum,f2DerivIter_sum]
  simp only [f2DerivIter_const_mul,topFormOn_apply]

private lemma pivot_coeff {n p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q = 3)
    (A B : Fin (n+1) → E → F) (hA : ∀ i, IsDegLe p (A i)) (hB : ∀ i, IsDegLe q (B i))
    {r₀ : ℕ} (Q : Fin r₀ → E → F) (hQ : ∀ i, IsDegLe 2 (Q i))
    (d : QSet r₀ 2 → E → F) (hd : ∀ i, IsDegLe (p-1) (d i))
    (h : IsDegLe (p+q-1) (prodSum A B + sum48 Q d)) (hn : topFormOn p _ (hA 0) ≠ 0) :
    ∃ (a b : Fin (n+1) → F) (hm : IsDegLe q (mix a b A B)),
      a 0 = 1 ∧ sliceRank (topFormOn q _ hm) ≤ 6*(n+1)+4*r₀ := by
  subst q
  let T := fun i => topFormOn p _ (hA i)
  let U := fun i => topFormOn 3 _ (hB i)
  obtain ⟨v,hv⟩ : ∃ v, T 0 v ≠ 0 := by
    by_contra! hh; exact hn (AlternatingMap.ext hh)
  let a := fun i => T i v
  have ha := (zmod2_eq_zero_or_one (a 0)).resolve_left hv
  by_cases he : p = 3
  · subst p
    let b := fun i => U i v
    obtain ⟨hm,he⟩ := mix_rank A B hA hB a b
    refine ⟨a,b,hm,ha,?_⟩
    rw [he]
    exact deg6_triple_quad_4r_cut_bound _ T U (syzygy3 A B hA hB Q hQ d hd h) v
  · have hp' : p = 2 := by omega
    subst p
    obtain ⟨hm,he⟩ := mix_rank A B (fun i => isDegLe_mono hpq (hA i)) hB a 0
    refine ⟨a,0,hm,ha,?_⟩
    rw [he,_root_.map_zero,add_zero]
    exact pair_mod_bound _ T U (syzygy2 A B hA hB Q hQ d hd h) v

private def twist {n : ℕ} (a : Fin (n+1) → F) (f : E → F)
    (A : Fin (n+1) → E → F) : Fin n → E → F := fun i => A i.succ + a i.succ • f

omit [AddCommGroup E] [Module F E] [FiniteDimensional F E] in
private lemma pivot_identity {n : ℕ} (a b : Fin (n+1) → F) (ha : a 0 = 1)
    (A B : Fin (n+1) → E → F) (x : E) :
    prodSum A B x = mix a b A B x * A 0 x + (∑ i, a i * b i) * A 0 x +
      prodSum (twist a (A 0) A) (twist b (A 0) B) x := by
  have hs : ∀ z : F, z*z=z := by decide
  have hh : ∀ c d f g z : F, (f+c*z)*(g+d*z) =
      f*g + ((c*g + d*f)*z + c*d*z) := by
    intro c d f g z
    calc _ = f*g + ((c*g + d*f)*z + c*d*(z*z)) := by ring
         _ = _ := by rw [hs]
  unfold prodSum mix
  simp only [twist, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => a i * B i x),
    Fin.sum_univ_succ (fun i => b i * A i x), Fin.sum_univ_succ (fun i => a i * b i),ha]
  generalize A 0 x = z
  have hz := hs z
  have htwo : (2 : F) = 0 := by decide
  linear_combination -b 0 * hz - ((∑ i : Fin n, a i.succ * B i.succ x) * z +
    (∑ i : Fin n, b i.succ * A i.succ x) * z + (∑ i : Fin n, a i.succ * b i.succ) * z + b 0 * z) * htwo

omit [AddCommGroup E] [Module F E] [FiniteDimensional F E] in
private lemma mix_mem {n : ℕ} (R : Submodule F (E → F)) (a b : Fin n → F)
    {A B : Fin n → E → F} (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R) :
    mix a b A B ∈ R := by
  rw [show mix a b A B = (∑ i, a i • B i) + ∑ i, b i • A i by
    ext x; simp [mix,Finset.sum_apply]]
  exact R.add_mem (R.sum_mem fun i _ => R.smul_mem _ (hb i))
    (R.sum_mem fun i _ => R.smul_mem _ (ha i))

private lemma const_on_cut (W : Submodule F E) {f : E → F} (hf : onSpace W 1 f) :
    ∃ (K : Submodule F E) (c : F), K ≤ W ∧ dim W - dim K ≤ 1 ∧ ∀ x : K, f x.val = c := by
  obtain ⟨L,c,he⟩ := (isDegLe_one_iff_affine _).mp hf
  let K := (LinearMap.ker L).map W.subtype
  refine ⟨K,c,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · have := LinearMap.finrank_range_add_finrank_ker L
    have hh := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_self] at hh
    dsimp [K]; rw [Submodule.finrank_map_subtype_eq]; omega
  · rintro ⟨_,x,hx,rfl⟩
    exact (he x).trans (by rw [show L x = 0 from hx,zero_add])

/-- One elimination. The sum is unchanged up to a member of R. The first
product moves down a degree and the remaining products keep their bidegrees. -/
private lemma pivot {n p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q = 3)
    (R : Submodule F (E → F)) (W : Submodule F E)
    (A B : Fin (n+1) → E → F) (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R)
    (hA : ∀ i, onSpace W p (A i)) (hB : ∀ i, onSpace W q (B i))
    {r₀ : ℕ} (Q : Fin r₀ → E → F) (hQ : ∀ i, onSpace W 2 (Q i))
    (z : E → F) (hzr : PairRep W Q (p-1) z)
    (h : onSpace W (p+q-1) (prodSum A B + z)) :
    ∃ (K : Submodule F E) (f g r : E → F) (C D : Fin n → E → F),
      K ≤ W ∧ dim W - dim K ≤ 6*(n+1)+4*r₀ ∧ f ∈ R ∧ g ∈ R ∧ r ∈ R ∧
      (∀ i, C i ∈ R) ∧ (∀ i, D i ∈ R) ∧ onSpace K (q-1) f ∧ onSpace K p g ∧
      (∀ i, onSpace K p (C i)) ∧ (∀ i, onSpace K q (D i)) ∧
      ∀ x : K, prodSum A B x.val = f x.val * g x.val + r x.val + prodSum C D x.val := by
  let a := fun i (x : W) => A i x.val
  let b := fun i (x : W) => B i x.val
  by_cases hz : topFormOn p _ (hA 0) = 0
  · rcases (by omega : p = 2 ∨ p = 3) with rfl|rfl
    · obtain ⟨K,c,hK,hc,he⟩ := const_on_cut W (lower (hA 0) hz)
      refine ⟨K,0,0,c • B 0,fun i => A i.succ,fun i => B i.succ,hK,by omega,
        R.zero_mem,R.zero_mem,R.smul_mem _ (hb _),fun i => ha _,fun i => hb _,
        isDegLe_const _ _,isDegLe_const _ _,fun i => on_mono hK (hA _),
        fun i => on_mono hK (hB _),fun x => ?_⟩
      simp [prodSum,Fin.sum_univ_succ,he x]
    · have he : q = 3 := by omega
      subst q
      refine ⟨W,A 0,B 0,0,fun i => A i.succ,fun i => B i.succ,le_rfl,by omega,ha _,hb _,
        R.zero_mem,fun i => ha _,fun i => hb _,lower (hA 0) hz,hB _,fun i => hA _,
        fun i => hB _,fun x => ?_⟩
      simp [prodSum,Fin.sum_univ_succ]
  obtain ⟨d₀,hd₀,he₀⟩ := hzr
  have hs : IsDegLe (p+q-1) (prodSum a b + sum48 (res48 Q W) d₀) := by
    rw [← show (fun x : W => z x.val) = sum48 (res48 Q W) d₀ from funext he₀]
    exact h
  obtain ⟨l,d,hm,hl,hr⟩ := pivot_coeff hp hpq hq a b hA hB (res48 Q W) hQ d₀ hd₀ hs hz
  have hm' : onSpace W q (mix l d A B) := hm
  obtain ⟨K,hK,hd,hf⟩ : ∃ K : Submodule F E, K ≤ W ∧ dim W - dim K ≤ 6*(n+1)+4*r₀ ∧
      onSpace K (q-1) (mix l d A B) := by
    cases q with
    | zero => omega
    | succ q => exact lift_cut (p:=q) (f:=mix l d A B) (W:=W) hm' hr
  refine ⟨K,mix l d A B,A 0,(∑ i, l i * d i) • A 0,twist l (A 0) A,twist d (A 0) B,
    hK,hd,mix_mem R _ _ ha hb,ha _,R.smul_mem _ (ha _),
    fun i => R.add_mem (ha _) (R.smul_mem _ (ha _)),
    fun i => R.add_mem (hb _) (R.smul_mem _ (ha _)),hf,on_mono hK (hA _),
    fun i => on_mono hK (isDegLe_add (hA i.succ) (isDegLe_smul (l i.succ) (hA 0))),
    fun i => on_mono hK (isDegLe_add (hB i.succ)
      (isDegLe_smul (d i.succ) (isDegLe_mono hpq (hA 0)))),
    fun x => pivot_identity l d hl A B x.val⟩

omit [Module F E] [FiniteDimensional F E] in
private lemma deg_cancel {k : ℕ} {f g r : E → F} (hf : IsDegLe k f) (hg : IsDegLe k g)
    (he : ∀ x, f x = g x + r x) : IsDegLe k r := by
  have hh : r = g + f := by
    funext x; rw [Pi.add_apply, he,← add_assoc,zmod2_add_self,zero_add]
  rw [hh]; exact isDegLe_add hg hf

private lemma cascade_step {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q = 3)
    (R : Submodule F (E → F)) (hR : ∀ f ∈ R, IsDegLe 3 f)
    (n : ℕ) (W : Submodule F E) (A B : Fin n → E → F)
    (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R)
    (hA : ∀ i, onSpace W p (A i)) (hB : ∀ i, onSpace W q (B i))
    {r₀ : ℕ} (Q : Fin r₀ → E → F) (hQ : ∀ i, onSpace W 2 (Q i))
    (z : E → F) (hzr : PairRep W Q (p-1) z)
    (h : onSpace W (p+q-1) (prodSum A B + z)) :
    ∃ (K : Submodule F E) (r : E → F) (C D : Fin n → E → F),
      K ≤ W ∧ dim W - dim K ≤ 3*n*(n+1)+4*n*r₀ ∧ r ∈ R ∧
      (∀ i, C i ∈ R) ∧ (∀ i, D i ∈ R) ∧
      (∀ i, onSpace K (q-1) (C i)) ∧ (∀ i, onSpace K p (D i)) ∧
      ∀ x : K, prodSum A B x.val = r x.val + prodSum C D x.val := by
  induction n generalizing W with
  | zero =>
    exact ⟨W,0,Fin.elim0,Fin.elim0,le_rfl,by simp,R.zero_mem,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => by simp [prodSum]⟩
  | succ n ih =>
    obtain ⟨K,f,g,r,C,D,hK,hd,hf,hg,hr,hc,he,hf',hg',hC,hD,heq⟩ :=
      pivot hp hpq hq R W A B ha hb hA hB Q hQ z hzr h
    have ht : onSpace K (p+q-1) (prodSum C D + z) := by
      have hu : onSpace K (p+q-1) (fun x => f x * g x + r x) :=
        isDegLe_add (isDegLe_mono (show q-1+p ≤ p+q-1 by omega) (isDegLe_mul hf' hg'))
          (isDegLe_mono (by omega) (isDegLe_comp_add K.subtype (fun _ _ => rfl) (hR _ hr)))
      exact deg_cancel (on_mono hK h) hu (fun x => by
        change prodSum A B x.val + z x.val = _ + (prodSum C D x.val + z x.val)
        rw [heq x,add_assoc])
    obtain ⟨V,r',X,Y,hV,hvd,hr',hx,hy,hX,hY,hxy⟩ := ih K C D hc he hC hD (fun i => on_mono hK (hQ i)) (hzr.mono hK) ht
    refine ⟨V,r+r',Fin.cons f X,Fin.cons g Y,hV.trans hK,(by
        have hh : 6*(n+1)+4*r₀+3*n*(n+1)+4*n*r₀ ≤ 3*(n+1)*(n+1+1)+4*(n+1)*r₀ := by nlinarith
        omega),
      R.add_mem hr hr',Fin.cases hf hx,Fin.cases hg hy,Fin.cases (on_mono hV hf') hX,
      Fin.cases (on_mono hV hg') hY,fun x => ?_⟩
    have hh : prodSum A B x.val = _ := heq ⟨x.val,hV x.property⟩
    change prodSum A B x.val = f x.val * g x.val + r x.val + prodSum C D x.val at hh
    rw [hh,hxy x,Pi.add_apply]
    simp only [prodSum,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    ring

omit [FiniteDimensional F E] in
private lemma on_glob (W : Submodule F E) {f : E → F} (hf : IsDegLe p f) : onSpace W p f :=
  isDegLe_comp_add W.subtype (fun _ _ => rfl) hf

omit [FiniteDimensional F E] in
private lemma on_prod {W : Submodule F E} {A B : Fin n → E → F}
    (ha : ∀ i, onSpace W p (A i)) (hb : ∀ i, onSpace W k (B i)) :
    onSpace W (p+k) (prodSum A B) :=
  isDegLe_sum _ _ (fun i _ => isDegLe_mul (ha i) (hb i))

omit [FiniteDimensional F E] in
private lemma on_congr {W : Submodule F E} {f g : E → F} (hf : onSpace W p f)
    (he : ∀ x : W, g x.val = f x.val) : onSpace W p g := by
  unfold onSpace
  rw [funext he]; exact hf

omit [FiniteDimensional F E] in
private lemma on_add {W : Submodule F E} {f g : E → F} (hf : onSpace W p f)
    (hg : onSpace W p g) : onSpace W p (f+g) := isDegLe_add hf hg

def cascadeCost (n r : ℕ) := 6*n*(n+1)+8*n*r

/-- Two pivot passes straighten a relation, leaving only products of quadratics.
The operands stay in the prescribed earlier span throughout. -/
theorem deg8_relation4_cascade_step (R : Submodule F (E → F)) (hR : ∀ f ∈ R, IsDegLe 3 f)
    (W : Submodule F E) (Q : Fin r → E → F)
    (hQ : HighPool W Q (2*(cascadeCost n r + 5*r)+2))
    (A B : Fin n → E → F) (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R)
    (f : E → F) (hf : IsDegLe 4 f) (hh : PairRep W Q 4 (f + prodSum A B)) :
    ∃ (V : Submodule F E) (u : E → F) (G H : Fin n → E → F),
      V ≤ W ∧ dim W - dim V ≤ cascadeCost n r ∧ u ∈ R ∧
      (∀ i, G i ∈ R) ∧ (∀ i, H i ∈ R) ∧ (∀ i, onSpace V 2 (G i)) ∧
      (∀ i, onSpace V 2 (H i)) ∧ PairRep V Q 0 (f + (u + prodSum G H)) := by
  let z := f + prodSum A B
  have hA := fun i => on_glob W (hR _ (ha i))
  have hB := fun i => on_glob W (hR _ (hb i))
  have hz : onSpace W 6 z := on_add (on_glob _ (isDegLe_mono (by decide : 4 ≤ 6) hf))
    (on_prod (A:=A) (B:=B) hA hB)
  have h₃ : PairRep W Q 3 z := hh.drop (hQ.mono le_rfl (by omega))
    (isDegLe_mono (by decide : 6 ≤ 7) hz)
  have h₂ : PairRep W Q 2 z := h₃.drop (hQ.mono le_rfl (by omega)) hz
  have hf' : onSpace W 5 (prodSum A B + z) := by
    unfold z
    rw [add_left_comm,mod2_add_self,add_zero]
    exact on_glob W (isDegLe_mono (by decide : 4 ≤ 5) hf)
  have hq := hQ.choose
  obtain ⟨K,u,C,D,hK,hk,hu,hc,hd,hC,hD,he⟩ :=
    cascade_step (p:=3) (q:=3) (by decide) le_rfl rfl R hR n W A B ha hb hA hB Q hq z h₂ hf'
  have hcst : cascadeCost n r = 2*(3*n*(n+1)+4*n*r) := by unfold cascadeCost; ring
  have ek (x : K) : z x.val = ((f+u) + prodSum C D) x.val := by
    simp only [z,Pi.add_apply,he x,add_assoc]
  have hfu : IsDegLe 4 (f+u) := isDegLe_add hf (isDegLe_mono (by decide) (hR _ hu))
  have hkz : onSpace K 5 z := on_congr (on_add (on_glob K (isDegLe_mono
    (by decide : 4 ≤ 5) hfu)) (on_prod (A:=C) (B:=D) hC hD)) ek
  have h₁ : PairRep K Q 1 z := (h₂.mono hK).drop (hQ.mono hK (by omega)) hkz
  have hfu' : onSpace K 4 (prodSum C D + z) := by
    refine on_congr (on_glob K hfu) (fun x => ?_)
    rw [Pi.add_apply,ek x,Pi.add_apply,add_left_comm,zmod2_add_self,add_zero]
  obtain ⟨V,v,G,H,hV,hv,hv',hg,hh',hG,hH,he'⟩ :=
    cascade_step (p:=2) (q:=3) le_rfl (by decide) rfl R hR n K C D hc hd hC hD Q
      (fun i => on_mono hK (hq i)) z h₁ hfu'
  have ev (x : V) : z x.val = ((f+(u+v)) + prodSum G H) x.val := by
    have h : z x.val = ((f+u) + prodSum C D) x.val := ek (inclusion hV x)
    simp only [h,Pi.add_apply,he' x,add_assoc]
  have hvz : onSpace V 4 z := on_congr (on_add (on_glob _ (isDegLe_add hf
    (isDegLe_mono (by decide) (hR _ (R.add_mem hu hv'))))) (on_prod (A:=G) (B:=H) hG hH)) ev
  have h₀ : PairRep V Q 0 z := (h₁.mono hV).drop (hQ.mono (hV.trans hK) (by omega)) hvz
  exact ⟨V,u+v,G,H,hV.trans hK,by omega,R.add_mem hu hv',hg,hh',hG,hH,
    rep_congr h₀ (fun x => by simp only [ev x,add_assoc])⟩

section Pool
variable {W V : Submodule F E} {R T : Submodule F (E → F)}
variable {S U : Finset (E → F)} {f g : E → F}

def enum48 (S : Finset (E → F)) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def pool (S : Finset (E → F)) (i : Fin S.card) := (enum48 S i).val

/-- A quadratic may only be used at a prefix where it belongs to the earlier span. -/
def PoolRep (W : Submodule F E) (R : Submodule F (E → F)) (S : Finset (E → F)) :=
  span F {f | f ∈ R ∨ (∃ a ∈ S, a ∈ R ∧ ∃ b ∈ S, b ∈ R ∧ f = a*b) ∨ ∀ x : W, f x.val = 0}

omit [FiniteDimensional F E] in
private lemma in_rep (h : f ∈ R) : f ∈ PoolRep W R S := subset_span (.inl h)

omit [FiniteDimensional F E] in
private lemma prod_rep (hf : f ∈ S) (hf' : f ∈ R) (hg : g ∈ S) (hg' : g ∈ R) :
    f*g ∈ PoolRep W R S := subset_span (.inr (.inl ⟨f,hf,hf',g,hg,hg',rfl⟩))

omit [FiniteDimensional F E] in
private lemma rep_agree (hf : f ∈ PoolRep W R S) (he : ∀ x : W, g x.val = f x.val) :
    g ∈ PoolRep W R S := by
  have hg : g+f ∈ PoolRep W R S := subset_span (.inr (.inr
    (fun x => by rw [Pi.add_apply,he x,zmod2_add_self])))
  simpa only [add_assoc,mod2_add_self,add_zero] using (PoolRep W R S).add_mem hg hf

omit [FiniteDimensional F E] in
lemma poolRep_mono (hv : V ≤ W) (hr : R ≤ T) (hs : S ⊆ U) :
    PoolRep W R S ≤ PoolRep V T U := by
  apply Submodule.span_le.mpr
  rintro f (hf|⟨a,ha,ha',b,hb,hb',rfl⟩|hf)
  · exact in_rep (hr hf)
  · exact prod_rep (hs ha) (hr ha') (hs hb) (hr hb')
  · exact subset_span (.inr (.inr (fun x => hf (inclusion hv x))))

omit [FiniteDimensional F E] [Module F E] [AddCommGroup E] in
private lemma pool_mem (S : Finset (E → F)) (i) : pool S i ∈ S := (enum48 S i).property

omit [FiniteDimensional F E] [Module F E] [AddCommGroup E] in
private lemma pool_surj (h : f ∈ S) : ∃ i, pool S i = f :=
  ⟨(enum48 S).symm ⟨f,h⟩,by simp [pool]⟩

omit [FiniteDimensional F E] in
private lemma unpack (hf : f ∈ PoolRep W R S) : ∃ g ∈ R, PairRep W (pool S) 0 (f+g) := by
  unfold PoolRep at hf
  refine Submodule.span_induction ?_ ⟨0,R.zero_mem,by rw [zero_add]; exact rep_zero _ _ _⟩ ?_ ?_ hf
  · rintro a (ha|⟨u,hu,hu',v,hv,_,rfl⟩|ha)
    · exact ⟨a,ha,by rw [mod2_add_self]; exact rep_zero _ _ _⟩
    · obtain ⟨i,rfl⟩ := pool_surj hu
      obtain ⟨j,rfl⟩ := pool_surj hv
      by_cases e : i = j
      · subst j
        refine ⟨_,hu',rep_congr (rep_zero _ _ _) (fun x => ?_)⟩
        simp only [Pi.add_apply,Pi.mul_apply,Pi.zero_apply]
        exact (by decide : ∀ a : F, a*a+a=0) _
      let I : QSet S.card 2 := ⟨{i,j},by simp [e]⟩
      refine ⟨0,R.zero_mem,Pi.single I (fun _ => 1),fun J => ?_,fun x => ?_⟩
      · by_cases h : J = I
        · rw [h,Pi.single_eq_same]; exact isDegLe_const _ _
        rw [Pi.single_eq_of_ne h]; exact isDegLe_const _ _
      · rw [sum_single48]
        simp [pair48,I,e,res48]
    · exact ⟨0,R.zero_mem,rep_congr (rep_zero _ _ _) (fun x => by simp [ha x])⟩
  · rintro a b _ _ ⟨x,hx,h⟩ ⟨y,hy,h'⟩
    exact ⟨_,R.add_mem hx hy,by rw [add_add_add_comm]; exact h.add h'⟩
  · rintro c a _ ⟨x,hx,h⟩
    rcases zmod2_eq_zero_or_one c with rfl|rfl
    · exact ⟨0,R.zero_mem,by rw [zero_smul,zero_add]; exact rep_zero _ _ _⟩
    · exact ⟨_,hx,by rwa [one_smul]⟩

omit [FiniteDimensional F E] in
private lemma pack (hf : PairRep W (pool S) 0 f) (hs : ∀ a ∈ S, a ∈ R) :
    f ∈ PoolRep W R S := by
  obtain ⟨a,ha,he⟩ := hf
  let H := ∑ I, a I 0 • pair48 (pool S) I
  have hh : H ∈ PoolRep W R S := by
    refine Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ ?_
    obtain ⟨i,j,hij,he'⟩ := Finset.card_eq_two.mp I.property
    rw [show pair48 (pool S) I = pool S i * pool S j by ext; simp [pair48,he',hij]]
    exact prod_rep (pool_mem _ _) (hs _ (pool_mem _ _)) (pool_mem _ _) (hs _ (pool_mem _ _))
  refine rep_agree hh fun x => ?_
  unfold H; rw [he,Finset.sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hx : a I x = a I 0 := f2DerivIter_base_indep (ha I) Fin.elim0 x
  rw [hx]; rfl

omit [FiniteDimensional F E] in
private lemma rep_products (hR : ∀ f ∈ R, IsDegLe 3 f)
    (A B : Fin n → E → F) (hA : ∀ i, A i ∈ PoolRep W R S) (hB : ∀ i, B i ∈ PoolRep W R S)
    (dB : ∀ i, IsDegLe 4 (B i)) :
    ∃ C D : Fin n → E → F, (∀ i, C i ∈ R) ∧ (∀ i, D i ∈ R) ∧
      PairRep W (pool S) 4 (prodSum A B + prodSum C D) := by
  choose C hc he using fun i => unpack (hA i)
  choose D hd he' using fun i => unpack (hB i)
  have aux (i) : PairRep W (pool S) 4 (A i * B i + C i * D i) := by
    have h := (rep_mul (he i) (on_glob W (dB i))).add
      (rep_mul (he' i) (on_glob W (isDegLe_mono (by decide : 3 ≤ 4) (hR _ (hc i)))))
    rw [mul_comm (B i + D i),add_mul,mul_add,← add_assoc,add_assoc (A i * B i),
      mod2_add_self,add_zero] at h
    exact h
  refine ⟨C,D,hc,hd,?_⟩
  choose a ha eh using aux
  refine ⟨fun I x => ∑ i, a i I x,fun I => isDegLe_sum _ _ (fun i _ => ha i I),fun x => ?_⟩
  simp only [Pi.add_apply,prodSum,← Finset.sum_add_distrib,sum48,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun I i =>
    a i I x * pair48 (res48 (pool S) W) I x)]
  exact Finset.sum_congr rfl fun i _ => eh i x

private lemma low_pool_cut (W : Submodule F E) (Q : Fin r → E → F)
    (hq : ∀ i, onSpace W 2 (Q i)) (k : ℕ) (hl : ¬ HighPool W Q (2*k+2)) :
    ∃ (V : Submodule F E) (c : Fin r → F) (d : F), V ≤ W ∧ dim W - dim V ≤ k+2 ∧
      c ≠ 0 ∧ ∀ x : V, ∑ i, c i * Q i x.val = d := by
  have hr : ¬ RegularQ (qForm (res48 Q W) hq) (2*k+2) := fun h => hl ⟨hq,h⟩
  unfold RegularQ at hr
  push Not at hr
  obtain ⟨c,hc,hd⟩ := hr
  let f := fun x => ∑ i, c i * Q i x
  have hf : onSpace W 2 f := isDegLe_sum _ _ (fun i _ => isDegLe_smul _ (hq i))
  let A := altFormToAlt2 (topFormOn _ _ hf)
  have he : A.bilin = ∑ i, c i • (qForm (res48 Q W) hq i).bilin := by
    ext x y
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    change f2DerivIter ![x,y] (fun z : W => ∑ i, c i * Q i z.val) 0 = _
    rw [f2DerivIter_sum]
    simp only [f2DerivIter_const_mul]
    rfl
  rw [← he] at hd
  obtain ⟨I,hI,hI'⟩ := alternating_exists_isotropic_codim_le (k+1) A.bilin A.alt (by omega)
  have hs : sliceRank (topFormOn _ _ hf) ≤ k+1 := by
    refine sliceRank_le ⟨I,hI,?_⟩
    ext v
    have e : (fun i => I.subtype (v i)) = ![(v 0).val,(v 1).val] := by funext i; fin_cases i <;> rfl
    rw [compLinearMap_apply,e]
    exact hI' _ (v 0).property _ (v 1).property
  obtain ⟨K,hK,hk,hf'⟩ := lift_cut (f:=f) hf hs
  obtain ⟨V,d,hV,hv,he'⟩ := const_on_cut K hf'
  exact ⟨V,c,d,hV.trans hK,by omega,hc,he'⟩

omit [FiniteDimensional F E] in
private lemma drop_latest (G : ℕ → Submodule F (E → F)) (hg : Monotone G)
    (hs : ∀ a ∈ S, a ∈ G k) (hv : V ≤ W) (c : Fin S.card → F) (hc : c ≠ 0)
    (d : F) (he : ∀ x : V, ∑ i, c i * pool S i x.val = d) :
    ∃ U ⊆ S, S.card = U.card + 1 ∧ ∀ j, PoolRep W (G j) S ≤ PoolRep V (G j) U := by
  classical
  have born (i : Fin S.card) : ∃ j, pool S i ∈ G j := ⟨k,hs _ (pool_mem _ i)⟩
  let A := Finset.univ.filter (fun i => c i ≠ 0)
  have ha : A.Nonempty := by
    by_contra! h
    exact hc (funext fun i => by
      change c i = 0; by_contra e; exact (Finset.notMem_empty i) (h ▸ (show i ∈ A by simp [A,e])))
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (fun i => Nat.find (born i)) ha
  have hm' := (zmod2_eq_zero_or_one (c m)).resolve_left (Finset.mem_filter.mp hm).2
  let U := S.erase (pool S m)
  have hi : Function.Injective (pool S) := fun _ _ h => (enum48 S).injective (Subtype.ext h)
  refine ⟨U,Finset.erase_subset _ _,(Finset.card_erase_add_one (pool_mem S m)).symm,fun j => ?_⟩
  have repl (a : E → F) (ha : a ∈ U) (ha' : a ∈ G j) (hmj : pool S m ∈ G j) :
      pool S m * a ∈ PoolRep V (G j) U := by
    let b := ∑ i ∈ Finset.univ.erase m, c i • (pool S i * a)
    have hb : b ∈ PoolRep V (G j) U := by
      refine Submodule.sum_mem _ fun i hi' => ?_
      by_cases h : c i = 0
      · rw [h,zero_smul]; exact zero_mem _
      have hj := (hmax i (by simp [A,h])).trans (Nat.find_min' (born m) hmj)
      have hd : pool S i ∈ G j := hg hj (Nat.find_spec (born i))
      have hu : pool S i ∈ U :=
        Finset.mem_erase.mpr ⟨hi.ne (Finset.mem_erase.mp hi').1,pool_mem _ i⟩
      exact Submodule.smul_mem _ _ (prod_rep hu hd ha ha')
    refine rep_agree (Submodule.add_mem _ (in_rep (Submodule.smul_mem _ d ha')) hb) (fun x => ?_)
    change pool S m x.val * a x.val = d * a x.val + b x.val
    rw [← he x,← Finset.add_sum_erase _ _ (Finset.mem_univ m),hm',one_mul,add_mul]
    simp only [b,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc,
      add_assoc,zmod2_add_self,add_zero]
  apply Submodule.span_le.mpr
  rintro f (hf|⟨a,ha,ha',b,hb,hb',rfl⟩|hf)
  · exact in_rep hf
  · by_cases ea : a = pool S m
    · subst a
      by_cases eb : b = pool S m
      · subst b
        rw [show pool S m * pool S m = pool S m by
          funext x; exact (by decide : ∀ a : F, a*a=a) _]
        exact in_rep ha'
      exact repl _ (Finset.mem_erase.mpr ⟨eb,hb⟩) hb' ha'
    have hU : a ∈ U := Finset.mem_erase.mpr ⟨ea,ha⟩
    by_cases eb : b = pool S m
    · subst b; rw [mul_comm]; exact repl a hU ha' hb'
    exact prod_rep hU ha' (Finset.mem_erase.mpr ⟨eb,hb⟩) hb'
  · exact subset_span (.inr (.inr (fun x => hf (inclusion hv x))))

def poolPotential (a b r : ℕ) := a*r*(r+1)+2*(b+2)*r

/-- Simultaneous preservation of every earlier span, charged to the size decrease. -/
theorem chronological_quad_pool_peeling (G : ℕ → Submodule F (E → F)) (hg : Monotone G)
    (k a b : ℕ) (S : Finset (E → F)) (W : Submodule F E)
    (hs : ∀ f ∈ S, f ∈ G k) (hd : ∀ f ∈ S, onSpace W 2 f) :
    ∃ (V : Submodule F E) (U : Finset (E → F)), V ≤ W ∧ U ⊆ S ∧
      2*(dim W-dim V) + poolPotential a b U.card ≤ poolPotential a b S.card ∧
      HighPool V (pool U) (2*(a*U.card+b)+2) ∧
      ∀ j, PoolRep W (G j) S ≤ PoolRep V (G j) U := by
  classical
  induction S using Finset.strongInductionOn generalizing W with
  | _ S ih =>
    by_cases h : HighPool W (pool S) (2*(a*S.card+b)+2)
    · exact ⟨W,S,le_rfl,Finset.Subset.refl _,by simp,h,fun _ => le_rfl⟩
    obtain ⟨K,c,d,hK,hk,hc,he⟩ := low_pool_cut W (pool S) (fun i => hd _ (pool_mem _ i)) _ h
    obtain ⟨T,ht,hcard,hr⟩ := drop_latest G hg hs hK c hc d he
    obtain ⟨V,U,hV,hu,hvu,hp,hr'⟩ := ih T ⟨ht,fun h' => by
      have := Finset.card_le_card h'; omega⟩ K (fun f hf => hs f (ht hf))
        (fun f hf => on_mono hK (hd f (ht hf)))
    have diff : poolPotential a b S.card = poolPotential a b T.card + 2*(a*S.card+b+2) := by
      rw [hcard]; unfold poolPotential; ring
    exact ⟨V,U,hV.trans hK,hu.trans ht,by omega,hp,fun j => (hr j).trans (hr' j)⟩

end Pool

/-- The uniform benchmark in the original arithmetic. The proof below uses a
threshold that varies with the current size instead. -/
def deg8PoolRankThreshold (t : ℕ) := 12*t^3 + 2*t^2 - 2*t + 2

def unstructuredDeg8CutBudget (t : ℕ) := 6*t^5 + 9*t^4 + 4*t^3 + 7*t^2 + 4*t

private def limit48 (j : ℕ) := j*(j+1)
private def charge (t r : ℕ) := poolPotential (8*t+5) (6*t*(t+1)) r
private def peak (t : ℕ) := cascadeCost t (limit48 (t-1))

private def Account (t j D r : ℕ) :=
  r ≤ limit48 j ∧ 2*D + charge t r ≤ charge t (limit48 j) + 2*j*peak t ∧
  2*D ≤ charge t (limit48 (j-1)) + 2*j*peak t

private lemma charge_mono (t : ℕ) : Monotone (charge t) := by
  intro i j h
  unfold charge poolPotential; gcongr

private lemma lim_mono : Monotone limit48 := by
  intro i j h
  unfold limit48; gcongr

private lemma account_step {t j D r D' u v : ℕ} (h : Account t j D r)
    (hu : u ≤ r) (hv : v ≤ u+2*(j+1))
    (hd : 2*D'+charge t u ≤ 2*D+charge t r+2*peak t) : Account t (j+1) D' v := by
  have hl := hu.trans h.1
  have he : limit48 (j+1) = limit48 j + 2*(j+1) := by unfold limit48; ring
  have hi : charge t v + charge t (limit48 j) ≤ charge t u + charge t (limit48 (j+1)) := by
    apply (Nat.add_le_add_right (charge_mono t hv) _).trans
    rw [he]
    unfold charge poolPotential
    nlinarith only [Nat.mul_le_mul_left (2*(8*t+5)*(2*(j+1))) hl]
  have h₁ := h.2.1
  have he' : 2*(j+1)*peak t = 2*j*peak t + 2*peak t := by ring
  unfold Account; rw [Nat.add_sub_cancel]; omega

private lemma budget_arith (t : ℕ) :
    charge t (limit48 (t-1)) + 2*t*peak t + poolPotential 1 0 (limit48 t) ≤
      2*unstructuredDeg8CutBudget t := by
  cases t with
  | zero => decide
  | succ t =>
    unfold peak charge poolPotential cascadeCost limit48 unstructuredDeg8CutBudget
    rw [Nat.add_sub_cancel]
    ring_nf
    gcongr <;> omega

private lemma account_finish {t j D r D' : ℕ} (hj : j ≤ t) (h : Account t j D r)
    (hd : 2*D' ≤ 2*D + poolPotential 1 0 r) : D' ≤ unstructuredDeg8CutBudget t := by
  have hl := h.1.trans (lim_mono hj)
  have hp : poolPotential 1 0 r ≤ poolPotential 1 0 (limit48 t) := by
    unfold poolPotential; gcongr
  have h' : 2*D ≤ charge t (limit48 (t-1)) + 2*t*peak t := by
    apply h.2.2.trans
    exact Nat.add_le_add (charge_mono _ (lim_mono (Nat.sub_le_sub_right hj 1)))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))
  have := budget_arith t
  omega

private lemma expand_pool {t j : ℕ} (hj : j+1 ≤ t)
    (G : ℕ → Submodule F (E → F)) (hg : Monotone G) (k : ℕ)
    (hG : ∀ f ∈ G k, IsDegLe 3 f) (W : Submodule F E) (S : Finset (E → F))
    (hs : ∀ f ∈ S, f ∈ G k) (hd : ∀ f ∈ S, onSpace W 2 f)
    (hc : Account t j (dim E-dim W) S.card) (hn : n ≤ j+1)
    (A B : Fin n → E → F) (hA : ∀ i, A i ∈ PoolRep W (G k) S)
    (hB : ∀ i, B i ∈ PoolRep W (G k) S) (dB : ∀ i, IsDegLe 4 (B i))
    (hf : IsDegLe 4 (prodSum A B)) :
    ∃ (V : Submodule F E) (T : Finset (E → F)), (∀ f ∈ T, f ∈ G k) ∧
      (∀ f ∈ T, onSpace V 2 f) ∧ Account t (j+1) (dim E-dim V) T.card ∧
      (∀ i, PoolRep W (G i) S ≤ PoolRep V (G i) T) ∧ prodSum A B ∈ PoolRep V (G k) T := by
  classical
  obtain ⟨K,U,hK,hu,hcost,hh,hrep⟩ :=
    chronological_quad_pool_peeling G hg k (8*t+5) (6*t*(t+1)) S W hs hd
  have hl := Finset.card_le_card hu
  have ht := hn.trans hj
  have hq : HighPool K (pool U) (2*(cascadeCost n U.card + 5*U.card)+2) := by
    apply hh.mono le_rfl
    have h' : cascadeCost n U.card ≤ cascadeCost t U.card := by unfold cascadeCost; gcongr
    have e : (8*t+5)*U.card+6*t*(t+1) = cascadeCost t U.card + 5*U.card := by
      unfold cascadeCost; ring
    omega
  obtain ⟨C,D,hC,hD,he⟩ := rep_products hG A B (fun i => hrep _ (hA i))
    (fun i => hrep _ (hB i)) dB
  obtain ⟨V,v,X,Y,hV,hv,hv',hx,hy,hX,hY,he'⟩ :=
    deg8_relation4_cascade_step _ hG K (pool U) hq C D hC hD _ hf he
  let T := U ∪ (Finset.univ.image X ∪ Finset.univ.image Y)
  have hu' : U ⊆ T := Finset.subset_union_left
  have tx (i) : X i ∈ T := by simp [T]
  have ty (i) : Y i ∈ T := by simp [T]
  have hmem (f) (h : f ∈ T) : f ∈ G k ∧ onSpace V 2 f := by
    simp only [T,Finset.mem_union,Finset.mem_image] at h
    rcases h with h|⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · exact ⟨hs _ (hu h),on_mono (hV.trans hK) (hd _ (hu h))⟩
    · exact ⟨hx i,hX i⟩
    · exact ⟨hy i,hY i⟩
  refine ⟨V,T,fun f h => (hmem f h).1,fun f h => (hmem f h).2,account_step hc hl ?_ ?_,
    fun i => (hrep i).trans (poolRep_mono hV le_rfl hu'),?_⟩
  · have hx' : (Finset.univ.image X).card ≤ n := by simpa using Finset.card_image_le (f:=X) (s:=Finset.univ)
    have hy' : (Finset.univ.image Y).card ≤ n := by simpa using Finset.card_image_le (f:=Y) (s:=Finset.univ)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (by omega)) _)
  · have hmax := hl.trans (hc.1.trans (lim_mono (show j ≤ t-1 by omega)))
    have hm : cascadeCost n U.card ≤ peak t := by unfold peak cascadeCost; gcongr
    change 2*(dim W-dim K)+charge t U.card ≤ charge t S.card at hcost
    omega
  · have hp : prodSum X Y ∈ PoolRep V (G k) T := by
      rw [show prodSum X Y = ∑ i, X i * Y i by ext; simp [prodSum,Finset.sum_apply]]
      exact Submodule.sum_mem _ (fun i _ => prod_rep (tx i) (hx i) (ty i) (hy i))
    have hz := poolRep_mono (V:=V) le_rfl (R:=G k) le_rfl hu' (pack he' (fun a h => hs _ (hu h)))
    simpa only [add_assoc,mod2_add_self,add_zero] using
      Submodule.add_mem _ hz (Submodule.add_mem _ (in_rep hv') hp)

private def IsGoodWire48 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m)) : Prop :=
  if _ : j.1 < N then True else IsGoodDeg3Gate P ⟨j.1 - N, by omega⟩

private lemma isGoodWire48_deg3 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m))
    (hj : IsGoodWire48 P j) : IsDegLe 3 (P.wireZ2 j) := by
  dsimp only [IsGoodWire48] at hj; split_ifs at hj with h
  · rw [show P.wireZ2 j = coordLin ⟨j.1, h⟩ from funext fun x => mcProgram_input_wire_eq P ⟨j.1, h⟩ x]
    exact isDegLe_linear 3 (by omega) _
  · obtain ⟨_, _, _, h3, _, _⟩ := hj
    have hj_eq : j = ⟨N + (j.1 - N), by omega⟩ := Fin.ext (by dsimp only; omega)
    rwa [hj_eq]

def IsDeg3OrArbitraryQuarticQuarticProgram {N m : ℕ} (t : ℕ) (P : MCProgram N m) : Prop :=
  nonDeg3GateCount P ≤ t ∧
  ∃ (Lc Ld : ∀ g : Fin m, MCAffine (N + g.1)),
    (∀ g : Fin m, ¬ IsGoodDeg3Gate P g →
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 4 (fun x => boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 4 (fun x => boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

section Circuits

variable {N m t : ℕ}

private def wires (P : MCProgram N m) (c : F) (a : Fin (N+m) → F) :
    (Fin N → F) → F := fun x => c + ∑ i, a i * P.wireZ2 i x

private lemma wires_add (P : MCProgram N m) (c d : F) (a b : Fin (N+m) → F) :
    wires P (c+d) (a+b) = wires P c a + wires P d b := by
  ext x
  simp only [wires,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring

private def earlier (P : MCProgram N m) (k : ℕ) : Submodule F ((Fin N → F) → F) where
  carrier := {f | IsDegLe 4 f ∧ ∃ c a, (∀ i, a i ≠ 0 → i.val < k) ∧ f = wires P c a}
  zero_mem' := ⟨isDegLe_const _ _,0,0,by simp,by ext; simp [wires]⟩
  add_mem' := by
    rintro f g ⟨hf,c,a,ha,rfl⟩ ⟨hg,d,b,hb,rfl⟩
    refine ⟨isDegLe_add hf hg,c+d,a+b,fun i hi => ?_,(wires_add _ _ _ _ _).symm⟩
    by_cases h : a i = 0
    · exact hb i (by simpa [h] using hi)
    exact ha i h
  smul_mem' := by
    rintro l f ⟨hf,c,a,ha,rfl⟩
    rcases zmod2_eq_zero_or_one l with rfl|rfl
    · rw [zero_smul]
      exact ⟨isDegLe_const _ _,0,0,by simp,by ext; simp [wires]⟩
    rw [one_smul]; exact ⟨hf,c,a,ha,rfl⟩

private lemma affine_earlier (P : MCProgram N m) (g : Fin m) (L : MCAffine (N+g.val))
    {k : ℕ} (hk : N+g.val ≤ k)
    (hf : IsDegLe 4 (fun x => boolToZ2 L.const +
      ∑ j : Fin (N+g.val), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.val,by omega⟩ x)) :
    (fun x => boolToZ2 L.const +
      ∑ j : Fin (N+g.val), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.val,by omega⟩ x) ∈ earlier P k := by
  let a : Fin (N+m) → F := fun i =>
    if h : i.val < N+g.val then boolToZ2 (L.mask ⟨i.val,h⟩) else 0
  refine ⟨hf,boolToZ2 L.const,a,fun i hi => ?_,?_⟩
  · by_contra hh
    exact hi (by simp [a,show ¬ i.val < N+g.val by omega])
  · ext x
    unfold wires
    congr 1
    symm
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun i : Fin (N+m) => i.val < N+g.val) Finset.univ) (fun i _ hi => by
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi; simp [a,hi])]
    exact Finset.sum_bij (fun i hi => ⟨i.val,(Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun j : Fin (N+g.val) => j.val) h))
      (fun j _ => ⟨⟨j.val,by omega⟩,by simp [j.isLt],Fin.ext rfl⟩)
      (fun i hi => by simp [a,(Finset.mem_filter.mp hi).2])

open Classical in
private def badWires (P : MCProgram N m) : Finset (Fin (N+m)) :=
  Finset.univ.filter fun i => ¬ IsGoodWire48 P i

private lemma bad_mem (P : MCProgram N m) (j : Fin (N+m)) :
    j ∈ badWires P ↔ ¬ IsGoodWire48 P j := by classical simp [badWires]

private lemma bad_count (P : MCProgram N m) : (badWires P).card = nonDeg3GateCount P := by
  classical
  symm
  unfold nonDeg3GateCount
  refine Finset.card_bij (fun g _ => (⟨N+g.val,by omega⟩ : Fin (N+m)))
    (fun g hg => ?_) (fun g _ h _ he => ?_) (fun i hi => ?_)
  · simpa [bad_mem,IsGoodWire48] using (Finset.mem_filter.mp hg).2
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  · have hn := (bad_mem P i).mp hi
    have hge : ¬ i.val < N := fun h => hn (by simp [IsGoodWire48,h])
    refine ⟨⟨i.val-N,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Fin.ext (by dsimp; omega)⟩
    simpa [IsGoodWire48,hge] using hn

private lemma factor_bad (P : MCProgram N m) (h : IsDeg3OrArbitraryQuarticQuarticProgram t P)
    (k : ℕ) (i : Fin (N+m)) (hi : i ∈ badWires P) (hik : i.val ≤ k) :
    ∃ f ∈ earlier P k, ∃ g ∈ earlier P k, ∀ x, P.wireZ2 i x = f x * g x := by
  obtain ⟨_,L,D,hh⟩ := h
  have hn := (bad_mem P i).mp hi
  have hge : ¬ i.val < N := fun he => hn (by simp [IsGoodWire48,he])
  let j : Fin m := ⟨i.val-N,by omega⟩
  have hj : ¬ IsGoodDeg3Gate P j := by simpa [IsGoodWire48,hge,j] using hn
  have he : i = ⟨N+j.val,by omega⟩ := Fin.ext (by dsimp [j]; omega)
  obtain ⟨heq,hL,hD⟩ := hh j hj
  have hk : N+j.val ≤ k := by dsimp [j]; omega
  exact ⟨_,affine_earlier P j (L j) hk hL,_,affine_earlier P j (D j) hk hD,
    fun x => by rw [he]; exact heq x⟩

private def Relation (P : MCProgram N m) (j : Fin (N+m)) (a : Fin (N+m) → F) : Prop :=
  a j = 1 ∧ (∀ i, a i ≠ 0 → i ∈ badWires P ∧ i.val ≤ j.val) ∧ IsDegLe 4 (wires P 0 a)

private def goodSpan (P : MCProgram N m) (k : ℕ) : Submodule F ((Fin N → F) → F) where
  carrier := {f | IsDegLe 3 f ∧ ∃ c a, (∀ i, a i ≠ 0 → i.val < k ∧ IsGoodWire48 P i) ∧ f = wires P c a}
  zero_mem' := ⟨isDegLe_const _ _,0,0,by simp,by ext; simp [wires]⟩
  add_mem' := by
    rintro f g ⟨hf,c,a,ha,rfl⟩ ⟨hg,d,b,hb,rfl⟩
    refine ⟨isDegLe_add hf hg,c+d,a+b,fun i hi => ?_,(wires_add _ _ _ _ _).symm⟩
    by_cases h : a i = 0
    · exact hb i (by simpa [h] using hi)
    exact ha i h
  smul_mem' := by
    rintro l f ⟨hf,c,a,ha,rfl⟩
    rcases zmod2_eq_zero_or_one l with rfl|rfl
    · rw [zero_smul]
      exact ⟨isDegLe_const _ _,0,0,by simp,by ext; simp [wires]⟩
    rw [one_smul]; exact ⟨hf,c,a,ha,rfl⟩


private lemma good_mono (P : MCProgram N m) : Monotone (goodSpan P) := by
  intro i j h f
  rintro ⟨hf,c,a,ha,rfl⟩
  exact ⟨hf,c,a,fun l hl => ⟨(ha _ hl).1.trans_le h,(ha _ hl).2⟩,rfl⟩

private def badPrefix (P : MCProgram N m) (k : ℕ) := (badWires P).filter fun i => i.val < k

private lemma badPrefix_bound (P : MCProgram N m) (h : IsDeg3OrArbitraryQuarticQuarticProgram t P) (k : ℕ) :
    (badPrefix P k).card ≤ t :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans ((bad_count P).le.trans h.1)

private lemma factors (P : MCProgram N m) (h : IsDeg3OrArbitraryQuarticQuarticProgram t P)
    (j : Fin (N+m)) (a : Fin (N+m) → F) (ha : Relation P j a) :
    ∃ n ≤ (badPrefix P (j.val+1)).card, ∃ A B : Fin n → (Fin N → F) → F,
      (∀ i, A i ∈ earlier P j.val) ∧ (∀ i, B i ∈ earlier P j.val) ∧
      wires P 0 a = prodSum A B := by
  classical
  let S := Finset.univ.filter fun i => a i ≠ 0
  have hS : S.card ≤ (badPrefix P (j.val+1)).card := by
    apply Finset.card_le_card
    intro i hi
    have hh := ha.2.1 i (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨hh.1,Nat.lt_succ_of_le hh.2⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  choose A hA B hB he using fun i : Fin S.card =>
    let hh := ha.2.1 (e i).val (Finset.mem_filter.mp (e i).property).2
    factor_bad P h j.val (e i).val hh.1 hh.2
  have heq : wires P 0 a = (fun x => ∑ i, A i x * B i x) := by
    funext x
    unfold wires
    rw [zero_add, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      simp [S] at hi; rw [hi,zero_mul])]
    symm
    refine Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
      (fun i _ k _ he => e.injective (Subtype.ext he))
      (fun i hi => ⟨e.symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩) (fun i _ => ?_)
    have hone := (zmod2_eq_zero_or_one (a (e i).val)).resolve_left
      (Finset.mem_filter.mp (e i).property).2
    rw [hone,one_mul,he i]
  exact ⟨S.card,hS,A,B,hA,hB,heq⟩

private lemma bad_relation (P : MCProgram N m) (c : F) (a : Fin (N+m) → F)
    (hd : IsDegLe 4 (wires P c a)) (j : Fin (N+m)) (hj : j ∈ badWires P) (hne : a j ≠ 0)
    (hmax : ∀ i ∈ badWires P, a i ≠ 0 → i.val ≤ j.val) : ∃ b, Relation P j b := by
  classical
  let b := fun i => if i ∈ badWires P then a i else 0
  have hh : IsDegLe 4 (wires P c (a+b)) := by
    refine isDegLe_add (isDegLe_const 4 c) (isDegLe_sum Finset.univ _ fun i _ => ?_)
    by_cases hi : i ∈ badWires P
    · simp only [Pi.add_apply,b,hi,↓reduceIte,zmod2_add_self,zero_mul]
      exact isDegLe_const _ _
    · exact isDegLe_mono (by decide : 3 ≤ 4) (isDegLe_smul _ (isGoodWire48_deg3 P i (of_not_not ((bad_mem _ _).not.mp hi))))
  refine ⟨b,by simp [b,hj,(zmod2_eq_zero_or_one _).resolve_left hne],fun i hi => ?_,?_⟩
  · simp [b] at hi
    exact ⟨hi.1,hmax i hi.1 hi.2⟩
  · have he := isDegLe_add hd hh
    rw [← wires_add,← add_assoc a,mod2_add_self a,zero_add,zmod2_add_self] at he
    exact he

private def Covered (P : MCProgram N m) (k : ℕ) (W : Submodule F (Fin N → F))
    (S : Finset ((Fin N → F) → F)) :=
  ∀ i ≤ k, earlier P i ≤ PoolRep W (goodSpan P i) S

private lemma advance (P : MCProgram N m) (j : Fin (N+m)) (W : Submodule F (Fin N → F))
    (S : Finset ((Fin N → F) → F)) (h : Covered P j.val W S)
    (hr : j ∈ badWires P → (∃ b, Relation P j b) → ∃ b, Relation P j b ∧
      wires P 0 b ∈ PoolRep W (goodSpan P j.val) S) : Covered P (j.val+1) W S := by
  intro i hi
  by_cases he : i ≤ j.val
  · exact h _ he
  have he' : i = j.val+1 := by omega
  subst i
  have hm := poolRep_mono (W:=W) le_rfl (good_mono P (Nat.le_succ j.val)) (Finset.Subset.refl S)
  have he₀ := (h _ le_rfl).trans hm
  intro f
  rintro ⟨hd,c,a,ha,rfl⟩
  by_cases hz : a j = 0
  · refine he₀ ⟨hd,c,a,fun i hi => ?_,rfl⟩
    have hne : i.val ≠ j.val := fun e => hi ((congrArg a (Fin.ext e)).trans hz)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (ha _ hi)) hne
  have aux : ∃ b : Fin (N+m) → F, b j = 1 ∧ (∀ i, b i ≠ 0 → i.val ≤ j.val) ∧
      IsDegLe 4 (wires P 0 b) ∧ wires P 0 b ∈ PoolRep W (goodSpan P (j.val+1)) S := by
    by_cases hj : j ∈ badWires P
    · obtain ⟨b,hb,he⟩ := hr hj (bad_relation P c a hd j hj hz
        (fun i _ hi => Nat.le_of_lt_succ (ha i hi)))
      exact ⟨b,hb.1,fun i h => (hb.2.1 i h).2,hb.2.2,hm he⟩
    have hg := of_not_not ((bad_mem _ _).not.mp hj)
    have heq : wires P 0 (Pi.single j 1) = P.wireZ2 j := by
      ext x; simp [wires,Pi.single_apply,ite_mul]
    have hg' : IsDegLe 3 (wires P 0 (Pi.single j 1)) := heq ▸ isGoodWire48_deg3 P j hg
    have hs (i) (hi : (Pi.single j 1 : Fin (N+m) → F) i ≠ 0) : i = j := by
      by_contra e; exact hi (Pi.single_eq_of_ne e _)
    refine ⟨Pi.single j 1,Pi.single_eq_same _ _,fun i hi => by rw [hs _ hi],
      isDegLe_mono (by decide : 3 ≤ 4) hg',in_rep ?_⟩
    exact ⟨hg',0,_,fun i hi => by rw [hs _ hi]; exact ⟨Nat.lt_succ_self _,hg⟩,rfl⟩
  obtain ⟨b,hb,hb',hbd,hm'⟩ := aux
  have h' : wires P c a + wires P 0 b ∈ earlier P j.val := by
    refine ⟨isDegLe_add hd hbd,c+0,a+b,fun i hi => ?_,(wires_add _ _ _ _ _).symm⟩
    have hne : i.val ≠ j.val := by
      intro e
      exact hi (by rw [Fin.ext e,Pi.add_apply,hb,(zmod2_eq_zero_or_one _).resolve_left hz,zmod2_add_self])
    apply lt_of_le_of_ne _ hne
    by_cases e : a i = 0
    · exact hb' i (by simpa [e] using hi)
    exact Nat.le_of_lt_succ (ha _ e)
  simpa only [add_assoc,mod2_add_self,add_zero] using Submodule.add_mem _ (he₀ h') hm'

private lemma uniform_relations (P : MCProgram N m) (h : IsDeg3OrArbitraryQuarticQuarticProgram t P)
    (k : ℕ) (hk : k ≤ N+m) :
    ∃ (W : Submodule F (Fin N → F)) (S : Finset ((Fin N → F) → F)),
      (∀ f ∈ S, f ∈ goodSpan P k) ∧ (∀ f ∈ S, onSpace W 2 f) ∧
      Account t (badPrefix P k).card (dim (Fin N → F) - dim W) S.card ∧ Covered P k W S := by
  classical
  induction k with
  | zero =>
    refine ⟨⊤,∅,by simp,by simp,?_,?_⟩
    · simp [Account,badPrefix,limit48,charge,poolPotential,finrank_top]
    intro i hi f
    rintro ⟨_,c,a,ha,rfl⟩
    have he : a = 0 := funext fun l => by by_contra h'; have := ha l h'; omega
    subst a
    have hc : wires P c 0 = fun _ => c := by ext; simp [wires]
    exact in_rep ⟨by rw [hc]; exact isDegLe_const _ _,c,0,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨W,S,hs,hd,hc,hrep⟩ := ih (by omega)
    let j : Fin (N+m) := ⟨k,hk⟩
    have hs' (f) (h : f ∈ S) := good_mono P (Nat.le_succ k) (hs f h)
    by_cases hj : j ∈ badWires P
    · have he : badPrefix P (k+1) = insert j (badPrefix P k) := by
        ext i
        simp only [badPrefix,Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,h'⟩
          by_cases e : i.val = k
          · exact .inl (Fin.ext e)
          exact .inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,h'⟩)
          · exact ⟨hj,Nat.lt_succ_self _⟩
          exact ⟨hi,by omega⟩
      have hcard : (badPrefix P (k+1)).card = (badPrefix P k).card+1 := by
        rw [he,Finset.card_insert_of_notMem (by simp [badPrefix,j])]
      have ht := badPrefix_bound P h (k+1)
      rw [hcard] at ht ⊢
      by_cases hx : ∃ a, Relation P j a
      · obtain ⟨a,ha⟩ := hx
        obtain ⟨n,hn,A,B,hA,hB,heq⟩ := factors P h j a ha
        change n ≤ (badPrefix P (k+1)).card at hn
        rw [hcard] at hn
        obtain ⟨V,T,ht',hd',hc',hr,hz⟩ := expand_pool ht (goodSpan P) (good_mono P) k
          (fun _ hf => hf.1) W S hs hd hc hn A B
          (fun i => hrep k le_rfl (hA i)) (fun i => hrep k le_rfl (hB i))
          (fun i => (hB i).1) (heq ▸ ha.2.2)
        exact ⟨V,T,fun f hf => good_mono P (Nat.le_succ k) (ht' f hf),hd',hc',
          advance P j V T (fun i hi => (hrep i hi).trans (hr i))
            (fun _ _ => ⟨a,ha,by rw [heq]; exact hz⟩)⟩
      · exact ⟨W,S,hs',hd,account_step hc le_rfl (by omega) (by omega),
          advance P j W S hrep (fun _ h => (hx h).elim)⟩
    · have he : badPrefix P (k+1) = badPrefix P k := by
        ext i
        simp only [badPrefix,Finset.mem_filter]
        have hne : i ∈ badWires P → i.val ≠ k := fun hi e => hj ((show i = j from Fin.ext e) ▸ hi)
        grind
      rw [he]
      exact ⟨W,S,hs',hd,hc,advance P j W S hrep (fun h => (hj h).elim)⟩

private lemma eliminate (P : MCProgram N m) (h : IsDeg3OrArbitraryQuarticQuarticProgram t P) :
    ∃ W : Submodule F (Fin N → F), N - dim W ≤ unstructuredDeg8CutBudget t ∧
      ∀ idx ≤ N+m, ∀ c a, (∀ i, a i ≠ 0 → i.val < idx) → IsDegLe 3 (wires P c a) →
        ∃ d b, (∀ i, b i ≠ 0 → i.val < idx ∧ IsGoodWire48 P i) ∧
          ∀ x : W, wires P c a x.val = wires P d b x.val := by
  obtain ⟨W,S,hs,hd,hc,hrep⟩ := uniform_relations P h _ le_rfl
  obtain ⟨V,U,_,_,hcost,hh,hr⟩ :=
    chronological_quad_pool_peeling (goodSpan P) (good_mono P) _ 1 0 S W hs hd
  refine ⟨V,?_,fun idx hi c a ha hda => ?_⟩
  · rw [Module.finrank_fin_fun] at hc
    exact account_finish (badPrefix_bound P h _) hc (by omega)
  · have hm : wires P c a ∈ earlier P idx := ⟨isDegLe_mono (by decide) hda,c,a,ha,rfl⟩
    obtain ⟨g,⟨hg,d,b,hb,rfl⟩,he⟩ := unpack (hr idx (hrep idx hi hm))
    simp only [one_mul,add_zero] at hh
    refine ⟨d,b,hb,fun x => ?_⟩
    have hz := he.vanish hh (on_glob V (isDegLe_add hda hg)) x
    exact (by decide : ∀ a b : F, a+b=0 → a=b) _ _ hz

theorem unstructured_deg8_quartic_quartic_collapse_to_deg3 {N m t₈ : ℕ}
    (P : MCProgram N m) (hhyb : IsDeg3OrArbitraryQuarticQuarticProgram t₈ P) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ unstructuredDeg8CutBudget t₈ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  obtain ⟨W₂,hW₂_tot,hchron_elim⟩ := eliminate P hhyb
  unfold wires at hchron_elim
  -- Rebuild the good gates and compare quotient dimensions as in Track 42.
  have hgate_rebuild : ∀ (g : ℕ) (hg : g < m), ∃ gate' : MCGate N g,
      (IsGoodDeg3Gate P ⟨g, hg⟩ →
        (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsGoodWire48 P ⟨j.1, by omega⟩) ∧
        (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsGoodWire48 P ⟨j.1, by omega⟩) ∧
        ∀ x : W₂, P.wireZ2 ⟨N + g, by omega⟩ x.1 =
          (boolToZ2 gate'.lhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 gate'.rhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      (¬ IsGoodDeg3Gate P ⟨g, hg⟩ → gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := fun g hg => by
    by_cases hgd : IsGoodDeg3Gate P ⟨g, hg⟩
    · have ⟨L₁, L₂, hgt, _, hu3, hv3⟩ := hgd
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x : Fin N → ZMod 2 => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g), (∀ j : Fin (N + g), L'.mask j = true → IsGoodWire48 P ⟨j.1, by omega⟩) ∧
            ∀ x : W₂, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun L hL3 => by
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
            boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβs, hβeq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by simp [αL, hge]))
          (by rw [show (fun x => boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x) =
              (fun x => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1,by omega⟩ x)
              from funext fun x => (hL_eq x).symm]; exact hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβs ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x.1, hβeq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [show β' j = 0 by by_contra hne; exact hj (hβs j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', h1m, h1e⟩ := elimAff L₁ hu3; obtain ⟨L₂', h2m, h2e⟩ := elimAff L₂ hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨h1m, h2m, fun x => by rw [hgt x.1, h1e x, h2e x]⟩, fun h => absurd hgd h⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h => absurd h hgd, fun _ => rfl⟩
  choose gates' hg_good hg_bad using hgate_rebuild
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₂),
      (IsGoodWire48 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsGoodWire48 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx x; by_cases hin : idx < N
      · exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1, mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1],
          fun h => absurd (by simp [IsGoodWire48, hin]) h⟩
      · let g : ℕ := idx - N; have hg : g < m := by omega
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
        rw [hidx_eq, show IsGoodWire48 P ⟨N + g, by omega⟩ ↔ IsGoodDeg3Gate P ⟨g, hg⟩ by simp [IsGoodWire48]]
        constructor
        · intro hgd; obtain ⟨h1m, h2m, hgt⟩ := hg_good g hg hgd
          rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgt x]
          congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun j _ => ?_)
          · cases hm : (gates' g hg).lhs.mask j; · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h1m j hm)]
          · cases hm : (gates' g hg).rhs.mask j; · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h2m j hm)]
        · intro hbad; rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hg_bad g hg hbad]; simp [boolToZ2]
  have hP'_eq0 : ∀ i, (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0) := fun i =>
    if h : IsGoodWire48 P i then Or.inl fun x => (hP'_wires i.1 i.isLt x).1 h
    else Or.inr fun x => (hP'_wires i.1 i.isLt x).2 h
  have hP'_deg3 : ∀ i, IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1) := fun i => by
    by_cases h : IsGoodWire48 P i
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun x => P.wireZ2 i x.1 from funext fun x => (hP'_wires i.1 i.isLt x).1 h]
      exact isDegLe_comp_add (fun x : W₂ => x.1) (fun _ _ => rfl) (isGoodWire48_deg3 P i h)
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun _ => 0 from funext fun x => (hP'_wires i.1 i.isLt x).2 h]
      exact isDegLe_const 3 0
  have hdim_le : degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 := by
    let res : ((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) →ₗ[ZMod 2] (W₂ → ZMod 2) :=
      { toFun := fun f x => f ⟨x.1, trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let qMap := Submodule.mapQ (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2) (degLeSubmodule W₂ 2) res
      (fun f hf => isDegLe_comp_add (fun x : W₂ => (⟨x.1, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))) (fun _ _ => rfl) hf)
    have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => (degLeSubmodule W₂ 2).mkQ (fun x : W₂ => P'.wireZ2 i x.1)) ≤
        Submodule.map qMap (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2).mkQ (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1))) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      dsimp only
      rcases hP'_eq0 i with heq | hzero
      · exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, congrArg (degLeSubmodule W₂ 2).mkQ (funext fun x => (heq x).symm)⟩
      · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = 0 from funext hzero, _root_.map_zero]; exact Submodule.zero_mem _
    exact le_trans (Submodule.finrank_mono hle) (Submodule.finrank_map_le qMap _)
  refine ⟨W₂, P', hW₂_tot, hP'_deg3, hP'_eq0, hdim_le, fun c₀ α h3 => ?_⟩
  obtain ⟨c', β, hβs, hβeq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt)
    h3
  exact ⟨c', β, fun x => by
    rw [hβeq x]; congr 1; exact Finset.sum_congr rfl fun j _ => by
      by_cases hβj : β j = 0; · simp [hβj]
      · rw [(hP'_wires j.1 j.isLt x).1 (hβs j hβj).2]⟩

theorem track48_unstructured_deg8_mm {n t₈ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsDeg3OrArbitraryQuarticQuarticProgram t₈ C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg8CutBudget t₈))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ :=
    unstructured_deg8_quartic_quartic_collapse_to_deg3 C.program hhyb
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n + n * n - finrank (ZMod 2) W₂ ≤
      degQuotDim C.program 2 + (unstructuredDeg8CutBudget t₈) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n + n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot G H fun i j => ?_
  have hout_eq : ∀ x : Fin (n * n + n * n) → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← h1, ← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

theorem track48_unstructured_deg8_matsq_quarter_nsq {n t₈ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsDeg3OrArbitraryQuarticQuarticProgram t₈ C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg8CutBudget t₈))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ :=
    unstructured_deg8_quartic_quartic_collapse_to_deg3 C.program hhyb
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n - finrank (ZMod 2) W₂ ≤
      degQuotDim C.program 2 + (unstructuredDeg8CutBudget t₈) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₂ hW₂_tot G H (fun i j => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    rw [← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

end Circuits
end
end RhoFloor.Frontier.Track48
