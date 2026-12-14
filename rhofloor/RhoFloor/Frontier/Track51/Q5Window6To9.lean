module

public import RhoFloor.Frontier.Track51.HyperbolicDim2kSub1

/-! # Nonlinear sheets and the multiplicity of a binary quadric cover -/

@[expose] public section

namespace RhoFloor.Frontier.Track51

open Module Submodule Classical
open RhoFloor.Frontier.Track20 RhoFloor.Frontier.Track31 RhoFloor.Frontier.Track37
open RhoFloor.Frontier.Track41 RhoFloor.Frontier.Track46

noncomputable section

local notation "𝔽" => ZMod 2
variable {b s : ℕ} {ι : Type*}
local notation "Q" => hyperbolicQ 𝔽 _
local notation "B" => hyperbolicPolar 𝔽 _

def originSheets (A : Sheets b ι) :=
  A.I.filter fun i => (0 : HV b) ∈ affineSheetSet (A.z i) (A.W i)

def ell (A : Sheets b ι) (v : HV b) :=
  ((originSheets A).filter fun i => v ∈ A.W i).card

def half (z : HV b) (W : Flat b) (c : 𝔽) :=
  {p : HV b | p ∈ affineSheetSet z W ∧ B z p = c}

def equator (z : HV b) (W : Flat b) := W ⊓ LinearMap.ker (B z)

def shiftMap (p : HV b) : HV b →ₗ[𝔽] HV b where
  toFun x := x + B p x • p
  map_add' x y := by simp only [map_add,add_smul]; abel
  map_smul' c x := by simp [smul_add,smul_smul]

def shifted (W : Flat b) (p : HV b) := W.map (shiftMap p)

private lemma pol_self (p : HV b) : B p p = 0 := by
  rw [hyperbolicPolar_self, show (2:𝔽) = 0 by decide,zero_mul]

private lemma shift_injective (p : HV b) : Function.Injective (shiftMap p) := by
  apply Function.Involutive.injective
  intro x
  simp [shiftMap,pol_self,add_assoc,add_twice]

private lemma half_coset {z p : HV b} {W : Flat b} {c : 𝔽} (hp : p ∈ half z W c) :
    half z W c = affineSheetSet p (equator z W) := by
  ext q
  change q ∈ affineSheetSet z W ∧ B z q = c ↔ q-p ∈ W ∧ B z (q-p) = 0
  rw [sheet_recenter hp.1,map_sub,sub_eq_zero,hp.2]

private lemma half_polar {z : HV b} {W : Flat b} (hq : ∀ w ∈ W, Q (z+w) = 0)
    {p q : HV b} (hp : p ∈ affineSheetSet z W) (h : q ∈ affineSheetSet z W) :
    B p q = B z q - B z p := by
  have h1 := sheet_phase_on (sheet_at_point hp hq) ((sheet_recenter hp q).mp h)
  have h2 := sheet_phase_on hq ((sheet_recenter hp q).mp h)
  rwa [map_sub,pol_self,sub_zero,← h2,map_sub] at h1

private lemma shifted_eq {z : HV b} {W : Flat b} (hq : ∀ w ∈ W, Q (z+w) = 0)
    {p : HV b} {c : 𝔽} (hp : p ∈ half z W c) :
    (shifted W p : Set (HV b)) = (equator z W : Set (HV b)) ∪ half z W (c+1) := by
  have he (w : HV b) (hw : w ∈ W) : B p w = B z w :=
    (sheet_phase_on (sheet_at_point hp.1 hq) hw).trans (sheet_phase_on hq hw).symm
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    change w + B p w • p ∈ _
    rw [he w hw]
    rcases two_cases (B z w) with h | h
    · rw [h,zero_smul,add_zero]; exact Or.inl ⟨hw,h⟩
    · rw [h,one_smul]
      exact Or.inr ⟨(sheet_recenter hp.1 _).mpr (by simpa using hw),
        by rw [map_add,h,hp.2,add_comm]⟩
  · rintro (hx | hx)
    · refine ⟨x,hx.1,?_⟩
      change x+B p x • p = x
      rw [he x hx.1,show B z x = 0 from hx.2,zero_smul,add_zero]
    · have hw := (sheet_recenter hp.1 x).mp hx.1
      refine ⟨x-p,hw,?_⟩
      change x-p+B p (x-p) • p = x
      rw [he _ hw,map_sub,hx.2,hp.2,add_sub_cancel_left,one_smul,sub_add_cancel]

private lemma card_affineSheet_h {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [DecidableEq V] [Fintype V] (z : V) (W : Submodule K V) :
    (Finset.univ.filter fun p : V => p ∈ affineSheetSet z W).card =
      Fintype.card K ^ finrank K W := by
  have hbij : (Finset.univ.filter fun p : V => p ∈ affineSheetSet z W).card = Fintype.card W :=
    Finset.card_bij (fun p hp => ⟨p - z, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
      (fun w _ => ⟨z + w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (z + w.1) - z ∈ W; simp [w.2]⟩, Subtype.ext (add_sub_cancel_left z w.1)⟩)
  rw [hbij, Module.card_eq_pow_finrank (K := K) (V := W)]

private lemma nonlinear_halves {z : HV b} {W : Flat b}
    (hd : finrank 𝔽 W = b) (hp : hypPerp W = W)
    (hn : (0 : HV b) ∉ affineSheetSet z W) :
    finrank 𝔽 (equator z W) = b-1 ∧ ∀ c, ∃ p ∈ half z W c, half z W c = affineSheetSet p (equator z W) ∧
      (Finset.univ.filter fun v => v ∈ half z W c).card = 2^(b-1) := by
  let f := (B z).comp W.subtype
  have hf : f ≠ 0 := by
    intro h
    have hz : z ∈ hypPerp W := fun x hx => DFunLike.congr_fun h (⟨x,hx⟩ : W)
    rw [hp] at hz
    exact hn (show 0 - z ∈ W by simpa)
  have hE : (LinearMap.ker f).map W.subtype = equator z W := by
    ext x
    exact ⟨fun ⟨y,hy,he⟩ => he ▸ (show (y : HV b) ∈ equator z W from ⟨y.2,hy⟩),
      fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  have he : finrank 𝔽 (equator z W) = b-1 := by
    rw [← hE,← (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq]
    have := Dual.finrank_ker_add_one_of_ne_zero hf
    omega
  refine ⟨he,fun c => ?_⟩
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_ne_zero hf c
  have hz : z+w.val ∈ half z W c := ⟨show z+w.val-z ∈ W by simp,
    by rw [map_add,pol_self,zero_add]; exact hw⟩
  refine ⟨_,hz,half_coset hz,?_⟩
  rw [half_coset hz,card_affineSheet_h,ZMod.card,he]

lemma shifted_geom {z : HV b} {W : Flat b} (hd : finrank 𝔽 W = b)
    (hq : ∀ w ∈ W, Q (z+w) = 0) {p : HV b} (hp : p ∈ affineSheetSet z W) :
    finrank 𝔽 (shifted W p) = b ∧ ∀ v ∈ shifted W p, Q v = 0 := by
  refine ⟨(Submodule.equivMapOfInjective _ (shift_injective p) W).finrank_eq.symm.trans hd, ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  change Q (w+B p w • p) = 0
  have h := sheet_at_point hp hq
  rcases two_cases (B p w) with he | he
  · rw [he,zero_smul,add_zero,← sheet_phase_on h hw,he]
  · rw [he,one_smul,add_comm]; exact h _ hw

lemma shifted_inter {z : HV b} {W : Flat b} (hq : ∀ w ∈ W, Q (z+w) = 0)
    {p q : HV b} (hp : p ∈ half z W 0) (h : q ∈ half z W 1) :
    shifted W p ⊓ shifted W q = equator z W := by
  ext v
  rw [Submodule.mem_inf]
  change (v ∈ (shifted W p : Set (HV b)) ∧ v ∈ (shifted W q : Set (HV b))) ↔ _
  rw [shifted_eq hq hp,shifted_eq hq h,zero_add,add_twice]
  simp only [Set.mem_union,SetLike.mem_coe]
  exact ⟨fun ⟨h₁,h₂⟩ => h₁.elim id fun a => h₂.elim id fun b =>
    (one_ne_zero (a.2.symm.trans b.2)).elim,fun h => ⟨.inl h,.inl h⟩⟩

lemma ell_le_freq (S : Sheets b ι) (p : HV b) : ell S p ≤ S.freq p :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

def side (W : Flat b) := finrank 𝔽 ↥(W ⊓ stdW0 𝔽 b) % 2

private lemma lin_mem (A : Sheets b ι) {i : ι} (hi : i ∈ originSheets A) (p : HV b) :
    p ∈ affineSheetSet (A.z i) (A.W i) ↔ p ∈ A.W i := by
  rw [sheet_recenter (Finset.mem_filter.mp hi).2, sub_zero]


theorem f2_odd_cover_same_ruling_hits (A : Sheets b ι) (ho : b % 2 = 1)
    {i j : ι} (hi : i ∈ A.I) (hj : j ∈ originSheets A)
    {p : HV b} (hp : p ∈ affineSheetSet (A.z i) (A.W i)) (hpj : p ∈ A.W j)
    (he : side (A.W j) = side (shifted (A.W i) p)) :
    2 ≤ ((Finset.univ.filter fun p => p ∈ affineSheetSet (A.z i) (A.W i)).filter fun v => v ∈ A.W j).card := by
  have hj' := (Finset.mem_filter.mp hj).1
  have hq : ∀ v ∈ A.W j, Q v = 0 := by
    intro v hv
    simpa using sheet_at_point (Finset.mem_filter.mp hj).2 (A.inside _ hj') v hv
  obtain ⟨hd,hu⟩ := shifted_geom (A.dim _ hi) (A.inside _ hi) hp
  have hpar := hyperbolic_max_ts_inter_parity (A.W j) (shifted (A.W i) p) (A.dim _ hj') hd hq hu
  have hr : 1 ≤ finrank 𝔽 ↥(A.W j ⊓ shifted (A.W i) p) := by
    unfold side at he
    exact (show ∀ b u v w : ℕ, b%2=1 → u%2=v%2 → w%2=(b+u+v)%2 → 1 ≤ w by omega)
      _ _ _ _ ho he hpar
  have hperp : p ∈ hypPerp (A.W j) := by rw [A.perp hj']; exact hpj
  have hfix (v) (hv : v ∈ A.W j) : shiftMap p v = v := by
    change v+B p v • p = v
    rw [hperp _ hv,zero_smul,add_zero]
  have heq : (A.W j).map (shiftMap p) = A.W j := by
    ext v
    exact ⟨fun ⟨u,hu,h⟩ => h ▸ (hfix u hu).symm ▸ hu,fun h => ⟨v,h,hfix v h⟩⟩
  have hr' : 1 ≤ finrank 𝔽 ↥(A.W i ⊓ A.W j) := by
    rw [inf_comm,(Submodule.equivMapOfInjective _ (shift_injective p) _).finrank_eq,
      Submodule.map_inf _ (shift_injective p),heq]
    exact hr
  simp_rw [← lin_mem A hj]
  rw [Finset.filter_filter,f2_affine_sheet_inter_card_eq _ _ _ _ (A.dim _ hi) (A.dim _ hj')
    (A.inside _ hi) (A.inside _ hj')]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hr'

theorem f2_odd_cover_half_split_bomb (hb : 2 ≤ b) (_hs2 : 2 ≤ s) (S : Sheets b ι)
    (hc : S.covers) (hs : S.I.card = 2^(b-1)+s)
    {i : ι} (hi : i ∈ S.I) (hnl : (0 : HV b) ∉ affineSheetSet (S.z i) (S.W i)) :
    let A := half (S.z i) (S.W i)
    let H := equator (S.z i) (S.W i)
    A 0 ∪ A 1 = affineSheetSet (S.z i) (S.W i) ∧ Disjoint (A 0) (A 1) ∧
    finrank 𝔽 H = b-1 ∧
    (∀ c, ∃ p ∈ A c, A c = affineSheetSet p H ∧
      (Finset.univ.filter fun v => v ∈ A c).card = 2^(b-1)) ∧
    (∀ c, ∀ p ∈ A c, ∀ q ∈ A c, shifted (S.W i) p = shifted (S.W i) q) ∧
    (∀ p ∈ A 0, ∀ q ∈ A 1, shifted (S.W i) p ⊓ shifted (S.W i) q = H ∧
      B p q = 1 ∧ Q (p+q) = 1 ∧ ell S p + ell S q ≤ s) ∧
    (∀ c, ∀ p ∈ A c, finrank 𝔽 (shifted (S.W i) p) = b ∧
        ∀ v ∈ shifted (S.W i) p, Q v = 0) ∧
    (∀ p ∈ A 0, ∀ q ∈ A 1, side (shifted (S.W i) p) ≠ side (shifted (S.W i) q)) ∧
    ∀ α ∈ originSheets S, ¬ ((∃ p ∈ A 0, p ∈ S.W α) ∧ (∃ q ∈ A 1, q ∈ S.W α)) := by
  intro A H
  obtain ⟨hd,ha⟩ := nonlinear_halves (S.dim i hi) (S.perp hi) hnl
  have hq := S.inside i hi
  have hpq (p) (hp : p ∈ A 0) (q) (h : q ∈ A 1) : B p q = 1 := by
    rw [half_polar hq hp.1 h.1,h.2,hp.2,sub_zero]
  refine ⟨?_,?_,hd,ha,?_,?_,?_,?_,?_⟩
  · ext p
    exact ⟨fun h => h.elim And.left And.left,fun h => (two_cases (B (S.z i) p)).elim
      (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr ⟨h,e⟩)⟩
  · exact Set.disjoint_left.mpr fun _ h h' => zero_ne_one (h.2.symm.trans h'.2)
  · intro c p hp q h
    exact SetLike.coe_injective ((shifted_eq hq hp).trans (shifted_eq hq h).symm)
  · intro p hp q h
    refine ⟨shifted_inter hq hp h,hpq p hp q h,?_,?_⟩
    · have hp0 : Q p = 0 := by simpa using hq _ hp.1
      have hq0 : Q q = 0 := by simpa using hq _ h.1
      rw [hyperbolicQ_add,hp0,hq0,hpq p hp q h,zero_add,add_zero]
    · have ht := f2_odd_cover_hyperbolic_triangle_ineq S (by omega) hc hs p q (hpq p hp q h)
      have hmem : p+q ∈ S.W i := by
        have hneg : -q = q := neg_eq_of_add_eq_zero_left (add_twice q)
        rw [← hneg,← sub_eq_add_neg]; exact (sheet_recenter h.1 _).mp hp.1
      have hv : 0 < S.freq (p+q) := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hmem⟩⟩
      have := ell_le_freq S p
      have := ell_le_freq S q
      omega
  · exact fun c p hp => shifted_geom (S.dim _ hi) hq hp.1
  · intro p hp q h
    obtain ⟨d₀,g₀⟩ := shifted_geom (S.dim _ hi) hq hp.1
    obtain ⟨d₁,g₁⟩ := shifted_geom (S.dim _ hi) hq h.1
    have hpar := hyperbolic_max_ts_inter_parity _ _ d₀ d₁ g₀ g₁
    rw [shifted_inter hq hp h,hd] at hpar
    unfold side
    exact (show ∀ b u v : ℕ, 2 ≤ b → (b-1)%2=(b+u+v)%2 → u%2 ≠ v%2 by omega)
      _ _ _ hb hpar
  · rintro α hα ⟨⟨p,hp,hp'⟩,⟨q,h,h'⟩⟩
    have h0 : p ∈ hypPerp (S.W α) := by rw [S.perp (Finset.mem_filter.mp hα).1]; exact hp'
    exact one_ne_zero ((hpq p hp q h).symm.trans (h0 _ h'))

private lemma card_filter_add_not_h {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

open Classical in
private lemma card_sub_nz_h {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [DecidableEq V] [Fintype V] (U : Submodule K V) :
    ((Finset.univ.filter fun p : V => p ∈ U).erase 0).card =
      Fintype.card K ^ finrank K U - 1 := by
  have h0 : (0 : V) ∈ Finset.univ.filter fun p : V => p ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.zero_mem⟩
  rw [Finset.card_erase_of_mem h0]
  have hcard : (Finset.univ.filter fun p : V => p ∈ U).card = Fintype.card U :=
    (Fintype.card_subtype (· ∈ U)).symm
  rw [hcard, Module.card_eq_pow_finrank (K := K) (V := U)]

private lemma sum_mult_pair_eq_h {α β : Type*} [DecidableEq β]
    (S : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
      ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, (S.filter fun a => R a b₁ ∧ R a b₂).card := by
  classical
  have hpt : ∀ a ∈ S,
      (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
        ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0 := fun a _ => by
    let Ia := I.filter fun b => R a b
    calc Ia.card * (Ia.card - 1)
        = ∑ b₁ ∈ Ia, (Ia.erase b₁).card := by
            rw [Finset.sum_congr rfl fun b₁ hb₁ => Finset.card_erase_of_mem hb₁]; simp
      _ = ∑ b₁ ∈ Ia, ∑ b₂ ∈ I.erase b₁, if R a b₂ then 1 else 0 := Finset.sum_congr rfl fun b₁ _ => by
            rw [← Finset.card_filter]; congr 1; ext b₂
            simp only [Ia, Finset.mem_erase, Finset.mem_filter]; tauto
      _ = ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            by_cases h1 : R a b₁
            · simp [h1]
            · simp [h1]
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b₂ _ => (Finset.card_filter _ _).symm

private def nonlin (A : Sheets 5 ι) :=
  A.I.filter fun i => (0 : HV 5) ∉ affineSheetSet (A.z i) (A.W i)
private def Fstar := Finset.univ.filter fun v : HV 5 => Q v = 0 ∧ v ≠ 0
private def triples (A : Sheets 5 ι) := Fstar.filter fun p => ell A p = 3
private def uncovered (A : Sheets 5 ι) := Fstar.filter fun p => ell A p = 0
private def pts (A : Sheets 5 ι) (i : ι) :=
  Finset.univ.filter fun v => v ∈ affineSheetSet (A.z i) (A.W i)
private def hits (A : Sheets 5 ι) (i : ι) := (pts A i).filter fun v => ell A v ≠ 0

variable (A : Sheets 5 ι)

private lemma lin_le (hc : A.covers) (hm : A.I.card = 19) {v : HV 5} (hv : v ≠ 0) :
    ell A v ≤ 3 := by
  apply (ell_le_freq A v).trans
  by_cases h : v ∈ A.satSpace 3
  · exact (sat_value A (by decide) hc hm (by decide) h hv).le
  exact (freq_lt_outside A (by decide) hc hm h).le

private lemma triple_mem (hc : A.covers) (hm : A.I.card = 19) {v : HV 5}
    (ht : v ∈ triples A) : v ∈ A.satSpace 3 := by
  by_contra h
  exact (freq_lt_outside A (by decide) hc hm h).not_ge
    ((Finset.mem_filter.mp ht).2 ▸ ell_le_freq A v)

private def g := ((originSheets A).filter fun i => side (A.W i) = 0).card
private def l := ((originSheets A).filter fun i => ¬ side (A.W i) = 0).card
private def pairs := g A * (g A - 1) + l A * (l A - 1)

private lemma missing_plus_triples (hc : A.covers) (hm : A.I.card = 19) :
    pairs A + 1054 ≤ 62 * (originSheets A).card + 2 * (uncovered A).card + 2 * (triples A).card := by
  let V := HV 5
  let W'' := A.W
  let Ilin := originSheets A
  let mlin := fun p : V => (Ilin.filter fun i => p ∈ W'' i).card
  let Fnz := Finset.univ.filter fun v : V => Q v = 0 ∧ v ≠ 0
  let U0 := Fnz.filter fun p => mlin p = 0
  let Tlin := Fnz.filter fun p => mlin p = 3
  have hIlin_Q : ∀ i ∈ Ilin, ∀ p ∈ W'' i, Q p = 0 := by
    intro i hi p hp
    simpa using sheet_at_point (Finset.mem_filter.mp hi).2 (A.inside i (Finset.mem_filter.mp hi).1) p hp
  have hdim'' := A.dim
  have hmlin_le3 : ∀ p ∈ Fnz, mlin p ≤ 3 :=
    fun _ hp => lin_le A hc hm (Finset.mem_filter.mp hp).2.2
  have hmlin_ge1_outside : ∀ p ∈ Fnz, p ∉ U0 → 1 ≤ mlin p := by
    intro p hp h
    exact Nat.one_le_iff_ne_zero.mpr (fun he => h (Finset.mem_filter.mpr ⟨hp,he⟩))
  have hFnz_card : Fnz.card = 527 := by
    have hF0 : (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0).card = 528 := by
      have h0 := hyperbolic_fiber0_card_general (K := ZMod 2) (b := 5) (by omega)
      rw [ZMod.card] at h0; norm_num at h0
      rw [← h0]
      exact Finset.card_bij (fun p _ => p)
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (fun _ _ _ _ h => h)
        (fun p hp => ⟨p, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
    have h0_mem : (0 : V) ∈ Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
  have hsum_mlin : ∑ p ∈ Fnz, mlin p = Ilin.card * 31 := by
    rw [incidence_sum]
    have heach : ∀ α ∈ Ilin, (Fnz.filter fun p => p ∈ W'' α).card = 31 := fun α hα => by
      have hαI := (Finset.mem_filter.mp hα).1
      have hEq : Fnz.filter (fun p => p ∈ W'' α) = (Finset.univ.filter fun p : V => p ∈ W'' α).erase 0 := by
        ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨hIlin_Q α hα p hpW, hp0⟩, hpW⟩⟩
      rw [hEq, card_sub_nz_h (W'' α), hdim'' α hαI, ZMod.card]; norm_num
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hpair : pairs A ≤ ∑ p ∈ Fnz, mlin p * (mlin p - 1) := by
    let G0 := Ilin.filter fun α => finrank (ZMod 2) ↥(W'' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0
    let L0 := Ilin.filter fun α => ¬ (finrank (ZMod 2) ↥(W'' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0)
    have hsame : ∀ α₁ ∈ Ilin, ∀ α₂ ∈ Ilin,
        finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5) % 2 = finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5) % 2 →
        1 ≤ (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card := fun α₁ h1 α₂ h2 hpar => by
      have hodd := hyperbolic_max_ts_inter_parity (W'' α₁) (W'' α₂) (hdim'' α₁ (Finset.mem_filter.mp h1).1)
        (hdim'' α₂ (Finset.mem_filter.mp h2).1) (hIlin_Q α₁ h1) (hIlin_Q α₂ h2)
      have hd1 : 1 ≤ finrank (ZMod 2) ↥(W'' α₁ ⊓ W'' α₂) := by
        have hpar' : finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5) % 2 =
            finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5) % 2 := hpar
        set s1 := finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5)
        set s2 := finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5)
        set w := finrank (ZMod 2) ↥(W'' α₁ ⊓ W'' α₂)
        change w % 2 = (5 + s1 + s2) % 2 at hodd
        omega
      have hEq : Fnz.filter (fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂) =
          (Finset.univ.filter fun p : V => p ∈ (W'' α₁ ⊓ W'' α₂ : Submodule (ZMod 2) V)).erase 0 := by
        ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
        exact ⟨fun ⟨⟨_, hp0⟩, a, b⟩ => ⟨hp0, a, b⟩, fun ⟨hp0, a, b⟩ => ⟨⟨hIlin_Q α₁ h1 p a, hp0⟩, a, b⟩⟩
      rw [hEq, card_sub_nz_h (W'' α₁ ⊓ W'' α₂), ZMod.card]
      have : 2 ^ 1 ≤ 2 ^ finrank (ZMod 2) ↥(W'' α₁ ⊓ W'' α₂) := Nat.pow_le_pow_right (by omega) hd1; omega
    have hfam : ∀ A : Finset ι, A ⊆ Ilin →
        (∀ α₁ ∈ A, ∀ α₂ ∈ A, finrank (ZMod 2) ↥(W'' α₁ ⊓ stdW0 (ZMod 2) 5) % 2 =
          finrank (ZMod 2) ↥(W'' α₂ ⊓ stdW0 (ZMod 2) 5) % 2) →
        A.card * (A.card - 1) ≤ ∑ α₁ ∈ A, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
      fun A hAI hpar => calc
        A.card * (A.card - 1) = ∑ α₁ ∈ A, ∑ _α₂ ∈ A.erase α₁, 1 := by
          rw [Finset.sum_congr rfl fun α₁ hα₁ => by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα₁]]
          simp
        _ ≤ ∑ α₁ ∈ A, ∑ α₂ ∈ A.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
          Finset.sum_le_sum fun α₁ h1 => Finset.sum_le_sum fun α₂ h2 =>
            hsame α₁ (hAI h1) α₂ (hAI (Finset.mem_of_mem_erase h2)) (hpar α₁ h1 α₂ (Finset.mem_of_mem_erase h2))
        _ ≤ ∑ α₁ ∈ A, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase _ hAI)
    have hsum_gl : G0.card * (G0.card - 1) + L0.card * (L0.card - 1) ≤ ∑ p ∈ Fnz, mlin p * (mlin p - 1) := by
      rw [sum_mult_pair_eq_h]
      have hsplit : ∑ α₁ ∈ Ilin, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card =
          ∑ α₁ ∈ G0, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card +
          ∑ α₁ ∈ L0, ∑ α₂ ∈ Ilin.erase α₁, (Fnz.filter fun p => p ∈ W'' α₁ ∧ p ∈ W'' α₂).card :=
        (Finset.sum_filter_add_sum_filter_not Ilin _ _).symm
      rw [hsplit]
      exact Nat.add_le_add
        (hfam G0 (Finset.filter_subset _ _) fun α₁ h1 α₂ h2 =>
          (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        (hfam L0 (Finset.filter_subset _ _) fun α₁ h1 α₂ h2 => by
          have h1ne := (Finset.mem_filter.mp h1).2; have h2ne := (Finset.mem_filter.mp h2).2; omega)
    exact hsum_gl
  change pairs A + 1054 ≤ 62 * Ilin.card + 2 * U0.card + 2 * Tlin.card
  suffices hsum_u_T : pairs A + 1054 ≤ 62 * Ilin.card + 2 * U0.card + 2 * Tlin.card from hsum_u_T
  ·
    have hpt : ∀ p ∈ Fnz, mlin p * (mlin p - 1) + 2 ≤ 2 * mlin p + (if p ∈ U0 then 2 else 0) + (if mlin p = 3 then 2 else 0) :=
      fun p hp => by
        have hle3 := hmlin_le3 p hp
        by_cases hpU : p ∈ U0
        · have hm0 : mlin p = 0 := (Finset.mem_filter.mp hpU).2; simp [hpU, hm0]
        · have hm1 := hmlin_ge1_outside p hp hpU
          simp only [hpU, ↓reduceIte, add_zero]
          interval_cases h : mlin p <;> decide
    have hU0_sub : U0 ⊆ Fnz := (Finset.filter_subset _ _)
    have hsum_le : ∑ p ∈ Fnz, (mlin p * (mlin p - 1) + 2) ≤
        ∑ p ∈ Fnz, (2 * mlin p + (if p ∈ U0 then 2 else 0) + (if mlin p = 3 then 2 else 0)) :=
      Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum_mlin, Finset.sum_const, smul_eq_mul, hFnz_card, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hsum_le
    have hEqU : Fnz.filter (fun p => p ∈ U0) = U0 := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hU0_sub h, h⟩⟩
    rw [hEqU] at hsum_le; change _ ≤ _ + _ + Tlin.card * 2 at hsum_le
    omega

private lemma slice_bound (z : HV 5) (W U : Flat 5) :
    ((Finset.univ.filter fun p => p ∈ affineSheetSet z W).filter fun p => p ∈ U).card ≤
      2 ^ finrank 𝔽 ↥(W ⊓ U) := by
  let D := (Finset.univ.filter fun p => p ∈ affineSheetSet z W).filter fun p => p ∈ U
  change D.card ≤ _
  rcases D.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  have hh : D ⊆ Finset.univ.filter fun v => v ∈ affineSheetSet p (W ⊓ U) := by
    intro v hv
    obtain ⟨hp,hpU⟩ := Finset.mem_filter.mp hp
    obtain ⟨hv,hvU⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨(sheet_recenter (Finset.mem_filter.mp hp).2 v).mp (Finset.mem_filter.mp hv).2, U.sub_mem hvU hpU⟩⟩
  have h := Finset.card_le_card hh
  rwa [card_affineSheet_h,ZMod.card] at h


private lemma uncovered_bound (hc : A.covers) :
    (uncovered A).card + ∑ i ∈ nonlin A, (hits A i).card ≤ (nonlin A).card * 32 := by
  let U := fun i => (pts A i).filter fun p => ell A p = 0
  have hs : uncovered A ⊆ (nonlin A).biUnion U := by
    intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi,hp⟩ := hc p (Finset.mem_filter.mp hp).2.1
    have hn : i ∈ nonlin A := by
      refine Finset.mem_filter.mpr ⟨hi,fun h => ?_⟩
      have hl : i ∈ originSheets A := Finset.mem_filter.mpr ⟨hi,h⟩
      have hh : 0 < ell A p := Finset.card_pos.mpr
        ⟨i,Finset.mem_filter.mpr ⟨hl,(lin_mem A hl p).mp hp⟩⟩
      omega
    exact Finset.mem_biUnion.mpr ⟨i,hn,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hp⟩, he⟩⟩
  have hu : ∀ i ∈ nonlin A, (U i).card + (hits A i).card = 32 := by
    intro i hi
    have hh : (U i).card + (hits A i).card = (pts A i).card :=
      card_filter_add_not_h (pts A i) (fun p => ell A p = 0)
    have he : (pts A i).card = 32 := by
      unfold pts; rw [card_affineSheet_h,A.dim i (Finset.mem_filter.mp hi).1,ZMod.card]; decide
    exact hh.trans he
  refine (Nat.add_le_add_right ((Finset.card_le_card hs).trans Finset.card_biUnion_le) _).trans ?_
  rw [← Finset.sum_add_distrib,Finset.sum_congr rfl hu,Finset.sum_const,smul_eq_mul]


private def tHits (i : ι) := ((pts A i).filter fun v => v ∈ triples A).card
private def cost (i : ι) : ℕ := 2 ^ finrank 𝔽 ↥(A.W i ⊓ A.satSpace 3)

private lemma weighted_lower {i : ι} (hi : i ∈ A.I) {c : 𝔽} {u : HV 5}
    (hu : u ∈ half (A.z i) (A.W i) c) :
    (originSheets A).card + min (g A) (l A) ≤
      ∑ v ∈ pts A i, (if B (A.z i) v = c then 1 else 2) * ell A v := by
  let w := fun v => if B (A.z i) v = c then 1 else 2
  let a := side (shifted (A.W i) u)
  let J := originSheets A
  have he : min (g A) (l A) ≤ (J.filter fun j => side (A.W j) = a).card := by
    by_cases h : a = 0
    · rw [h]; exact min_le_left _ _
    refine (min_le_right _ _).trans (Finset.card_le_card ?_)
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    unfold a side at *
    omega
  have hf (j) (hj : j ∈ J) :
      1 + (if side (A.W j) = a then 1 else 0) ≤ ∑ v ∈ pts A i, if v ∈ A.W j then w v else 0 := by
    have hj' := (Finset.mem_filter.mp hj).1
    obtain ⟨p,hp,hpj⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general _ _ _ _
      (A.dim _ hi) (A.dim _ hj') (A.inside _ hi) (A.inside _ hj')
    have hpj' := (lin_mem A hj p).mp hpj
    rw [← Finset.sum_filter]
    have hw : w p ≤ ∑ v ∈ (pts A i).filter (fun v => v ∈ A.W j), w v :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hpj'⟩)
    by_cases h : B (A.z i) p = c
    · split
      · next ha =>
          have hshift : shifted (A.W i) u = shifted (A.W i) p :=
            SetLike.coe_injective ((shifted_eq (A.inside _ hi) hu).trans
              (shifted_eq (A.inside _ hi) (show p ∈ half _ _ c from ⟨hp,h⟩)).symm)
          unfold a at ha
          rw [hshift] at ha
          refine (f2_odd_cover_same_ruling_hits A (by decide) hi hj hp hpj' ha).trans ?_
          simpa [pts] using (Finset.sum_le_sum (s := (pts A i).filter fun v => v ∈ A.W j)
            (f := fun _ => 1) (g := w) (fun v _ => by unfold w; split <;> decide))
      · simpa [w,h] using hw
    · simp only [w,h,↓reduceIte] at hw
      split <;> exact le_trans (by decide) hw
  have hs := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,← Finset.card_filter,Finset.sum_comm] at hs
  refine ((Nat.add_le_add_left he _).trans hs).trans_eq ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold ell
  rw [Finset.card_filter,Finset.mul_sum]
  simp [J,w]

private lemma per_sheet (hc : A.covers) (hm : A.I.card = 19) {i : ι} (hi : i ∈ nonlin A) :
    (originSheets A).card + min (g A) (l A) ≤ 2 * (hits A i).card + tHits A i := by
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,_,_,ha,_,hpq,_⟩ := f2_odd_cover_half_split_bomb (s := 3) (by decide)
    (by decide) A hc hm hi hn
  have light : ∃ c : 𝔽, ∀ p ∈ affineSheetSet (A.z i) (A.W i), B (A.z i) p ≠ c → ell A p ≤ 1 := by
    by_cases h : ∃ p ∈ half (A.z i) (A.W i) 0, 2 ≤ ell A p
    · obtain ⟨p,hp,he⟩ := h
      refine ⟨0,fun q hq h => ?_⟩
      have := (hpq p hp q ⟨hq,(two_cases _).resolve_left h⟩).2.2.2
      omega
    · exact ⟨1,fun p hp h' => Nat.le_of_not_gt fun he =>
        h ⟨p,⟨hp,(two_cases _).resolve_right h'⟩,he⟩⟩
  obtain ⟨c,hl⟩ := light
  obtain ⟨u,hu,_⟩ := ha c
  refine (weighted_lower A hi hu).trans ?_
  unfold hits tHits
  rw [Finset.card_filter,Finset.card_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  have hp := (Finset.mem_filter.mp hv).2
  have hnz : v ≠ 0 := by rintro rfl; contradiction
  have hle := lin_le A hc hm hnz
  have htr : ell A v = 3 → v ∈ triples A := fun he => Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using A.inside i hi _ hp,hnz⟩,he⟩
  by_cases he : B (A.z i) v = c
  · rw [ite_eq_left he,one_mul]
    by_cases ht : ell A v = 3
    · simp [ht,htr ht]
    split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  have h1 := hl v hp he
  rw [ite_eq_right he]
  split_ifs <;> simp only [mul_one,mul_zero] <;> omega


private def satPts := Finset.univ.filter fun v => v ∈ A.satSpace 3
private def extra (v : HV 5) :=
  ((nonlin A).filter fun i => v ∈ affineSheetSet (A.z i) (A.W i)).card

private lemma cost_split (hc : A.covers) (hm : A.I.card = 19) :
    ∑ v ∈ satPts A, ell A v + ∑ i ∈ nonlin A, cost A i =
      16 + 3 * 2 ^ finrank 𝔽 (A.satSpace 3) := by
  have he : ∑ v ∈ satPts A, ell A v = ∑ i ∈ originSheets A, cost A i := by
    unfold ell
    rw [incidence_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold cost satPts
    rw [Finset.filter_filter,← flat_size,inf_comm]
    simp only [Submodule.mem_inf]
  rw [he]
  exact (Finset.sum_filter_add_sum_filter_not A.I
    (fun i => (0 : HV 5) ∈ affineSheetSet (A.z i) (A.W i)) (cost A)).trans
    (f2_odd_cover_saturated_partition_sum A (by decide) hc (s := 3) hm (by decide))

private lemma sat_budget (hc : A.covers) (hm : A.I.card = 19)
    (hq : ∀ v ∈ A.satSpace 3, Q v = 0) :
    (originSheets A).card + 2 * (triples A).card + ∑ i ∈ nonlin A, tHits A i ≤
      17 + 2 * 2 ^ finrank 𝔽 (A.satSpace 3) ∧
    (originSheets A).card + 3 * (triples A).card + ∑ i ∈ nonlin A, cost A i ≤
      16 + 3 * 2 ^ finrank 𝔽 (A.satSpace 3) := by
  let F := satPts A
  let T := triples A
  let k := (originSheets A).card
  have h0 : (0 : HV 5) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero_mem _⟩
  have hT : F.filter (fun p => p ∈ T) = T := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right,fun hp =>
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,triple_mem A hc hm hp⟩,hp⟩⟩
  have hE : ∑ v ∈ F, extra A v ≤ ∑ i ∈ nonlin A, cost A i := by
    unfold extra
    rw [incidence_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (Finset.card_le_card ?_).trans (slice_bound (A.z i) (A.W i) (A.satSpace 3))
    intro p hp
    simpa only [F,satPts,Finset.mem_filter,and_assoc,and_comm,and_left_comm] using hp
  have htr : ∑ v ∈ T, extra A v = ∑ i ∈ nonlin A, tHits A i := by
    unfold extra
    rw [incidence_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold tHits pts
    congr 1
    ext v
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
  have hpoint (p) (hp : p ∈ F) :
      ((if p = 0 then k else 0) + (if p ∈ T then 3 else 0) ≤ ell A p) ∧
      ((if p = 0 then k else 0) + 1 + (if p ∈ T then 2 + extra A p else 0) ≤
        ell A p + extra A p + (if p = 0 then 1 else 0)) := by
    by_cases he : p = 0
    · subst p
      have ht : (0 : HV 5) ∉ T := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2 rfl
      have hk : ell A 0 = k := by simp [ell,k]
      simp [ht,hk]
    by_cases ht : p ∈ T
    · have h3 : ell A p = 3 := (Finset.mem_filter.mp ht).2
      simp [he,ht,h3,← add_assoc]
    have hpos : 1 ≤ ell A p + extra A p := by
      obtain ⟨i,hi,hp⟩ := hc p (hq _ (Finset.mem_filter.mp hp).2)
      by_cases ho : (0 : HV 5) ∈ affineSheetSet (A.z i) (A.W i)
      · have hj : i ∈ originSheets A := Finset.mem_filter.mpr ⟨hi,ho⟩
        exact (show 0 < ell A p from Finset.card_pos.mpr
          ⟨i,Finset.mem_filter.mpr ⟨hj,(lin_mem A hj _).mp hp⟩⟩).trans_le (Nat.le_add_right ..)
      exact (show 0 < extra A p from Finset.card_pos.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,ho⟩,hp⟩⟩).trans_le (Nat.le_add_left ..)
    simp [he,ht,hpos]
  have h1 := Finset.sum_le_sum fun p hp => (hpoint p hp).1
  have h2 := Finset.sum_le_sum fun p hp => (hpoint p hp).2
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left h0,← Finset.sum_filter,hT,
    Finset.sum_const,smul_eq_mul] at h1
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left h0,Finset.sum_const,smul_eq_mul,
    mul_one] at h2
  rw [← Finset.sum_filter,hT,Finset.sum_add_distrib,htr,Finset.sum_const,smul_eq_mul] at h2
  have hf : F.card = 2 ^ finrank 𝔽 (A.satSpace 3) := flat_size _
  have := cost_split A hc hm
  unfold F T k at *
  omega


private lemma arithmetic {g l k q v : ℕ} (lo : 10 ≤ k) (hi : k ≤ 15) (hgl : g+l=k)
    (hn : k+q=19) (hv : v ≤ 8)
    (h : g*(g-1)+l*(l-1)+q*(k+min g l)+3*k ≤ 179+2*v) :
    k = 10 ∧ q = 9 ∧ min g l = 3 ∧ g*(g-1)+l*(l-1) = 48 ∧ v = 8 := by
  have core (x y : ℕ) (he : x+y=k) (hle : x ≤ y)
      (hh : x*(x-1)+y*(y-1)+q*(k+x)+3*k ≤ 179+2*v) :
      k=10 ∧ q=9 ∧ x=3 ∧ x*(x-1)+y*(y-1)=48 ∧ v=8 := by
    have hx : x ≤ 7 := by omega
    have e (a : ℕ) : a*(a-1)+a = a*a := by
      cases a with
      | zero => rfl
      | succ a => rw [Nat.succ_sub_one,mul_add, mul_one]
    have bound : 2*x*x + 19*x + 21*k ≤ 179 + 2*v + 3*k*x := by
      nlinarith only [hh,e x,e y,congrArg (· * (k+x)) hn,congrArg (· * k) he,
        congrArg (· * x) he,congrArg (· * y) he]
    interval_cases x <;> try omega
    have hy : y = 7 := by omega
    subst y
    omega
  rcases le_total g l with he | he
  · rw [min_eq_left he] at *
    exact core g l hgl he h
  · rw [min_eq_right he,add_comm (g*(g-1))] at h ⊢
    exact core l g (add_comm _ _ |>.trans hgl) he h

private lemma even_cost_bound (hc : A.covers) (hm : A.I.card = 19)
    (hq : ∀ v ∈ A.satSpace 3, Q v = 0) (hd : finrank 𝔽 (A.satSpace 3) = 3)
    (hs : (originSheets A).card + min (g A) (l A) = 13)
    (i : ι) (hi : i ∈ nonlin A) : 14 ≤ 2 * (hits A i).card + cost A i := by
  have hi' := (Finset.mem_filter.mp hi).1
  have ht : tHits A i ≤ cost A i := by
    refine (Finset.card_le_card ?_).trans (slice_bound (A.z i) (A.W i) (A.satSpace 3))
    exact fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
      triple_mem A hc hm (Finset.mem_filter.mp h).2⟩
  have hper := per_sheet A hc hm hi
  rw [hs] at hper
  have hpos : finrank 𝔽 ↥(A.W i ⊓ A.satSpace 3) ≠ 0 := by
    intro he
    have hh := lagrangian_inf_perp (A.satSpace 3) (A.W i) (A.dim _ hi') (A.perp hi')
    rw [he,hd] at hh
    have hd1 : finrank 𝔽 ↥(A.W i ⊓ hypPerp (A.satSpace 3)) = 2 := by omega

    have hs : hits A i ⊆ (pts A i).filter (fun p => p ∈ hypPerp (A.satSpace 3)) := by
      intro p hp
      obtain ⟨hp,hp0⟩ := Finset.mem_filter.mp hp
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hp0)
      obtain ⟨hj,hpj⟩ := Finset.mem_filter.mp hj
      have hne : i ≠ j := fun h => (Finset.mem_filter.mp hi).2 (h ▸ (Finset.mem_filter.mp hj).2)
      have h2 := overlap_at A hi' (Finset.mem_filter.mp hj).1 hne (Finset.mem_filter.mp hp).2
        ((lin_mem A hj p).mpr hpj)
      exact Finset.mem_filter.mpr ⟨hp,fun v hv =>
        (f2_saturated_overlap_phase A (by decide) hc (s := 3) hm (by decide) h2 hv).trans (hq v hv)⟩
    have hu := (Finset.card_le_card hs).trans (slice_bound (A.z i) (A.W i) (hypPerp (A.satSpace 3)))
    rw [hd1] at hu
    unfold cost at ht
    rw [he] at ht
    omega
  unfold cost at ht ⊢
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hr,pow_succ] at ht ⊢
  omega

private lemma zero_impossible (hc : A.covers) (hm : A.I.card = 19)
    (lo : 10 ≤ (originSheets A).card) : False := by
  have hi : (originSheets A).card ≤ 15 := (ip_f2_b5_affine19_max_window A hc hm).2 0
  have hsum : (originSheets A).card + (nonlin A).card = 19 :=
    (card_filter_add_not_h A.I (fun i => (0 : HV 5) ∈ affineSheetSet (A.z i) (A.W i))).trans hm
  have hq : ∀ v ∈ A.satSpace 3, Q v = 0 := by
    intro v hv
    have h0 : 2 ≤ A.count 0 := (show 2 ≤ 10 by decide).trans lo
    have hh := f2_saturated_overlap_phase A (by decide) hc (s := 3) hm (by decide) h0 hv
    simpa only [map_zero,LinearMap.zero_apply] using hh.symm
  have hgl : g A + l A = (originSheets A).card := card_filter_add_not_h _ _
  have hd := q5_19_satSpace_finrank_le_3 A hc hm
  have hv : 2 ^ finrank 𝔽 (A.satSpace 3) ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  obtain ⟨ht,hcst⟩ := sat_budget A hc hm hq
  have hm1 := missing_plus_triples A hc hm
  have hu := uncovered_bound A hc
  have hh := Finset.sum_le_sum fun i hi => per_sheet A hc hm (i := i) hi
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have ha : pairs A + (nonlin A).card * ((originSheets A).card + min (g A) (l A)) +
      3*(originSheets A).card ≤ 179 + 2 * 2 ^ finrank 𝔽 (A.satSpace 3) := by omega
  obtain ⟨hk,hn,hmn,hp,he⟩ := arithmetic lo hi hgl hsum hv ha
  change pairs A = 48 at hp
  have hd3 : finrank 𝔽 (A.satSpace 3) = 3 := by
    exact (show ∀ d : ℕ, d ≤ 3 → 2^d = 8 → d = 3 by
      intro d hd he; interval_cases d <;> simp_all) _ hd he
  have h14 := Finset.sum_le_sum (even_cost_bound A hc hm hq hd3 (by omega))
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at h14
  omega

theorem ip_f2_b5_affine19_mult_le_9 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard : I.card = 19)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 9 := by
  let V := (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)
  -- First extend every sheet to dim 5 (only increases multiplicities)!
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) V,
      α ∈ I → finrank (ZMod 2) W' = 5 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 5 (z α + w) = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ⟩ := hyperbolic_f2_affine_sheet_extends_to_dim_b (z α) (W α) (hin α hα)
      exact ⟨W', fun _ => ⟨hd, hle, hQ⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext
  intro p₀ hp₀Q
  by_contra hgt; push Not at hgt
  have hge10 : 10 ≤ (I.filter fun α => p₀ ∈ affineSheetSet (z α) (W' α)).card := by
    have hsub : I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W α)) ⊆
        I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W' α)) := fun α hα => by
      have ⟨hαI, hpA⟩ := Finset.mem_filter.mp hα
      exact Finset.mem_filter.mpr ⟨hαI, (hW' α hαI).2.1 hpA⟩
    exact (by omega : 10 ≤ (I.filter fun α => p₀ ∈ affineSheetSet (z α) (W α)).card).trans (Finset.card_le_card hsub)
  have hcov' : ∀ p : V, hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hαI, hpA⟩ := hcov p hp; exact ⟨α, hαI, (hW' α hαI).2.1 hpA⟩
  -- Shift `p₀ ↦ 0` via `Φ : V ≃ₗ V` with `Q_5(p₀ + Φ w) = Q_5(w)`!
  obtain ⟨Φ, hΦ⟩ := shift_equiv p₀ hp₀Q
  let z' : ι → V := fun α => Φ.symm (z α - p₀)
  let W'' : ι → Submodule (ZMod 2) V := fun α => (W' α).map Φ.symm.toLinearMap
  have hdim'' : ∀ α ∈ I, finrank (ZMod 2) (W'' α) = 5 := fun α hα => by
    rw [LinearEquiv.finrank_map_eq, (hW' α hα).1]
  have hmem_iff : ∀ α (w : V), w ∈ affineSheetSet (z' α) (W'' α) ↔ p₀ + Φ w ∈ affineSheetSet (z α) (W' α) := fun α w => by
    change w - Φ.symm (z α - p₀) ∈ (W' α).map Φ.symm.toLinearMap ↔ (p₀ + Φ w) - z α ∈ W' α
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, hEq⟩
      have h1 := congrArg Φ hEq
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_sub] at h1
      have h2 : (p₀ + Φ w) - z α = u := by
        calc (p₀ + Φ w) - z α = Φ w - (z α - p₀) := by abel
          _ = u := h1.symm
      rwa [h2]
    · intro hu; refine ⟨(p₀ + Φ w) - z α, hu, ?_⟩
      apply Φ.injective; simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_sub]; abel
  have hin'' : ∀ α ∈ I, ∀ w ∈ W'' α, hyperbolicQ (ZMod 2) 5 (z' α + w) = 0 := fun α hα w hw => by
    rw [← hΦ (z' α + w)]
    have hmem : z' α + w ∈ affineSheetSet (z' α) (W'' α) := by change (z' α + w) - z' α ∈ W'' α; simpa using hw
    have hmem' := (hmem_iff α (z' α + w)).mp hmem
    have h := (hW' α hα).2.2 _ hmem'; rwa [add_sub_cancel] at h
  have hcov'' : ∀ p : V, hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z' α) (W'' α) := fun p hp => by
    obtain ⟨α, hαI, hmem⟩ := hcov' (p₀ + Φ p) (by rw [hΦ p, hp])
    exact ⟨α, hαI, (hmem_iff α p).mpr hmem⟩
  let A : Sheets 5 ι := ⟨I,z',W'',hdim'',hin''⟩
  apply zero_impossible A hcov'' hcard
  change 10 ≤ (I.filter fun α => (0 : V) ∈ affineSheetSet (z' α) (W'' α)).card
  have he : I.filter (fun α => (0 : V) ∈ affineSheetSet (z' α) (W'' α)) =
      I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W' α)) := by
    ext α; simp only [Finset.mem_filter, hmem_iff, map_zero, add_zero]
  rw [he]
  exact hge10

/-- The lower endpoint of the window is for maximal sheets. -/
theorem ip_f2_b5_affine19_window_6_9 (hc : A.covers) (hm : A.I.card = 19) :
    (∃ p, Q p = 0 ∧ 6 ≤ A.count p) ∧ ∀ p, A.count p ≤ 9 := by
  refine ⟨(ip_f2_b5_affine19_mult_window A.I A.z A.W hm A.inside hc).2 A.dim,fun p => ?_⟩
  by_cases hp : Q p = 0
  · exact ip_f2_b5_affine19_mult_le_9 A.I A.z A.W hm A.inside hc p hp
  rw [A.count_off hp]; decide

end
end RhoFloor.Frontier.Track51
