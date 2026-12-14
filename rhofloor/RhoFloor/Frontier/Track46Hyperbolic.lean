module

public import RhoFloor.Frontier.Track41Hyperbolic

/-!
# The binary hyperbolic quadric

A family is indexed. All counts retain repeated sheets. The Walsh
transform uses the polar form and integer coefficients throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track46

open Module Submodule
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31
open RhoFloor.Frontier.Track37
open RhoFloor.Frontier.Track41

noncomputable section
open Classical

local notation "𝔽" => ZMod 2
abbrev HV (b : ℕ) := (Fin b → 𝔽) × (Fin b → 𝔽)
abbrev Flat (b : ℕ) := Submodule 𝔽 (HV b)
variable {b s : ℕ} {ι : Type*}
local notation "Q" => hyperbolicQ 𝔽 _
local notation "B" => hyperbolicPolar 𝔽 _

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

open Classical in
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

private lemma sum_mult_eq_h {α β : Type*} (S : Finset α) (I : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card = ∑ b ∈ I, (S.filter fun a => R a b).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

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

private lemma zmod2_cases_h (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma mod2_odd_of_same_parity_h {u v w s1 s2 s3 b : ℕ} (hb : b % 2 = 1)
    (h1 : u % 2 = (b + s1 + s3) % 2) (h2 : v % 2 = (b + s2 + s3) % 2)
    (h12 : w % 2 = (b + s1 + s2) % 2) (hsame : u % 2 = v % 2) : 1 ≤ w := by omega

private lemma f2_add_self_h {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) : x + x = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = (2 : ZMod 2) • x := by norm_num
    _ = 0 := by rw [h, zero_smul]


private lemma self_perp {W : Flat b} (hd : finrank 𝔽 W = b) (hi : W ≤ hypPerp W) :
    hypPerp W = W :=
  (Submodule.eq_of_le_of_finrank_eq hi (by
    have hh := finrank_add_finrank_hypPerp W
    rw [hd] at hh ⊢
    exact (show ∀ n : ℕ, b + n = 2 * b → b = n by omega) _ hh)).symm

private lemma recenter {z p : HV b} {W : Flat b} (hp : p ∈ affineSheetSet z W) (y : HV b) :
    y ∈ affineSheetSet z W ↔ y - p ∈ W := by
  change y - z ∈ W ↔ _
  exact ⟨fun hy => by simpa using W.sub_mem hy (show p - z ∈ W from hp),
    fun hy => by simpa using W.add_mem hy (show p - z ∈ W from hp)⟩

private lemma at_point {z p : HV b} {W : Flat b} (hp : p ∈ affineSheetSet z W)
    (hq : ∀ w ∈ W, Q (z + w) = 0) : ∀ w ∈ W, Q (p + w) = 0 := by
  intro w hw
  have h : p + w ∈ affineSheetSet z W := (recenter hp _).mpr (by simpa using hw)
  simpa using hq _ h

private lemma phase_on {z : HV b} {W : Flat b} (hq : ∀ w ∈ W, Q (z + w) = 0)
    {w : HV b} (hw : w ∈ W) : B z w = Q w := by
  have h := hq w hw
  have hz : Q z = 0 := by simpa using hq 0 W.zero_mem
  rw [hyperbolicQ_add, hz, zero_add] at h
  exact add_right_cancel (h.trans (f2_add_self_h _).symm)

/-- Every Lagrangian has exactly one constant coset, and its value is zero. -/
theorem f2_lagrangian_unique_zero_coset (W : Flat b) (hd : finrank 𝔽 W = b)
    (hi : W ≤ hypPerp W) :
    ∃ z : HV b, (∀ w ∈ W, Q (z + w) = 0) ∧
      ∀ (p : HV b) (a : 𝔽), (∀ w ∈ W, Q (p + w) = a) →
        a = 0 ∧ affineSheetSet p W = affineSheetSet z W := by
  let f : W →ₗ[𝔽] 𝔽 :=
    { toFun := fun w => Q w.val
      map_add' := fun x y => by
        change Q (x.val + y.val) = _
        rw [hyperbolicQ_add, hi x.2 _ y.2, add_zero]
      map_smul' := fun c x => by
        rcases zmod2_cases_h c with rfl | rfl <;> simp [hyperbolicQ] }
  let L : HV b →ₗ[𝔽] (W →ₗ[𝔽] 𝔽) :=
    { toFun := fun x => (B x).comp W.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  have hk : LinearMap.ker L = hypPerp W := by
    ext x
    exact ⟨fun h y hy => LinearMap.congr_fun (show L x = 0 from h) ⟨y,hy⟩,
      fun h => LinearMap.ext fun y => h _ y.2⟩
  have hs : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_of_le_of_finrank_eq le_top
    have hr := LinearMap.finrank_range_add_finrank_ker L
    rw [hk, self_perp hd hi, hd, Module.finrank_prod, Module.finrank_fin_fun] at hr
    rw [finrank_top, Module.finrank_linearMap, Module.finrank_self, mul_one, hd]
    omega
  obtain ⟨z,hz⟩ := hs f
  have hconst : ∀ w ∈ W, Q (z + w) = Q z := by
    intro w hw
    have he : B z w = Q w := LinearMap.congr_fun hz ⟨w,hw⟩
    rw [hyperbolicQ_add, he, add_assoc, f2_add_self_h, add_zero]
  have hz0 : Q z = 0 := by
    by_contra hn
    exact (ne_of_lt (hyperbolic_no_dim_b_sheet_in_nonzero_fiber z W _ hn hconst)) hd
  rw [hz0] at hconst
  refine ⟨z,hconst,fun p a hp => ?_⟩
  have ha : a = 0 := by
    by_contra hn
    exact (ne_of_lt (hyperbolic_no_dim_b_sheet_in_nonzero_fiber p W a hn hp)) hd
  subst a
  obtain ⟨y, hy, hy'⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general p z W W hd hd hp hconst
  exact ⟨rfl, Set.ext fun x => (recenter hy x).trans (recenter hy' x).symm⟩

/-- Directions give a bijection on sets of points, independent of the choice of origin. -/
theorem f2_lagrangian_sheet_bijection (b : ℕ) :
    Nonempty ({W : Flat b // finrank 𝔽 W = b ∧ W ≤ hypPerp W} ≃
      {S : Set (HV b) // ∃ (z : HV b) (W : Flat b), finrank 𝔽 W = b ∧
        (∀ w ∈ W, Q (z + w) = 0) ∧ S = affineSheetSet z W}) := by
  let L := {W : Flat b // finrank 𝔽 W = b ∧ W ≤ hypPerp W}
  choose z hz hu using fun W : L => f2_lagrangian_unique_zero_coset W.val W.2.1 W.2.2
  let S := {S : Set (HV b) // ∃ (z : HV b) (W : Flat b), finrank 𝔽 W = b ∧
    (∀ w ∈ W, Q (z + w) = 0) ∧ S = affineSheetSet z W}
  let f : L → S := fun W => ⟨affineSheetSet (z W) W.val, z W, W.val, W.2.1, hz W, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro U W he
    have h : affineSheetSet (z U) U.val = affineSheetSet (z W) W.val := congrArg Subtype.val he
    have hp : z U ∈ affineSheetSet (z U) U.val := by simp [affineSheetSet]
    have hp' := h ▸ hp
    apply Subtype.ext
    ext w
    have hm := recenter (show z U ∈ affineSheetSet (z W) W.val from hp') (z U + w)
    rw [← h, recenter hp] at hm
    simpa using hm
  · rintro ⟨_,p,W,hd,hq,rfl⟩
    let U : L := ⟨W,hd,(hyperbolic_const_sheet_totally_isotropic p W 0 hq).1⟩
    exact ⟨U, Subtype.ext (hu U p 0 hq).2.symm⟩

theorem f2_affine_sheet_inter_card_eq (z y : HV b) (U W : Flat b)
    (hu : finrank 𝔽 U = b) (hw : finrank 𝔽 W = b)
    (hz : ∀ w ∈ U, Q (z + w) = 0) (hy : ∀ w ∈ W, Q (y + w) = 0) :
    (Finset.univ.filter fun p => p ∈ affineSheetSet z U ∧ p ∈ affineSheetSet y W).card =
      2 ^ finrank 𝔽 ↥(U ⊓ W) := by
  obtain ⟨p,hp,hp'⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general z y U W hu hw hz hy
  have he : (Finset.univ.filter fun x => x ∈ affineSheetSet z U ∧ x ∈ affineSheetSet y W) =
      Finset.univ.filter (fun x => x ∈ affineSheetSet p (U ⊓ W)) := by
    ext x
    simp only [Finset.mem_filter, recenter hp, recenter hp']
    rfl
  rw [he, card_affineSheet_h, ZMod.card]

structure Sheets (b : ℕ) (ι : Type*) where
  I : Finset ι
  z : ι → HV b
  W : ι → Flat b
  dim : ∀ i ∈ I, finrank 𝔽 (W i) = b
  inside : ∀ i ∈ I, ∀ w ∈ W i, hyperbolicQ 𝔽 b (z i + w) = 0

namespace Sheets
variable (S : Sheets b ι)

def covers : Prop := ∀ p : HV b, Q p = 0 → ∃ i ∈ S.I, p ∈ affineSheetSet (S.z i) (S.W i)
def count (p : HV b) := (S.I.filter fun i => p ∈ affineSheetSet (S.z i) (S.W i)).card
def freq (v : HV b) := (S.I.filter fun i => v ∈ S.W i).card
def excess (p : HV b) : ℤ := (S.count p : ℤ) - if Q p = 0 then 1 else 0
def sat (s : ℕ) : Finset (HV b) := Finset.univ.filter fun v => v ≠ 0 ∧ S.freq v = s
def satSpace (s : ℕ) : Flat b := span 𝔽 (S.sat s : Set (HV b))

lemma zero_freq : S.freq 0 = S.I.card := by simp [freq]

lemma excess_nonneg (hc : S.covers) (p : HV b) : 0 ≤ S.excess p := by
  unfold excess
  split
  next hp =>
    obtain ⟨i,hi,hm⟩ := hc p hp
    have hh : 0 < S.count p := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hm⟩⟩
    omega
  next => omega

lemma count_off {p : HV b} (hp : Q p ≠ 0) : S.count p = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi',hm⟩ := Finset.mem_filter.mp hi
  exact hp (by simpa using S.inside i hi' _ hm)

lemma perp {i : ι} (hi : i ∈ S.I) : hypPerp (S.W i) = S.W i :=
  self_perp (S.dim i hi) (hyperbolic_const_sheet_totally_isotropic _ _ 0 (S.inside i hi)).1

end Sheets

def sign2 (a : 𝔽) : ℤ := if a = 0 then 1 else -1

private lemma sign_add (x y : 𝔽) : sign2 (x + y) = sign2 x * sign2 y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma sign_sq (x : 𝔽) : sign2 x * sign2 x = 1 := by
  rw [← sign_add, f2_add_self_h]; rfl

def wave (x y : HV b) := sign2 (B x y)

def walsh (f : HV b → ℤ) (v : HV b) := ∑ x, wave v x * f x

private lemma wave_symm (x y : HV b) : wave x y = wave y x := by
  unfold wave; rw [hyperbolicPolar_symm]

private lemma wave_add (x y z : HV b) : wave x (y + z) = wave x y * wave x z := by
  unfold wave; rw [map_add, sign_add]

private lemma wave_add_left (x y z : HV b) : wave (x + y) z = wave x z * wave y z := by
  unfold wave; rw [map_add, LinearMap.add_apply, sign_add]

private lemma space_size (U : Flat b) :
    (Finset.univ.filter fun x => x ∈ U).card = 2 ^ finrank 𝔽 U := by
  rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := 𝔽) (V := U), ZMod.card]

private lemma orthogonal_sum (U : Flat b) (x : HV b) :
    ∑ y ∈ Finset.univ.filter (fun y => y ∈ U), wave x y =
      if x ∈ hypPerp U then (2 : ℤ) ^ finrank 𝔽 U else 0 := by
  let F := Finset.univ.filter (fun y => y ∈ U)
  split
  next hx =>
    have hh : ∀ y ∈ F, wave x y = 1 := fun y hy => by
      rw [wave, hx y (Finset.mem_filter.mp hy).2]; rfl
    rw [Finset.sum_congr rfl hh, Finset.sum_const, space_size, nsmul_eq_mul]; simp
  next hx =>
    change ¬ ∀ y ∈ U, B x y = 0 at hx
    push Not at hx
    obtain ⟨u, hu, hne⟩ := hx
    have hh : ∑ y ∈ F, wave x y = ∑ y ∈ F, wave x (y + u) := by
      symm
      exact Finset.sum_nbij' (· + u) (· - u)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.add_mem (Finset.mem_filter.mp hy).2 hu⟩)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.sub_mem (Finset.mem_filter.mp hy).2 hu⟩)
        (fun _ _ => add_sub_cancel_right ..) (fun _ _ => sub_add_cancel ..) (fun _ _ => rfl)
    have hw : wave x u = -1 := ite_eq_right hne
    simp only [wave_add, hw, mul_neg, mul_one, Finset.sum_neg_distrib] at hh
    change ∑ y ∈ F, wave x y = 0
    omega

private lemma sheet_wave (z : HV b) (W : Flat b) (v : HV b) :
    ∑ p ∈ Finset.univ.filter (fun p => p ∈ affineSheetSet z W), wave v p =
      wave v z * (if v ∈ hypPerp W then (2 : ℤ) ^ finrank 𝔽 W else 0) := by
  rw [← orthogonal_sum, Finset.mul_sum]
  symm
  exact Finset.sum_nbij' (z + ·) (· - z)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change z + y - z ∈ W; simpa using (Finset.mem_filter.mp hy).2⟩)
    (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ => add_sub_cancel_left ..) (fun _ _ => add_sub_cancel ..) (fun y _ => (wave_add v z y).symm)

private lemma transform_count {R : ι → HV b → Prop} [∀ i p, Decidable (R i p)]
    (I : Finset ι) (v : HV b) :
    walsh (fun p => ((I.filter fun i => R i p).card : ℤ)) v =
      ∑ i ∈ I, ∑ p ∈ Finset.univ.filter (R i), wave v p := by
  simp only [walsh, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  rw [Finset.sum_comm]

variable (S : Sheets b ι)

private lemma transform_family (v : HV b) :
    walsh (fun p => (S.count p : ℤ)) v = (2:ℤ)^b * (sign2 (Q v) * S.freq v) := by
  unfold Sheets.count Sheets.freq
  rw [transform_count (R := fun i p => p ∈ affineSheetSet (S.z i) (S.W i))]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sheet_wave, S.perp hi, S.dim i hi]
  by_cases h : v ∈ S.W i
  · have hw : wave v (S.z i) = sign2 (Q v) := by
      rw [wave_symm, wave, phase_on (S.inside i hi) h]
    rw [ite_eq_left h, ite_eq_left h, hw]; ring
  simp [h]

private lemma transform_directions (v : HV b) :
    walsh (fun p => (S.freq p : ℤ)) v = (2:ℤ)^b * S.freq v := by
  unfold Sheets.freq
  rw [transform_count (R := fun i p => p ∈ S.W i)]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [orthogonal_sum, S.perp hi, S.dim i hi]
  split <;> simp

private lemma sum_wave (v : HV b) :
    ∑ y, wave v y = if v = 0 then (2:ℤ)^b * 2^b else 0 := by
  have he : v ∈ hypPerp (⊤ : Flat b) ↔ v = 0 :=
    ⟨fun h => hyperbolicPolar_nondegen v fun w => h w trivial, fun h => by rw [h]; exact zero_mem _⟩
  simpa only [Submodule.mem_top, Finset.filter_true, he, finrank_top, Module.finrank_prod,
    Module.finrank_fin_fun, pow_add] using orthogonal_sum (⊤ : Flat b) v

private lemma gauss_sum (hb : 1 ≤ b) :
    ∑ x : HV b, sign2 (Q x) = (2:ℤ)^b := by
  let Z := Finset.univ.filter (fun x : HV b => Q x = 0)
  have hz : Z.card = 2^(b-1) * (2^b + 1) := by
    have h := hyperbolic_fiber0_card_general (K := 𝔽) hb
    rw [ZMod.card, show ∀ n : ℕ, n + 2 - 1 = n + 1 from fun n => by omega] at h
    rw [← h]; congr 1; ext; simp [Z]
  have hn : Fintype.card (HV b) = 2^b * 2^b := by simp [HV, ZMod.card]
  have he (x : HV b) : sign2 (Q x) = 2 * (if Q x = 0 then (1:ℤ) else 0) - 1 := by
    unfold sign2; split <;> norm_num
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, hn, hz]
  have hpow : (2:ℤ)^b = 2^(b-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hb]
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  rw [hpow]; ring

private lemma gauss_transform (hb : 1 ≤ b) (v : HV b) :
    walsh (fun x => sign2 (Q x)) v = sign2 (Q v) * (2:ℤ)^b := by
  rw [← gauss_sum hb, ← Equiv.sum_comp (Equiv.addLeft v) (fun x => sign2 (Q x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change wave v x * sign2 (Q x) = sign2 (Q v) * sign2 (Q (v + x))
  rw [hyperbolicQ_add, sign_add, sign_add, ← mul_assoc, ← mul_assoc, sign_sq, one_mul]
  rfl

private lemma transform_excess (hb : 1 ≤ b) (v : HV b) :
    2 * walsh S.excess v = 2 * ((2:ℤ)^b * (sign2 (Q v) * S.freq v)) -
      (if v = 0 then (2:ℤ)^b * 2^b else 0) - sign2 (Q v) * 2^b := by
  rw [← transform_family, ← sum_wave, ← gauss_transform hb]
  unfold walsh
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Sheets.excess sign2
  by_cases h : Q x = 0 <;> simp only [h, ↓reduceIte] <;> ring

/-- At the origin the frequency in the formula is the surplus. -/
theorem f2_odd_cover_walsh_fourier_eq (hb : 1 ≤ b) (hs : S.I.card = 2^(b-1) + s) (v : HV b) :
    walsh S.excess v = sign2 (Q v) * (2 * (↑(if v = 0 then s else S.freq v) : ℤ) - 1) * 2^(b-1) := by
  have he := transform_excess S hb v
  have hp : (2:ℤ)^b = 2^(b-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hb]
  rw [hp] at he
  by_cases hv : v = 0
  · subst v
    rw [S.zero_freq, hs, show sign2 (Q (0 : HV b)) = 1 by simp [sign2,hyperbolicQ]] at he
    rw [show sign2 (Q (0 : HV b)) = 1 by simp [sign2,hyperbolicQ]]
    simp only [↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at he ⊢
    linarith only [he]
  · simp only [hv, ↓reduceIte] at he ⊢
    linarith only [he]

private lemma slice_transform (U : Flat b) (a : HV b) :
    ∑ v ∈ Finset.univ.filter (fun v => v ∈ U), wave v a * walsh S.excess v =
      (2:ℤ) ^ finrank 𝔽 U * ∑ y ∈ Finset.univ.filter (fun y => a + y ∈ hypPerp U), S.excess y := by
  simp only [walsh, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [← mul_assoc, ← wave_add, wave_symm _ (a+y)]
  rw [← Finset.sum_mul, orthogonal_sum]
  split <;> simp

/-- The exact master slice formula with the factor |U| cleared. -/
theorem f2_odd_cover_master_slice (hb : 1 ≤ b) (hc : S.covers) (hs : S.I.card = 2^(b-1) + s)
    (U : Flat b) (a : HV b) :
    let rhs := (2 * (s:ℤ) - 1) +
      ∑ v ∈ (Finset.univ.filter (fun v => v ∈ U)).erase 0,
        sign2 (Q v + B v a) * (2 * (S.freq v : ℤ) - 1)
    0 ≤ rhs ∧ rhs * 2^(b-1) =
      (2:ℤ)^finrank 𝔽 U * ∑ y ∈ Finset.univ.filter (fun y => a + y ∈ hypPerp U), S.excess y := by
  intro rhs
  have he : rhs * 2^(b-1) =
      (2:ℤ)^finrank 𝔽 U * ∑ y ∈ Finset.univ.filter (fun y => a + y ∈ hypPerp U), S.excess y := by
    rw [← slice_transform, ← Finset.add_sum_erase _ _ (show (0 : HV b) ∈
      Finset.univ.filter (fun v => v ∈ U) by simp)]
    unfold rhs
    rw [add_mul, Finset.sum_mul]
    congr 1
    · rw [f2_odd_cover_walsh_fourier_eq S hb hs]
      simp [wave, sign2, hyperbolicQ]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [f2_odd_cover_walsh_fourier_eq S hb hs, ite_eq_right (Finset.mem_erase.mp hv).1,
      sign_add, wave]; ring
  refine ⟨?_,he⟩
  have hh : 0 ≤ rhs * 2^(b-1) := by
    rw [he]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => S.excess_nonneg hc y)
  exact nonneg_of_mul_nonneg_left hh (by positivity)

private lemma pair_slice (hb : 1 ≤ b) (hc : S.covers) (hs : S.I.card = 2^(b-1) + s)
    (x y : HV b) (hx : x ≠ 0) (hy : y ≠ 0) (hz : x + y ≠ 0) :
    0 ≤ (2 * (s:ℤ) - 1) - (2 * (S.freq x:ℤ) - 1) - (2 * (S.freq y:ℤ) - 1) +
      sign2 (B x y) * (2 * (S.freq (x+y):ℤ) - 1) := by
  have hpos : 0 ≤ walsh S.excess 0 - sign2 (Q x) * walsh S.excess x -
      sign2 (Q y) * walsh S.excess y +
      sign2 (Q x) * sign2 (Q y) * walsh S.excess (x+y) := by
    simp only [walsh, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun p _ => ?_
    rw [show wave 0 p = 1 by simp [wave, sign2], wave_add_left]
    have h (u : HV b) : 0 ≤ 1 - sign2 (Q u) * wave u p := by
      rw [wave, ← sign_add]; unfold sign2; split <;> norm_num
    convert mul_nonneg (mul_nonneg (h x) (h y)) (S.excess_nonneg hc p) using 1
    ring
  simp only [f2_odd_cover_walsh_fourier_eq S hb hs, hx, hy, hz, ↓reduceIte,
    show sign2 (Q (0 : HV b)) = 1 by simp [sign2,hyperbolicQ], one_mul] at hpos
  have hsign : sign2 (Q x) * sign2 (Q y) * sign2 (Q (x + y)) = sign2 (B x y) := by
    rw [hyperbolicQ_add, sign_add, sign_add]
    calc
      _ = (sign2 (Q x) * sign2 (Q x)) * (sign2 (Q y) * sign2 (Q y)) * sign2 (B x y) := by ring
      _ = _ := by rw [sign_sq, sign_sq, one_mul, one_mul]
  simp only [← mul_assoc, sign_sq, hsign, one_mul] at hpos
  apply nonneg_of_mul_nonneg_left _ (by positivity : (0:ℤ) < 2^(b-1))
  simpa only [sub_mul, add_mul, mul_assoc] using hpos

theorem f2_odd_cover_hyperbolic_triangle_ineq (hb : 1 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1) + s) (x y : HV b) (h : B x y = 1) :
    S.freq x + S.freq y + S.freq (x+y) ≤ s + 1 := by
  have hx : x ≠ 0 := by intro he; simp [he] at h
  have hy : y ≠ 0 := by intro he; simp [he] at h
  have hz : x+y ≠ 0 := by
    intro he
    have hh := congrArg (B x) he
    rw [map_add, hyperbolicPolar_self, show (2:𝔽) = 0 by decide, zero_mul, zero_add,
      map_zero, h] at hh
    exact one_ne_zero hh
  have hp := pair_slice S hb hc hs x y hx hy hz
  rw [h, show sign2 1 = -1 by decide] at hp; omega

theorem f2_odd_cover_isotropic_pair_ineq (hb : 1 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1) + s) (x y : HV b) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : x+y ≠ 0) (h : B x y = 0) : S.freq x + S.freq y ≤ s + S.freq (x+y) := by
  have hp := pair_slice S hb hc hs x y hx hy hz
  rw [h, show sign2 0 = 1 by decide] at hp; omega

theorem f2_odd_cover_half_saturated_totally_isotropic (hb : 1 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1) + s) :
    let T := {v : HV b | v ≠ 0 ∧ s + 1 < 2 * S.freq v}
    span 𝔽 T ≤ hypPerp (span 𝔽 T) ∧ finrank 𝔽 (span 𝔽 T) ≤ b := by
  intro T
  have hi : span 𝔽 T ≤ hypPerp (span 𝔽 T) := by
    rw [span_le]
    intro x hx
    have he : span 𝔽 T ≤ LinearMap.ker (B x) := by
      rw [span_le]
      intro y hy
      change B x y = 0
      rcases zmod2_cases_h (B x y) with h | h
      · exact h
      have := f2_odd_cover_hyperbolic_triangle_ineq S hb hc hs x y h
      have := hx.2; have := hy.2; omega
    exact fun _ hy => he hy
  have hd := finrank_add_finrank_hypPerp (span 𝔽 T)
  have hm := Submodule.finrank_mono hi
  exact ⟨hi, (show ∀ n m : ℕ, n + m = 2 * b → n ≤ m → n ≤ b by omega) _ _ hd hm⟩

private lemma freq_le (hb : 1 ≤ b) (hc : S.covers) (hs : S.I.card = 2^(b-1) + s)
    {x : HV b} (hx : x ≠ 0) : S.freq x ≤ s := by
  have hh := (f2_odd_cover_excess_slice_eq hb S.I S.z S.W S.dim S.inside hc x hx).1
  rw [hs] at hh; exact Nat.le_of_add_le_add_left hh

theorem f2_odd_cover_saturated_eq_subspace (hb : 2 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1) + s) (hs2 : 2 ≤ s) :
    S.sat s = (Finset.univ.filter fun v => v ∈ S.satSpace s).erase 0 := by
  have hi := (f2_odd_cover_saturated_dirs_totally_isotropic hb hs2
    S.I S.z S.W hs S.dim S.inside hc).1
  change S.satSpace s ≤ hypPerp (S.satSpace s) at hi
  have he : ∀ v ∈ S.satSpace s, v ≠ 0 → S.freq v = s := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact fun _ => (Finset.mem_filter.mp hv).2.2
    | zero => exact fun h => (h rfl).elim
    | add x y hx hy ihx ihy =>
      intro hn
      by_cases hx0 : x = 0
      · subst x; rw [zero_add] at hn ⊢; exact ihy hn
      by_cases hy0 : y = 0
      · subst y; rw [add_zero] at hn ⊢; exact ihx hn
      have hu := freq_le S (by omega) hc hs hn
      have hl := f2_odd_cover_isotropic_pair_ineq S (by omega) hc hs x y hx0 hy0 hn (hi hx y hy)
      rw [ihx hx0, ihy hy0] at hl; omega
    | smul a x _ ih =>
      rcases zmod2_cases_h a with rfl | rfl
      · simp
      simpa using ih
  ext v
  exact ⟨fun h => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2.1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,subset_span (show v ∈ (S.sat s : Set _) from h)⟩⟩,
    fun h => by
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,he v (Finset.mem_filter.mp hm).2 hne⟩⟩

private lemma sat_freq (hb : 2 ≤ b) (hc : S.covers) (hs : S.I.card = 2^(b-1) + s)
    (hs2 : 2 ≤ s) (v : HV b) (hv : v ∈ S.satSpace s) (hn : v ≠ 0) : S.freq v = s := by
  have h : v ∈ S.sat s := by
    rw [f2_odd_cover_saturated_eq_subspace S hb hc hs hs2]
    exact Finset.mem_erase.mpr ⟨hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  exact (Finset.mem_filter.mp h).2.2

theorem f2_odd_cover_saturated_partition_sum (hb : 2 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1) + s) (hs2 : 2 ≤ s) :
    ∑ i ∈ S.I, 2 ^ finrank 𝔽 ↥(S.W i ⊓ S.satSpace s) =
      2^(b-1) + s * 2 ^ finrank 𝔽 (S.satSpace s) := by
  let U := S.satSpace s
  let F := Finset.univ.filter fun v => v ∈ U
  have he : ∑ v ∈ F, S.freq v = ∑ i ∈ S.I, 2 ^ finrank 𝔽 ↥(S.W i ⊓ U) := by
    unfold Sheets.freq
    rw [sum_mult_eq_h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← space_size, Finset.filter_filter]
    simp only [Submodule.mem_inf, and_comm]
  have h0 : (0 : HV b) ∈ F := by simp [F]
  rw [← he, ← Finset.add_sum_erase _ _ h0, S.zero_freq, hs]
  have hh : ∀ v ∈ F.erase 0, S.freq v = s := fun v hv =>
    sat_freq S hb hc hs hs2 v (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      (Finset.mem_erase.mp hv).1
  rw [Finset.sum_congr rfl hh, Finset.sum_const, smul_eq_mul]
  have hF : (F.erase 0).card + 1 = 2 ^ finrank 𝔽 U := by
    rw [Finset.card_erase_add_one h0, space_size]
  change _ = _ + s * 2 ^ finrank 𝔽 U
  rw [← hF]; ring

/-- A saturated direction fixes the polar phase at every multiple point. -/
theorem f2_saturated_overlap_phase (hb : 2 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1) + s) (hs2 : 2 ≤ s)
    {p : HV b} (hm : 2 ≤ S.count p) {v : HV b} (hv : v ∈ S.satSpace s) : B p v = Q v := by
  by_cases hv0 : v = 0
  · simp [hv0,hyperbolicQ]
  have hp : Q p = 0 := by by_contra h; rw [S.count_off h] at hm; omega
  have hh := (f2_odd_cover_excess_slice_eq (by omega) S.I S.z S.W S.dim S.inside hc v hv0).2
  have hf := sat_freq S hb hc hs hs2 v hv hv0
  unfold Sheets.freq at hf
  rw [hs, hf, Nat.add_sub_cancel_left, Nat.sub_self, zero_mul] at hh
  rw [hyperbolicPolar_symm]
  by_contra hn
  have hpol : B v p = Q v + 1 := by
    rcases zmod2_cases_h (B v p) with h | h <;>
      rcases zmod2_cases_h (Q v) with h' | h' <;> rw [h,h'] at hn ⊢ <;> revert hn <;> decide
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hh p
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp,hpol⟩)
  change S.count p - 1 = 0 at hz
  omega

/-- Include the origin on the direction side, where its term is M(M-1). -/
theorem f2_odd_cover_second_moment_duality :
    ∑ p, S.count p * (S.count p - 1) =
      S.I.card * (S.I.card - 1) + ∑ v ∈ Finset.univ.erase 0, S.freq v * (S.freq v - 1) := by
  rw [← S.zero_freq, Finset.add_sum_erase _ (fun v => S.freq v * (S.freq v - 1)) (Finset.mem_univ 0)]
  unfold Sheets.count Sheets.freq
  rw [sum_mult_pair_eq_h, sum_mult_pair_eq_h]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_erase.mp hj).2
  rw [f2_affine_sheet_inter_card_eq _ _ _ _ (S.dim i hi) (S.dim j hj') (S.inside i hi) (S.inside j hj')]
  rw [← space_size]; congr 1; ext; simp

private lemma inversion (f : HV b → ℤ) (v : HV b) :
    walsh (walsh f) v = (2:ℤ)^b * 2^b * f v := by
  simp only [walsh, Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (y : HV b) : ∑ x, wave v x * (wave x y * f y) =
      (if v+y = 0 then (2:ℤ)^b * 2^b else 0) * f y := by
    rw [← sum_wave, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [wave_add_left, wave_symm x y, mul_assoc]
  simp_rw [he]
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · rw [f2_add_self_h, ite_eq_left rfl]
  intro y _ hy
  have hn : v + y ≠ 0 := fun h => hy (add_left_cancel (h.trans (f2_add_self_h v).symm))
  simp [hn]

private def triangles (f : HV b → ℤ) : ℤ := ∑ x, ∑ y, f x * f y * f (x+y)

private lemma cube_walsh (f g : HV b → ℤ) (h : ∀ v, walsh f v = (2:ℤ)^b * g v) :
    triangles f = (2:ℤ)^b * ∑ v, g v ^ 3 := by
  have he : ∑ v, walsh f v ^ 3 = (2:ℤ)^b * 2^b * triangles f := by
    have hp (v : HV b) : walsh f v ^ 3 =
        ∑ x, ∑ y, f x * f y * (wave (x+y) v * walsh f v) := by
      rw [pow_succ, pow_two]
      conv_lhs => lhs; unfold walsh
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [wave_add_left, wave_symm x v, wave_symm y v]; ring
    simp_rw [hp]
    unfold triangles
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, show ∑ v, wave (x+y) v * walsh f v = _ from inversion f (x+y)]
    ring
  simp only [h, mul_pow, ← Finset.mul_sum] at he
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^b * 2^b ≠ 0)
  rw [← he]; ring

/-- Exact cubic defect. The sum on the right runs over ordered hyperbolic pairs.
The frequency at zero is the number of sheets. -/
theorem f2_odd_cover_third_moment_eq (hb : 1 ≤ b) :
    (2:ℤ)^(b-1) * ((∑ v, (S.freq v:ℤ)^3) - ∑ y, (S.count y:ℤ)^3) =
      ∑ x, ∑ y ∈ Finset.univ.filter (fun y => B x y = 1),
        (S.freq x:ℤ) * S.freq y * S.freq (x+y) := by
  let f : HV b → ℤ := fun x => S.freq x
  let h : HV b → ℤ := fun x => sign2 (Q x) * f x
  let g : HV b → ℤ := fun y => S.count y
  have hi (v : HV b) : walsh h v = (2:ℤ)^b * g v := by
    have hh := inversion g v
    have he (x : HV b) : walsh g x = (2:ℤ)^b * h x := transform_family S x
    have he' : walsh (walsh g) v = (2:ℤ)^b * walsh h v := by
      unfold walsh
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change wave v x * walsh g x = _
      rw [he]; ring
    rw [he', mul_assoc] at hh
    exact mul_left_cancel₀ (by positivity) hh
  have hd := cube_walsh f f (transform_directions S)
  have hm := cube_walsh h g hi
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hb, mul_sub, ← hd, ← hm]
  unfold triangles
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : h x * h y * h (x+y) = sign2 (B x y) * (f x * f y * f (x+y)) := by
    unfold h
    rw [hyperbolicQ_add, sign_add, sign_add]
    calc
      _ = (sign2 (Q x) * sign2 (Q x)) * (sign2 (Q y) * sign2 (Q y)) *
          sign2 (B x y) * (f x * f y * f (x+y)) := by ring
      _ = _ := by rw [sign_sq, sign_sq, one_mul, one_mul]
  rw [he]
  rcases zmod2_cases_h (B x y) with hx | hx <;> simp [hx,sign2,f]; ring

/-! ## Affine parity

At a common point the three translated sheets have linear directions
in one hyperbolic model. This is a local change of coordinates at each
pair of indices. It puts no common-origin assumption on the cover.
-/

private lemma exists_shift_equiv_f2_pt (p : HV b) (hp : Q p = 0) :
    ∃ Φ : HV b ≃ₗ[𝔽] HV b, ∀ w, Q (p + Φ w) = Q w := by
  let f := fun x => x + B p x • p
  have he : Function.Involutive f := by
    intro x
    simp only [f, map_add, map_smul, hyperbolicPolar_self, hp, mul_zero, smul_zero, add_zero,
      add_assoc, f2_add_self_h]
  let Φ : HV b ≃ₗ[𝔽] HV b :=
    { toFun := f, invFun := f, left_inv := he, right_inv := he
      map_add' := fun x y => by simp only [f, map_add, add_smul]; abel
      map_smul' := fun c x => by simp [f, smul_add, smul_smul] }
  refine ⟨Φ, fun w => ?_⟩
  change Q (p + (w + B p w • p)) = Q w
  rcases zmod2_cases_h (B p w) with h | h
  · rw [h, zero_smul, add_zero, hyperbolicQ_add, hp, h, zero_add, zero_add]
  · rw [h, one_smul, add_left_comm, f2_add_self_h, add_zero]

private lemma triple_parity {U W L : Flat b} (ho : b % 2 = 1)
    (hu : finrank 𝔽 U = b) (hw : finrank 𝔽 W = b) (hl : finrank 𝔽 L = b)
    (p : HV b) (hp : Q p = 0)
    (hU : ∀ x ∈ U, Q (p + x) = 0) (hW : ∀ x ∈ W, Q (p + x) = 0)
    (hL : ∀ x ∈ L, Q (p + x) = 0)
    (hpar : finrank 𝔽 ↥(U ⊓ L) % 2 = finrank 𝔽 ↥(W ⊓ L) % 2) :
    1 ≤ finrank 𝔽 ↥(U ⊓ W) := by
  obtain ⟨Φ,hΦ⟩ := exists_shift_equiv_f2_pt p hp
  let d := fun V : Flat b => V.map Φ.symm.toLinearMap
  have hd (V : Flat b) : finrank 𝔽 (d V) = finrank 𝔽 V := LinearEquiv.finrank_map_eq ..
  have hi (V T : Flat b) : finrank 𝔽 ↥(d V ⊓ d T) = finrank 𝔽 ↥(V ⊓ T) := by
    unfold d
    rw [← Submodule.map_inf _ Φ.symm.injective, LinearEquiv.finrank_map_eq]
  have hq (V : Flat b) (h : ∀ x ∈ V, Q (p + x) = 0) : ∀ x ∈ d V, Q x = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← hΦ]
    simpa using h x hx
  have h₁ := hyperbolic_max_ts_inter_parity (d U) (d L) ((hd _).trans hu) ((hd _).trans hl) (hq U hU) (hq L hL)
  have h₂ := hyperbolic_max_ts_inter_parity (d W) (d L) ((hd _).trans hw) ((hd _).trans hl) (hq W hW) (hq L hL)
  have h₃ := hyperbolic_max_ts_inter_parity (d U) (d W) ((hd _).trans hu) ((hd _).trans hw) (hq U hU) (hq W hW)
  rw [hi] at h₁ h₂ h₃
  exact mod2_odd_of_same_parity_h ho h₁ h₂ h₃ hpar

private lemma overlap_at {i j : ι} (hi : i ∈ S.I) (hj : j ∈ S.I) (hne : i ≠ j)
    {p : HV b} (hpi : p ∈ affineSheetSet (S.z i) (S.W i))
    (hpj : p ∈ affineSheetSet (S.z j) (S.W j)) : 2 ≤ S.count p := by
  have hh : ({i,j} : Finset ι) ⊆ S.I.filter (fun a => p ∈ affineSheetSet (S.z a) (S.W a)) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact Finset.mem_filter.mpr ⟨hi,hpi⟩
    · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hj,hpj⟩
  exact (show 2 ≤ ({i,j} : Finset ι).card by simp [hne]).trans (Finset.card_le_card hh)

private lemma full_incidence (hb : 2 ≤ b) (hs2 : 2 ≤ s) (hc : S.covers)
    (hs : S.I.card = 2^(b-1) + s) (hd : finrank 𝔽 (S.satSpace s) = b) (ho : b % 2 = 1)
    {i j : ι} (hi : i ∈ S.I) (hj : j ∈ S.I) (hne : i ≠ j) :
    S.W i ⊓ S.W j ≤ S.satSpace s ∧
    (finrank 𝔽 ↥(S.W i ⊓ S.satSpace s) % 2 = finrank 𝔽 ↥(S.W j ⊓ S.satSpace s) % 2 →
      1 ≤ finrank 𝔽 ↥(S.W i ⊓ S.W j)) := by
  obtain ⟨p,hpi,hpj⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general _ _ _ _
    (S.dim i hi) (S.dim j hj) (S.inside i hi) (S.inside j hj)
  have hm := overlap_at S hi hj hne hpi hpj
  have hp : Q p = 0 := by simpa using S.inside i hi _ hpi
  have hL : ∀ x ∈ S.satSpace s, Q (p + x) = 0 := by
    intro x hx
    rw [hyperbolicQ_add, hp, zero_add, f2_saturated_overlap_phase S hb hc hs hs2 hm hx, f2_add_self_h]
  refine ⟨?_, triple_parity ho (S.dim i hi) (S.dim j hj) hd p hp
    (at_point hpi (S.inside i hi)) (at_point hpj (S.inside j hj)) hL⟩
  intro x hx
  have hm' := overlap_at S hi hj hne
    ((recenter hpi (p+x)).mpr (by simpa using hx.1))
    ((recenter hpj (p+x)).mpr (by simpa using hx.2))
  have hh := (f2_odd_cover_saturated_dirs_totally_isotropic hb hs2 S.I S.z S.W hs S.dim
    S.inside hc).2.2.2 hd (p+x) p (at_point hpi (S.inside i hi) x hx.1) hp hm' hm
  rw [add_sub_cancel_left] at hh
  exact hh

private lemma geomSum_mul_sub_one (q r : ℕ) (hq : 1 ≤ q) :
    (q - 1) * geomSum q r = q ^ r - 1 := by
  induction r with
  | zero => simp [geomSum]
  | succ r ih =>
    have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    have h2 : 1 ≤ q ^ (r + 1) := Nat.one_le_pow (r + 1) q (by omega)
    simp only [geomSum, Finset.sum_range_succ, mul_add]
    change (q - 1) * geomSum q r + (q - 1) * q ^ r = q ^ (r + 1) - 1
    rw [ih]
    have hZ : (((q ^ r - 1) + (q - 1) * q ^ r : ℕ) : ℤ) = ((q ^ (r + 1) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_sub h2, pow_succ']
      push_cast; ring
    exact_mod_cast hZ

private lemma f2_odd_wstar_arith_cert (t x : ℕ) (ht2 : 2 ≤ t) (hx1 : 1 ≤ x) (hxt : x ≤ t) :
    let M := 4 * t ^ 2 + x + 1
    let c := x + 1
    2 * (x ^ 2 * (8 * t ^ 2 - 1) + x * (4 * t ^ 2 - 1)) < M * (M - 2) * 1 ∧
    ((2 * t - 1) * x + 1) + ((t - 1) * x + 1) < M ∧
    c * (8 * t ^ 2 - 1) < (M - ((t - 1) * x + 1)) * (8 * t - 1) ∧
    c * (8 * t ^ 2 - 1) < (M - ((2 * t - 1) * x + 1)) * (4 * t - 1) + ((2 * t - 1) * x + 1) * (2 * t - 1) ∧
    ∀ Bk2 : ℕ, 2 * Bk2 = (t - 2) * x + 2 → c * (8 * t ^ 2 - 1) < (M - Bk2) * (4 * t - 1) := by
  dsimp only
  have htZ : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht2
  have hxZ : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx1
  have htxZ : (x : ℤ) ≤ (t : ℤ) := by exact_mod_cast hxt
  have h8t2 : 1 ≤ 8 * t ^ 2 := by nlinarith
  have h4t2 : 1 ≤ 4 * t ^ 2 := by nlinarith
  have hM2 : 2 ≤ 4 * t ^ 2 + x + 1 := by nlinarith
  have h8t : 1 ≤ 8 * t := by omega
  have h4t : 1 ≤ 4 * t := by omega
  have h2t : 1 ≤ 2 * t := by omega
  have ht1 : 1 ≤ t := by omega
  have hle_t1 : (t - 1) * x + 1 ≤ 4 * t ^ 2 + x + 1 := by
    have : (t - 1) * x ≤ t * t := Nat.mul_le_mul (by omega) hxt; nlinarith
  have hle_2t1 : (2 * t - 1) * x + 1 ≤ 4 * t ^ 2 + x + 1 := by
    have : (2 * t - 1) * x ≤ (2 * t) * t := Nat.mul_le_mul (by omega) hxt; nlinarith
  refine ⟨?_, ?_, ?_, ?_, fun Bk2 hBk2_mul => ?_⟩
  · zify [h8t2, h4t2, hM2]
    have hdiff : (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) * (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1 - 2) * 1 -
        2 * ((x : ℤ) ^ 2 * (8 * (t : ℤ) ^ 2 - 1) + (x : ℤ) * (4 * (t : ℤ) ^ 2 - 1)) =
        16 * (t : ℤ) ^ 2 * ((t : ℤ) - (x : ℤ)) * ((t : ℤ) + (x : ℤ)) + 3 * (x : ℤ) ^ 2 + 2 * (x : ℤ) - 1 := by ring
    have hnonneg : 0 ≤ 16 * (t : ℤ) ^ 2 * ((t : ℤ) - (x : ℤ)) * ((t : ℤ) + (x : ℤ)) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    nlinarith
  · zify [h2t, ht1]; nlinarith
  · zify [h8t2, h8t, ht1, hle_t1]
    have hdiff : ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - (((t : ℤ) - 1) * (x : ℤ) + 1)) * (8 * (t : ℤ) - 1) -
        ((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1) =
        (16 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 1) * ((t : ℤ) - (x : ℤ)) +
        (16 * (t : ℤ) ^ 3 + 5 * (t : ℤ) ^ 2 - (t : ℤ) + 1) := by ring
    have hpos1 : 0 ≤ (16 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 1) * ((t : ℤ) - (x : ℤ)) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith
  · zify [h8t2, h4t, h2t, hle_2t1]
    have hdiff : ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - ((2 * (t : ℤ) - 1) * (x : ℤ) + 1)) * (4 * (t : ℤ) - 1) +
        ((2 * (t : ℤ) - 1) * (x : ℤ) + 1) * (2 * (t : ℤ) - 1) - ((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1) =
        (12 * (t : ℤ) ^ 2 - 6 * (t : ℤ)) * ((t : ℤ) - (x : ℤ)) + 2 * (t : ℤ) * (2 * (t : ℤ) - 1) * ((t : ℤ) - 1) := by ring
    have hpos1 : 0 ≤ (12 * (t : ℤ) ^ 2 - 6 * (t : ℤ)) * ((t : ℤ) - (x : ℤ)) :=
      mul_nonneg (by nlinarith) (by linarith)
    have hpos2 : 0 < 2 * (t : ℤ) * (2 * (t : ℤ) - 1) * ((t : ℤ) - 1) := by nlinarith
    linarith
  · have hBk2_le : Bk2 ≤ 4 * t ^ 2 + x + 1 := by
      have : (t - 2) * x ≤ t * t := Nat.mul_le_mul (by omega) hxt; nlinarith
    suffices h2 : 2 * ((x + 1) * (8 * t ^ 2 - 1)) < 2 * ((4 * t ^ 2 + x + 1 - Bk2) * (4 * t - 1)) by omega
    have hBk2Z : (2 : ℤ) * (Bk2 : ℤ) = ((t : ℤ) - 2) * (x : ℤ) + 2 := by
      have h : ((2 * Bk2 : ℕ) : ℤ) = (((t - 2) * x + 2 : ℕ) : ℤ) := by exact_mod_cast hBk2_mul
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht2] at h; push_cast at h; exact h
    zify [h8t2, h4t, hBk2_le]
    have hdiff : 2 * ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1 - (Bk2 : ℤ)) * (4 * (t : ℤ) - 1)) -
        2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1)) =
        (20 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 2) * ((t : ℤ) - (x : ℤ)) +
        (12 * (t : ℤ) ^ 3 - 7 * (t : ℤ) ^ 2 - 2 * (t : ℤ) + 2) := by
      calc 2 * ((4 * (t : ℤ) ^ 2 + (x : ℤ) + 1 - (Bk2 : ℤ)) * (4 * (t : ℤ) - 1)) -
            2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1))
          = (2 * (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - 2 * (Bk2 : ℤ)) * (4 * (t : ℤ) - 1) -
            2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1)) := by ring
        _ = (2 * (4 * (t : ℤ) ^ 2 + (x : ℤ) + 1) - (((t : ℤ) - 2) * (x : ℤ) + 2)) * (4 * (t : ℤ) - 1) -
            2 * (((x : ℤ) + 1) * (8 * (t : ℤ) ^ 2 - 1)) := by rw [hBk2Z]
        _ = _ := by ring
    have hpos1 : 0 ≤ (20 * (t : ℤ) ^ 2 - 17 * (t : ℤ) + 2) * ((t : ℤ) - (x : ℤ)) :=
      mul_nonneg (by nlinarith) (by linarith)
    have hpos2 : 0 < 12 * (t : ℤ) ^ 3 - 7 * (t : ℤ) ^ 2 - 2 * (t : ℤ) + 2 := by nlinarith
    linarith


/-- Indexed version of the four parity cases of Track 41.
Only the intersection and frequency data enter this counting lemma. -/
private lemma parity_caps {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 2 ≤ k)
    (S : Finset ι) (W : ι → Submodule K ((Fin (2*k+1) → K) × (Fin (2*k+1) → K)))
    (Wstar : Submodule K ((Fin (2*k+1) → K) × (Fin (2*k+1) → K)))
    (hWstar_dim : finrank K Wstar = 2*k+1)
    (hm_Wnz : ∀ p ∈ (Finset.univ.filter fun p => p ∈ Wstar).erase 0,
      (S.filter fun i => p ∈ W i).card = S.card - Fintype.card K ^ (2*k))
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i ⊓ W j ≤ Wstar ∧
      (finrank K ↥(W i ⊓ Wstar) % 2 = finrank K ↥(W j ⊓ Wstar) % 2 →
        1 ≤ finrank K ↥(W i ⊓ W j)))
    (hsumB : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      (geomSum q k * (c - 1) + 1) + (geomSum q (k - 1) * (c - 1) + 1) < M)
    (hcase1 : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      let Bk1 := geomSum q (k - 1) * (c - 1) + 1
      c * (q ^ (2 * k + 1) - 1) < (M - Bk1) * (q ^ (k + 2) - 1))
    (hcase3 : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      let Bk := geomSum q k * (c - 1) + 1
      c * (q ^ (2 * k + 1) - 1) < (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1))
    (hcase4 : let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
      let Bk2 := geomSum q (k - 2) * (c - 1) + 1
      c * (q ^ (2 * k + 1) - 1) < (M - Bk2) * (q ^ (k + 1) - 1)) :
    False := by
  classical
  let b := 2 * k + 1
  let V := (Fin b → K) × (Fin b → K)
  let q := Fintype.card K; let M := S.card; let c := M - q ^ (2 * k)
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : 0 < q := Fintype.card_pos
  let Wnz : Finset V := (Finset.univ.filter fun p : V => p ∈ Wstar).erase 0
  have hWnz_card : Wnz.card = q ^ b - 1 := by rw [card_sub_nz_h Wstar, hWstar_dim]
  -- Exact incidence sum on `W* \ {0}`: `∑_{U ∈ S} (q^{dim(W U ⊓ W*)} - 1) = c * (q^b - 1)`.
  have hinc_eq : ∑ U ∈ S, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) = c * (q ^ b - 1) := by
    have hlhs : ∑ p ∈ Wnz, (S.filter fun U => p ∈ W U).card = ∑ U ∈ S, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) := by
      rw [sum_mult_eq_h]
      refine Finset.sum_congr rfl fun U _ => ?_
      have hEq : Wnz.filter (fun p => p ∈ W U) =
          (Finset.univ.filter fun p : V => p ∈ (W U ⊓ Wstar : Submodule K V)).erase 0 := by
        ext p; simp only [Wnz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, Submodule.mem_inf]
        tauto
      rw [hEq, card_sub_nz_h (W U ⊓ Wstar)]
    rw [← hlhs, Finset.sum_congr rfl hm_Wnz, Finset.sum_const, smul_eq_mul, hWnz_card, mul_comm]
  -- Parity partition of `S` by `dim(W U ⊓ W*) % 2`: `Fk` (`≡ k mod 2`) and `Fk1` (`≡ k + 1 mod 2`).
  let Fk := S.filter fun U => finrank K ↥(W U ⊓ Wstar) % 2 = k % 2
  let Fk1 := S.filter fun U => ¬ (finrank K ↥(W U ⊓ Wstar) % 2 = k % 2)
  have hpart : Fk.card + Fk1.card = M := card_filter_add_not_h S _
  -- Universal family cap: if `F ⊆ S` has constant `dim(· ⊓ W*) % 2`, then any `U ∈ F` with `dim(W U ⊓ W*) ≤ r`
  -- forces `F.card ≤ geomSum q r * (c - 1) + 1`!
  have hfam_cap : ∀ (F : Finset ι), F ⊆ S →
      (∀ U₁ ∈ F, ∀ U₂ ∈ F, finrank K ↥(W U₁ ⊓ Wstar) % 2 = finrank K ↥(W U₂ ⊓ Wstar) % 2) →
      ∀ (r : ℕ), geomSum q r * (c - 1) + 1 < F.card →
      ∀ U ∈ F, r < finrank K ↥(W U ⊓ Wstar) := fun F hFS hpar r hbig U hUF => by
    by_contra hle; push Not at hle
    let UWnz : Finset V := (Finset.univ.filter fun p : V => p ∈ (W U ⊓ Wstar : Submodule K V)).erase 0
    have hUWnz_card : UWnz.card = q ^ finrank K ↥(W U ⊓ Wstar) - 1 := card_sub_nz_h (W U ⊓ Wstar)
    have hUWnz_sub : UWnz ⊆ Wnz := fun p hp => by
      have ⟨hp0, hpUW⟩ := Finset.mem_erase.mp hp
      exact Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpUW).2.2⟩⟩
    have hlb : (F.card - 1) * (q - 1) ≤ ∑ V' ∈ F.erase U, (UWnz.filter fun p => p ∈ W V').card := by
      have heach : ∀ V' ∈ F.erase U, q - 1 ≤ (UWnz.filter fun p => p ∈ W V').card := fun V' hV' => by
        have ⟨hne, hV'F⟩ := Finset.mem_erase.mp hV'
        have hdim_ge1 : 1 ≤ finrank K ↥(W U ⊓ W V') :=
          (hpair U (hFS hUF) V' (hFS hV'F) hne.symm).2 (hpar U hUF V' hV'F)
        have hsub : (Finset.univ.filter fun p : V => p ∈ (W U ⊓ W V' : Submodule K V)).erase 0 ⊆
            UWnz.filter (fun p => p ∈ W V') := fun p hp => by
          have ⟨hp0, hpUV⟩ := Finset.mem_erase.mp hp
          have ⟨hpU, hpV'⟩ : p ∈ W U ∧ p ∈ W V' := (Finset.mem_filter.mp hpUV).2
          have hpW : p ∈ Wstar := (hpair U (hFS hUF) V' (hFS hV'F) hne.symm).1 ⟨hpU, hpV'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpU, hpW⟩⟩, hpV'⟩
        have h1 : q - 1 ≤ ((Finset.univ.filter fun p : V => p ∈ (W U ⊓ W V' : Submodule K V)).erase 0).card := by
          rw [card_sub_nz_h (W U ⊓ W V')]
          have hqle : q ^ 1 ≤ q ^ finrank K ↥(W U ⊓ W V') := Nat.pow_le_pow_right hq_pos hdim_ge1
          rw [pow_one] at hqle; change q - 1 ≤ q ^ finrank K ↥(W U ⊓ W V') - 1; omega
        exact h1.trans (Finset.card_le_card hsub)
      calc (F.card - 1) * (q - 1) = (F.erase U).card * (q - 1) := by rw [Finset.card_erase_of_mem hUF]
        _ = ∑ _V' ∈ F.erase U, (q - 1) := by simp
        _ ≤ ∑ V' ∈ F.erase U, (UWnz.filter fun p => p ∈ W V').card := Finset.sum_le_sum heach
    have hub : ∑ V' ∈ F.erase U, (UWnz.filter fun p => p ∈ W V').card ≤ (q ^ r - 1) * (c - 1) := by
      rw [← sum_mult_eq_h]
      have hpt : ∀ p ∈ UWnz, ((F.erase U).filter fun V' => p ∈ W V').card ≤ c - 1 := fun p hp => by
        have hsub : (F.erase U).filter (fun V' => p ∈ W V') ⊆ (S.filter fun V' => p ∈ W V').erase U := fun V' hV' => by
          have ⟨hV'e, hpV'⟩ := Finset.mem_filter.mp hV'
          have ⟨hne, hV'F⟩ := Finset.mem_erase.mp hV'e
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hFS hV'F, hpV'⟩⟩
        have hpU : U ∈ S.filter (fun V' => p ∈ W V') :=
          Finset.mem_filter.mpr ⟨hFS hUF, (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2.1⟩
        calc ((F.erase U).filter fun V' => p ∈ W V').card
            ≤ ((S.filter fun V' => p ∈ W V').erase U).card := Finset.card_le_card hsub
          _ = (S.filter fun V' => p ∈ W V').card - 1 := Finset.card_erase_of_mem hpU
          _ = c - 1 := by rw [hm_Wnz p (hUWnz_sub hp)]
      have hcard_le : UWnz.card ≤ q ^ r - 1 := by
        rw [hUWnz_card]; exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos hle) 1
      calc ∑ p ∈ UWnz, ((F.erase U).filter fun V' => p ∈ W V').card
          ≤ ∑ _p ∈ UWnz, (c - 1) := Finset.sum_le_sum hpt
        _ = UWnz.card * (c - 1) := by simp
        _ ≤ (q ^ r - 1) * (c - 1) := Nat.mul_le_mul_right _ hcard_le
    have hmul : (q - 1) * (F.card - 1) ≤ (q - 1) * (geomSum q r * (c - 1)) := by
      have h1 : (q - 1) * (F.card - 1) ≤ (q ^ r - 1) * (c - 1) := by rw [mul_comm]; exact hlb.trans hub
      rw [← geomSum_mul_sub_one q r (by omega), mul_assoc] at h1; exact h1
    have hdiv := Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q - 1)
    omega
  have hFk_par : ∀ U₁ ∈ Fk, ∀ U₂ ∈ Fk, finrank K ↥(W U₁ ⊓ Wstar) % 2 = finrank K ↥(W U₂ ⊓ Wstar) % 2 :=
    fun U₁ h1 U₂ h2 => (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
  have hFk1_par : ∀ U₁ ∈ Fk1, ∀ U₂ ∈ Fk1, finrank K ↥(W U₁ ⊓ Wstar) % 2 = finrank K ↥(W U₂ ⊓ Wstar) % 2 :=
    fun U₁ h1 U₂ h2 => by
      have h1ne := (Finset.mem_filter.mp h1).2; have h2ne := (Finset.mem_filter.mp h2).2; omega
  let Bk2 := geomSum q (k - 2) * (c - 1) + 1
  let Bk1 := geomSum q (k - 1) * (c - 1) + 1
  let Bk := geomSum q k * (c - 1) + 1
  have hsumB' : Bk + Bk1 < M := hsumB
  have hcase1' : c * (q ^ b - 1) < (M - Bk1) * (q ^ (k + 2) - 1) := hcase1
  have hcase3' : c * (q ^ b - 1) < (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1) := hcase3
  have hcase4' : c * (q ^ b - 1) < (M - Bk2) * (q ^ (k + 1) - 1) := hcase4
  have hinc_split : ∑ U ∈ Fk, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) +
      ∑ U ∈ Fk1, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) = c * (q ^ b - 1) := by
    rw [← hinc_eq, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext U; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  -- 4-case arithmetic contradiction!
  by_cases h1 : Fk1.card ≤ Bk1
  · -- Case 1: `Fk1.card ≤ Bk1` ⇒ `Fk.card ≥ M - Bk1 > Bk` ⇒ all `Fk` have `dim ≥ k + 2`!
    have hFk_big : Bk < Fk.card := by omega
    have hdim_k2 : ∀ U ∈ Fk, k + 2 ≤ finrank K ↥(W U ⊓ Wstar) := fun U hU => by
      have hgt : k < finrank K ↥(W U ⊓ Wstar) := hfam_cap Fk (Finset.filter_subset _ _) hFk_par k hFk_big U hU
      have hpar : finrank K ↥(W U ⊓ Wstar) % 2 = k % 2 := (Finset.mem_filter.mp hU).2
      omega
    have hlb : (M - Bk1) * (q ^ (k + 2) - 1) ≤ c * (q ^ b - 1) := calc
      (M - Bk1) * (q ^ (k + 2) - 1) ≤ Fk.card * (q ^ (k + 2) - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _U ∈ Fk, (q ^ (k + 2) - 1) := by simp
      _ ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) :=
          Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k2 U hU)) 1
      _ ≤ c * (q ^ b - 1) := by omega
    exact absurd hlb (not_le_of_gt hcase1')
  · -- Now `Bk1 < Fk1.card`, so every `U ∈ Fk1` has `dim(W U ⊓ W*) ≥ k + 1`!
    push Not at h1
    have hdim_k1 : ∀ U ∈ Fk1, k + 1 ≤ finrank K ↥(W U ⊓ Wstar) := fun U hU => by
      have hgt : k - 1 < finrank K ↥(W U ⊓ Wstar) := hfam_cap Fk1 (Finset.filter_subset _ _) hFk1_par (k - 1) h1 U hU
      have hpar : finrank K ↥(W U ⊓ Wstar) % 2 ≠ k % 2 := (Finset.mem_filter.mp hU).2
      omega
    have hFk1_sum : Fk1.card * (q ^ (k + 1) - 1) ≤ ∑ U ∈ Fk1, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) := calc
      Fk1.card * (q ^ (k + 1) - 1) = ∑ _U ∈ Fk1, (q ^ (k + 1) - 1) := by simp
      _ ≤ ∑ U ∈ Fk1, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) :=
          Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k1 U hU)) 1
    by_cases h2 : Bk < Fk.card
    · -- Case 2: `Bk < Fk.card` ⇒ all `Fk` have `dim ≥ k + 2 ≥ k + 1`!
      have hdim_k2 : ∀ U ∈ Fk, k + 1 ≤ finrank K ↥(W U ⊓ Wstar) := fun U hU => by
        have hgt : k < finrank K ↥(W U ⊓ Wstar) := hfam_cap Fk (Finset.filter_subset _ _) hFk_par k h2 U hU
        omega
      have hFk_sum : Fk.card * (q ^ (k + 1) - 1) ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) := calc
        Fk.card * (q ^ (k + 1) - 1) = ∑ _U ∈ Fk, (q ^ (k + 1) - 1) := by simp
        _ ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) :=
            Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k2 U hU)) 1
      have hM_le : M * (q ^ (k + 1) - 1) ≤ c * (q ^ b - 1) := by
        rw [← hpart, add_mul]; omega
      have hcase2 : (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1) ≤ M * (q ^ (k + 1) - 1) := by
        have hmono : q ^ k - 1 ≤ q ^ (k + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (by omega)) 1
        have hBk_le : Bk ≤ M := by omega
        calc (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1)
            ≤ (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ (k + 1) - 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hmono) _
          _ = ((M - Bk) + Bk) * (q ^ (k + 1) - 1) := (add_mul ..).symm
          _ = M * (q ^ (k + 1) - 1) := by rw [Nat.sub_add_cancel hBk_le]
      exact absurd (hcase2.trans hM_le) (not_le_of_gt hcase3')
    · push Not at h2
      by_cases h3 : Bk2 < Fk.card
      · -- Case 3: `Bk2 < Fk.card ≤ Bk` ⇒ all `Fk` have `dim ≥ k`!
        have hdim_k : ∀ U ∈ Fk, k ≤ finrank K ↥(W U ⊓ Wstar) := fun U hU => by
          have hgt : k - 2 < finrank K ↥(W U ⊓ Wstar) := hfam_cap Fk (Finset.filter_subset _ _) hFk_par (k - 2) h3 U hU
          have hpar : finrank K ↥(W U ⊓ Wstar) % 2 = k % 2 := (Finset.mem_filter.mp hU).2
          omega
        have hFk_sum : Fk.card * (q ^ k - 1) ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) := calc
          Fk.card * (q ^ k - 1) = ∑ _U ∈ Fk, (q ^ k - 1) := by simp
          _ ≤ ∑ U ∈ Fk, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) :=
              Finset.sum_le_sum fun U hU => Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (hdim_k U hU)) 1
        have hmono : q ^ k - 1 ≤ q ^ (k + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right hq_pos (by omega)) 1
        have hBk_le : Bk ≤ M := by omega
        have hshift : (M - Bk) * (q ^ (k + 1) - 1) + Bk * (q ^ k - 1) ≤
            Fk1.card * (q ^ (k + 1) - 1) + Fk.card * (q ^ k - 1) := by
          have hFk1_eq : Fk1.card = (M - Bk) + (Bk - Fk.card) := by omega
          have hBk_eq : Bk = Fk.card + (Bk - Fk.card) := by omega
          have hA : Fk1.card * (q ^ (k + 1) - 1) = (M - Bk) * (q ^ (k + 1) - 1) + (Bk - Fk.card) * (q ^ (k + 1) - 1) := by
            rw [hFk1_eq, add_mul]
          have hB : Bk * (q ^ k - 1) = Fk.card * (q ^ k - 1) + (Bk - Fk.card) * (q ^ k - 1) := by
            conv_lhs => rw [hBk_eq, add_mul]
          have hdiff := Nat.mul_le_mul_left (Bk - Fk.card) hmono
          omega
        have htot : Fk1.card * (q ^ (k + 1) - 1) + Fk.card * (q ^ k - 1) ≤ c * (q ^ b - 1) := by omega
        exact absurd (hshift.trans htot) (not_le_of_gt hcase3')
      · -- Case 4: `Fk.card ≤ Bk2` ⇒ `Fk1.card ≥ M - Bk2`!
        push Not at h3
        have hlb : (M - Bk2) * (q ^ (k + 1) - 1) ≤ c * (q ^ b - 1) := calc
          (M - Bk2) * (q ^ (k + 1) - 1) ≤ Fk1.card * (q ^ (k + 1) - 1) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ ∑ U ∈ Fk1, (q ^ finrank K ↥(W U ⊓ Wstar) - 1) := hFk1_sum
          _ ≤ c * (q ^ b - 1) := by omega
        exact absurd hlb (not_le_of_gt hcase4')


theorem f2_odd_all_affine_saturated_dim_lt_b {k : ℕ} (hk : 2 ≤ k)
    (A : Sheets (2*k+1) ι) (hc : A.covers)
    (hub : A.I.card ≤ 2^(2*k) + 2^(k-1) + 1) :
    finrank 𝔽 (A.satSpace (A.I.card - 2^(2*k))) < 2*k+1 := by
  have hlo := ip_f2_odd_affine_cover_ge_2pow2k_add_3 hk A.I A.z A.W A.inside hc
  set M := A.I.card
  have hc2 : 2 ≤ M - 2 ^ (2 * k) := by omega
  set t := 2 ^ (k - 1)
  have ht2 : 2 ≤ t := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega); simpa [t] using this
  have h2k_eq : 2 ^ k = 2 * t := by rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h2k1_eq : 2 ^ (k + 1) = 4 * t := by rw [pow_succ', h2k_eq]; ring
  have h2k2_eq : 2 ^ (k + 2) = 8 * t := by rw [pow_succ', h2k1_eq]; ring
  have h22k_eq : 2 ^ (2 * k) = 4 * t ^ 2 := by
    rw [show 2 * k = k + k by omega, pow_add, h2k_eq]; ring
  have h22k1_eq : 2 ^ (2 * k + 1) = 8 * t ^ 2 := by rw [pow_succ', h22k_eq]; ring
  have hgeom2 : ∀ r : ℕ, geomSum 2 r = 2 ^ r - 1 := fun r => by
    have h := geomSum_mul_sub_one 2 r (by omega); simpa using h
  set c := M - 2 ^ (2 * k)
  set x := c - 1
  have hx1 : 1 ≤ x := by omega
  have hxt : x ≤ t := by omega
  have hM_eq : M = 4 * t ^ 2 + x + 1 := by omega
  have hc_eq : c = x + 1 := by omega
  have hBk2_mul : 2 * (geomSum 2 (k - 2) * x + 1) = (t - 2) * x + 2 := by
    rw [hgeom2 (k - 2)]
    have hpow : 2 * 2 ^ (k - 2) = t := by
      rw [← pow_succ', show (k - 2) + 1 = k - 1 by omega]
    have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ 2 (by omega)
    have hZ : ((2 * ((2 ^ (k - 2) - 1) * x + 1) : ℕ) : ℤ) = (((t - 2) * x + 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht2]
      have hpZ : (2 : ℤ) * (2 ^ (k - 2) : ℤ) = (t : ℤ) := by exact_mod_cast hpow
      push_cast; nlinarith
    exact_mod_cast hZ
  have ⟨htrig', hsumB', hcase1', hcase3', hcase4'⟩ := f2_odd_wstar_arith_cert t x ht2 hx1 hxt
  have hcase4'' := hcase4' (geomSum 2 (k - 2) * x + 1) hBk2_mul

  have hs : A.I.card = 2^(2*k+1-1) + c := by rw [Nat.add_sub_cancel]; omega
  have hd := (f2_odd_cover_saturated_dirs_totally_isotropic (b := 2*k+1) (by omega) hc2
    A.I A.z A.W hs A.dim A.inside hc).2.1
  change finrank 𝔽 (A.satSpace c) ≤ 2*k+1 at hd
  change finrank 𝔽 (A.satSpace c) < 2*k+1
  by_contra! hn
  have he := le_antisymm hd hn
  refine parity_caps hk A.I A.W (A.satSpace c) he ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [ZMod.card]
    simp only [Finset.mem_erase, Finset.mem_filter] at hp
    exact sat_freq A (by omega) hc hs hc2 p hp.2.2 hp.1
  · exact fun _ hi _ hj hne => full_incidence A (by omega) hc2 hc hs he (by omega) hi hj hne
  · dsimp only; rw [ZMod.card, hgeom2 k, hgeom2 (k - 1), h2k_eq]; change ((2 * t - 1) * x + 1) + ((t - 1) * x + 1) < M
    rw [hM_eq]; exact hsumB'
  · dsimp only; rw [ZMod.card, hgeom2 (k - 1), h22k1_eq, h2k2_eq]
    change c * (8 * t ^ 2 - 1) < (M - ((t - 1) * x + 1)) * (8 * t - 1)
    rw [hM_eq, hc_eq]; exact hcase1'
  · dsimp only; rw [ZMod.card, hgeom2 k, h22k1_eq, h2k1_eq, h2k_eq]
    change c * (8 * t ^ 2 - 1) < (M - ((2 * t - 1) * x + 1)) * (4 * t - 1) + ((2 * t - 1) * x + 1) * (2 * t - 1)
    rw [hM_eq, hc_eq]; exact hcase3'
  · dsimp only; rw [ZMod.card, h22k1_eq, h2k1_eq]
    change c * (8 * t ^ 2 - 1) < (M - (geomSum 2 (k - 2) * x + 1)) * (4 * t - 1)
    rw [hM_eq, hc_eq]; exact hcase4''

/-! ### Nineteen sheets -/

private def lin (A : Sheets 5 ι) :=
  A.I.filter fun i => (0 : HV 5) ∈ affineSheetSet (A.z i) (A.W i)
private def nonlin (A : Sheets 5 ι) :=
  A.I.filter fun i => (0 : HV 5) ∉ affineSheetSet (A.z i) (A.W i)
private def lmult (A : Sheets 5 ι) (v : HV 5) := ((lin A).filter fun i => v ∈ A.W i).card
private def Fstar := Finset.univ.filter fun v : HV 5 => Q v = 0 ∧ v ≠ 0
private def triples (A : Sheets 5 ι) := Fstar.filter fun p => lmult A p = 3
private def uncovered (A : Sheets 5 ι) := Fstar.filter fun p => lmult A p = 0
private def pts (A : Sheets 5 ι) (i : ι) :=
  Finset.univ.filter fun v => v ∈ affineSheetSet (A.z i) (A.W i)
private def hits (A : Sheets 5 ι) (i : ι) := (pts A i).filter fun v => lmult A v ≠ 0

private lemma pair_minimum {g l k : ℕ} (h : g + l = k) (lo : 16 ≤ k) (hi : k ≤ 17) :
    (if k = 16 then 112 else 128) ≤ g * (g-1) + l * (l-1) := by
  have hle : g ≤ k := by omega
  rw [show l = k - g by omega]
  interval_cases k <;> interval_cases g <;> decide

variable (A : Sheets 5 ι)

private lemma lin_mem {i : ι} (hi : i ∈ lin A) (p : HV 5) :
    p ∈ affineSheetSet (A.z i) (A.W i) ↔ p ∈ A.W i := by
  rw [recenter (Finset.mem_filter.mp hi).2, sub_zero]

private lemma lin_sub (p : HV 5) :
    (lin A).filter (fun i => p ∈ A.W i) ⊆ A.I.filter (fun i => p ∈ A.W i) := by
  intro i hi
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hp⟩

private lemma lin_le (hc : A.covers) (hm : A.I.card = 19) {v : HV 5} (hv : v ≠ 0) :
    lmult A v ≤ 3 :=
  (Finset.card_le_card (lin_sub A v)).trans (freq_le A (by decide) hc (s := 3) hm hv)

private lemma freq_mem (v : HV b) (hv : v ≠ 0) (hf : S.freq v = s) : v ∈ S.satSpace s := by
  have h : v ∈ S.sat s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hf⟩
  exact subset_span (show v ∈ (S.sat s : Set _) from h)

private lemma lin_three (hc : A.covers) (hm : A.I.card = 19) {v : HV 5} (hv : v ≠ 0)
    (ht : lmult A v = 3) : v ∈ A.satSpace 3 := by
  have hh : lmult A v ≤ A.freq v := Finset.card_le_card (lin_sub A v)
  rw [ht] at hh
  exact freq_mem A v hv (le_antisymm (freq_le A (by decide) hc (s := 3) hm hv) hh)

private lemma missing_plus_triples (hc : A.covers) (hm : A.I.card = 19)
    (lo : 16 ≤ (lin A).card) (hi : (lin A).card ≤ 17) :
    (if (lin A).card = 16 then 87 else 64) ≤ (uncovered A).card + (triples A).card := by
  let V := HV 5
  let W'' := A.W
  let Ilin := lin A
  let mlin := fun p : V => (Ilin.filter fun i => p ∈ W'' i).card
  let Fnz := Finset.univ.filter fun v : V => Q v = 0 ∧ v ≠ 0
  let U0 := Fnz.filter fun p => mlin p = 0
  let Tlin := Fnz.filter fun p => mlin p = 3
  have hIlin_Q : ∀ i ∈ Ilin, ∀ p ∈ W'' i, Q p = 0 := by
    intro i hi p hp
    simpa using at_point (Finset.mem_filter.mp hi).2 (A.inside i (Finset.mem_filter.mp hi).1) p hp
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
    rw [sum_mult_eq_h]
    have heach : ∀ α ∈ Ilin, (Fnz.filter fun p => p ∈ W'' α).card = 31 := fun α hα => by
      have hαI := (Finset.mem_filter.mp hα).1
      have hEq : Fnz.filter (fun p => p ∈ W'' α) = (Finset.univ.filter fun p : V => p ∈ W'' α).erase 0 := by
        ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨hIlin_Q α hα p hpW, hp0⟩, hpW⟩⟩
      rw [hEq, card_sub_nz_h (W'' α), hdim'' α hαI, ZMod.card]; norm_num
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hpair : (if Ilin.card = 16 then 112 else 128) ≤ ∑ p ∈ Fnz, mlin p * (mlin p - 1) := by
    let G0 := Ilin.filter fun α => finrank (ZMod 2) ↥(W'' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0
    let L0 := Ilin.filter fun α => ¬ (finrank (ZMod 2) ↥(W'' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0)
    have hGL : G0.card + L0.card = Ilin.card := card_filter_add_not_h Ilin _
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
    exact (pair_minimum hGL lo hi).trans hsum_gl
  have hsum_u_T : (if Ilin.card = 16 then 87 else 64) ≤ U0.card + Tlin.card := by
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
    change 16 ≤ Ilin.card at lo
    change Ilin.card ≤ 17 at hi
    split_ifs at * <;> omega
  exact hsum_u_T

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
      ⟨(recenter (Finset.mem_filter.mp hp).2 v).mp (Finset.mem_filter.mp hv).2, U.sub_mem hvU hpU⟩⟩
  have h := Finset.card_le_card hh
  rwa [card_affineSheet_h,ZMod.card] at h

private lemma lin_on_sat (hc : A.covers) (hm : A.I.card = 19) (hn : (nonlin A).card ≤ 3)
    (hq : ∀ v ∈ A.satSpace 3, Q v = 0)
    {v : HV 5} (hv : v ∈ A.satSpace 3) (hv0 : v ≠ 0) : 1 ≤ lmult A v := by
  by_contra! h
  have hnz {i : ι} (hi : i ∈ lin A) (hvi : v ∈ A.W i) : False :=
    h.not_ge (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hvi⟩⟩)
  have hs : A.I.filter (fun i => v ∈ A.W i) ⊆ nonlin A := by
    intro i hi
    obtain ⟨hi,hvi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,fun h0 => hnz (Finset.mem_filter.mpr ⟨hi,h0⟩) hvi⟩
  have he := Finset.eq_of_subset_of_card_le hs
    (hn.trans (sat_freq A (by decide) hc (s := 3) hm (by decide) v hv hv0).ge)
  obtain ⟨i,hi,hvi⟩ := hc v (hq _ hv)
  by_cases hi0 : (0 : HV 5) ∈ affineSheetSet (A.z i) (A.W i)
  · have hl : i ∈ lin A := Finset.mem_filter.mpr ⟨hi,hi0⟩
    exact hnz hl ((lin_mem A hl v).mp hvi)
  have hni : i ∈ nonlin A := Finset.mem_filter.mpr ⟨hi,hi0⟩
  rw [← he] at hni
  exact hi0 ((recenter hvi _).mpr (by simpa using (A.W i).neg_mem (Finset.mem_filter.mp hni).2))

private lemma paired_sums {i : ι} (hi : i ∈ A.I) :
    ∑ p ∈ pts A i, lmult A p =
      ∑ v ∈ Finset.univ.filter (fun v => v ∈ A.W i), lmult A v := by
  unfold lmult
  rw [sum_mult_eq_h _ (lin A),sum_mult_eq_h _ (lin A)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_filter.mp hj).1
  have he := f2_affine_sheet_inter_card_eq _ _ _ _ (A.dim i hi) (A.dim j hj')
    (A.inside i hi) (A.inside j hj')
  have hleft : (pts A i).filter (fun v => v ∈ A.W j) =
      Finset.univ.filter (fun v => v ∈ affineSheetSet (A.z i) (A.W i) ∧
        v ∈ affineSheetSet (A.z j) (A.W j)) := by
    ext v
    simp only [pts,Finset.mem_filter,Finset.mem_univ,true_and,lin_mem A hj]
  have hright : (Finset.univ.filter fun v => v ∈ A.W i).filter (fun v => v ∈ A.W j) =
      Finset.univ.filter (fun v => v ∈ affineSheetSet 0 (A.W i ⊓ A.W j)) := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change _ ↔ v - 0 ∈ (A.W i ⊓ A.W j : Flat 5)
    rw [sub_zero]; rfl
  rw [hleft,he,hright,card_affineSheet_h,ZMod.card]

private lemma eight_hits (hc : A.covers) (hm : A.I.card = 19) (lo : 16 ≤ (lin A).card)
    (hn : (nonlin A).card ≤ 3) (hq : ∀ v ∈ A.satSpace 3, Q v = 0)
    {i : ι} (hi : i ∈ nonlin A) : 8 ≤ (hits A i).card := by
  let D := Finset.univ.filter fun v => v ∈ A.W i
  let L := (A.W i ⊓ A.satSpace 3 : Flat 5)
  let E := (Finset.univ.filter fun v => v ∈ L).erase 0
  have he : E.card = 2 ^ finrank 𝔽 L - 1 := by
    unfold E; rw [card_sub_nz_h,ZMod.card]
  have hs : E ⊆ D.erase 0 := by
    intro v hv
    obtain ⟨h0,hv⟩ := Finset.mem_erase.mp hv
    exact Finset.mem_erase.mpr ⟨h0,Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩⟩
  have hl : E.card + (lin A).card ≤ ∑ p ∈ pts A i, lmult A p := by
    rw [paired_sums A (Finset.mem_filter.mp hi).1]
    have h0 : (0 : HV 5) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(A.W i).zero_mem⟩
    rw [← Finset.sum_erase_add _ _ h0,show lmult A 0 = (lin A).card by simp [lmult]]
    apply Nat.add_le_add_right
    calc
      E.card = ∑ _v ∈ E, 1 := by simp
      _ ≤ ∑ v ∈ E, lmult A v := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨h0,hv⟩ := Finset.mem_erase.mp hv
        exact lin_on_sat A hc hm hn hq (Finset.mem_filter.mp hv).2.2 h0
      _ ≤ ∑ v ∈ D.erase 0, lmult A v := Finset.sum_le_sum_of_subset hs
  have hu : ∑ p ∈ pts A i, lmult A p ≤ (hits A i).card * 2 +
      ((pts A i).filter fun p => p ∈ A.satSpace 3).card := by
    have hu' : ∑ p ∈ pts A i, lmult A p ≤ ∑ p ∈ pts A i,
        ((if lmult A p ≠ 0 then 2 else 0) + (if p ∈ A.satSpace 3 then 1 else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp0 : p ≠ 0 := fun heq => (Finset.mem_filter.mp hi).2 (heq ▸ (Finset.mem_filter.mp hp).2)
      have hu := lin_le A hc hm hp0
      have ht := lin_three A hc hm hp0
      by_cases h3 : lmult A p = 3
      · simp [h3,ht h3]
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
      Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hu'
    exact hu'
  have hh := (hl.trans hu).trans (Nat.add_le_add_left
    (slice_bound (A.z i) (A.W i) (A.satSpace 3)) _)
  change E.card + (lin A).card ≤ (hits A i).card * 2 + 2 ^ finrank 𝔽 L at hh
  omega

private lemma uncovered_bound (hc : A.covers)
    (h8 : ∀ i ∈ nonlin A, 8 ≤ (hits A i).card) :
    (uncovered A).card ≤ (nonlin A).card * 24 := by
  let U := fun i => (pts A i).filter fun p => lmult A p = 0
  have hs : uncovered A ⊆ (nonlin A).biUnion U := by
    intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,hi,hp⟩ := hc p (Finset.mem_filter.mp hp).2.1
    have hn : i ∈ nonlin A := by
      refine Finset.mem_filter.mpr ⟨hi,fun h => ?_⟩
      have hl : i ∈ lin A := Finset.mem_filter.mpr ⟨hi,h⟩
      have hh : 0 < lmult A p := Finset.card_pos.mpr
        ⟨i,Finset.mem_filter.mpr ⟨hl,(lin_mem A hl p).mp hp⟩⟩
      omega
    exact Finset.mem_biUnion.mpr ⟨i,hn,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hp⟩, he⟩⟩
  have hu : ∀ i ∈ nonlin A, (U i).card ≤ 24 := by
    intro i hi
    have hh : (U i).card + (hits A i).card = (pts A i).card :=
      card_filter_add_not_h (pts A i) (fun p => lmult A p = 0)
    have he : (pts A i).card = 32 := by
      unfold pts; rw [card_affineSheet_h,A.dim i (Finset.mem_filter.mp hi).1,ZMod.card]; decide
    have := h8 i hi
    omega
  exact ((Finset.card_le_card hs).trans Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum hu).trans (by simp))

private lemma at_most_two_hits (hc : A.covers) (hm : A.I.card = 19)
    (hq : ∀ v ∈ A.satSpace 3, Q v = 0) (hd : finrank 𝔽 (A.satSpace 3) = 4)
    (ht : ∀ v ∈ A.satSpace 3, v ≠ 0 → lmult A v = 3)
    {i : ι} (hi : i ∈ nonlin A) : (hits A i).card ≤ 2 := by
  have hi' := (Finset.mem_filter.mp hi).1
  have hbot : A.W i ⊓ A.satSpace 3 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    change v = 0
    by_contra h0
    have he : A.freq v ≤ lmult A v := by
      rw [ht v hv.2 h0]
      exact freq_le A (by decide) hc (s := 3) hm h0
    have heq := Finset.eq_of_subset_of_card_le (lin_sub A v) he
    have h : i ∈ A.I.filter (fun j => v ∈ A.W j) := Finset.mem_filter.mpr ⟨hi',hv.1⟩
    rw [← heq] at h
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (A.W i) (A.satSpace 3)
  rw [hbot,finrank_bot,A.dim i hi',hd,add_zero] at hsup
  have hp := finrank_add_finrank_hypPerp (A.W i ⊔ A.satSpace 3)
  rw [hypPerp_sup_eq_inf,A.perp hi',hsup] at hp
  have hd1 : finrank 𝔽 ↥(A.W i ⊓ hypPerp (A.satSpace 3)) = 1 := by
    exact (show ∀ n : ℕ, 5+4+n = 2*5 → n = 1 by omega) _ hp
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
  rw [hd1,pow_one] at hu
  exact hu

private lemma zero_impossible (hc : A.covers) (hm : A.I.card = 19)
    (lo : 16 ≤ (lin A).card) : False := by
  have hi : (lin A).card ≤ 17 :=
    ip_f2_b5_affine19_mult_le_17 A.I A.z A.W hm A.inside hc 0 (by simp [hyperbolicQ,dotProduct])
  have hsum : (lin A).card + (nonlin A).card = 19 :=
    (card_filter_add_not_h A.I (fun i => (0 : HV 5) ∈ affineSheetSet (A.z i) (A.W i))).trans hm
  have hq : ∀ v ∈ A.satSpace 3, Q v = 0 := by
    intro v hv
    have h0 : 2 ≤ A.count 0 := (show 2 ≤ 16 by decide).trans lo
    have hh := f2_saturated_overlap_phase A (by decide) hc (s := 3) hm (by decide) h0 hv
    simpa only [map_zero,LinearMap.zero_apply] using hh.symm
  have h8 : ∀ i ∈ nonlin A, 8 ≤ (hits A i).card :=
    fun _ hi => eight_hits A hc hm lo (by omega) hq hi
  have hu := uncovered_bound A hc h8
  have hl := missing_plus_triples A hc hm lo hi
  have h15 : 15 ≤ (triples A).card := by split_ifs at hl <;> omega
  have hdim := f2_odd_all_affine_saturated_dim_lt_b (k := 2) (by decide) A hc (by rw [hm]; decide)
  rw [hm] at hdim
  change finrank 𝔽 (A.satSpace 3) < 5 at hdim
  let E := (Finset.univ.filter fun v => v ∈ A.satSpace 3).erase 0
  have hs : triples A ⊆ E := by
    intro v hv
    obtain ⟨hv,ht⟩ := Finset.mem_filter.mp hv
    have h0 := (Finset.mem_filter.mp hv).2.2
    exact Finset.mem_erase.mpr ⟨h0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lin_three A hc hm h0 ht⟩⟩
  have he : E.card = 2 ^ finrank 𝔽 (A.satSpace 3) - 1 := by
    unfold E; rw [card_sub_nz_h,ZMod.card]
  have hd : finrank 𝔽 (A.satSpace 3) = 4 := by
    have hle := h15.trans (Finset.card_le_card hs)
    rw [he] at hle
    by_contra hne
    have : 2 ^ finrank 𝔽 (A.satSpace 3) ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hd] at he
  have heq := Finset.eq_of_subset_of_card_le hs (by omega)
  have ht : ∀ v ∈ A.satSpace 3, v ≠ 0 → lmult A v = 3 := by
    intro v hv hv0
    have h : v ∈ E := Finset.mem_erase.mpr ⟨hv0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
    rw [← heq] at h
    exact (Finset.mem_filter.mp h).2
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (nonlin A).card by omega)
  exact (by decide : ¬ 8 ≤ 2) ((h8 i hi).trans (at_most_two_hits A hc hm hq hd ht hi))

/-- Arbitrary sheet dimensions and indexed families are allowed. -/
theorem ip_f2_b5_affine19_mult_le_15 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard : I.card = 19)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 15 := by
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
  have hge16 : 16 ≤ (I.filter fun α => p₀ ∈ affineSheetSet (z α) (W' α)).card := by
    have hsub : I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W α)) ⊆
        I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W' α)) := fun α hα => by
      have ⟨hαI, hpA⟩ := Finset.mem_filter.mp hα
      exact Finset.mem_filter.mpr ⟨hαI, (hW' α hαI).2.1 hpA⟩
    exact (by omega : 16 ≤ (I.filter fun α => p₀ ∈ affineSheetSet (z α) (W α)).card).trans (Finset.card_le_card hsub)
  have hcov' : ∀ p : V, hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W' α) := fun p hp => by
    obtain ⟨α, hαI, hpA⟩ := hcov p hp; exact ⟨α, hαI, (hW' α hαI).2.1 hpA⟩
  -- Shift `p₀ ↦ 0` via `Φ : V ≃ₗ V` with `Q_5(p₀ + Φ w) = Q_5(w)`!
  obtain ⟨Φ, hΦ⟩ := exists_shift_equiv_f2_pt p₀ hp₀Q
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
  change 16 ≤ (I.filter fun α => (0 : V) ∈ affineSheetSet (z' α) (W'' α)).card
  have he : I.filter (fun α => (0 : V) ∈ affineSheetSet (z' α) (W'' α)) =
      I.filter (fun α => p₀ ∈ affineSheetSet (z α) (W' α)) := by
    ext α; simp only [Finset.mem_filter, hmem_iff, map_zero, add_zero]
  rw [he]
  exact hge16

/-- The lower endpoint of the window is for maximal sheets. -/
theorem ip_f2_b5_affine19_max_window (hc : A.covers) (hm : A.I.card = 19) :
    (∃ p, Q p = 0 ∧ 6 ≤ A.count p) ∧ ∀ p, A.count p ≤ 15 := by
  refine ⟨(ip_f2_b5_affine19_mult_window A.I A.z A.W hm A.inside hc).2 A.dim,fun p => ?_⟩
  by_cases hp : Q p = 0
  · exact ip_f2_b5_affine19_mult_le_15 A.I A.z A.W hm A.inside hc p hp
  rw [A.count_off hp]; decide

/-! ### Symplectic lift and enumeration -/

/-- The displacement of a symplectic map is uniquely determined by its polar equations. -/
theorem f2_symplectic_affine_lift (M : HV b ≃ₗ[𝔽] HV b)
    (hm : ∀ x y, B (M x) (M y) = B x y) :
    ∃ z : HV b, (∀ x, B (M x) z = Q (M x) + Q x) ∧ Q z = 0 ∧
      (∀ x, Q (M x + z) = Q x) ∧ Function.Bijective (fun x => M x + z) ∧
      ∀ y, (∀ x, B (M x) y = Q (M x) + Q x) → y = z := by
  let f : HV b →ₗ[𝔽] 𝔽 :=
    { toFun := fun x => Q (M x) + Q x
      map_add' := fun x y => by
        rw [map_add,hyperbolicQ_add,hyperbolicQ_add,hm]
        calc
          _ = Q (M x) + Q x + (Q (M y) + Q y) + (B x y + B x y) := by abel
          _ = _ := by rw [f2_add_self_h,add_zero]
      map_smul' := fun c x => by
        rcases zmod2_cases_h c with rfl | rfl <;> simp [hyperbolicQ] }
  let L : HV b →ₗ[𝔽] (HV b →ₗ[𝔽] 𝔽) :=
    { toFun := fun z => (B z).comp M.toLinearMap
      map_add' := fun _ _ => LinearMap.ext fun _ => by simp
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply hyperbolicPolar_nondegen
    intro w
    obtain ⟨x,rfl⟩ := M.surjective w
    exact LinearMap.congr_fun hz x
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_linearMap,Module.finrank_self,mul_one])).mp hinj
  obtain ⟨z,hz⟩ := hsurj f
  have he (x : HV b) : B (M x) z = Q (M x) + Q x := by
    rw [hyperbolicPolar_symm]
    exact LinearMap.congr_fun hz x
  have hq (x : HV b) : Q (M x + z) = Q x + Q z := by
    rw [hyperbolicQ_add,he]
    calc
      _ = Q x + Q z + (Q (M x) + Q (M x)) := by abel
      _ = _ := by rw [f2_add_self_h,add_zero]
  have h0 : Q z = 0 := by
    by_contra hn
    let U := (stdW0 𝔽 b).map M.toLinearMap
    have hc : ∀ w ∈ U, Q (z + w) = Q z := by
      rintro _ ⟨x,hx,rfl⟩
      change Q (z + M x) = _
      rw [add_comm,hq,show Q x = 0 by change dotProduct x.1 x.2 = 0; rw [hx,dotProduct_zero],zero_add]
    have hh := hyperbolic_no_dim_b_sheet_in_nonzero_fiber z U _ hn hc
    unfold U at hh
    rw [LinearEquiv.finrank_map_eq] at hh
    let e : stdW0 𝔽 b ≃ₗ[𝔽] (Fin b → 𝔽) :=
      { toFun := fun v => v.1.1
        invFun := fun x => ⟨(x,0),rfl⟩
        left_inv := fun ⟨⟨x,y⟩,hy⟩ => Subtype.ext (Prod.ext rfl hy.symm)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_fin_fun] at hh
    exact lt_irrefl _ hh
  refine ⟨z,he,h0,fun x => by rw [hq,h0,add_zero],
    ⟨fun _ _ h => M.injective (add_right_cancel h),fun y => ⟨M.symm (y-z),by simp⟩⟩,?_⟩
  intro y hy
  apply hinj
  rw [hz]
  exact LinearMap.ext fun x => (hyperbolicPolar_symm y (M x)).trans (hy x)

abbrev Lagrangian (b : ℕ) := {W : Flat b // finrank 𝔽 W = b ∧ W ≤ hypPerp W}

private lemma iso_extend (U : Flat b) (hi : U ≤ hypPerp U) (v : HV b) (hv : v ∈ hypPerp U) :
    let W := U ⊔ span 𝔽 ({v} : Set (HV b))
    W ≤ hypPerp W := by
  intro W
  have h : W ≤ hypPerp U := sup_le hi ((span_singleton_le_iff_mem _ _).mpr hv)
  have h' : W ≤ hypPerp (span 𝔽 ({v} : Set (HV b))) := by
    intro y hy
    have hm : v ∈ hypPerp W := by
      unfold W; rw [hypPerp_sup_eq_inf]
      refine ⟨hv,?_⟩
      intro x hx
      obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
      rw [map_smul,hyperbolicPolar_self,show (2:𝔽) = 0 by decide,zero_mul,smul_zero]
    intro x hx
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hx
    rw [map_smul,hyperbolicPolar_symm,hm _ hy,smul_zero]
  unfold W
  rw [hypPerp_sup_eq_inf]
  exact le_inf h h'

private def diffPts (U V : Flat b) := (Finset.univ.filter fun v => v ∈ V) \
    (Finset.univ.filter fun v => v ∈ U)

private lemma diff_card (U V : Flat b) (h : U ≤ V) :
    (diffPts U V).card = 2 ^ finrank 𝔽 V - 2 ^ finrank 𝔽 U := by
  unfold diffPts
  rw [Finset.card_sdiff_of_subset (by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hx).2⟩),
    space_size,space_size]

private lemma lag_arith {r n b p t : ℕ} (h : r + (n+1) = b)
    (he : (2^(b+(n+1)) - 2^r) * p = t * (2^b - 2^r)) :
    t = p * (2^(n+1) + 1) := by
  have hx : 2^r < (2:ℕ)^b := Nat.pow_lt_pow_right (by decide) (by omega)
  have hf : (2^b - 2^r) * (2^(n+1) + 1) = 2^(b+(n+1)) - 2^r := by
    have ha : 2^r * (2:ℕ)^(n+1) = 2^b := by rw [← pow_add,h]
    rw [Nat.sub_mul,mul_add,mul_add,ha,mul_one,mul_one,← pow_add]
    omega
  rw [← hf] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hx)
  rw [← he]
  ring

private lemma lag_count_aux [Fintype (Lagrangian b)] (n : ℕ) (U : Flat b)
    (hi : U ≤ hypPerp U) (hd : finrank 𝔽 U + n = b) :
    (Finset.univ.filter fun W : Lagrangian b => U ≤ W.val).card =
      ∏ i ∈ Finset.range n, (2^(i+1) + 1) := by
  induction n generalizing U with
  | zero =>
    rw [Nat.add_zero] at hd
    let L : Lagrangian b := ⟨U,hd,hi⟩
    have he : (Finset.univ.filter fun W : Lagrangian b => U ≤ W.val) = {L} := by
      ext W
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h => Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (hd.trans W.2.1.symm)).symm,
        by rintro rfl; exact le_rfl⟩
    rw [he]; simp
  | succ n ih =>
    let D := diffPts U (hypPerp U)
    let I := Finset.univ.filter fun W : Lagrangian b => U ≤ W.val
    let p := ∏ i ∈ Finset.range n, (2^(i+1) + 1 : ℕ)
    have hx : ∀ v ∈ D, (I.filter fun W => v ∈ W.val).card = p := by
      intro v hv
      have hm : v ∈ hypPerp U ∧ v ∉ U := by simpa [D,diffPts] using hv
      have he : I.filter (fun W => v ∈ W.val) = Finset.univ.filter
          (fun W : Lagrangian b => (U ⊔ span 𝔽 {v}) ≤ W.val) := by
        ext W
        simp [I,sup_le_iff,span_singleton_le_iff_mem]
      rw [he]
      exact ih _ (iso_extend U hi v hm.1) (by rw [finrank_sup_span_singleton hm.2]; omega)
    have hw : ∀ W ∈ I, (D.filter fun v => v ∈ W.val).card = 2^b - 2^finrank 𝔽 U := by
      intro W hW
      have hu := (Finset.mem_filter.mp hW).2
      have hs : W.val ≤ hypPerp U := fun x hx y hy => W.2.2 hx y (hu hy)
      have he : D.filter (fun v => v ∈ W.val) = diffPts U W.val := by
        ext v
        simp only [D,diffPts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,true_and]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
      rw [he,diff_card _ _ hu,W.2.1]
    have ht := sum_mult_eq_h D I (fun v W => v ∈ W.val)
    have hd' : finrank 𝔽 (hypPerp U) = b + (n+1) := by
      exact (show ∀ i j : ℕ, i + (n+1) = b → i + j = 2*b → j = b + (n+1) by omega)
        _ _ hd (finrank_add_finrank_hypPerp U)
    have hc : D.card = 2^(b+(n+1)) - 2^finrank 𝔽 U := by
      unfold D; rw [diff_card _ _ hi,hd']
    rw [Finset.sum_congr rfl hx,Finset.sum_congr rfl hw,Finset.sum_const,Finset.sum_const,
      smul_eq_mul,smul_eq_mul,hc] at ht
    rw [Finset.prod_range_succ]
    exact lag_arith hd ht

theorem f2_lagrangian_card (b : ℕ) :
    Nat.card (Lagrangian b) = ∏ i ∈ Finset.range b, (2^(i+1) + 1) := by
  let _ : Finite (Flat b) := Finite.of_injective (fun U : Flat b => (U : Set (HV b))) SetLike.coe_injective
  let _ := Fintype.ofFinite (Lagrangian b)
  simpa [Nat.card_eq_fintype_card] using lag_count_aux (b := b) b ⊥ bot_le (by simp)

theorem f2_affine_sheet_card (b : ℕ) :
    Nat.card {S : Set (HV b) // ∃ (z : HV b) (W : Flat b), finrank 𝔽 W = b ∧
        (∀ w ∈ W, Q (z + w) = 0) ∧ S = affineSheetSet z W} =
      ∏ i ∈ Finset.range b, (2^(i+1) + 1) :=
  (Nat.card_congr (f2_lagrangian_sheet_bijection b).some.symm).trans (f2_lagrangian_card b)

theorem f2_affine_sheet_card_five :
    Nat.card {S : Set (HV 5) // ∃ (z : HV 5) (W : Flat 5), finrank 𝔽 W = 5 ∧
        (∀ w ∈ W, Q (z + w) = 0) ∧ S = affineSheetSet z W} = 75735 := by
  rw [f2_affine_sheet_card]
  decide

end
end RhoFloor.Frontier.Track46
