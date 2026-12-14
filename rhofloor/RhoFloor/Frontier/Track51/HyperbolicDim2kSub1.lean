module

public import RhoFloor.Frontier.Track46Hyperbolic

/-! # The three direction classes of a saturated hyperplane -/

@[expose] public section

namespace RhoFloor.Frontier.Track51

open Module Submodule Classical
open RhoFloor.Frontier.Track20 RhoFloor.Frontier.Track31 RhoFloor.Frontier.Track37
open RhoFloor.Frontier.Track41 RhoFloor.Frontier.Track46

noncomputable section

local notation "𝔽" => ZMod 2
variable {b s k : ℕ} {ι : Type*}
local notation "Q" => hyperbolicQ 𝔽 _
local notation "B" => hyperbolicPolar 𝔽 _

lemma add_twice {E : Type*} [AddCommGroup E] [Module 𝔽 E] (x : E) : x + x = 0 := by
  simpa only [add_smul, one_smul, zero_smul] using
    congrArg (fun c : 𝔽 => c • x) (by decide : (1:𝔽)+1 = 0)

lemma two_cases (c : 𝔽) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma sat_value (S : Sheets b ι) (hb : 2 ≤ b) (hc : S.covers) (hs : S.I.card = 2^(b-1)+s)
    (h2 : 2 ≤ s) {x : HV b} (hx : x ∈ S.satSpace s) (hn : x ≠ 0) : S.freq x = s := by
  have h : x ∈ S.sat s := by
    rw [f2_odd_cover_saturated_eq_subspace S hb hc hs h2]
    simp [hx,hn]
  exact (Finset.mem_filter.mp h).2.2

lemma freq_lt_outside (S : Sheets b ι) (hb : 2 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1)+s) {x : HV b} (hx : x ∉ S.satSpace s) : S.freq x < s := by
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have h := (f2_odd_cover_excess_slice_eq (by omega : 1 ≤ b) S.I S.z S.W S.dim S.inside hc x hn).1
  rw [hs] at h
  refine lt_of_le_of_ne (Nat.le_of_add_le_add_left h) (fun he => hx (subset_span ?_))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, he⟩

lemma sat_translate (S : Sheets b ι) (hb : 2 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1)+s) (h2 : 2 ≤ s) {v u : HV b} (hv : v ∉ S.satSpace s)
    (hu : u ∈ S.satSpace s) :
    (B v u = 0 → S.freq (v+u) = S.freq v) ∧
    (B v u = 1 → S.freq v + S.freq (v+u) ≤ 1) := by
  by_cases hu0 : u = 0
  · simp [hu0]
  have hn : v ≠ 0 := by rintro rfl; simp at hv
  have ht : v+u ≠ 0 := by
    intro h
    apply hv
    have hm : v+u ∈ S.satSpace s := by rw [h]; exact zero_mem _
    simpa using (S.satSpace s).sub_mem hm hu
  have hsat := sat_value S hb hc hs h2 hu hu0
  constructor
  · intro h
    have h' : B (v+u) u = 0 := by
      simp [hyperbolicPolar_self,h,show (2:𝔽) = 0 by decide]
    have h0 : v+u+u = v := by rw [add_assoc,add_twice,add_zero]
    have h₁ := f2_odd_cover_isotropic_pair_ineq S (by omega) hc hs v u hn hu0 ht h
    have h₂ := f2_odd_cover_isotropic_pair_ineq S (by omega) hc hs (v+u) u ht hu0
      (by rwa [h0]) h'
    rw [h0] at h₂
    omega
  · intro h
    have := f2_odd_cover_hyperbolic_triangle_ineq S (by omega) hc hs v u h
    omega

theorem f2_odd_cover_vs_coset_rigidity {b s : ℕ} {ι : Type*}
    (hb : 2 ≤ b) (hs2 : 2 ≤ s) (S : Sheets b ι) (hc : S.covers)
    (hs : S.I.card = 2 ^ (b - 1) + s) :
    (∀ v : HV b, v ∉ hypPerp (S.satSpace s) → S.freq v ≤ 1) ∧
    (∀ v ∈ hypPerp (S.satSpace s), v ∉ S.satSpace s →
      ∀ u ∈ S.satSpace s, S.freq (v + u) = S.freq v) := by
  constructor
  · intro v hv
    have hi : S.satSpace s ≤ hypPerp (S.satSpace s) :=
      (f2_odd_cover_saturated_dirs_totally_isotropic hb hs2 S.I S.z S.W hs S.dim S.inside hc).1
    have hn : v ∉ S.satSpace s := fun h => hv (hi h)
    change ¬ ∀ u ∈ S.satSpace s, B v u = 0 at hv
    push Not at hv
    obtain ⟨u,hu,h⟩ := hv
    exact (Nat.le_add_right _ _).trans
      ((sat_translate S hb hc hs hs2 hn hu).2 ((two_cases _).resolve_left h))
  · exact fun _ hv hn u hu => (sat_translate S hb hc hs hs2 hn hu).1 (hv u hu)

lemma lagrangian_inf_perp (U W : Flat b) (hw : finrank 𝔽 W = b)
    (hp : hypPerp W = W) :
    finrank 𝔽 ↥(W ⊓ hypPerp U) + finrank 𝔽 U = b + finrank 𝔽 ↥(W ⊓ U) := by
  have h := finrank_add_finrank_hypPerp (W ⊓ U)
  rw [hypPerp_inf_eq_sup,hp] at h
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq W (hypPerp U)
  have h₂ := finrank_add_finrank_hypPerp U
  exact (show ∀ x y z r d : ℕ, r + x = 2*b → x+y = b+z → d+z = 2*b → y+d = b+r by omega)
    _ _ _ _ _ h (by rw [hw] at h₁; exact h₁) h₂

lemma flat_size (W : Flat b) :
    (Finset.univ.filter fun x => x ∈ W).card = 2 ^ finrank 𝔽 W := by
  rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K := 𝔽),ZMod.card]

lemma incidence_sum {α β : Type*} (A : Finset α) (I : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ A, (I.filter fun i => R a i).card = ∑ i ∈ I, (A.filter fun a => R a i).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

lemma sheet_recenter {z p : HV b} {W : Flat b} (hp : p ∈ affineSheetSet z W) (y : HV b) :
    y ∈ affineSheetSet z W ↔ y - p ∈ W := by
  change y - z ∈ W ↔ _
  exact ⟨fun hy => by simpa using W.sub_mem hy (show p - z ∈ W from hp),
    fun hy => by simpa using W.add_mem hy (show p - z ∈ W from hp)⟩

lemma sheet_at_point {z p : HV b} {W : Flat b} (hp : p ∈ affineSheetSet z W)
    (hq : ∀ w ∈ W, Q (z + w) = 0) : ∀ w ∈ W, Q (p + w) = 0 := by
  intro w hw
  have h : p + w ∈ affineSheetSet z W := (sheet_recenter hp _).mpr (by simpa using hw)
  simpa using hq _ h

lemma sheet_phase_on {z : HV b} {W : Flat b} (hq : ∀ w ∈ W, Q (z + w) = 0)
    {w : HV b} (hw : w ∈ W) : B z w = Q w := by
  have h := hq w hw
  have hz : Q z = 0 := by simpa using hq 0 W.zero_mem
  rw [hyperbolicQ_add, hz, zero_add] at h
  exact add_right_cancel (h.trans (add_twice _).symm)

lemma shift_equiv (p : HV b) (hp : Q p = 0) :
    ∃ Φ : HV b ≃ₗ[𝔽] HV b, ∀ w, Q (p + Φ w) = Q w := by
  let f := fun x => x + B p x • p
  have he : Function.Involutive f := by
    intro x
    simp only [f, map_add, map_smul, hyperbolicPolar_self, hp, mul_zero, smul_zero, add_zero,
      add_assoc, add_twice]
  let Φ : HV b ≃ₗ[𝔽] HV b :=
    { toFun := f, invFun := f, left_inv := he, right_inv := he
      map_add' := fun x y => by simp only [f, map_add, add_smul]; abel
      map_smul' := fun c x => by simp [f, smul_add, smul_smul] }
  refine ⟨Φ, fun w => ?_⟩
  change Q (p + (w + B p w • p)) = Q w
  rcases two_cases (B p w) with h | h
  · rw [h, zero_smul, add_zero, hyperbolicQ_add, hp, h, zero_add, zero_add]
  · rw [h, one_smul, add_left_comm, add_twice, add_zero]

private lemma triple_parity {U W L : Flat b} (ho : b % 2 = 1)
    (hu : finrank 𝔽 U = b) (hw : finrank 𝔽 W = b) (hl : finrank 𝔽 L = b)
    (p : HV b) (hp : Q p = 0)
    (hU : ∀ x ∈ U, Q (p + x) = 0) (hW : ∀ x ∈ W, Q (p + x) = 0)
    (hL : ∀ x ∈ L, Q (p + x) = 0)
    (hpar : finrank 𝔽 ↥(U ⊓ L) % 2 = finrank 𝔽 ↥(W ⊓ L) % 2) :
    1 ≤ finrank 𝔽 ↥(U ⊓ W) := by
  obtain ⟨Φ,hΦ⟩ := shift_equiv p hp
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
  omega

lemma overlap_at (S : Sheets b ι) {i j : ι} (hi : i ∈ S.I) (hj : j ∈ S.I) (hne : i ≠ j)
    {p : HV b} (hpi : p ∈ affineSheetSet (S.z i) (S.W i))
    (hpj : p ∈ affineSheetSet (S.z j) (S.W j)) : 2 ≤ S.count p := by
  have hh : ({i,j} : Finset ι) ⊆ S.I.filter (fun a => p ∈ affineSheetSet (S.z a) (S.W a)) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact Finset.mem_filter.mpr ⟨hi,hpi⟩
    · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨hj,hpj⟩
  exact (show 2 ≤ ({i,j} : Finset ι).card by simp [hne]).trans (Finset.card_le_card hh)

private def extension (U : Flat b) (x : HV b) := U ⊔ span 𝔽 {x}

private lemma mem_ext {U : Flat b} {x v : HV b} :
    v ∈ extension U x ↔ v ∈ U ∨ ∃ w ∈ U, v = x+w := by
  constructor
  · intro hv
    obtain ⟨w,hw,z,hz,rfl⟩ := mem_sup.mp hv
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
    rcases two_cases c with rfl | rfl
    · left; simpa
    · exact Or.inr ⟨w,hw,by simp [add_comm]⟩
  · rintro (h | ⟨w,hw,rfl⟩)
    · exact mem_sup_left h
    · exact add_mem (mem_sup_right (mem_span_singleton_self x)) (mem_sup_left hw)

private lemma ext_perp {U : Flat b} (hu : U ≤ hypPerp U) (hd : finrank 𝔽 U + 1 = b)
    {x : HV b} (hx : x ∈ hypPerp U) (hn : x ∉ U) :
    hypPerp (extension U x) = extension U x := by
  have h : extension U x ≤ hypPerp (extension U x) := by
    unfold extension
    rw [hypPerp_sup_eq_inf]
    have he : extension U x ≤ hypPerp U := sup_le hu ((span_singleton_le_iff_mem ..).mpr hx)
    refine le_inf he ?_
    intro v hv w hw
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
    have hvx : B v x = 0 := by
      rw [hyperbolicPolar_symm]
      rcases mem_ext.mp hv with h | ⟨y,hy,rfl⟩
      · exact hx _ h
      · rw [map_add,hx _ hy,hyperbolicPolar_self,show (2:𝔽) = 0 by decide,zero_mul,add_zero]
    rw [map_smul,hvx,smul_zero]
  have hh : finrank 𝔽 (extension U x) = b := (Submodule.finrank_sup_span_singleton hn).trans hd
  refine (Submodule.eq_of_le_of_finrank_eq h ?_).symm
  have ht := finrank_add_finrank_hypPerp (extension U x)
  rw [hh] at ht ⊢
  exact (show ∀ n, b+n = 2*b → b = n by omega) _ ht

private lemma classes {U : Flat b} (hu : U ≤ hypPerp U) (hd : finrank 𝔽 U + 1 = b) :
    ∃ a : Fin 3 → HV b, a 2 = a 0 + a 1 ∧
      (∀ j, a j ∈ hypPerp U ∧ a j ∉ U) ∧
      (∀ j l, j ≠ l → B (a j) (a l) = 1) ∧
      ∀ v ∈ hypPerp U, ∃ j, v ∈ extension U (a j) := by
  have hlt : ¬ hypPerp U ≤ U := by
    intro h
    have he := le_antisymm hu h
    have ht := finrank_add_finrank_hypPerp U
    rw [← he] at ht
    exact (show ∀ n : ℕ, n+1 = b → n+n = 2*b → False by omega) _ hd ht
  obtain ⟨x,hx,hxn⟩ := Set.not_subset.mp (show ¬ (hypPerp U : Set (HV b)) ⊆ U from hlt)
  change x ∈ hypPerp U at hx
  have hz : ¬ ∀ y ∈ hypPerp U, B x y = 0 := fun h =>
    hxn (by rw [← hypPerp_hypPerp U]; exact h)
  push Not at hz
  obtain ⟨y,hy,hxy⟩ := hz
  have he := (two_cases _).resolve_left hxy
  have he' : B y x = 1 := by rw [hyperbolicPolar_symm,he]
  let a : Fin 3 → HV b := ![x,y,x+y]
  have hmem (j : Fin 3) : a j ∈ hypPerp U ∧ a j ∉ U := by
    fin_cases j
    · exact ⟨hx,hxn⟩
    · exact ⟨hy,fun h => hxy (hx _ h)⟩
    · refine ⟨(hypPerp U).add_mem hx hy,fun h => ?_⟩
      have h0 : B x (x+y) = 0 := hx _ h
      rw [map_add,hyperbolicPolar_self,show (2:𝔽) = 0 by decide,zero_mul,zero_add] at h0
      exact hxy h0
  refine ⟨a,rfl,hmem,?_,?_⟩
  · intro j l h
    fin_cases j <;> fin_cases l <;>
      simp [a,he,he',hyperbolicPolar_self,show (2:𝔽) = 0 by decide] at *
  · intro v hv
    obtain ⟨j,hj⟩ : ∃ j, B v (a j) = 0 := by
      rcases two_cases (B v x) with h | h
      · exact ⟨0,h⟩
      rcases two_cases (B v y) with g | g
      · exact ⟨1,g⟩
      exact ⟨2,show B v (x+y) = 0 by rw [map_add,h,g,add_twice]⟩
    refine ⟨j,?_⟩
    rw [← ext_perp hu hd (hmem j).1 (hmem j).2]
    intro z hz
    rcases mem_ext.mp hz with h | ⟨w,hw,rfl⟩
    · exact hv _ h
    · rw [map_add,hj,hv _ hw,zero_add]

private lemma choose_class (U W : Flat b) (hd : finrank 𝔽 U + 1 = b)
    (hw : finrank 𝔽 W = b) (hp : hypPerp W = W) (hu : U ≤ hypPerp U)
    (a : Fin 3 → HV b) (ha : ∀ j, a j ∈ hypPerp U ∧ a j ∉ U)
    (hab : ∀ j l, j ≠ l → B (a j) (a l) = 1)
    (hcov : ∀ v ∈ hypPerp U, ∃ j, v ∈ extension U (a j)) :
    ∃ j : Fin 3, (∃ v ∈ W, ∃ u ∈ U, v = a j + u) ∧
      ∀ l, finrank 𝔽 ↥(W ⊓ extension U (a l)) =
        finrank 𝔽 ↥(W ⊓ U) + if j = l then 1 else 0 := by
  have hdim := lagrangian_inf_perp U W hw hp
  have hn : ¬ W ⊓ hypPerp U ≤ U := by
    intro h
    have ht := Submodule.finrank_mono (show W ⊓ hypPerp U ≤ W ⊓ U from le_inf inf_le_left h)
    omega
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ W ⊓ hypPerp U, v ∉ U := by
    by_contra! h; exact hn h
  obtain ⟨j,hj⟩ := hcov v hv.2
  obtain ⟨u,hu',he⟩ := (mem_ext.mp hj).resolve_left hv'
  refine ⟨j,⟨v,hv.1,u,hu',he⟩,fun l => ?_⟩
  have hle : W ⊓ U ≤ W ⊓ extension U (a l) := inf_le_inf_left _ le_sup_left
  have hl : extension U (a l) ≤ hypPerp U :=
    sup_le hu ((span_singleton_le_iff_mem ..).mpr (ha l).1)
  split
  next h =>
    subst l
    have hlt : W ⊓ U < W ⊓ extension U (a j) :=
      lt_of_le_not_ge hle (fun h => hv' (h (show v ∈ W ⊓ extension U (a j) from ⟨hv.1,hj⟩)).2)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_mono (inf_le_inf_left W hl)
    omega
  next h =>
    rw [Nat.add_zero]
    suffices W ⊓ extension U (a l) = W ⊓ U by rw [this]
    refine le_antisymm (fun w hw => ⟨hw.1,?_⟩) hle
    rcases mem_ext.mp hw.2 with h0 | ⟨z,hz,hwz⟩
    · exact h0
    have h0 : B v w = 0 := (show v ∈ hypPerp W by rw [hp]; exact hv.1) w hw.1
    rw [hwz,map_add,hv.2 z hz,add_zero,he,map_add,LinearMap.add_apply,
      hab j l h,hyperbolicPolar_symm u,(ha l).1 u hu',add_zero] at h0
    exact (one_ne_zero h0).elim

private def pts (U : Flat b) := Finset.univ.filter fun v => v ∈ U

private lemma pts_card (U : Flat b) : (pts U).card = 2 ^ finrank 𝔽 U := flat_size U

private lemma pts_mem {U : Flat b} {v : HV b} : v ∈ pts U ↔ v ∈ U := by simp [pts]

private lemma freq_sum (S : Sheets b ι) (U : Flat b) :
    ∑ v ∈ pts U, S.freq v = ∑ i ∈ S.I, 2 ^ finrank 𝔽 ↥(S.W i ⊓ U) := by
  unfold Sheets.freq
  rw [incidence_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pts_card]
  congr 1
  ext v
  simp [pts,and_comm]

private lemma relative_sum (S : Sheets b ι) {U W : Flat b} (hle : U ≤ W)
    (hs : ∀ v ∈ U, v ≠ 0 → S.freq v = s)
    {c : ℕ} (hc : ∀ v ∈ W, v ∉ U → S.freq v = c) :
    (∑ v ∈ pts W, S.freq v) + s + 2^finrank 𝔽 U * c =
      S.I.card + 2^finrank 𝔽 U * s + 2^finrank 𝔽 W * c := by
  have h0 : (0 : HV b) ∈ pts U := pts_mem.mpr (zero_mem _)
  have hsub : pts U ⊆ pts W := fun _ hv => pts_mem.mpr (hle (pts_mem.mp hv))
  have he : ∑ v ∈ (pts U).erase 0, S.freq v = ((pts U).erase 0).card * s := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun v hv =>
      hs v (pts_mem.mp (Finset.mem_erase.mp hv).2) (Finset.mem_erase.mp hv).1
  have hf : ∑ v ∈ pts W \ pts U, S.freq v = (pts W \ pts U).card * c := by
    rw [← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun v hv =>
      hc v (pts_mem.mp (Finset.mem_sdiff.mp hv).1) (fun h => (Finset.mem_sdiff.mp hv).2 (pts_mem.mpr h))
  rw [← Finset.sum_sdiff hsub, hf, ← Finset.add_sum_erase _ _ h0, S.zero_freq, he,
    ← pts_card,← pts_card, ← Finset.card_sdiff_add_card_eq_card hsub,add_mul,
    ← Finset.card_erase_add_one h0,add_mul,one_mul]
  ring

private lemma extension_sum (S : Sheets b ι) (hb : 2 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1)+s) (h2 : 2 ≤ s)
    {a : HV b} (ha : a ∈ hypPerp (S.satSpace s)) (hn : a ∉ S.satSpace s)
    {W : Flat b} (hw : W ≤ extension (S.satSpace s) a)
    (he : finrank 𝔽 W = finrank 𝔽 ↥(W ⊓ S.satSpace s) + 1) :
    (∑ v ∈ pts W, S.freq v) + s =
      S.I.card + 2^finrank 𝔽 ↥(W ⊓ S.satSpace s) * (s + S.freq a) := by
  have hz : ∀ v ∈ W, v ∉ W ⊓ S.satSpace s → S.freq v = S.freq a := by
    intro v hv h
    obtain ⟨u,hu,rfl⟩ := (mem_ext.mp (hw hv)).resolve_left (fun ht => h ⟨hv, ht⟩)
    exact (f2_odd_cover_vs_coset_rigidity hb h2 S hc hs).2 a ha hn u hu
  have hsum := relative_sum S inf_le_left (fun _ hv h => sat_value S hb hc hs h2 hv.2 h) hz
  rw [he,pow_succ] at hsum
  rw [mul_add]
  linarith

private lemma count_class (S : Sheets b ι) (hb : 2 ≤ b) (hc : S.covers)
    (hs : S.I.card = 2^(b-1)+s) (h2 : 2 ≤ s) (hd : finrank 𝔽 (S.satSpace s) + 1 = b)
    {a : HV b} (ha : a ∈ hypPerp (S.satSpace s)) (hn : a ∉ S.satSpace s)
    {f : ι → Fin 3} {j : Fin 3} (hf : ∀ i ∈ S.I,
      finrank 𝔽 ↥(S.W i ⊓ extension (S.satSpace s) a) =
      finrank 𝔽 ↥(S.W i ⊓ S.satSpace s) + if f i = j then 1 else 0) :
    ∑ i ∈ S.I.filter (fun i => f i = j), 2^finrank 𝔽 ↥(S.W i ⊓ S.satSpace s) =
      S.freq a * 2^(b-1) := by
  let U := S.satSpace s
  let L := extension U a
  have hle : U ≤ L := le_sup_left
  have hdim : finrank 𝔽 L = finrank 𝔽 U + 1 := Submodule.finrank_sup_span_singleton hn
  have hd' : finrank 𝔽 U = b-1 := by unfold U; omega
  have h0 := extension_sum S hb hc hs h2 ha hn (W := L) le_rfl (by rw [inf_eq_right.mpr hle]; exact hdim)
  rw [inf_eq_right.mpr hle, freq_sum, hd'] at h0
  have h₁ := f2_odd_cover_saturated_partition_sum S hb hc hs h2
  rw [show finrank 𝔽 (S.satSpace s) = b-1 from hd'] at h₁
  have h₂ : ∑ i ∈ S.I, 2^finrank 𝔽 ↥(S.W i ⊓ L) =
      (∑ i ∈ S.I, 2^finrank 𝔽 ↥(S.W i ⊓ S.satSpace s)) +
      ∑ i ∈ S.I.filter (fun i => f i = j), 2^finrank 𝔽 ↥(S.W i ⊓ S.satSpace s) := by
    rw [Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold L U
    rw [hf i hi]
    split <;> simp [pow_succ,mul_two]
  rw [h₂,h₁,hs] at h0
  linarith

private lemma incidence_cap (S : Sheets b ι) (L : Flat b) (J : Finset ι) (hj : J ⊆ S.I)
    {i : ι} (hi : i ∈ J) (hle : L ≤ S.W i)
    (hp : ∀ j ∈ J, j ≠ i → 1 ≤ finrank 𝔽 ↥(S.W j ⊓ L)) :
    S.I.card + J.card + 2 ^ finrank 𝔽 L ≤ (∑ v ∈ pts L, S.freq v) + 2 := by
  rw [freq_sum]
  have h0 (j : ι) : 1 ≤ 2 ^ finrank 𝔽 ↥(S.W j ⊓ L) := by exact Nat.one_le_pow _ _ (by decide)
  have h1 : (S.I \ J).card ≤ ∑ j ∈ S.I \ J, 2 ^ finrank 𝔽 ↥(S.W j ⊓ L) := by
    simpa using Finset.sum_le_sum (s := S.I \ J) (fun j _ => h0 j)
  have h2 : (J.erase i).card * 2 ≤ ∑ j ∈ J.erase i, 2 ^ finrank 𝔽 ↥(S.W j ⊓ L) := by
    simpa using Finset.sum_le_sum (s := J.erase i) (fun j h =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (hp j (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1))
  rw [← Finset.sum_sdiff hj,← Finset.add_sum_erase _ _ hi,inf_eq_right.mpr hle]
  have := Finset.card_sdiff_add_card_eq_card hj
  have := Finset.card_erase_add_one hi
  omega

private lemma mixed_incidence (S : Sheets b ι) (hb : 2 ≤ b) (ho : b % 2 = 1)
    (hc : S.covers) (hs : S.I.card = 2^(b-1)+s) (h2 : 2 ≤ s)
    (hd : finrank 𝔽 (S.satSpace s) + 1 = b)
    {a : HV b} (ha : a ∈ hypPerp (S.satSpace s)) (hn : a ∉ S.satSpace s)
    {i j : ι} (hi : i ∈ S.I) (hj : j ∈ S.I) (hne : j ≠ i)
    (hit : ∃ v ∈ S.W i, ∃ u ∈ S.satSpace s, v = a + u)
    (hpar : finrank 𝔽 ↥(S.W i ⊓ extension (S.satSpace s) a) % 2 =
      finrank 𝔽 ↥(S.W j ⊓ extension (S.satSpace s) a) % 2) :
    1 ≤ finrank 𝔽 ↥(S.W j ⊓ (S.W i ⊓ extension (S.satSpace s) a)) := by
  let U := S.satSpace s
  let L := extension U a
  obtain ⟨p,hpi,hpj⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general _ _ _ _
    (S.dim i hi) (S.dim j hj) (S.inside i hi) (S.inside j hj)
  have hm := overlap_at S hi hj hne.symm hpi hpj
  have hp : Q p = 0 := by simpa using S.inside i hi _ hpi
  have hU (x : HV b) (hx : x ∈ U) : Q (p+x) = 0 := by
    rw [hyperbolicQ_add,hp,zero_add,f2_saturated_overlap_phase S hb hc hs h2 hm hx,add_twice]
  obtain ⟨v,hv,u,hu,he⟩ := hit
  have hL : ∀ x ∈ L, Q (p+x) = 0 := by
    intro x hx
    rcases mem_ext.mp hx with h | ⟨z,hz,rfl⟩
    · exact hU x h
    have hq := sheet_at_point hpi (S.inside i hi) v hv
    rw [he,← add_assoc,hyperbolicQ_add,map_add,LinearMap.add_apply,
      ha u hu,add_zero,f2_saturated_overlap_phase S hb hc hs h2 hm hu,
      add_assoc,add_twice,add_zero] at hq
    rw [← add_assoc,hyperbolicQ_add,map_add,LinearMap.add_apply,ha z hz,add_zero,
      f2_saturated_overlap_phase S hb hc hs h2 hm hz,add_assoc,add_twice,add_zero,hq]
  have hl : finrank 𝔽 L = b := (Submodule.finrank_sup_span_singleton hn).trans hd
  have hpos := triple_parity ho (S.dim j hj) (S.dim i hi) hl p hp
    (sheet_at_point hpj (S.inside j hj)) (sheet_at_point hpi (S.inside i hi)) hL hpar.symm
  refine hpos.trans (Submodule.finrank_mono (fun w hw => ⟨hw.1,hw.2,?_⟩))
  have hwP : w ∈ hypPerp U := by
    by_contra h
    have h1 := (f2_odd_cover_vs_coset_rigidity hb h2 S hc hs).1 w h
    have hsub : ({j,i} : Finset ι) ⊆ S.I.filter (fun l => w ∈ S.W l) := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hli
      · exact Finset.mem_filter.mpr ⟨hj,hw.1⟩
      · rw [Finset.mem_singleton.mp hli]
        exact Finset.mem_filter.mpr ⟨hi,hw.2⟩
    have h2 := Finset.card_le_card hsub
    simp [hne] at h2
    exact (show 2 ≤ S.freq w from h2).not_gt (by omega)
  have hIso : U ≤ hypPerp U :=
    (f2_odd_cover_saturated_dirs_totally_isotropic hb h2 S.I S.z S.W hs S.dim S.inside hc).1
  rw [← ext_perp hIso hd ha hn]
  have hva : B w a = 0 := by
    have hv0 := (show w ∈ hypPerp (S.W i) by rw [S.perp hi]; exact hw.2) v hv
    rwa [he,map_add,hwP u hu,add_zero] at hv0
  intro x hx
  rcases mem_ext.mp hx with h | ⟨z,hz,rfl⟩
  · exact hwP x h
  · rw [map_add,hva,hwP z hz,zero_add]

/-- Sheet indices split by the parity of the intersection dimension.
The cap counts indices of the same parity in this class and of the
other parity in the two remaining classes. -/
def parityGroup (I : Finset ι) (r : ι → ℕ) (e : ℕ) :=
  I.filter fun i => r i % 2 = e % 2

def fiberGroup (I : Finset ι) (f : ι → Fin 3) (j : Fin 3) :=
  I.filter fun i => f i = j

private lemma sum_fibers (I : Finset ι) (f : ι → Fin 3) (g : ι → ℕ) :
    ∑ j, ∑ i ∈ fiberGroup I f j, g i = ∑ i ∈ I, g i := by
  simp only [fiberGroup,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private lemma cap_group (S : Sheets b ι) (hb : 2 ≤ b) (ho : b % 2 = 1)
    (hc : S.covers) (hs : S.I.card = 2^(b-1)+s) (h2 : 2 ≤ s)
    (hd : finrank 𝔽 (S.satSpace s) + 1 = b)
    {a : HV b} (ha : a ∈ hypPerp (S.satSpace s)) (hn : a ∉ S.satSpace s)
    {f : ι → Fin 3} {j : Fin 3} (hf : ∀ i ∈ S.I,
      finrank 𝔽 ↥(S.W i ⊓ extension (S.satSpace s) a) =
      finrank 𝔽 ↥(S.W i ⊓ S.satSpace s) + if f i = j then 1 else 0)
    (hit : ∀ i ∈ S.I, f i = j → ∃ v ∈ S.W i, ∃ u ∈ S.satSpace s, v = a + u)
    {e e' : ℕ} (he : e % 2 ≠ e' % 2) :
    let r := fun i => finrank 𝔽 ↥(S.W i ⊓ S.satSpace s)
    let P := parityGroup S.I r e
    let T := parityGroup S.I r e'
    ∀ i ∈ fiberGroup P f j, (fiberGroup P f j).card + (T.card - (fiberGroup T f j).card) + s ≤
      2^r i * (s + S.freq a - 2) + 2 := by
  intro r P T i hi
  obtain ⟨hip,hij⟩ := Finset.mem_filter.mp hi
  obtain ⟨hiS,hie⟩ := Finset.mem_filter.mp hip
  let J := fiberGroup P f j ∪ (T \ fiberGroup T f j)
  have hsub : J ⊆ S.I := by
    intro l hl
    rcases Finset.mem_union.mp hl with h | h
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have hcard : J.card = (fiberGroup P f j).card + (T.card - (fiberGroup T f j).card) := by
    unfold J
    rw [Finset.card_union_of_disjoint,Finset.card_sdiff_of_subset (show fiberGroup T f j ⊆ T from
      Finset.filter_subset _ _)]
    exact Finset.disjoint_left.mpr fun _ h g => (Finset.mem_sdiff.mp g).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp g).1,(Finset.mem_filter.mp h).2⟩)
  let L := S.W i ⊓ extension (S.satSpace s) a
  have hL : finrank 𝔽 L = r i + 1 := by unfold L; rw [hf i hiS,ite_eq_left hij]
  have hcap := incidence_cap S L J hsub (Finset.mem_union_left _ hi) inf_le_left
    (fun l hl hne => mixed_incidence S hb ho hc hs h2 hd ha hn hiS (hsub hl) hne
      (hit i hiS hij) (by
        rw [hf i hiS,hf l (hsub hl),ite_eq_left hij]
        change (r i + 1) % 2 = (r l + if f l = j then 1 else 0) % 2
        rcases Finset.mem_union.mp hl with h | h
        · obtain ⟨hp,hlj⟩ := Finset.mem_filter.mp h
          have := (Finset.mem_filter.mp hp).2
          rw [ite_eq_left hlj]; omega
        · obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp h
          have := (Finset.mem_filter.mp ht).2
          have hlj : f l ≠ j := fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
          rw [ite_eq_right hlj]; omega))
  have hLU : L ⊓ S.satSpace s = S.W i ⊓ S.satSpace s := by
    unfold L; rw [inf_assoc,inf_eq_right.mpr (show S.satSpace s ≤ extension _ a from le_sup_left)]
  have hsum := extension_sum S hb hc hs h2 ha hn (W := L) inf_le_right (by rw [hLU]; exact hL)
  rw [hLU] at hsum
  rw [hcard,hL,pow_succ] at hcap
  have hh : 2^r i * (s + S.freq a - 2) + 2^r i * 2 = 2^r i * (s+S.freq a) := by
    rw [← mul_add,Nat.sub_add_cancel (by omega)]
  change _ + s = S.I.card + 2^r i * _ at hsum
  omega

/-- The zero-slack equality, three exact class budgets and both parity caps. -/
theorem f2_odd_cover_dim_2k_zero_slack_and_caps (hk : 2 ≤ k) (hs2 : 2 ≤ s)
    (S : Sheets (2*k+1) ι) (hc : S.covers) (hs : S.I.card = 2^(2*k)+s)
    (hd : finrank 𝔽 (S.satSpace s) = 2*k) :
    let r := fun i => finrank 𝔽 ↥(S.W i ⊓ S.satSpace s)
    ∃ (a : Fin 3 → HV (2*k+1)) (f : ι → Fin 3),
      a 2 = a 0 + a 1 ∧ (∀ j, a j ∈ hypPerp (S.satSpace s) ∧ a j ∉ S.satSpace s) ∧
      (∀ j l, j ≠ l → B (a j) (a l) = 1) ∧
      (∑ j, S.freq (a j)) = s+1 ∧
      ∀ j, S.freq (a j) < s ∧
        (∀ i ∈ S.I, finrank 𝔽 ↥(S.W i ⊓ hypPerp (S.satSpace s)) = r i + 1 ∧
            (f i = j ↔ ∃ v ∈ S.W i, ∃ u ∈ S.satSpace s, v = a j + u)) ∧
        (∑ i ∈ fiberGroup S.I f j, 2^r i) = S.freq (a j) * 2^(2*k) ∧
        ∀ e e' : ℕ, e % 2 ≠ e' % 2 →
          let P := parityGroup S.I r e
          let T := parityGroup S.I r e'
          ∀ i ∈ fiberGroup P f j, (fiberGroup P f j).card + (T.card - (fiberGroup T f j).card) + s ≤
            2^r i * (s + S.freq (a j) - 2) + 2 := by
  intro r
  have hb : 2 ≤ 2*k+1 := by omega
  have hi : S.satSpace s ≤ hypPerp (S.satSpace s) :=
    (f2_odd_cover_saturated_dirs_totally_isotropic hb hs2 S.I S.z S.W hs S.dim S.inside hc).1
  have hd' := congrArg Nat.succ hd
  obtain ⟨a,ha,hm,hb',hcov⟩ := classes hi hd'
  choose! f hf using fun i h => choose_class _ _ hd' (S.dim i h) (S.perp h) hi a hm hb' hcov
  have hcount (j : Fin 3) : (∑ i ∈ fiberGroup S.I f j, 2^r i) = S.freq (a j) * 2^(2*k) :=
    count_class S hb hc hs hs2 hd' (hm j).1 (hm j).2 (fun i h => (hf i h).2 j)
  refine ⟨a,f,ha,hm,hb',?_,fun j => ⟨freq_lt_outside S hb hc hs (hm j).2,?_,hcount j,?_⟩⟩
  · have ht := sum_fibers S.I f (fun i => 2^r i)
    simp_rw [hcount] at ht
    rw [← Finset.sum_mul] at ht
    have hu := f2_odd_cover_saturated_partition_sum S hb hc hs hs2
    rw [hd,Nat.add_sub_cancel] at hu
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^(2*k))
    rw [ht,show (∑ i ∈ S.I, 2^r i) = _ from hu]; ring
  · intro i h
    have hd₁ := lagrangian_inf_perp (S.satSpace s) (S.W i) (S.dim i h) (S.perp h)
    refine ⟨by unfold r; omega,?_,?_⟩
    · rintro rfl; exact (hf i h).1
    rintro ⟨v,hv,u,hu,hvu⟩
    by_contra hne
    have hn : v ∉ S.satSpace s := by
      intro h'
      apply (hm j).2
      simpa [hvu] using (S.satSpace s).sub_mem h' hu
    have hlt : S.W i ⊓ S.satSpace s < S.W i ⊓ extension (S.satSpace s) (a j) :=
      lt_of_le_not_ge (inf_le_inf_left _ le_sup_left) fun hle =>
        hn (hle (show v ∈ S.W i ⊓ extension (S.satSpace s) (a j) from
          ⟨hv,mem_ext.mpr (.inr ⟨u,hu,hvu⟩)⟩)).2
    have he := (hf i h).2 j
    rw [ite_eq_right hne,add_zero] at he
    exact (Submodule.finrank_lt_finrank_of_lt hlt).ne he.symm
  · exact fun _ _ he => cap_group S hb (by omega) hc hs hs2 hd' (hm j).1 (hm j).2
      (fun i h => (hf i h).2 j) (fun i h hj => hj ▸ (hf i h).1) he

/- Put x = s−2. Both states are expressed without division. -/
private def State (t x P Tot c p q : ℕ) : Prop :=
  (p + Tot + x ≤ t*(x+c) + q ∧ 2*p+q+Tot+x ≤ 5*t*c+t*x) ∨
  (p ≤ t*c ∧ 2*(p+q)+2*x ≤ 4*t*c+t*x ∧ 4*p+2*q+2*x ≤ 5*t*c+t*x ∧ p ≤ P)

private lemma class_state {t x P Tot c p q u v : ℕ} (ht : 2 ≤ t) (hx : x+1 ≤ t)
    (hc : c ≤ x+1) (hP : p ≤ P) (hQ : q ≤ Tot) (htot : P+Tot = 4*t^2+x+2)
    (hbudget : u+v = c*(4*t^2))
    (hcap : (p+(Tot-q)+x)*p ≤ (x+c)*u)
    (hbig : t*(x+c) < p+(Tot-q)+x → 4*t*p ≤ u)
    (hsmall : t*(x+c) < 2*(q+(P-p)+x) → 2*t*q ≤ v) :
    State t x P Tot c p q := by
  have he : 2*x ≤ t*x := by exact Nat.mul_le_mul_right x ht
  by_cases h : p+(Tot-q)+x ≤ t*(x+c)
  · left
    refine ⟨by omega,?_⟩
    have hq : t*(x+c) < 2*(q+(P-p)+x) := by
      have hsum : p+(Tot-q)+x+(q+(P-p)+x) = 4*t^2+3*x+2 := by omega
      have hw : t*(x+c) ≤ 2*t^2 := by nlinarith
      omega
    have hleft := hsmall hq
    have h' : p ≤ t*(x+c) := by omega
    have hgap : t*(x+c)*p + t*(x+c)*(p+(Tot-q)+x) ≤
        t*(x+c)*(t*(x+c)) + (p+(Tot-q)+x)*p := by
      nlinarith only [Nat.mul_le_mul_left (t*(x+c)-p) h, Nat.sub_add_cancel h',
        congrArg (fun z => z*(p+(Tot-q)+x)) (Nat.sub_add_cancel h'),
        congrArg (fun z => z*(t*(x+c))) (Nat.sub_add_cancel h')]
    by_cases hw : x+c = 0
    · have hz : c = 0 := by omega
      rw [hz,zero_mul] at hbudget
      rw [hw,mul_zero] at h
      have : 2*q ≤ 2*t*q := Nat.mul_le_mul_right q (by omega)
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t*(x+c) by positivity)
    have hq' := Nat.mul_le_mul_left (x+c) hleft
    have hf := congrArg (fun z => t*(x+c)*z) (Nat.sub_add_cancel hQ)
    have hb := congrArg (fun z => (x+c)*z) hbudget
    linarith only [hgap,hcap,hq',hf,hb]
  · right
    have hu := hbig (by omega)
    have hp : p ≤ t*c := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t by omega)
      nlinarith only [hu,hbudget,Nat.zero_le v]
    refine ⟨hp,?_,?_,hP⟩
    all_goals
      by_cases hq : t*(x+c) < 2*(q+(P-p)+x)
      · have hv := hsmall hq
        have hh : 2*p+q ≤ 2*t*c := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
          nlinarith only [hu,hv,hbudget]
        nlinarith only [hh,he,Nat.zero_le p,Nat.zero_le (t*c)]
      · rw [mul_add] at hq
        simp only [mul_assoc]
        omega

private lemma margins {t x : ℕ} (ht : 2 ≤ t) (hx : x+1 ≤ t) :
    4*(4*t^2+x+2) + 6*x > 8*(t*x+3*t) + 6*(t*x) ∧
    4*(4*t^2+x+2) + 6*x > 5*(t*x+3*t+t*x+t) + 4*(t*x) := by
  zify at *
  have h : 0 ≤ (14*(t:ℤ)-10)*(t-(x+1)) := mul_nonneg (by omega) (by omega)
  constructor <;> nlinarith

private lemma class_contradiction {t x P Tot a b c p q r u v w : ℕ}
    (ht : 2 ≤ t) (hx : x+1 ≤ t) (ha : a ≤ x+1) (hb : b ≤ x+1) (hc : c ≤ x+1)
    (hs : a+b+c = x+3) (hp : p+r+v = P) (hq : q+u+w = Tot)
    (hm : P+Tot = 4*t^2+x+2)
    (h₁ : State t x P Tot a p q) (h₂ : State t x P Tot b r u) (h₃ : State t x P Tot c v w) :
    False := by
  have hs' : t*a+t*b+t*c = t*x+3*t := by rw [← mul_add,← mul_add,hs]; ring
  have hle (u : ℕ) (hu : u ≤ x+1) : t*u ≤ t*x+t := by simpa [mul_add] using Nat.mul_le_mul_left t hu
  have ha' := hle a ha
  have hb' := hle b hb
  have hc' := hle c hc
  have hlt : t*x+t ≤ t^2 := by simpa [mul_add,pow_two] using Nat.mul_le_mul_left t hx
  obtain ⟨hA,hB⟩ := margins ht hx
  rcases h₁ with ⟨a₁,a₂⟩ | ⟨a₃,a₄,a₅,_⟩ <;>
    rcases h₂ with ⟨b₁,b₂⟩ | ⟨b₃,b₄,b₅,_⟩ <;>
    rcases h₃ with ⟨c₁,c₂⟩ | ⟨c₃,c₄,c₅,_⟩
  · linarith only [hs',hlt,hp,hq,hm,a₁,b₁,c₁,Nat.zero_le Tot,Nat.zero_le x,Nat.zero_le t]
  · linarith only [hs',hlt,hp,hq,hm,a₁,b₁,c₃,Nat.zero_le w,Nat.zero_le x,Nat.zero_le (t*x)]
  · linarith only [hs',hlt,hp,hq,hm,a₁,c₁,b₃,Nat.zero_le u,Nat.zero_le x,Nat.zero_le (t*x)]
  · linarith only [hB,ha',hs',hp,hq,hm,a₂,b₅,c₅]
  · linarith only [hs',hlt,hp,hq,hm,b₁,c₁,a₃,Nat.zero_le q,Nat.zero_le x,Nat.zero_le (t*x)]
  · linarith only [hB,hb',hs',hp,hq,hm,b₂,a₅,c₅]
  · linarith only [hB,hc',hs',hp,hq,hm,c₂,a₅,b₅]
  · linarith only [hA,hs',hp,hq,hm,a₄,b₄,c₄,Nat.zero_le x]

private lemma cost_floor (I : Finset ι) (r : ι → ℕ) (u : ℕ)
    (h : ∀ i ∈ I, u ≤ 2^r i) :
    u*I.card ≤ ∑ i ∈ I, 2^r i := by
  simpa [mul_comm] using Finset.sum_le_sum h

private lemma partition_parity (I : Finset ι) (r g : ι → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (∑ i ∈ parityGroup I r (k-1), g i) + (∑ i ∈ parityGroup I r k, g i) = ∑ i ∈ I, g i := by
  have he : parityGroup I r k = I.filter fun i => ¬r i % 2 = (k-1)%2 := by
    ext i; simp only [parityGroup,Finset.mem_filter]; apply and_congr_right; intro; omega
  rw [he]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private lemma local_state {t x : ℕ} (hk : 2 ≤ k) (ht : t = 2^(k-1)) (hx : x+1 ≤ t)
    (I : Finset ι) (r : ι → ℕ) (f : ι → Fin 3) (j : Fin 3) (c : ℕ) (hc : c ≤ x+1)
    (hm : I.card = 4*t^2+x+2)
    (hcost : ∑ i ∈ fiberGroup I f j, 2^r i = c*(4*t^2))
    (hcap : ∀ e e' : ℕ, e % 2 ≠ e' % 2 →
      let P := parityGroup I r e
      let T := parityGroup I r e'
      ∀ i ∈ fiberGroup P f j, (fiberGroup P f j).card + (T.card - (fiberGroup T f j).card) + x ≤
        2^r i * (x+c)) :
    let P := parityGroup I r (k-1)
    let T := parityGroup I r k
    State t x P.card T.card c (fiberGroup P f j).card (fiberGroup T f j).card := by
  intro P T
  have h2 : 2 ≤ t := ht ▸ (show 2^1 ≤ 2^(k-1) from Nat.pow_le_pow_right (by decide) (by omega))
  have htot : P.card+T.card = 4*t^2+x+2 := by
    simpa [hm,P,T] using partition_parity I r (fun _ => 1) k hk
  let A := fiberGroup P f j
  let D := fiberGroup T f j
  have hcost' : (∑ i ∈ A, 2^r i) + (∑ i ∈ D, 2^r i) = c*(4*t^2) := by
    rw [← hcost,← partition_parity (fiberGroup I f j) r _ k hk]
    simp only [A,D,T,P,fiberGroup,parityGroup,Finset.filter_filter,and_comm]
  have hP := hcap (k-1) k (by omega)
  have hT := hcap k (k-1) (by omega)
  apply class_state h2 hx hc (Finset.card_filter_le ..) (Finset.card_filter_le ..) htot hcost'
  · rw [Finset.mul_sum]
    simpa [mul_comm,A,P,T,fiberGroup] using Finset.sum_le_sum hP
  · intro h
    apply cost_floor
    intro i hi
    have hle : t < 2^r i := Nat.lt_of_mul_lt_mul_right (h.trans_le (hP i hi))
    have hlt : k-1 < r i := by
      by_contra! hn; exact hle.not_ge (ht ▸ Nat.pow_le_pow_right (by decide) hn)
    have hpar : r i % 2 = (k-1)%2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    rw [ht,show 4 * 2^(k-1) = 2^(k+1) by rw [show k+1 = k-1+2 by omega,pow_add]; ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro h
    apply cost_floor
    intro i hi
    have hl : t < 2*2^r i := Nat.lt_of_mul_lt_mul_right (by
      rw [mul_assoc]; exact h.trans_le (Nat.mul_le_mul_left 2 (hT i hi)))
    have hpar : r i % 2 = k%2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    rw [ht,← pow_succ'] at hl
    have hlt : k-1 < r i+1 := by
      by_contra! hn; exact hl.not_ge (Nat.pow_le_pow_right (by decide) hn)
    rw [ht,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem f2_odd_cover_satSpace_finrank_le_2k_sub_1 {k s : ℕ} {ι : Type*}
    (hk : 2 ≤ k) (hs2 : 2 ≤ s) (hs_ub : s ≤ 2 ^ (k - 1) + 1)
    (S : Sheets (2 * k + 1) ι) (hc : S.covers)
    (hs : S.I.card = 2 ^ (2 * k) + s) :
    Module.finrank (ZMod 2) (S.satSpace s) ≤ 2 * k - 1 := by
  have h0 := f2_odd_all_affine_saturated_dim_lt_b hk S hc (by omega)
  rw [hs,Nat.add_sub_cancel_left] at h0
  by_contra! h
  have hd : finrank 𝔽 (S.satSpace s) = 2*k := by omega
  let r := fun i => finrank 𝔽 ↥(S.W i ⊓ S.satSpace s)
  obtain ⟨a,f,_,_,_,hsum,hclass⟩ := f2_odd_cover_dim_2k_zero_slack_and_caps hk hs2 S hc hs hd
  let t := 2^(k-1)
  let x := s-2
  have ht : 2 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k-1)
  have hx : x+1 ≤ t := by unfold x t; omega
  have he : s = x+2 := by omega
  have hp : 2^(2*k) = 4*t^2 := by
    have hh : 2^k = 2*t := by rw [show k = k-1+1 by omega, pow_succ']
    rw [show 2*k = k+k by omega,pow_add,hh]; ring
  have hm : S.I.card = 4*t^2+x+2 := by rw [hs,hp,he,add_assoc]
  let P := parityGroup S.I r (k-1)
  let T := parityGroup S.I r k
  have ht' : P.card + T.card = 4*t^2+x+2 := by
    simpa [hm,P,T] using partition_parity S.I r (fun _ => 1) k hk
  have hf (I : Finset ι) :
      (fiberGroup I f 0).card + (fiberGroup I f 1).card + (fiberGroup I f 2).card = I.card := by
    simpa [Fin.sum_univ_succ,add_assoc] using sum_fibers I f (fun _ => 1)
  have hlt (j : Fin 3) : S.freq (a j) ≤ x+1 := by have := (hclass j).1; omega
  have hr (j : Fin 3) : State t x P.card T.card (S.freq (a j))
      (fiberGroup P f j).card (fiberGroup T f j).card := by
    apply local_state hk rfl hx S.I r f j _ (hlt j) hm
    · rw [← hp]; exact (hclass j).2.2.1
    intro e e' he' A D i hi
    have hu := (hclass j).2.2.2 e e' he' i hi
    rw [show s + S.freq (a j) - 2 = x + S.freq (a j) by omega] at hu
    dsimp only at hu
    unfold A D r
    omega
  refine class_contradiction ht hx (hlt 0) (hlt 1) (hlt 2) ?_ (hf P) (hf T) ht' (hr 0) (hr 1) (hr 2)
  simpa [Fin.sum_univ_succ,he,add_assoc] using hsum

theorem q5_19_satSpace_finrank_le_3 {ι : Type*}
    (S : Sheets 5 ι) (hc : S.covers) (hM : S.I.card = 19) :
    finrank 𝔽 (S.satSpace 3) ≤ 3 :=
  f2_odd_cover_satSpace_finrank_le_2k_sub_1 (k := 2) (by decide) (by decide) (by decide) S hc hM

end
end RhoFloor.Frontier.Track51
