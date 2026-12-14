module

public import RhoFloor.Frontier.Track57SubquadWhiteBoxAvoid
public import RhoFloor.SyzygyAvoidFloor
public import RhoFloor.RangeAvoidanceDeepFloor

@[expose] public section
namespace RhoFloor.Track60
open Track57 Finset Module
open scoped Matrix
noncomputable section

section Peeling
variable {m N : ℕ}

abbrev Dial (m : ℕ) := Word (Fin m)
abbrev Printer (m N : ℕ) := Dial m → Dial N
def Printer.Avoids (G : Printer m N) (y : Dial N) := ∀ x, G x ≠ y
def Fits (G : Printer m N) (E : Finset (Fin N)) (y : Dial N) (x : Dial m) :=
  ∀ i ∈ E, G x i = y i

def AffineGate (g : Dial m → Bit) :=
  ∃ (L : Dial m →ₗ[Bit] Bit) (b : Bit), ∀ x, g x = L x + b

def EasyGate (g : Dial m → Bit) :=
  AffineGate g ∨ ∃ (L : Dial m →ₗ[Bit] Dial 3) (f : Dial 3 → Bit) (b : Bit),
    (∀ x, g x = f (L x)) ∧ #{y | f y = b} ≤ 3

theorem card_le_three_subset_proper_affine_hyperplane
    (P : Submodule Bit (Dial 3)) (F : Finset (Dial 3)) (hn : F.Nonempty)
    (h : F.card ≤ finrank Bit P) :
    ∃ φ : Dial 3 →ₗ[Bit] Bit, (∃ w ∈ P, φ w ≠ 0) ∧ ∃ b, ∀ x ∈ F, φ x = b := by
  classical
  obtain ⟨x,hx⟩ := hn
  let S := (F.erase x).image (fun y => y-x)
  let W := Submodule.span Bit (S : Set (Dial 3))
  have hw : finrank Bit W ≤ S.card := by
    simpa [W] using (finrank_span_le_card (R := Bit) (S : Set (Dial 3)))
  have hlt : ¬P ≤ W := by
    intro he
    have ht := (Submodule.finrank_mono he).trans (hw.trans card_image_le)
    rw [card_erase_of_mem hx] at ht
    have := card_pos.mpr (show F.Nonempty from ⟨x,hx⟩)
    omega
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hlt
  obtain ⟨φ,hφ,hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv' inferInstance
  refine ⟨φ,⟨v,hv,hφ⟩,φ x,fun y hy => ?_⟩
  by_cases he : y = x
  · rw [he]
  have hw : y-x ∈ W := Submodule.subset_span (mem_image.mpr ⟨y,mem_erase.mpr ⟨he,hy⟩,rfl⟩)
  have hh : φ (y-x) ∈ W.map φ := ⟨_,hw,rfl⟩
  rwa [hk,Submodule.mem_bot,map_sub,sub_eq_zero] at hh

open scoped Classical in
private theorem small_fiber (P : Submodule Bit (Dial 3)) (z : Dial 3) (f : Dial 3 → Bit)
    (b : Bit) (hb : #{y | f y = b} ≤ 3) :
    ∃ c, #{y : Dial 3 | y ∈ P ∧ f (y+z) = c} ≤ finrank Bit P := by
  classical
  let S : Finset (Dial 3) := {y | y ∈ P}
  have hs : #S = 2^finrank Bit P := by
    rw [← Fintype.card_coe]
    let e : S ≃ P := Equiv.subtypeEquivRight (by simp [S])
    rw [Fintype.card_congr e,Module.card_eq_pow_finrank (K := Bit),show Fintype.card Bit = 2 from ZMod.card 2]
  by_cases h : 3 ≤ finrank Bit P
  · refine ⟨b, le_trans ?_ (hb.trans h)⟩
    exact card_le_card_of_injOn (fun y => y+z)
      (fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.2⟩)
      (fun _ _ _ _ he => add_right_cancel he)
  have he := card_filter_add_card_filter_not (s := S) (fun y => f (y+z) = 0)
  have hbit (a : Bit) : a ≠ 0 ↔ a = 1 := by revert a; decide
  simp only [S,filter_filter,hbit] at he
  unfold S at hs
  by_contra! hn
  have h0 := hn 0
  have h1 := hn 1
  have hP : finrank Bit P = 0 ∨ finrank Bit P = 1 ∨ finrank Bit P = 2 := by omega
  rcases hP with hP|hP|hP <;> rw [hP] at hs <;> omega

private theorem easy_cut (g : Dial m → Bit) (hg : EasyGate g) (W : Submodule Bit (Dial m))
    (z : Dial m) :
    ∃ b, (∀ x, x-z ∈ W → g x ≠ b) ∨
      ∃ W' : Submodule Bit (Dial m), W' < W ∧ ∃ y, ∀ x, x-z ∈ W → g x = b → x-y ∈ W' := by
  classical
  have cut (b : Bit) (φ : Dial m →ₗ[Bit] Bit) (hv : ∃ v ∈ W, φ v ≠ 0)
      (c : Bit) (hc : ∀ x, x-z ∈ W → g x = b → φ x = c) :
      (∀ x, x-z ∈ W → g x ≠ b) ∨
      ∃ W' : Submodule Bit (Dial m), W' < W ∧ ∃ y, ∀ x, x-z ∈ W → g x = b → x-y ∈ W' := by
    by_cases h : ∃ y, y-z ∈ W ∧ g y = b
    · obtain ⟨y,hy,he⟩ := h
      obtain ⟨v,hv,hn⟩ := hv
      refine Or.inr ⟨W ⊓ φ.ker, lt_of_le_not_ge inf_le_left (fun hh => hn (hh hv).2),
        y,fun x hx ha => ⟨?_,?_⟩⟩
      · simpa using W.sub_mem hx hy
      · change x-y ∈ φ.ker
        rw [LinearMap.mem_ker,map_sub,hc x hx ha,hc y hy he,sub_self]
    exact Or.inl (fun x hx he => h ⟨x,hx,he⟩)
  rcases hg with ⟨L,c,he⟩ | ⟨L,f,b,he,hb⟩
  · by_cases hv : ∃ v ∈ W, L v ≠ 0
    · exact ⟨c,cut c L hv 0 fun x _ hh => by simpa [he] using hh⟩
    push Not at hv
    refine ⟨g z + 1, Or.inl fun x hx hh => ?_⟩
    have ht := hv _ hx
    rw [map_sub,sub_eq_zero] at ht
    rw [he,he,ht] at hh
    exact one_ne_zero (α := Bit) (add_left_cancel (show L z+c+1 = L z+c+0 by simpa using hh.symm))
  · obtain ⟨c,hc⟩ := small_fiber (W.map L) (L z) f b hb
    let F : Finset (Dial 3) := {y | y ∈ W.map L ∧ f (y+L z) = c}
    have hf (x) (hx : x-z ∈ W) (ha : g x = c) : L (x-z) ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,⟨_,hx,rfl⟩,?_⟩
      simpa [map_sub, he] using ha
    refine ⟨c,?_⟩
    by_cases hn : F.Nonempty
    · obtain ⟨φ,⟨_,⟨v,hv,rfl⟩,hn⟩,a,ha⟩ :=
        card_le_three_subset_proper_affine_hyperplane (W.map L) F hn hc
      apply cut c (φ.comp L) ⟨v,hv,hn⟩ (a+φ (L z))
      intro x hx ht
      simpa [map_sub,sub_eq_iff_eq_add] using ha _ (hf x hx ht)
    exact Or.inl (fun x hx ha => hn ⟨_,hf x hx ha⟩)

private theorem peel (G : Printer m N) (E : Finset (Fin N)) (W : Submodule Bit (Dial m))
    (z : Dial m) (h : finrank Bit W < E.card) (hg : ∀ i ∈ E, EasyGate fun x => G x i) :
    ∃ y, ∀ x, x-z ∈ W → ¬Fits G E y x := by
  induction E using Finset.strongInductionOn generalizing W z with
  | _ E ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
    obtain ⟨b,hb|⟨W',hw,z',hz⟩⟩ := easy_cut _ (hg i hi) W z
    · exact ⟨fun _ => b, fun x hx he => hb x hx (he i hi)⟩
    obtain ⟨y,hy⟩ := ih (E.erase i) (erase_ssubset hi) W' z'
      (by rw [card_erase_of_mem hi]; have := Submodule.finrank_lt_finrank_of_lt hw; omega)
      (fun j hj => hg j (mem_of_mem_erase hj))
    refine ⟨Function.update y i b,fun x hx he => hy x (hz x hx (by simpa using he i hi)) ?_⟩
    intro j hj
    simpa [(mem_erase.mp hj).1] using he j (mem_of_mem_erase hj)

theorem affineHull_peeling_200_nc03_avoid (G : Printer m N) (h : m+1 ≤ N)
    (hg : ∀ i, EasyGate fun x => G x i) : ∃ y, G.Avoids y := by
  obtain ⟨y,hy⟩ := peel G univ ⊤ 0 (by simpa [Dial,Word] using h) (fun i _ => hg i)
  exact ⟨y,fun x he => hy x Submodule.mem_top (fun i _ => congrFun he i)⟩

abbrev Lit (m : ℕ) := Fin m × Bit
def lit (a : Lit m) (x : Dial m) := x a.1 + a.2
def maj (a b c : Bit) := if a = b then a else c
def mux (a b c : Bit) := if a = 1 then b else c
def SignedGate (g : Dial m → Bit) (e : Finset (Fin m)) :=
  ∃ a b c : Lit m, e = {a.1,b.1,c.1} ∧
    ((∀ x, g x = maj (lit a x) (lit b x) (lit c x)) ∨
     (∀ x, g x = mux (lit a x) (lit b x) (lit c x)))

def FixedOn (P : Dial m → Prop) (i : Fin m) :=
  ∀ x y, P x → P y → x i = y i

private theorem flip_ne (x : Bit) : x ≠ x + 1 := by revert x; decide

private theorem agrees (P : Dial m → Prop) (K : Finset (Fin m)) (hf : ∀ j ∈ K, FixedOn P j)
    (a : Lit m) (ha : a.1 ∈ K) {x y} (hx : P x) (hy : P y) : lit a x = lit a y := by
  unfold lit
  rw [hf _ ha x y hx hy]

theorem single_gate_coordinate_forcing {g : Dial m → Bit} {e K : Finset (Fin m)}
    (hg : SignedGate g e) (P : Dial m → Prop) (hf : ∀ j ∈ K, FixedOn P j)
    (ht : ∃ j ∈ e, j ∈ K) :
    ∃ d, (∀ x, P x → g x ≠ d) ∨
      ∃ i ∈ e, i ∉ K ∧ FixedOn (fun x => P x ∧ g x = d) i := by
  by_cases hp : ∃ x, P x
  swap
  · exact ⟨0,.inl (fun x hx => (hp ⟨x,hx⟩).elim)⟩
  obtain ⟨z,hz⟩ := hp
  have stop (h : ∀ x, P x → g x = g z) : ∀ x, P x → g x ≠ g z+1 :=
    fun x hx => by rw [h x hx]; exact flip_ne _
  obtain ⟨a,b,c,rfl,he⟩ := hg
  simp only [mem_insert,mem_singleton] at ht
  have touch : a.1 ∈ K ∨ b.1 ∈ K ∨ c.1 ∈ K := by
    obtain ⟨j,hj,hk⟩ := ht
    rcases hj with rfl|rfl|rfl <;> simp [hk]
  have fixL := agrees P K hf
  rcases he with he|he
  · by_cases hall : ∀ i ∈ ({a.1,b.1,c.1} : Finset _), i ∈ K
    · refine ⟨_,.inl (stop fun x hx => ?_)⟩
      rw [he,he,fixL a (hall _ (by simp)) hx hz,fixL b (hall _ (by simp)) hx hz,
        fixL c (hall _ (by simp)) hx hz]
    push Not at hall
    obtain ⟨i,hi,hn⟩ := hall
    obtain ⟨v,hv⟩ : ∃ v, ∀ x, P x → g x = v+1 →
        (a.1 ∈ K ∨ lit a x = v+1) ∧ (b.1 ∈ K ∨ lit b x = v+1) ∧
        (c.1 ∈ K ∨ lit c x = v+1) := by
      rcases touch with ha|hb|hc
      · refine ⟨lit a z, fun x hx hh => ?_⟩
        rw [he,fixL a ha hx hz] at hh
        have h := (show ∀ u w t : Bit, maj u w t = u+1 → w = u+1 ∧ t = u+1 by decide) _ _ _ hh
        exact ⟨.inl ha,.inr h.1,.inr h.2⟩
      · refine ⟨lit b z, fun x hx hh => ?_⟩
        rw [he,fixL b hb hx hz] at hh
        have h := (show ∀ u w t : Bit, maj u w t = w+1 → u = w+1 ∧ t = w+1 by decide) _ _ _ hh
        exact ⟨.inr h.1,.inl hb,.inr h.2⟩
      · refine ⟨lit c z, fun x hx hh => ?_⟩
        rw [he,fixL c hc hx hz] at hh
        have h := (show ∀ u w t : Bit, maj u w t = t+1 → u = t+1 ∧ w = t+1 by decide) _ _ _ hh
        exact ⟨.inr h.1,.inr h.2,.inl hc⟩
    refine ⟨v+1,.inr ⟨i,hi,hn,fun x y hx hy => ?_⟩⟩
    obtain ⟨p,q,r⟩ := hv x hx.1 hx.2
    obtain ⟨s,t,u⟩ := hv y hy.1 hy.2
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact add_right_cancel ((p.resolve_left hn).trans (s.resolve_left hn).symm)
    · exact add_right_cancel ((q.resolve_left hn).trans (t.resolve_left hn).symm)
    · exact add_right_cancel ((r.resolve_left hn).trans (u.resolve_left hn).symm)
  · by_cases ha : a.1 ∈ K
    · obtain ⟨u,hu,hg⟩ : ∃ u : Lit m, u.1 ∈ ({a.1,b.1,c.1} : Finset _) ∧
          ∀ x, P x → g x = lit u x := by
        by_cases h : lit a z = 1
        · exact ⟨b,by simp,fun x hx => by rw [he,fixL a ha hx hz]; simp [mux,h]⟩
        exact ⟨c,by simp,fun x hx => by rw [he,fixL a ha hx hz]; simp [mux,h]⟩
      by_cases hk : u.1 ∈ K
      · exact ⟨_,.inl (stop fun x hx => by rw [hg x hx,hg z hz,fixL u hk hx hz])⟩
      refine ⟨0,.inr ⟨_,hu,hk,fun x y hx hy => add_right_cancel (b := u.2) ?_⟩⟩
      exact (hg x hx.1).symm.trans (hx.2.trans (hy.2.symm.trans (hg y hy.1)))
    rcases touch with h|hb|hc
    · contradiction
    · have ff (x) (hx : P x ∧ g x = lit b z+1) : lit a x ≠ 1 := by
        intro hh
        exact flip_ne (lit b z) (by simpa [he,mux,hh,fixL b hb hx.1 hz] using hx.2)
      exact ⟨_,.inr ⟨_,by simp,ha,fun x y hx hy => add_right_cancel
        ((show ∀ u v : Bit, u ≠ 1 → v ≠ 1 → u = v by decide) _ _ (ff x hx) (ff y hy))⟩⟩
    · have ff (x) (hx : P x ∧ g x = lit c z+1) : lit a x = 1 := by
        by_contra hh
        exact flip_ne (lit c z) (by simpa [he,mux,hh,fixL c hc hx.1 hz] using hx.2)
      exact ⟨_,.inr ⟨_,by simp,ha,fun x y hx hy => add_right_cancel ((ff x hx).trans (ff y hy).symm)⟩⟩

def MinimalDense (e : Fin N → Finset (Fin m)) (E : Finset (Fin N)) :=
  E.Nonempty ∧ E.card = (E.biUnion e).card ∧ ∀ F ⊂ E, F.card ≤ (F.biUnion e).card ∧
    (F.Nonempty → F.card < (F.biUnion e).card)

private theorem dense_extract {E : Finset (Fin N)} (e : Fin N → Finset (Fin m))
    (hm : 0 < m) (h : m ≤ E.card) (he : ∀ i ∈ E, (e i).Nonempty) :
    ∃ F ⊆ E, MinimalDense e F := by
  classical
  let D := E.powerset.filter fun F => F.Nonempty ∧ (F.biUnion e).card ≤ F.card
  have hd : E ∈ D := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    card_pos.mp (hm.trans_le h), (card_le_univ _).trans (by simpa using h)⟩
  obtain ⟨F,hF,hmin⟩ := exists_min_image D card ⟨E,hd⟩
  obtain ⟨hsub,hne,hc⟩ := mem_filter.mp hF
  have hs := mem_powerset.mp hsub
  have hh (B) (hb : B ⊂ F) (hn : B.Nonempty) : B.card < (B.biUnion e).card := by
    by_contra! ht
    exact (card_lt_card hb).not_ge (hmin B (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans hb.1 hs),hn,ht⟩))
  refine ⟨F,hs,hne,le_antisymm ?_ hc,fun B hB => ⟨?_,hh B hB⟩⟩
  · obtain ⟨i,hi⟩ := hne
    by_cases hn : (F.erase i).Nonempty
    · have hh' := (hh _ (erase_ssubset hi) hn).trans_le
        (card_le_card (biUnion_subset_biUnion_of_subset_left e (erase_subset i F)))
      rw [card_erase_of_mem hi] at hh'
      omega
    have h0 := not_nonempty_iff_eq_empty.mp hn
    have h1 := card_erase_of_mem hi
    rw [h0,card_empty] at h1
    obtain ⟨v,hv⟩ := he i (hs hi)
    have := card_pos.mpr (show (F.biUnion e).Nonempty from ⟨v,mem_biUnion.mpr ⟨i,hi,hv⟩⟩)
    omega
  · by_cases hn : B.Nonempty
    · exact (hh B hB hn).le
    simp [not_nonempty_iff_eq_empty.mp hn]

theorem minimalDenseSubhypergraph_avalanche_kill (G : Printer m N)
    (e : Fin N → Finset (Fin m)) (E : Finset (Fin N)) (hd : MinimalDense e E)
    (hg : ∀ i ∈ E, SignedGate (fun x => G x i) (e i))
    (v : Fin m) (hv : v ∈ E.biUnion e) (b : Bit) :
    ∃ y, ∀ x, x v = b → ¬Fits G E y x := by
  suffices aux : ∀ U ⊆ E, ∀ K ⊆ E.biUnion e, E.card < U.card + K.card →
      ∀ P : Dial m → Prop, (∀ i ∈ K, FixedOn P i) → ∃ y, ∀ x, P x → ¬Fits G U y x by
    exact aux E Subset.rfl {v} (singleton_subset_iff.mpr hv) (by simp) (fun x => x v = b)
      (by simp [FixedOn]; exact fun x y hx hy => hx.trans hy.symm)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu K hk hc P hp
    obtain ⟨i,hi,j,hj,hK⟩ : ∃ i ∈ U, ∃ j ∈ e i, j ∈ K := by
      by_contra! ht
      have hdis : Disjoint (U.biUnion e) K := disjoint_left.mpr fun a ha =>
        let ⟨i,hi,hj⟩ := mem_biUnion.mp ha
        ht i hi a hj
      have hh := card_le_card (union_subset (biUnion_subset_biUnion_of_subset_left e hu) hk)
      rw [card_union_of_disjoint hdis, ← hd.2.1] at hh
      have hl : U.card ≤ (U.biUnion e).card := by
        rcases eq_or_ssubset_of_subset hu with rfl|hs
        · exact hd.2.1.le
        exact (hd.2.2 _ hs).1
      omega
    obtain ⟨d,hstop|⟨a,ha,hn,hfix⟩⟩ :=
      single_gate_coordinate_forcing (hg i (hu hi)) P hp ⟨j,hj,hK⟩
    · exact ⟨fun _ => d,fun x hx he => hstop x hx (he i hi)⟩
    obtain ⟨y,hy⟩ := ih (U.erase i) (erase_ssubset hi) (Subset.trans (erase_subset _ _) hu)
      (insert a K) (insert_subset (mem_biUnion.mpr ⟨i,hu hi,ha⟩) hk)
      (by rw [card_erase_of_mem hi,card_insert_of_notMem hn]; omega)
      (fun x => P x ∧ G x i = d) (by
        intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · exact hfix
        exact fun x z hx hz => hp l hl x z hx.1 hz.1)
    refine ⟨Function.update y i d,fun x hx he => hy x ⟨hx,by simpa using he i hi⟩ ?_⟩
    intro l hl
    simpa [(mem_erase.mp hl).1] using he l (mem_of_mem_erase hl)

private theorem overlap {E : Finset (Fin N)} (e : Fin N → Finset (Fin m))
    (hm : 0 < m) (h : 2*m ≤ E.card) (he : ∀ i ∈ E, (e i).Nonempty) :
    ∃ A ⊆ E, ∃ B ⊆ E, MinimalDense e A ∧ MinimalDense e B ∧ Disjoint A B ∧
      ∃ v ∈ A.biUnion e, v ∈ B.biUnion e := by
  classical
  let ok (F : Finset (Fin N)) := F.card ≤ (F.biUnion e).card ∧
    ∀ v ∈ F.biUnion e, ∃ A ⊆ F, MinimalDense e A ∧ v ∈ A.biUnion e
  let D := E.powerset.filter ok
  obtain ⟨F,hF,hmax⟩ := exists_max_image D card (show D.Nonempty from ⟨∅,by simp [D,ok]⟩)
  obtain ⟨hs,hc,hv⟩ := mem_filter.mp hF
  have hf := mem_powerset.mp hs
  have hl : F.card ≤ m := hc.trans (by simpa using card_le_univ (F.biUnion e))
  obtain ⟨B,hb,hd⟩ := dense_extract (E := E \ F) e hm
    (by rw [card_sdiff_of_subset hf]; omega) (fun i hi => he i (mem_sdiff.mp hi).1)
  have hh : B ⊆ E := Subset.trans hb sdiff_subset
  have hdis : Disjoint F B := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hb hj)).2 hi
  by_cases ht : ∃ v ∈ F.biUnion e, v ∈ B.biUnion e
  · obtain ⟨v,hv',hv''⟩ := ht
    obtain ⟨A,ha,hd',ha'⟩ := hv v hv'
    exact ⟨A,Subset.trans ha hf,B,hh,hd',hd,hdis.mono_left ha,v,ha',hv''⟩
  have hnew : F ∪ B ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hf hh),?_⟩
    unfold ok
    rw [union_biUnion,card_union_of_disjoint hdis,card_union_of_disjoint
      (disjoint_left.mpr fun v h1 h2 => ht ⟨v,h1,h2⟩)]
    refine ⟨Nat.add_le_add hc hd.2.1.le, fun v h1 => ?_⟩
    rcases mem_union.mp h1 with h1|h1
    · obtain ⟨A,ha,ha'⟩ := hv v h1
      exact ⟨A,Subset.trans ha subset_union_left,ha'⟩
    exact ⟨B,subset_union_right,hd,h1⟩
  have hh' := hmax _ hnew
  rw [card_union_of_disjoint hdis] at hh'
  have := card_pos.mpr hd.1
  omega

private theorem avalanche (G : Printer m N) (e : Fin N → Finset (Fin m))
    (E : Finset (Fin N)) (hm : 0 < m) (h : 2*m ≤ E.card)
    (hg : ∀ i ∈ E, SignedGate (fun x => G x i) (e i)) : ∃ y, G.Avoids y := by
  obtain ⟨A,ha,B,hb,da,db,hd,v,va,vb⟩ := overlap e hm h (by
    intro i hi
    obtain ⟨a,b,c,he,_⟩ := hg i hi
    rw [he]; simp)
  obtain ⟨y,hy⟩ := minimalDenseSubhypergraph_avalanche_kill G e A da
    (fun i hi => hg i (ha hi)) v va 0
  obtain ⟨z,hz⟩ := minimalDenseSubhypergraph_avalanche_kill G e B db
    (fun i hi => hg i (hb hi)) v vb 1
  refine ⟨fun i => if i ∈ A then y i else z i,fun x he => ?_⟩
  rcases bit_cases (x v) with h0|h1
  · exact hy x h0 fun i hi => by simp [he,hi]
  exact hz x h1 fun i hi => by simp [he,show i ∉ A from fun h => disjoint_left.mp hd h hi]

theorem maj3_mux_linear_2m_avoid (G : Printer m N) (e : Fin N → Finset (Fin m))
    (hm : 0 < m) (h : 2*m ≤ N) (hg : ∀ i, SignedGate (fun x => G x i) (e i)) :
    ∃ y, G.Avoids y :=
  avalanche G e univ hm (by simpa) (fun i _ => hg i)

theorem mixed_232_linear_3m_avoid (G : Printer m N) (e : Fin N → Finset (Fin m))
    (hm : 0 < m) (h : 3*m ≤ N)
    (hg : ∀ i, EasyGate (fun x => G x i) ∨ SignedGate (fun x => G x i) (e i)) :
    ∃ y, G.Avoids y := by
  classical
  let E : Finset (Fin N) := {i | EasyGate (fun x => G x i)}
  by_cases he : m < E.card
  · obtain ⟨y,hy⟩ := peel G E ⊤ 0 (by simpa [Dial,Word] using he) (fun _ hi => (mem_filter.mp hi).2)
    exact ⟨y,fun x hx => hy x Submodule.mem_top (fun i _ => congrFun hx i)⟩
  apply avalanche G e Eᶜ hm (by rw [card_compl,Fintype.card_fin]; omega)
  exact fun i hi => (hg i).resolve_left fun hp => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,hp⟩)


/-- The residual edges in path order after relabelling the six vertices. -/
def residual (i : Fin 5) : Finset (Fin 6) :=
  {i.castSucc, i.succ, (![5,4,0,0,1] : Fin 5 → Fin 6) i}

private theorem repeated_triple (V : Finset (Fin 6)) (h : V.card = 3) :
    MinimalDense (fun _ : Fin 3 => V) univ := by
  have he (F : Finset (Fin 3)) (hn : F.Nonempty) : (F.biUnion fun _ => V) = V := by
    obtain ⟨i,hi⟩ := hn
    ext v
    exact ⟨fun hv => by obtain ⟨_,_,h'⟩ := mem_biUnion.mp hv; exact h',
      fun hv => mem_biUnion.mpr ⟨i,hi,hv⟩⟩
  refine ⟨univ_nonempty,by rw [he _ univ_nonempty,h,card_univ,Fintype.card_fin], fun F hf => ?_⟩
  by_cases hn : F.Nonempty
  · have hlt := card_lt_card hf
    rw [he F hn,h]
    rw [card_univ,Fintype.card_fin] at hlt
    exact ⟨hlt.le,fun _ => hlt⟩
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem greedy_sharpness :
    3+3+Fintype.card (Fin 5) = 2*6-1 ∧
    MinimalDense (fun _ : Fin 3 => ({0,1,2} : Finset (Fin 6))) univ ∧
    MinimalDense (fun _ : Fin 3 => ({3,4,5} : Finset (Fin 6))) univ ∧
    Disjoint ({0,1,2} : Finset (Fin 6)) {3,4,5} ∧
    (∀ i, (residual i).card = 3) ∧
    ∀ E : Finset (Fin 5), E.Nonempty → E.card < (E.biUnion residual).card := by
  refine ⟨by decide,repeated_triple _ (by decide),repeated_triple _ (by decide),
    by decide, by decide, fun E hn => ?_⟩
  have hsub : E.image Fin.castSucc ⊆ E.biUnion residual := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨i,hi,by simp [residual]⟩
  rw [← card_image_of_injective E (Fin.castSucc_injective 5)]
  apply card_lt_card
  refine ⟨hsub, fun he => ?_⟩
  let i := E.max' hn
  have hi : i ∈ E := max'_mem _ _
  obtain ⟨j,hj,hh⟩ := mem_image.mp (he (mem_biUnion.mpr ⟨i,hi,
    show i.succ ∈ residual i by simp [residual]⟩))
  have hji : j ≤ i := le_max' _ _ hj
  have hh' := congrArg Fin.val hh
  simp only [Fin.val_castSucc,Fin.val_succ] at hh'
  omega

def AndXor (a b : Lit m) (c : Fin m) (γ : Bit) (x : Dial m) :=
  lit a x * lit b x + x c + γ

private theorem linearizedGate (a b : Lit m) (c : Fin m) (γ : Bit)
    (P : Dial m → Prop) (hh : FixedOn P a.1 ∨ FixedOn P b.1) (z) (hz : P z) :
    ∃ g : Dial m → Bit, AffineGate g ∧ ∀ x, P x → AndXor a b c γ x = g x := by
  have lin (u : Bit) (v : Lit m) : AffineGate (fun x => u * lit v x + x c + γ) := by
    let L : Dial m →ₗ[Bit] Bit := linearOfAdd (fun x => u*x v.1 + x c)
      (by intros; simp only [Pi.add_apply]; ring)
    refine ⟨L,u*v.2 + γ,fun x => ?_⟩
    change u * (x v.1 + v.2) + x c + γ = u*x v.1 + x c + (u*v.2 + γ)
    ring
  rcases hh with ha|hb
  · exact ⟨_,lin (lit a z) b, fun x hx => by simp [AndXor,lit,ha x z hx hz]⟩
  exact ⟨_,lin (lit b z) a, fun x hx => by simp [AndXor,lit,hb x z hx hz,mul_comm]⟩

def CherryStep (G : Printer m N) (a b : Fin N → Lit m) (c : Fin N → Fin m) (γ : Dial N)
    (K : Finset (Fin m)) (S : Finset (Fin N)) (y : Dial N)
    (K' : Finset (Fin m)) (S' : Finset (Fin N)) (y' : Dial N) : Prop :=
  let T := Sᶜ.filter fun i => (a i).1 ∈ K ∨ (b i).1 ∈ K
  let U := Sᶜ \ T
  ∃ i ∈ U, ∃ j ∈ U, ∃ l : Lit m,
    i ≠ j ∧ c i = c j ∧ l ∈ ({a i, b i} : Finset _) ∧ l ∈ ({a j, b j} : Finset _) ∧
    K' = insert l.1 K ∧ S' = insert i (insert j S) ∧
    y' = Function.update (Function.update y i (γ i)) j (γ j + 1) ∧
    ∃ x, Fits G S' y' x

def CherryReachable (G : Printer m N) (a b : Fin N → Lit m) (c : Fin N → Fin m) (γ : Dial N) :
    ℕ → Finset (Fin m) → Finset (Fin N) → Dial N → Prop
  | 0, K, S, y => K = ∅ ∧ S = ∅ ∧ y = 0
  | k + 1, K', S', y' => ∃ K S y, CherryReachable G a b c γ k K S y ∧
      CherryStep G a b c γ K S y K' S' y'

private theorem cherryReachable_inv (G : Printer m N) (a b : Fin N → Lit m)
    (c : Fin N → Fin m) (γ : Dial N)
    (hg : ∀ x i, G x i = AndXor (a i) (b i) (c i) (γ i) x) :
    ∀ {k K S y}, CherryReachable G a b c γ k K S y →
      K.card = k ∧ S.card ≤ 2 * k ∧ (∃ x, Fits G S y x) ∧ ∀ v ∈ K, FixedOn (Fits G S y) v
  | 0, K, S, y, h => by
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by simp, by simp, ⟨0, fun _ hi => (notMem_empty _ hi).elim⟩, by simp⟩
  | k + 1, K', S', y', ⟨K, S, y, hprev, i, hi, j, hj, l, hij, he, hli, hlj, hK', hS', hy', hsat⟩ => by
      subst hK'; subst hS'; subst hy'
      obtain ⟨hK, hS, _, hf⟩ := cherryReachable_inv G a b c γ hg hprev
      have free (p) (hp : p ∈ Sᶜ \ Sᶜ.filter fun q => (a q).1 ∈ K ∨ (b q).1 ∈ K) :
          p ∉ S ∧ (a p).1 ∉ K ∧ (b p).1 ∉ K := by
        simp only [mem_sdiff, mem_compl, mem_filter, not_and, not_or] at hp
        exact ⟨hp.1, hp.2 hp.1⟩
      have hn : l.1 ∉ K := by
        simp only [mem_insert, mem_singleton] at hli
        rcases hli with rfl|rfl
        · exact (free i hi).2.1
        exact (free i hi).2.2
      have keep (x) (hx : Fits G (insert i (insert j S))
          (Function.update (Function.update y i (γ i)) j (γ j + 1)) x) : Fits G S y x := by
        intro p hp
        have hi' : p ≠ i := by rintro rfl; exact (free _ hi).1 hp
        have hj' : p ≠ j := by rintro rfl; exact (free _ hj).1 hp
        simpa [hi', hj'] using hx p (by simp [hp])
      have forced (x) (hx : Fits G (insert i (insert j S))
          (Function.update (Function.update y i (γ i)) j (γ j + 1)) x) : lit l x ≠ 0 := by
        intro h0
        have hzero (p) (hl : l ∈ ({a p, b p} : Finset _)) : G x p = x (c p) + γ p := by
          rw [hg, AndXor]
          simp only [mem_insert, mem_singleton] at hl
          rcases hl with rfl|rfl <;> simp [h0]
        have fi := hx i (by simp)
        have fj := hx j (by simp)
        rw [hzero i hli, he] at fi
        rw [hzero j hlj] at fj
        simp [hij] at fi fj
        simp [fi] at fj
      refine ⟨by rw [card_insert_of_notMem hn, hK],
        (card_insert_le _ _).trans (by have := card_insert_le j S; omega),
        hsat, fun v hv => ?_⟩
      rcases mem_insert.mp hv with rfl|hv
      · exact fun x w hx hw => add_right_cancel
          ((show ∀ u v : Bit, u ≠ 0 → v ≠ 0 → u = v by decide) _ _ (forced x hx) (forced w hw))
      exact fun x w hx hw => hf v hv x w (keep x hx) (keep w hw)

theorem cherry_forced_linearization (G : Printer m N) (a b : Fin N → Lit m)
    (c : Fin N → Fin m) (γ : Dial N)
    (hg : ∀ x i, G x i = AndXor (a i) (b i) (c i) (γ i) x) :
    ∃ k K S y, CherryReachable G a b c γ k K S y ∧
      (∃ x, Fits G S y x) ∧
      let T := Sᶜ.filter fun i => (a i).1 ∈ K ∨ (b i).1 ∈ K
      let U := Sᶜ \ T
      (m < T.card ∧ ∃ t : Dial N, G.Avoids (fun i => if i ∈ S then y i else t i)) ∨
      (T.card ≤ m ∧ ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ c i = c j ∧
        ¬ Disjoint ({a i, b i} : Finset _) {a j, b j} ∧
        G.Avoids (Function.update (Function.update y i (γ i)) j (γ j + 1))) ∨
      (T.card ≤ m ∧ N - 3 * m ≤ U.card ∧
        ∀ i ∈ U, ∀ j ∈ U, i ≠ j → c i = c j →
          Disjoint ({a i, b i} : Finset _) {a j, b j}) := by
  classical
  let D := (univ : Finset (Finset (Fin m))).filter fun K =>
    ∃ k S y, CherryReachable G a b c γ k K S y
  have hd : ∅ ∈ D := mem_filter.mpr ⟨mem_univ _, 0, ∅, 0, rfl, rfl, rfl⟩
  obtain ⟨K, hk, hmax⟩ := exists_max_image D card ⟨_, hd⟩
  obtain ⟨k, S, y, hreach⟩ := (mem_filter.mp hk).2
  obtain ⟨hKeq, hSc, ⟨z, hz⟩, hf⟩ := cherryReachable_inv G a b c γ hg hreach
  refine ⟨k, K, S, y, hreach, ⟨z, hz⟩, ?_⟩
  dsimp only
  let T := Sᶜ.filter fun i => (a i).1 ∈ K ∨ (b i).1 ∈ K
  let U := Sᶜ \ T
  by_cases ht : m < T.card
  · left
    have hl (i) : ∃ g : Dial m → Bit, AffineGate g ∧
        (i ∈ T → ∀ x, Fits G S y x → G x i = g x) := by
      by_cases hi : i ∈ T
      · have h0 := (mem_filter.mp hi).2
        obtain ⟨g, ha, he⟩ := linearizedGate (a i) (b i) (c i) (γ i) _
          (h0.imp (hf _) (hf _)) z hz
        exact ⟨g, ha, fun _ x hx => (hg x i).trans (he x hx)⟩
      exact ⟨fun _ => 0, ⟨0, 0, by simp⟩, fun h => (hi h).elim⟩
    choose g ha he using hl
    obtain ⟨t, hh⟩ := peel (fun x i => g i x) T ⊤ 0 (by simpa [Dial, Word] using ht)
      (fun i _ => Or.inl (ha i))
    refine ⟨ht, t, fun x hx => ?_⟩
    have hfit : Fits G S y x := fun i hi => by simp [hx, hi]
    apply hh x Submodule.mem_top
    intro i hi
    change g i x = t i
    rw [← he i hi x hfit, hx]
    simp [mem_compl.mp (mem_filter.mp hi).1]
  right
  have ht_le : T.card ≤ m := Nat.not_lt.mp ht
  by_cases hch : ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ c i = c j ∧
      ¬ Disjoint ({a i, b i} : Finset _) {a j, b j}
  · left
    obtain ⟨i, hi, j, hj, hij, he, hnd⟩ := hch
    obtain ⟨l, hli, hlj⟩ := Finset.not_disjoint_iff.mp hnd
    have free (p) (hp : p ∈ U) : p ∉ S ∧ (a p).1 ∉ K ∧ (b p).1 ∉ K := by
      simp only [U, T, mem_sdiff, mem_compl, mem_filter, not_and, not_or] at hp
      exact ⟨hp.1, hp.2 hp.1⟩
    have hn : l.1 ∉ K := by
      simp only [mem_insert, mem_singleton] at hli
      rcases hli with rfl|rfl
      · exact (free i hi).2.1
      exact (free i hi).2.2
    refine ⟨ht_le, i, hi, j, hj, hij, he, hnd, fun x hx => ?_⟩
    have hsat : ∃ x', Fits G (insert i (insert j S))
        (Function.update (Function.update y i (γ i)) j (γ j + 1)) x' :=
      ⟨x, fun p _ => congrFun hx p⟩
    have hstep : CherryStep G a b c γ K S y (insert l.1 K) (insert i (insert j S))
        (Function.update (Function.update y i (γ i)) j (γ j + 1)) :=
      ⟨i, hi, j, hj, l, hij, he, hli, hlj, rfl, rfl, rfl, hsat⟩
    have hnew : insert l.1 K ∈ D :=
      mem_filter.mpr ⟨mem_univ _, k + 1, _, _, K, S, y, hreach, hstep⟩
    have := hmax _ hnew
    rw [card_insert_of_notMem hn] at this
    omega
  · right
    have hK : K.card ≤ m := by simpa using card_le_univ K
    refine ⟨ht_le, ?_, fun i hi j hj hij he => by_contra fun hnd => hch ⟨i, hi, j, hj, hij, he, hnd⟩⟩
    change N - 3 * m ≤ #(Sᶜ \ T)
    rw [card_sdiff_of_subset (show T ⊆ Sᶜ from filter_subset _ _), card_compl, Fintype.card_fin]
    omega

theorem cherry_matching_reachable_of_disjoint (G : Printer m N) (a b : Fin N → Lit m)
    (c : Fin N → Fin m) (γ : Dial N)
    (hdisj : ∀ i j : Fin N, i ≠ j → c i = c j →
      Disjoint ({a i, b i} : Finset _) {a j, b j})
    {k K S y} (hreach : CherryReachable G a b c γ k K S y) :
    k = 0 ∧ K = ∅ ∧ S = ∅ ∧ y = 0 ∧
      (Sᶜ.filter fun i => (a i).1 ∈ K ∨ (b i).1 ∈ K) = ∅ ∧
      (Sᶜ \ (Sᶜ.filter fun i => (a i).1 ∈ K ∨ (b i).1 ∈ K)) = univ := by
  cases k with
  | zero =>
      rcases hreach with ⟨rfl, rfl, rfl⟩
      simp
  | succ k =>
      rcases hreach with ⟨_, _, _, _, i, _, j, _, l, hij, he, hli, hlj, _⟩
      exact (Finset.disjoint_left.mp (hdisj i j hij he) hli hlj).elim
end Peeling

section Trace
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

private theorem dot_sq {X : Type} [Fintype X] (x y : X → ℤ) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa only [dotProduct,← sq] using sum_mul_sq_le_sq_mul_sq univ x y

private theorem dot_nn {X : Type} [Fintype X] (x : X → ℤ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq I] in
private theorem gram_dot {X : Type} [Fintype X] (B : Matrix I X ℤ) (x y : I → ℤ) :
    x ⬝ᵥ (B*Bᵀ) *ᵥ y = (x ᵥ* B) ⬝ᵥ (y ᵥ* B) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]

omit [DecidableEq I] in
private theorem gram_trace {X : Type} [Fintype X] (B : Matrix I X ℤ) (x : I → ℤ) :
    x ⬝ᵥ (B*Bᵀ) *ᵥ x ≤ (x ⬝ᵥ x) * (B*Bᵀ).trace := by
  rw [gram_dot,Matrix.trace_mul_comm,Matrix.trace,mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [Matrix.vecMul,Matrix.diag_apply,Matrix.mul_apply, Matrix.transpose_apply,sq,
    dotProduct] using dot_sq x (fun i => B i j)

private theorem gram_power (M : Matrix I J ℤ) (q : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (B : Matrix I X ℤ), (M*Mᵀ)^q = B*Bᵀ := by
  let A := M*Mᵀ
  have he : Aᵀ = A := by simp [A]
  rcases Nat.even_or_odd q with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact ⟨I, inferInstance, A^k, by rw [Matrix.transpose_pow,he,pow_add]⟩
  · refine ⟨J, inferInstance, A^k*M, ?_⟩
    change A^(2*k+1) = _
    rw [Matrix.transpose_mul,Matrix.transpose_pow,he,two_mul,pow_succ,pow_add]
    rw [Matrix.mul_assoc (A^k) M, ← Matrix.mul_assoc M Mᵀ,show M*Mᵀ = A from rfl,
      mul_assoc, ← pow_succ, ← pow_succ']

private theorem moment_ratio (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i)
    (hc : ∀ i, f (i+1)^2 ≤ f i * f (i+2)) (n : ℕ) :
    f 1 * f n ≤ f 0 * f (n+1) := by
  induction n with
  | zero => exact (mul_comm _ _).le
  | succ n ih =>
    by_cases h : f (n+1) = 0
    · rw [h,mul_zero]; exact mul_nonneg (hf _) (hf _)
    have hp : 0 < f n := pos_of_mul_pos_left
      ((sq_pos_of_ne_zero h).trans_le (hc n)) (hf _)
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = f 1 * f n * f (n+1) := by ring
      _ ≤ f 0 * f (n+1) * f (n+1) := mul_le_mul_of_nonneg_right ih (hf _)
      _ = f 0 * f (n+1)^2 := by ring
      _ ≤ f 0 * (f n * f (n+2)) := mul_le_mul_of_nonneg_left (hc n) (hf _)
      _ = _ := by ring

private theorem moment_power (f : ℕ → ℤ) (hf : ∀ i, 0 ≤ f i)
    (hc : ∀ i, f (i+1)^2 ≤ f i * f (i+2)) (n : ℕ) :
    f 1 ^ (n+1) ≤ f 0 ^ n * f (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),pow_succ (f 0) n]
    apply (mul_le_mul_of_nonneg_right ih (hf _)).trans
    rw [mul_assoc,mul_comm (f (n+1)),mul_assoc]
    exact mul_le_mul_of_nonneg_left (moment_ratio f hf hc (n+1)) (pow_nonneg (hf _) _)

theorem andXor_pureZ_trace_soundness (M : Matrix I J ℤ) (u : I → ℤ) (v : J → ℤ)
    {q : ℕ} (hq : 1 ≤ q) :
    (u ⬝ᵥ M *ᵥ v)^(2*q) ≤ (u ⬝ᵥ u)^q * (v ⬝ᵥ v)^q * ((M*Mᵀ)^q).trace := by
  let A := M*Mᵀ
  let f (i : ℕ) := u ⬝ᵥ (A^i) *ᵥ u
  have hf (i) : 0 ≤ f i := by
    obtain ⟨X,hX,B,h⟩ := gram_power M i
    change 0 ≤ u ⬝ᵥ ((M*Mᵀ)^i) *ᵥ u
    rw [h,gram_dot]
    exact dot_nn _
  have hc (i) : f (i+1)^2 ≤ f i * f (i+2) := by
    have ht : Aᵀ = A := by simp [A]
    have hs (y) : (A *ᵥ u) ⬝ᵥ y = u ⬝ᵥ A *ᵥ y := by
      rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,ht]
    obtain ⟨X,hX,B,h⟩ := gram_power M i
    change A^i = B*Bᵀ at h
    have hh := dot_sq (u ᵥ* B) ((A *ᵥ u) ᵥ* B)
    rw [← gram_dot,← gram_dot,← gram_dot,← h,hs,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      ← pow_succ,← pow_succ'] at hh
    exact hh
  have h0 : f 0 = u ⬝ᵥ u := by simp [f]
  have h1 : (u ⬝ᵥ M *ᵥ v)^2 ≤ f 1 * (v ⬝ᵥ v) := by
    unfold f A
    rw [pow_one,gram_dot,Matrix.dotProduct_mulVec]
    exact dot_sq _ _
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have ht : f (n+1) ≤ (u ⬝ᵥ u) * ((M*Mᵀ)^(n+1)).trace := by
    obtain ⟨X,hX,B,h⟩ := gram_power M (n+1)
    unfold f A
    rw [h]
    exact gram_trace B u
  have hh := moment_power f hf hc n
  rw [h0] at hh
  have hu := dot_nn u
  have hv := dot_nn v
  rw [pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h1 (n+1)).trans
  rw [mul_pow,mul_right_comm _ ((v ⬝ᵥ v)^(n+1))]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hv _)
  apply hh.trans
  rw [pow_succ (u ⬝ᵥ u),mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg hu _)
end Trace

section Walks
variable {X C Ω : Type} {n q D : ℕ}

/-- Each block is named by its first index. -/
def partitionsGE2 (n : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter fun p => ∀ i, p i ≤ i ∧ p (p i) = p i ∧ ∃ j, j ≠ i ∧ p j = p i

private theorem blocks_le {p : Fin (2*q) → Fin (2*q)} (hp : p ∈ partitionsGE2 (2*q)) :
    (univ.image p).card ≤ q := by
  have hh (b) (hb : b ∈ univ.image p) : 2 ≤ #{i | p i = b} := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨j,hj,he⟩ := ((mem_filter.mp hp).2 i).2.2
    by_contra! h
    exact hj (card_le_one.mp (by omega : #{k | p k = p i} ≤ 1) j (by simp [he]) i (by simp))
  have he := sum_le_sum hh
  rw [sum_const,smul_eq_mul, ← card_eq_sum_card_fiberwise
    (show Set.MapsTo p ↑(univ : Finset (Fin (2*q))) ↑(univ.image p) from fun i hi => mem_image_of_mem p hi),
    card_univ,Fintype.card_fin] at he
  omega

variable [DecidableEq C]

private def first (w : Fin n → C) (i : Fin n) :=
  ({j | w j = w i} : Finset _).min' ⟨i,by simp⟩

private theorem first_spec (w : Fin n → C) (i : Fin n) :
    first w i ≤ i ∧ w (first w i) = w i :=
  ⟨min'_le _ i (by simp), (mem_filter.mp (min'_mem ({j | w j = w i} : Finset _) ⟨i,by simp⟩)).2⟩

private theorem same_first (w : Fin n → C) (i j : Fin n) (h : w i = w j) :
    first w i = first w j := by
  unfold first
  simp [h]

private theorem pattern_ok (w : Fin n → C) (h : ∀ i, ∃ j, j ≠ i ∧ w j = w i) :
    first w ∈ partitionsGE2 n := by
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  obtain ⟨j,hj,he⟩ := h i
  exact ⟨(first_spec w i).1,same_first w _ _ (first_spec w i).2,j,hj,same_first w _ _ he⟩

def walk (step : X → C → X) (x : X) (w : Fin n → C) : ℕ → X :=
  Nat.rec x fun i y => if hi : i < n then step y (w ⟨i,hi⟩) else x

omit [DecidableEq C] in
private theorem walk_succ (step : X → C → X) (x : X) (w : Fin n → C) (i : ℕ) :
    walk step x w (i+1) = if hi : i < n then step (walk step x w i) (w ⟨i,hi⟩) else x := rfl

omit [DecidableEq C] in
private theorem walk_cons (step : X → C → X) (x : X) (c : C) (w : Fin n → C)
    (i : ℕ) (hi : i ≤ n) :
    walk step x (Fin.cons c w : Fin (n+1) → C) (i+1) = walk step (step x c) w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk_succ, dite_eq_left (by omega),ih (by omega), walk_succ, dite_eq_left (show i < n from hi)]
    rw [show (⟨i+1,by omega⟩ : Fin (n+1)) = (⟨i,hi⟩ : Fin n).succ from rfl, Fin.cons_succ]

omit [DecidableEq C] in
private theorem walk_congr (step : X → C → X) (x : X) (u v : Fin n → C)
    (i : ℕ) (h : ∀ j : Fin n, j.val < i → u j = v j) :
    walk step x u i = walk step x v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk_succ,walk_succ,ih (fun j hj => h j (by omega))]
    split
    · rw [h _ (Nat.lt_succ_self _)]
    rfl

private theorem word_count [Fintype C] (step : X → C → X) (x : X)
    (live : X → Finset C) (slot : X → C → Fin D)
    (hs : ∀ z, Set.InjOn (slot z) ↑(live z)) (hd : 1 ≤ D)
    (p : Fin (2*q) → Fin (2*q)) (hp : p ∈ partitionsGE2 (2*q)) :
    #{w : Fin (2*q) → C | first w = p ∧ ∀ i, w i ∈ live (walk step x w i.val)} ≤ D^q := by
  let R := univ.image p
  let enc (w : Fin (2*q) → C) (i : R) := slot (walk step x w i.val.val) (w i)
  have he : Fintype.card (R → Fin D) ≤ D^q := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right hd (blocks_le hp)
  rw [← card_univ] at he
  apply le_trans _ he
  apply card_le_card_of_injOn enc (fun _ _ => mem_univ _)
  intro u hu v hv huv
  obtain ⟨pu,lu⟩ := (mem_filter.mp hu).2
  obtain ⟨pv,lv⟩ := (mem_filter.mp hv).2
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi := (mem_filter.mp hp).2 i
    have he := congrFun huv (⟨p i,mem_image_of_mem p (mem_univ _)⟩ : R)
    change slot (walk step x u (p i).val) (u (p i)) =
      slot (walk step x v (p i).val) (v (p i)) at he
    have hw := walk_congr step x u v (p i).val (fun j hj => ih j
      (lt_of_lt_of_le (show j < p i from hj) hi.1))
    rw [hw] at he
    have h0 := lu (p i)
    rw [hw] at h0
    have hh := hs _ h0 (lv _) he
    have hu' := (first_spec u i).2
    have hv' := (first_spec v i).2
    rw [pu] at hu'
    rw [pv] at hv'
    exact hu'.symm.trans (hh.trans hv')

variable [Fintype C] [Fintype X] [DecidableEq X]

def walkMatrix (step : X → C → X) (Y : Ω → C → X → ℤ) (ω : Ω) : Matrix X X ℤ :=
  fun x y => ∑ c, if step x c = y then Y ω c x else 0

def walkWeight (step : X → C → X) (Y : Ω → C → X → ℤ) (ω : Ω)
    (x : X) (w : Fin n → C) := ∏ i, Y ω (w i) (walk step x w i.val)

omit [DecidableEq C] in
private theorem expand_walk (step : X → C → X) (Y : Ω → C → X → ℤ) (ω : Ω)
    (x z : X) (n : ℕ) :
    (walkMatrix step Y ω ^ n) x z =
      ∑ w : Fin n → C, if walk step x w n = z then walkWeight step Y ω x w else 0 := by
  induction n generalizing x with
  | zero => simp [walk,walkWeight,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    simp only [walkMatrix, sum_mul,ite_mul,zero_mul]
    rw [sum_comm,← (Fin.consEquiv (fun _ : Fin (n+1) => C)).sum_comp
      (fun w => if walk step x w (n+1) = z then walkWeight step Y ω x w else 0),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
    change Y ω c x * (walkMatrix step Y ω ^ n) (step x c) z = _
    rw [ih,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Fin.consEquiv_apply,walk_cons step x c w n le_rfl]
    have he : walkWeight step Y ω x (Fin.cons c w : Fin (n+1) → C) =
        Y ω c x * walkWeight step Y ω (step x c) w := by
      unfold walkWeight
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.val_zero,Fin.cons_succ,Fin.val_succ]
      rw [show walk step x (Fin.cons c w : Fin (n+1) → C) 0 = x from rfl]
      congr 1
      exact prod_congr rfl fun i _ => by rw [walk_cons _ _ _ _ _ i.isLt.le]
    simp only [he,mul_ite,mul_zero]

variable [Fintype Ω]

/-- Mixed moments of entries vanish when one color occurs once. -/
def SingletonCancellation (Y : Ω → C → X → ℤ) (n : ℕ) :=
  ∀ (w : Fin n → C) (z : Fin n → X) (i : Fin n), (∀ j, j ≠ i → w j ≠ w i) →
    (∑ ω, ∏ j, Y ω (w j) (z j)) = 0

omit [DecidableEq C] [Fintype C] [Fintype X] [DecidableEq X] in
theorem independent_centered_cancellation (Y : Ω → C → X → ℤ)
    (hc : ∀ (c : C) (x : X) (g : Ω → ℤ),
      (∀ ω τ, (∀ d, d ≠ c → Y ω d = Y τ d) → g ω = g τ) →
      ∑ ω, Y ω c x * g ω = 0) (n : ℕ) : SingletonCancellation Y n := by
  intro w z i hi
  simp_rw [← mul_prod_erase _ _ (mem_univ i)]
  apply hc
  intro ω τ h
  exact prod_congr rfl fun j hj => congrFun (h _ (hi j (mem_erase.mp hj).1)) (z j)

omit [DecidableEq C] [Fintype C] [Fintype X] [DecidableEq X] [Fintype Ω] in
private theorem weight_le (step : X → C → X) (Y : Ω → C → X → ℤ)
    (hy : ∀ ω c x, |Y ω c x| ≤ 1) (x : X) (w : Fin n → C) (ω : Ω) :
    walkWeight step Y ω x w ≤ 1 := by
  apply (le_abs_self _).trans
  unfold walkWeight
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hy _ _ _)

private theorem diagonal_bound (step : X → C → X) (Y : Ω → C → X → ℤ)
    (live : X → Finset C) (slot : X → C → Fin D)
    (hs : ∀ z, Set.InjOn (slot z) ↑(live z)) (hd : 1 ≤ D)
    (hy : ∀ ω c x, |Y ω c x| ≤ 1) (hz : ∀ ω c x, c ∉ live x → Y ω c x = 0)
    (hc : SingletonCancellation Y (2*q)) (x : X) :
    ∑ ω, (walkMatrix step Y ω ^ (2*q)) x x ≤
      (Fintype.card Ω : ℤ) * (partitionsGE2 (2*q)).card * (D:ℤ)^q := by
  let good (w : Fin (2*q) → C) := first w ∈ partitionsGE2 (2*q) ∧
    ∀ i, w i ∈ live (walk step x w i.val)
  let T := univ.filter good
  have ht : T.card ≤ (partitionsGE2 (2*q)).card * D^q := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo (first (C := C) (n := 2*q)) (T : Set (Fin (2*q) → C))
      (partitionsGE2 (2*q) : Set (Fin (2*q) → Fin (2*q))) from
      fun w (h : w ∈ T) => (mem_filter.mp h).2.1)]
    rw [show (partitionsGE2 (2*q)).card * D^q = ∑ _ ∈ partitionsGE2 (2*q), D^q by simp]
    refine sum_le_sum fun p hp => le_trans (card_le_card ?_) (word_count step x live slot hs hd p hp)
    intro w hw
    obtain ⟨ht,hp⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _,hp,(mem_filter.mp ht).2.2⟩
  let F (w : Fin (2*q) → C) (ω : Ω) :=
    if walk step x w (2*q) = x then walkWeight step Y ω x w else 0
  have he (w) (_ : w ∈ univ) (hw : w ∉ T) : ∑ ω, F w ω = 0 := by
    unfold F
    split_ifs
    swap
    · simp
    by_cases hl : ∀ i, w i ∈ live (walk step x w i.val)
    · have h : ¬∀ i, ∃ j, j ≠ i ∧ w j = w i :=
        fun h => hw (mem_filter.mpr ⟨mem_univ _,pattern_ok w h,hl⟩)
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact hc w (fun j => walk step x w j.val) i hi
    push Not at hl
    obtain ⟨i,hi⟩ := hl
    exact sum_eq_zero fun ω _ => prod_eq_zero (mem_univ i) (hz ω _ _ hi)
  simp_rw [expand_walk]
  rw [sum_comm]
  change ∑ w, ∑ ω, F w ω ≤ _
  rw [← sum_subset (subset_univ T) he]
  calc
    _ ≤ ∑ _w ∈ T, ∑ _ω : Ω, (1:ℤ) := by
      refine sum_le_sum fun w _ => sum_le_sum fun ω _ => ?_
      unfold F
      split
      · exact weight_le step Y hy x w ω
      norm_num
    _ = (Fintype.card Ω : ℤ)*T.card := by simp [mul_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)

end Walks
section Bipartite
variable {I J C Ω : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype C] [DecidableEq C] [Fintype Ω] {q D k : ℕ}

/-- Symmetric dilation with the two vertex sets kept distinct. -/
def dilation (M : Matrix I J ℤ) : Matrix (I ⊕ J) (I ⊕ J) ℤ :=
  Matrix.fromBlocks 0 M Mᵀ 0

private theorem dilation_even (M : Matrix I J ℤ) (i j : I) (q : ℕ) :
    (dilation M ^ (2*q)) (.inl i) (.inl j) = ((M*Mᵀ)^q) i j := by
  induction q generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ q ih =>
    rw [Nat.mul_succ,pow_succ',pow_succ',pow_succ' (M*Mᵀ),Matrix.mul_apply,
      Fintype.sum_sum_type]
    simp only [dilation,Matrix.fromBlocks_apply₁₁,Matrix.zero_apply,zero_mul,sum_const_zero,
      zero_add,Matrix.fromBlocks_apply₁₂]
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.mul_apply]
    simp only [Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply,
      zero_mul,sum_const_zero,add_zero]
    exact congrArg (M i a * ·) (sum_congr rfl fun b _ => congrArg (Mᵀ a b * ·) (ih b))

/-- The left side is the sum over a uniform sample. The sample size clears the denominator.
A slot labels each incident color locally. A repeated color uses no new slot. -/
theorem matching_walk_trace_expectation_le [Nonempty Ω]
    (M : Ω → Matrix I J ℤ) (step : I ⊕ J → C → I ⊕ J)
    (Y : Ω → C → I ⊕ J → ℤ) (live : I ⊕ J → Finset C)
    (hd : 1 ≤ D) (deg : ∀ x, (live x).card ≤ D) (hk : Fintype.card I ≤ k*k)
    (hy : ∀ ω c x, |Y ω c x| ≤ 1) (hz : ∀ ω c x, c ∉ live x → Y ω c x = 0)
    (hm : ∀ ω, dilation (M ω) = walkMatrix step Y ω)
    (hc : SingletonCancellation Y (2*q)) :
    ∑ ω, ((M ω * (M ω)ᵀ)^q).trace ≤
      (Fintype.card Ω : ℤ) * (partitionsGE2 (2*q)).card * (k:ℤ)^2 * (D:ℤ)^q := by
  classical
  have hs (x) : ∃ f : C → Fin D, Set.InjOn f ↑(live x) := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (live x) ≤ Fintype.card (Fin D) by simpa using deg x)
    refine ⟨fun c => if h : c ∈ live x then e ⟨c,h⟩ else ⟨0,hd⟩,fun a ha b hb he => ?_⟩
    have ha' : a ∈ live x := ha
    have hb' : b ∈ live x := hb
    simp only [dite_eq_left ha',dite_eq_left hb'] at he
    exact congrArg Subtype.val (e.injective he)
  choose slot hs using hs
  simp only [Matrix.trace,Matrix.diag_apply,← dilation_even,hm]
  rw [sum_comm]
  apply le_trans (sum_le_sum fun i _ => diagonal_bound step Y live slot hs hd hy hz hc (.inl i))
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hk' : (Fintype.card I : ℤ) ≤ (k:ℤ)^2 := by rw [sq]; exact_mod_cast hk
  apply (mul_le_mul_of_nonneg_right hk' (by positivity)).trans
  exact le_of_eq (by ring)
end Bipartite

section Certificate
variable {I J C E : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype C] [DecidableEq E]

/-- Ordered distinct edges. The extra diagonal-pair rows and columns are zero on matchings. -/
def pairedMatrix (B : C → Finset E) (l : E → I) (r : E → J) (σ : E → ℤ) :
    Matrix (I × I) (J × J) ℤ :=
  ∑ c, ∑ e ∈ B c, ∑ d ∈ (B c).erase e,
    Matrix.single (l e,l d) (r e,r d) (σ e * σ d)

def pairVec (x : I → ℤ) (i : I × I) := x i.1 * x i.2

private theorem single_bilinear (i : I) (j : J) (s : ℤ) (u : I → ℤ) (v : J → ℤ) :
    u ⬝ᵥ Matrix.single i j s *ᵥ v = u i * (s * v j) := by
  rw [Matrix.single_mulVec]
  exact dotProduct_single u _ _

theorem paired_identity (B : C → Finset E) (l : E → I) (r : E → J) (σ : E → ℤ)
    (u : I → ℤ) (v : J → ℤ) :
    let a (e) := σ e * (u (l e) * v (r e))
    pairVec u ⬝ᵥ pairedMatrix B l r σ *ᵥ pairVec v =
      ∑ c, ((∑ e ∈ B c, a e)^2 - ∑ e ∈ B c, a e ^ 2) := by
  intro a
  simp only [pairedMatrix,Matrix.sum_mulVec,dotProduct_sum,single_bilinear]
  refine sum_congr rfl fun c _ => ?_
  rw [eq_sub_iff_add_eq, ← sum_add_distrib,sq,sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [mul_sum, ← sum_erase_add _ _ he]
  refine congrArg₂ (· + ·) (sum_congr rfl fun d _ => ?_) (sq _)
  simp only [a,pairVec]
  ring

def traceMargin (B : C → Finset E) (σ : E → ℤ) :=
  ∑ c, (((B c).card : ℤ)^2 - 2*(∑ e ∈ B c, σ e)^2 - 8*(B c).card)

omit [DecidableEq E] in
private theorem local_cost (T : Finset E) (σ w : E → ℤ) (s : ℤ)
    (hw : ∀ e, w e = 0 ∨ w e = 1) (hσ : ∀ e, σ e ^ 2 = 1)
    (hs : s^2 = 1) (hf : ∀ e ∈ T, 2*w e - 1 = s*σ e) :
    (T.card:ℤ)^2 - 2*(∑ e ∈ T, σ e)^2 - 8*T.card ≤
      8*((∑ e ∈ T, σ e * w e)^2 - ∑ e ∈ T, (σ e * w e)^2) := by
  have h : 2*(∑ e ∈ T, σ e*w e) - ∑ e ∈ T, σ e = s*T.card := by
    rw [mul_sum, ← sum_sub_distrib]
    trans ∑ _e ∈ T, s
    · refine sum_congr rfl fun e he => ?_
      rw [show 2*(σ e*w e) - σ e = (2*w e-1)*σ e by ring,hf e he,mul_assoc,
        ← sq,hσ,mul_one]
    simp [mul_comm]
  have hu : (∑ e ∈ T, (σ e*w e)^2) ≤ T.card := by
    apply le_trans (b := ∑ _e ∈ T, (1:ℤ))
    · refine sum_le_sum fun e _ => ?_
      rw [mul_pow,hσ]
      rcases hw e with h0|h0 <;> norm_num [h0]
    simp
  have he := congrArg (fun x : ℤ => x^2) h
  rw [mul_pow s,hs,one_mul] at he
  nlinarith [sq_nonneg (2*(∑ e ∈ T, σ e*w e) + ∑ e ∈ T, σ e)]

omit [DecidableEq I] in
private theorem pair_size (u : I → ℤ) (hu : ∀ i, u i = 0 ∨ u i = 1) :
    (pairVec u ⬝ᵥ pairVec u) ≤ (Fintype.card I : ℤ)^2 := by
  apply le_trans (b := ∑ _i : I × I, (1:ℤ))
  · refine sum_le_sum fun i _ => ?_
    rcases hu i.1 with h|h <;> rcases hu i.2 with g|g <;> simp [pairVec,h,g]
  simp [sq]

/-- The trace test rules out all binary literal evaluations and all bucket signs. -/
theorem andXor_trace_certificate (B : C → Finset E) (l : E → I) (r : E → J)
    (σ : E → ℤ) (hσ : ∀ e, σ e^2 = 1) {q : ℕ} (hq : 1 ≤ q)
    (hp : 0 < traceMargin B σ)
    (ht : let M := pairedMatrix B l r σ
          8^(2*q) * (((Fintype.card I : ℤ)^2)^q * ((Fintype.card J : ℤ)^2)^q *
            ((M*Mᵀ)^q).trace) < traceMargin B σ ^ (2*q)) :
    ¬∃ (u : I → ℤ) (v : J → ℤ) (s : C → ℤ), (∀ i, u i = 0 ∨ u i = 1) ∧
      (∀ j, v j = 0 ∨ v j = 1) ∧ (∀ c, s c ^ 2 = 1) ∧
      ∀ c, ∀ e ∈ B c, 2*(u (l e)*v (r e))-1 = s c * σ e := by
  rintro ⟨u,v,s,hu,hv,hs,hf⟩
  let M := pairedMatrix B l r σ
  have h : traceMargin B σ ≤ 8*(pairVec u ⬝ᵥ M *ᵥ pairVec v) := by
    unfold M
    rw [paired_identity]
    dsimp only
    rw [mul_sum]
    refine sum_le_sum fun c _ => local_cost (B c) σ (fun e => u (l e)*v (r e)) (s c) ?_ hσ
      (hs c) (hf c)
    intro e
    rcases hu (l e) with h|h <;> simp [h,hv]
  have hn : 0 ≤ ((M*Mᵀ)^q).trace := by
    obtain ⟨X,hX,A,ha⟩ := gram_power M q
    rw [ha,Matrix.trace]
    exact sum_nonneg fun i _ => dot_nn (fun j => A i j)
  apply ht.not_ge
  apply (pow_le_pow_left₀ hp.le h (2*q)).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (andXor_pureZ_trace_soundness M (pairVec u) (pairVec v) hq).trans
  apply mul_le_mul_of_nonneg_right _ hn
  exact mul_le_mul (pow_le_pow_left₀ (dot_nn _) (pair_size u hu) q)
    (pow_le_pow_left₀ (dot_nn _) (pair_size v hv) q) (pow_nonneg (dot_nn _) _) (by positivity)
end Certificate
end
end RhoFloor.Track60
