module

public import B2FourNFloor.FairPrimitives

/-!
# Multi-Constant Substitution, Collision Wrapper, Normalization, and Head-AR Promotion (`B2FourNFloor.Normalization`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

namespace FairState

/-! ### 2.5 Multi-Constant Substitution, Collision Wrapper, Normalization, & Head-AR Promotion -/

/-- Extract the output wire ID as an `Option ℕ` (`none` if `outWire` is constant). -/
def outIdOf {n : ℕ} (S : FairState n) : Option ℕ :=
  match S.outWire with
  | .const _ => none
  | .wire w => some w

theorem z2_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 :=
  (z2_eq_zero_or_one a).resolve_right h

theorem isLinearB2Op_spec (op : B2Op) (h : isLinearB2Op op = true) :
    ∃ cop : Bool, ∀ a b, op a b = xor cop (xor a b) := by
  refine ⟨op false false, fun a b => ?_⟩
  unfold isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    cases a <;> cases b <;> simp_all

theorem finset_sum_sdiff_add_inter {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s t : Finset α) (f : α → β) :
    (∑ x ∈ s \ t, f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x := by
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

theorem mem_acycReadSet_iff_exists {r : ℕ} {gs : List AcycGate} :
    r ∈ acycReadSet gs ↔ ∃ g ∈ gs, r ∈ awireSet g.left ∨ r ∈ awireSet g.right := by
  induction gs with
  | nil => simp [acycReadSet]
  | cons a b ih =>
      simp only [acycReadSet, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Substitute every `u ∈ K` to `c u` simultaneously in an `AffEq`. -/
def substAffEqConstSet (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) : AffEq :=
  ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩

theorem substAffEqConstSet_vars_subset (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) :
    (substAffEqConstSet K c e).vars ⊆ e.vars \ K := Finset.Subset.rfl

theorem substAffEqConstSet_card_le (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) :
    (substAffEqConstSet K c e).vars.card ≤ e.vars.card :=
  Finset.card_le_card Finset.sdiff_subset

theorem substAffEqConstSet_eval (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq e (fun x => if x ∈ K then c x else val x) =
      evalAffEq (substAffEqConstSet K c e) val + ∑ u ∈ e.vars ∩ K, c u := by
  unfold evalAffEq substAffEqConstSet
  rw [← finset_sum_sdiff_add_inter e.vars K (fun x => if x ∈ K then c x else val x)]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp [(Finset.mem_sdiff.mp hx).2]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp [(Finset.mem_inter.mp hx).2]

theorem substAffEqConstSet_sat (K : Finset ℕ) (c : ℕ → ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq (substAffEqConstSet K c e) val = (substAffEqConstSet K c e).rhs ↔
      evalAffEq e (fun x => if x ∈ K then c x else val x) = e.rhs := by
  rw [substAffEqConstSet_eval]
  dsimp only [substAffEqConstSet]
  constructor
  · intro h; rw [h]
    calc e.rhs + ∑ u ∈ e.vars ∩ K, c u + ∑ u ∈ e.vars ∩ K, c u
        = e.rhs + ((∑ u ∈ e.vars ∩ K, c u) + ∑ u ∈ e.vars ∩ K, c u) := by abel
      _ = e.rhs := by simp [z2_add_self]
  · intro h
    have h1 := congrArg (· + ∑ u ∈ e.vars ∩ K, c u) h
    have h2 : evalAffEq ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩ val +
        ∑ u ∈ e.vars ∩ K, c u + ∑ u ∈ e.vars ∩ K, c u =
        evalAffEq ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩ val := by
      calc _ = evalAffEq ⟨e.vars \ K, e.rhs + ∑ u ∈ e.vars ∩ K, c u⟩ val +
            ((∑ u ∈ e.vars ∩ K, c u) + ∑ u ∈ e.vars ∩ K, c u) := by abel
        _ = _ := by simp [z2_add_self]
    exact h2.symm.trans h1

/-- Environment mapping every wire `w ∈ K` to `.const (z2ToBool (c w))` and all others to `.lit w false`. -/
def constSetEnv (K : Finset ℕ) (c : ℕ → ZMod 2) : ℕ → SymVal :=
  fun w => if w ∈ K then .const (z2ToBool (c w)) else .lit w false

/-- **Simultaneous Multi-Constant Substitution (`applySubstConstSet`):**
Fixes all parameters `u ∈ K ⊆ S.params` to `c u` in ONE single `simplifyAcyc` pass!
Powers `DK-1`, `DK-2`, and `Case 5 (k = 1, 2)` via `simplifyAcyc_collision`! -/
def applySubstConstSet {n : ℕ} (S : FairState n) (K : Finset ℕ) (hK : K ⊆ S.params)
    (c : ℕ → ZMod 2) (pairs' : List PairEntry) (hp' : PairsValid (S.params \ K) pairs') :
    FairState n :=
  have hK_na : Disjoint K S.auxs := Finset.disjoint_of_subset_left hK S.hDisjPA
  have hunion : S.params \ K ∪ S.auxs = (S.params ∪ S.auxs) \ K := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hp, hnK⟩ | ha)
      · exact ⟨Or.inl hp, hnK⟩
      · exact ⟨Or.inr ha, fun hxK => Finset.disjoint_left.mp hK_na hxK ha⟩
    · rintro ⟨hp | ha, hnK⟩
      · exact Or.inl ⟨hp, hnK⟩
      · exact Or.inr ha
  let env := constSetEnv K c
  have henv : EnvMapsTo (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K) env := by
    intro w hw u neg hwu
    by_cases hwK : w ∈ K
    · simp [env, constSetEnv, hwK] at hwu
    · simp only [env, constSetEnv, hwK, ite_false] at hwu
      injection hwu with hu _; subst hu
      exact Finset.mem_sdiff.mpr ⟨hw, hwK⟩
  have hdisj_acyc : ∀ g ∈ S.acyc, g.id ∉ (S.params ∪ S.auxs) \ K :=
    fun g hg hm => acycValid_not_mem_rest_id S.hAcyc (Finset.mem_sdiff.mp hm).1 g hg rfl
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := simplifyAcyc_valid_and_env (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K)
    env S.acyc S.hAcyc henv hdisj_acyc
  { params := S.params \ K
    auxs := S.auxs
    pairs := pairs'
    eqs := S.eqs.map (substAffEqConstSet K c)
    acyc := acycRes.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst + ∑ u ∈ K, c u • S.phiCol u
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_of_subset_left Finset.sdiff_subset S.hDisjPA
    hPairs := hp'
    hEqs :=
      { hlen := by simp [S.hEqs.hlen]
        hsub := by
          intro e' he' x hx
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          rw [hunion]
          rcases Finset.mem_sdiff.mp hx with ⟨hxe, hxnK⟩
          exact Finset.mem_sdiff.mpr ⟨S.hEqs.hsub e he hxe, hxnK⟩
        hwt := by
          intro e' he'
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          exact (substAffEqConstSet_card_le K c e).trans (S.hEqs.hwt e he)
        hFair := by
          intro val hpar heqs0 w hw
          let val' : ℕ → ZMod 2 := fun x => if x ∈ K then 0 else val x
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            by_cases hxK : x ∈ K
            · simp [val', hxK]
            · simp [val', hxK, hpar x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            have h1 := substAffEqConstSet_eval K (fun _ => 0) e val
            have h0 := heqs0 (substAffEqConstSet K c e) (List.mem_map.mpr ⟨e, he, rfl⟩)
            have hsame : evalAffEq (substAffEqConstSet K (fun _ => 0) e) val =
                evalAffEq (substAffEqConstSet K c e) val := rfl
            have hsum0 : (∑ u ∈ e.vars ∩ K, (0 : ZMod 2)) = 0 := Finset.sum_const_zero
            rw [h1, hsum0, add_zero, hsame, h0]
          have h0 := S.hEqs.hFair val' hpar' heqs' w hw
          have hwnK : w ∉ K := fun hm => Finset.disjoint_left.mp hK_na hm hw
          simpa [val', hwnK] using h0 }
    hAcyc := hunion.symm ▸ hac.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hw
      | lit x neg =>
          simp only [hres] at hw; injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire y =>
              simp only [how, resolveAWire] at hres
              rw [hunion]; exact hac.2.1 y (S.hOut y how) x neg hres
    hPhiInj := by
      intro u' hsum w hw
      let u_ext : ℕ → ZMod 2 := fun x => if x ∈ K then 0 else u' x
      have hsum_ext : (∑ x ∈ S.params, u_ext x • S.phiCol x) = 0 := by
        rw [← finset_sum_sdiff_add_inter S.params K (fun x => u_ext x • S.phiCol x)]
        have h1 : (∑ x ∈ S.params \ K, u_ext x • S.phiCol x) = ∑ x ∈ S.params \ K, u' x • S.phiCol x :=
          Finset.sum_congr rfl fun x hx => by simp [u_ext, (Finset.mem_sdiff.mp hx).2]
        have h2 : (∑ x ∈ S.params ∩ K, u_ext x • S.phiCol x) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [u_ext, (Finset.mem_inter.mp hx).2]
        rw [h1, h2, add_zero]; exact hsum
      have h0 := S.hPhiInj u_ext hsum_ext w (Finset.mem_sdiff.mp hw).1
      simpa [u_ext, (Finset.mem_sdiff.mp hw).2] using h0 }

theorem applySubstConstSet_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (K : Finset ℕ) (hK : K ⊆ S.params)
    (c : ℕ → ZMod 2) (pairs' : List PairEntry) (hp' : PairsValid (S.params \ K) pairs')
    (hpair_emb : ∀ u', inPairZeroSet pairs' u' →
      inPairZeroSet S.pairs (fun x => if x ∈ K then c x else u' x)) :
    let S' := S.applySubstConstSet K hK c pairs' hp'
    S'.Computes f ∧ S'.eqs.length = S.eqs.length ∧
    S'.params.card + K.card = S.params.card ∧
    (∀ w ∈ S'.params, S'.wireUsed w → S.wireUsed w) := by
  let S' := S.applySubstConstSet K hK c pairs' hp'
  have hK_na : Disjoint K S.auxs := Finset.disjoint_of_subset_left hK S.hDisjPA
  have hcard : S'.params.card + K.card = S.params.card := by
    change (S.params \ K).card + K.card = S.params.card
    exact Finset.card_sdiff_add_card_eq_card hK
  refine ⟨?_, by simp [applySubstConstSet], hcard, ?_⟩
  · intro u' hu'
    let u_orig : ℕ → ZMod 2 := fun x => if x ∈ K then c x else u' x
    have hphi : S'.phiMap u' = S.phiMap u_orig := by
      unfold phiMap; dsimp only [S', applySubstConstSet]
      rw [← finset_sum_sdiff_add_inter S.params K (fun x => u_orig x • S.phiCol x)]
      have h1 : (∑ x ∈ S.params \ K, u_orig x • S.phiCol x) = ∑ x ∈ S.params \ K, u' x • S.phiCol x :=
        Finset.sum_congr rfl fun x hx => by simp [u_orig, (Finset.mem_sdiff.mp hx).2]
      have h2 : (∑ x ∈ S.params ∩ K, u_orig x • S.phiCol x) = ∑ x ∈ K, c x • S.phiCol x := by
        rw [Finset.inter_eq_right.mpr hK]
        exact Finset.sum_congr rfl fun x hx => by simp [u_orig, hx]
      rw [h1, h2]; abel
    rw [hphi, ← hcomp u_orig (hpair_emb u' hu')]
    let valNew := solAuxVal S'.hDisjPA S'.hEqs u'
    let valExt : ℕ → ZMod 2 := fun x => if x ∈ K then c x else valNew x
    have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u_orig x := by
      refine solAuxVal_unique S.hDisjPA S.hEqs u_orig valExt ?_ ?_
      · intro x hx
        by_cases hxK : x ∈ K
        · simp [valExt, u_orig, hxK]
        · simp [valExt, u_orig, hxK, valNew,
            solAuxVal_param S'.hDisjPA S'.hEqs u' (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)]
      · intro e he
        exact (substAffEqConstSet_sat K c e valNew).mp
          (solAuxVal_eq S'.hDisjPA S'.hEqs u' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have henv : EnvMapsTo (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K) (constSetEnv K c) := by
      intro w hw u neg hwu
      by_cases hwK : w ∈ K
      · simp [constSetEnv, hwK] at hwu
      · simp only [constSetEnv, hwK, ite_false] at hwu
        injection hwu with hu _; subst hu
        exact Finset.mem_sdiff.mpr ⟨hw, hwK⟩
    have hdisj_acyc : ∀ g ∈ S.acyc, g.id ∉ (S.params ∪ S.auxs) \ K :=
      fun g hg hm => acycValid_not_mem_rest_id S.hAcyc (Finset.mem_sdiff.mp hm).1 g hg rfl
    have hagree : ∀ w ∈ S.params ∪ S.auxs,
        z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig w) =
          (constSetEnv K c w).eval (fun x => z2ToBool (valNew x)) := by
      intro w hw
      rw [← hsol_ext w hw]
      by_cases hwK : w ∈ K
      · simp [valExt, constSetEnv, hwK, SymVal.eval]
      · simp [valExt, constSetEnv, hwK, SymVal.eval]
    have hsnd := simplifyAcyc_sound (S.params ∪ S.auxs) ((S.params ∪ S.auxs) \ K)
      (constSetEnv K c) S.acyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x))
      (fun x => z2ToBool (valNew x)) S.hAcyc henv hdisj_acyc hagree
    show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) S'.acyc) S'.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x)) S.acyc) S.outWire)
    change xor (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).2
      (evalAWire (evalAcyc (fun x => z2ToBool (valNew x))
        (simplifyAcyc (constSetEnv K c) S.acyc).1)
        (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).1) = _
    rw [mapOutByEnv_eval]
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x => exact (hsnd x (S.hOut x how)).symm
  · intro w hw hwused
    have hwp : w ∈ S.params := (Finset.mem_sdiff.mp hw).1
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact Or.inl ⟨e, he, (Finset.mem_sdiff.mp hwe').1⟩
    · have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := constSetEnv K c)
        (P := fun x => x ∈ S.params → S.wireUsed x) S.hAcyc
        (fun x hx y neg hxy hyp => by
          by_cases hxK : x ∈ K
          · simp [constSetEnv, hxK] at hxy
          · simp only [constSetEnv, hxK, ite_false] at hxy
            injection hxy with hy _; subst hy; exact Or.inr (Or.inl hx))
        (fun g hg y neg hgy hyp => by
          have hne : g.id ∉ K := fun hm => acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ (hK hm)) g hg rfl
          simp only [constSetEnv, hne, ite_false] at hgy
          injection hgy with hy _; subst hy
          exact absurd (Finset.mem_union_left _ hyp)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact h12.1 w hread (Finset.mem_union_left _ hwp) hwp
    · dsimp only [S', applySubstConstSet, mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := constSetEnv K c)
                  (P := fun z => z ∈ S.params → S.wireUsed z) S.hAcyc
                  (fun z hz y' neg' hzy hyp => by
                    by_cases hzK : z ∈ K
                    · simp [constSetEnv, hzK] at hzy
                    · simp only [constSetEnv, hzK, ite_false] at hzy
                      injection hzy with hy' _; subst hy'; exact Or.inr (Or.inl hz))
                  (fun g hg y' neg' hgy hyp => by
                    have hne : g.id ∉ K := fun hm =>
                      acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ (hK hm)) g hg rfl
                    simp only [constSetEnv, hne, ite_false] at hgy
                    injection hgy with hy' _; subst hy'
                    exact absurd (Finset.mem_union_left _ hyp)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact h12.2 x hxr w neg hres (Finset.mem_union_left _ hwp) hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxK : x ∈ K
                · simp [constSetEnv, hxK] at hres
                · simp only [constSetEnv, hxK, ite_false] at hres
                  injection hres with hy _; subst hy; exact Or.inr (Or.inr how)

/-- **Head-Collision + Unused-Partner Lemma for `applySubstConstSet`:**
When `S.acyc = g :: rest`, `AcycNoDead (outIdOf S) S.acyc`, `S.outWire ≠ .wire g.id`,
`simplifyOneGate (constSetEnv K c) g = .elim (.const c_g)`, and `S'` computes a `d`-disperser `f`
with `d ≤ S'.activeDim`:
1. Every subset `T ⊆ insert g.id K` with `T ⊆ acycReadSet rest` deletes `≥ T.card + 1` gates in `S.acyc`!
2. Any surviving wire `w ∈ S'.params` not appearing in `S.eqs`, `acycReadSet rest`, or `S.outWire`
   satisfies `¬ S'.wireUsed w`! -/
theorem applySubstConstSet_head_collision {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n)
    (K : Finset ℕ) (hK : K ⊆ S.params) (c : ℕ → ZMod 2)
    (pairs' : List PairEntry) (hp' : PairsValid (S.params \ K) pairs')
    (hcomp' : (S.applySubstConstSet K hK c pairs' hp').Computes f)
    (hd' : d ≤ (S.applySubstConstSet K hK c pairs' hp').activeDim)
    (g : AcycGate) (rest : List AcycGate) (hacyc : S.acyc = g :: rest)
    (hnd : AcycNoDead (outIdOf S) S.acyc) (hout_ne : S.outWire ≠ .wire g.id)
    (c_g : Bool) (hhead : simplifyOneGate (constSetEnv K c) g = .elim (.const c_g)) :
    let S' := S.applySubstConstSet K hK c pairs' hp'
    (∀ T : Finset ℕ, (∀ s ∈ T, s = g.id ∨ s ∈ K) → (∀ s ∈ T, s ∈ acycReadSet rest) →
      S'.acyc.length + (T.card + 1) ≤ S.acyc.length) ∧
    (∀ w ∈ S'.params, (∀ e ∈ S.eqs, w ∉ e.vars) → w ∉ acycReadSet rest →
      S.outWire ≠ .wire w → ¬ S'.wireUsed w) := by
  let S' := S.applySubstConstSet K hK c pairs' hp'
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
  have hnd_rest : AcycNoDead (outIdOf S) rest := (hacyc ▸ hnd).2
  let env1 := Function.update (constSetEnv K c) g.id (.const c_g)
  have hsimp_eq : simplifyAcyc (constSetEnv K c) S.acyc = simplifyAcyc env1 rest := by
    rw [hacyc, simplifyAcyc, hhead]
  have hfresh : ∀ g' ∈ rest, (env1 g'.id).isConst = false := by
    intro g' hg'
    have hne_g : g'.id ≠ g.id := acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
    have hni_K : g'.id ∉ K := fun hm =>
      acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hK hm))) g' hg' rfl
    simp [env1, Function.update_of_ne hne_g, constSetEnv, hni_K, SymVal.isConst]
  have hnotc : ∀ o, outIdOf S = some o → ((simplifyAcyc env1 rest).2 o).isConst = false := by
    intro o ho
    cases hco : ((simplifyAcyc env1 rest).2 o).isConst
    · rfl
    · exfalso
      have hex_b : ∃ b, (simplifyAcyc env1 rest).2 o = .const b := by
        cases hv2 : (simplifyAcyc env1 rest).2 o <;> simp_all [SymVal.isConst]
      rcases hex_b with ⟨b, hb⟩
      have how : S.outWire = .wire o := by
        cases h : S.outWire <;> simp [outIdOf, h] at ho
        subst ho; rfl
      have hsout : S'.outWire = .const (xor S.outNeg b) := by
        change (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).1 =
          .const (xor S.outNeg b)
        rw [hsimp_eq, how, mapOutByEnv, resolveAWire, hb]
      exact const_output_contradiction hf S' hcomp' hsout hd'
  constructor
  · intro T hTK hTread
    have hcol := simplifyAcyc_collision (insert g.id (S.params ∪ S.auxs)) (outIdOf S)
      env1 rest hv_rest hnd_rest hfresh hnotc
    have hTsub : T ⊆ activeConstSources env1 rest := by
      intro s hs
      refine Finset.mem_filter.mpr ⟨hTread s hs, ?_⟩
      rcases hTK s hs with rfl | hsK
      · simp [env1, SymVal.isConst]
      · by_cases hsg : s = g.id
        · subst hsg; simp [env1, SymVal.isConst]
        · simp [env1, Function.update_of_ne hsg, constSetEnv, hsK, SymVal.isConst]
    have hcard := Finset.card_le_card hTsub
    have hacyc' : S'.acyc = (simplifyAcyc env1 rest).1 := by
      change (simplifyAcyc (constSetEnv K c) S.acyc).1 = _
      rw [hsimp_eq]
    rw [hacyc', hacyc, List.length_cons]
    omega
  · intro w hw hweq hwrest hwout hwused
    have hwp : w ∈ S.params := (Finset.mem_sdiff.mp hw).1
    have hwnK : w ∉ K := (Finset.mem_sdiff.mp hw).2
    have hwg : w ≠ g.id := fun h => hv_all.1 (h ▸ Finset.mem_union_left _ hwp)
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact hweq e he (Finset.mem_sdiff.mp hwe').1
    · have hread' : w ∈ acycReadSet (simplifyAcyc env1 rest).1 := by
        change w ∈ acycReadSet (simplifyAcyc (constSetEnv K c) S.acyc).1 at hread
        rwa [hsimp_eq] at hread
      have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest) (env := env1)
        (P := fun u => u ≠ w) hv_rest
        (fun x hx u neg hxu => by
          by_cases hxg : x = g.id
          · subst hxg; simp [env1] at hxu
          · by_cases hxK : x ∈ K
            · simp [env1, Function.update_of_ne hxg, constSetEnv, hxK] at hxu
            · simp only [env1, Function.update_of_ne hxg, constSetEnv, hxK, ite_false] at hxu
              injection hxu with hu _; subst hu; intro heq; exact hwrest (heq ▸ hx))
        (fun g' hg' u neg hgu => by
          have hne_g : g'.id ≠ g.id := acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
          have hni_K : g'.id ∉ K := fun hm =>
            acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hK hm))) g' hg' rfl
          simp only [env1, Function.update_of_ne hne_g, constSetEnv, hni_K, ite_false] at hgu
          injection hgu with hu _; subst hu
          exact acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) g' hg')
      exact h12.1 w hread' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) rfl
    · change (mapOutByEnv (simplifyAcyc (constSetEnv K c) S.acyc).2 S.outWire S.outNeg).1 = .wire w at hout
      rw [hsimp_eq] at hout
      dsimp only [mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc env1 rest).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest) (env := env1)
                  (P := fun u => u ≠ w) hv_rest
                  (fun z hz u neg' hzu => by
                    by_cases hzg : z = g.id
                    · subst hzg; simp [env1] at hzu
                    · by_cases hzK : z ∈ K
                      · simp [env1, Function.update_of_ne hzg, constSetEnv, hzK] at hzu
                      · simp only [env1, Function.update_of_ne hzg, constSetEnv, hzK, ite_false] at hzu
                        injection hzu with hu _; subst hu; intro heq; exact hwrest (heq ▸ hz))
                  (fun g' hg' u neg' hgu => by
                    have hne_g : g'.id ≠ g.id := acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
                    have hni_K : g'.id ∉ K := fun hm =>
                      acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hK hm))) g' hg' rfl
                    simp only [env1, Function.update_of_ne hne_g, constSetEnv, hni_K, ite_false] at hgu
                    injection hgu with hu _; subst hu
                    exact acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) g' hg')
                exact h12.2 x hxr w neg hres (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) rfl
              · have hnot_g : ∀ g' ∈ rest, g'.id ≠ x := fun g' hg' heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_g] at hres
                by_cases hxg : x = g.id
                · exact hout_ne (hxg ▸ how)
                · by_cases hxK : x ∈ K
                  · simp [env1, Function.update_of_ne hxg, constSetEnv, hxK] at hres
                  · simp only [env1, Function.update_of_ne hxg, constSetEnv, hxK, ite_false] at hres
                    injection hres with hx' _; exact hwout (hx' ▸ how)

/-- Symmetric pair lookup: for any `u ∈ pairedSet ps`, find its index `idx`, partner `r`,
and polarities `(a, b)` together with `PairsValid` after erasing `u` (or `r`, or both)! -/
theorem findPairPartner {params : Finset ℕ} {ps : List PairEntry} (hpv : PairsValid params ps)
    {u : ℕ} (hu : u ∈ pairedSet ps) :
    ∃ (idx : Fin ps.length) (r : ℕ) (a b : ZMod 2),
      u ∈ params ∧ r ∈ params ∧ u ≠ r ∧
      u ∉ pairedSet (ps.eraseIdx idx.val) ∧
      r ∉ pairedSet (ps.eraseIdx idx.val) ∧
      PairsValid (params.erase u) (ps.eraseIdx idx.val) ∧
      PairsValid (params.erase r) (ps.eraseIdx idx.val) ∧
      PairsValid (params \ {u, r}) (ps.eraseIdx idx.val) ∧
      ((ps[idx].p = u ∧ ps[idx].r = r ∧ ps[idx].a = a ∧ ps[idx].b = b) ∨
       (ps[idx].p = r ∧ ps[idx].r = u ∧ ps[idx].a = b ∧ ps[idx].b = a)) := by
  induction ps with
  | nil => simp [pairedSet] at hu
  | cons hd tl ih =>
      rcases hpv with ⟨hp1, hr1, hne1, hpni, hrni, htl⟩
      simp only [pairedSet, Finset.mem_insert] at hu
      rcases hu with rfl | rfl | hu_tl
      · refine ⟨⟨0, Nat.succ_pos _⟩, hd.r, hd.a, hd.b, hp1, hr1, hne1, hpni, hrni,
          pairsValid_erase htl hpni, pairsValid_erase htl hrni, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        have hsub : params \ {hd.p, hd.r} = (params.erase hd.p).erase hd.r := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
        rw [hsub]
        exact pairsValid_erase (pairsValid_erase htl hpni) hrni
      · refine ⟨⟨0, Nat.succ_pos _⟩, hd.p, hd.b, hd.a, hr1, hp1, hne1.symm, hrni, hpni,
          pairsValid_erase htl hrni, pairsValid_erase htl hpni, ?_, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
        have hsub : params \ {hd.r, hd.p} = (params.erase hd.r).erase hd.p := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
        rw [hsub]
        exact pairsValid_erase (pairsValid_erase htl hrni) hpni
      · obtain ⟨idx', r, a, b, hup, hrp, hne, huni, hrni', hpu, hpr, hpur, hcase⟩ := ih htl hu_tl
        have hsub_ps : pairedSet (tl.eraseIdx idx'.val) ⊆ pairedSet tl :=
          pairedSet_eraseIdx_subset tl idx'.val
        have hr_in_tl : r ∈ pairedSet tl := by
          rcases hcase with ⟨_, hr_eq, _, _⟩ | ⟨hp_eq, _, _, _⟩
          · exact hr_eq ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx'.isLt)
          · exact hp_eq ▸ mem_pairedSet_of_mem (List.getElem_mem idx'.isLt)
        have hu_ne_hdp : u ≠ hd.p := fun h => hpni (h ▸ hu_tl)
        have hu_ne_hdr : u ≠ hd.r := fun h => hrni (h ▸ hu_tl)
        have hr_ne_hdp : r ≠ hd.p := fun h => hpni (h ▸ hr_in_tl)
        have hr_ne_hdr : r ≠ hd.r := fun h => hrni (h ▸ hr_in_tl)
        refine ⟨idx'.succ, r, a, b, hup, hrp, hne, ?_, ?_, ?_, ?_, ?_, hcase⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert, not_or]
          exact ⟨hu_ne_hdp, hu_ne_hdr, huni⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert, not_or]
          exact ⟨hr_ne_hdp, hr_ne_hdr, hrni'⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
          exact ⟨Finset.mem_erase.mpr ⟨hu_ne_hdp.symm, hp1⟩,
            Finset.mem_erase.mpr ⟨hu_ne_hdr.symm, hr1⟩,
            hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hpu⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
          exact ⟨Finset.mem_erase.mpr ⟨hr_ne_hdp.symm, hp1⟩,
            Finset.mem_erase.mpr ⟨hr_ne_hdr.symm, hr1⟩,
            hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hpr⟩
        · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
          refine ⟨Finset.mem_sdiff.mpr ⟨hp1, by simp [hu_ne_hdp.symm, hr_ne_hdp.symm]⟩,
            Finset.mem_sdiff.mpr ⟨hr1, by simp [hu_ne_hdr.symm, hr_ne_hdr.symm]⟩,
            hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hpur⟩

/-- Pair-elimination embedding: fixing `u := a` satisfies pair `idx` while leaving all other pairs
in `ps.eraseIdx idx.val` untouched! -/
theorem inPairZeroSet_eraseIdx_const {params : Finset ℕ} {ps : List PairEntry}
    (_hpv : PairsValid params ps) (idx : Fin ps.length) {u r : ℕ} {a b : ZMod 2}
    (hcase : (ps[idx].p = u ∧ ps[idx].r = r ∧ ps[idx].a = a ∧ ps[idx].b = b) ∨
             (ps[idx].p = r ∧ ps[idx].r = u ∧ ps[idx].a = b ∧ ps[idx].b = a))
    (hu_ni : u ∉ pairedSet (ps.eraseIdx idx.val))
    (u' : ℕ → ZMod 2) (hu' : inPairZeroSet (ps.eraseIdx idx.val) u') :
    inPairZeroSet ps (Function.update u' u a) := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  let jf : Fin ps.length := ⟨j, hj⟩
  by_cases hji : jf = idx
  · subst hji
    change (Function.update u' u a (ps[jf]).p + (ps[jf]).a) *
      (Function.update u' u a (ps[jf]).r + (ps[jf]).b) = 0
    rcases hcase with ⟨hp, _, ha, _⟩ | ⟨_, hr, _, hb⟩
    · rw [hp, ha, Function.update_self, z2_add_self, zero_mul]
    · rw [hr, hb, Function.update_self, z2_add_self, mul_zero]
  · have hmem : ps[jf] ∈ ps.eraseIdx idx.val := (mem_eraseIdx_iff_exists_ne idx).mpr ⟨jf, hji, rfl⟩
    have hnp : (ps[jf]).p ≠ u := fun h => hu_ni (h ▸ mem_pairedSet_of_mem hmem)
    have hnr : (ps[jf]).r ≠ u := fun h => hu_ni (h ▸ mem_pairedSet_r_of_mem hmem)
    change (Function.update u' u a (ps[jf]).p + (ps[jf]).a) *
      (Function.update u' u a (ps[jf]).r + (ps[jf]).b) = 0
    rw [Function.update_of_ne hnp, Function.update_of_ne hnr]
    exact hu' (ps[jf]) hmem

/-- **All-16 `B2Op` Pair-Collapse Lemma (Case 2, `H ∈ acyc`):**
For ANY 2-input Boolean gate `op` and ANY polarity bits `a, b : Bool`, at least one of:
1. fixing `x := a`,
2. fixing `y := b`, or
3. setting `x := y ^^ (a ^^ b ^^ true)` (`PFXor`)
collapses `op x y` to a CONSTANT independent of the remaining variable! -/
theorem b2Op_pair_collapse (op : B2Op) (a b : Bool) :
    (∀ y, op a y = op a false) ∨
    (∀ x, op x b = op false b) ∨
    (∀ y, op (xor y (xor a (xor b true))) y = op (xor a (xor b true)) false) := by
  have h1 : ∀ (f00 f01 f10 f11 a b : Bool),
      (∀ y, (match a, y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
            (match a, false with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)) ∨
      (∀ x, (match x, b with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
            (match false, b with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)) ∨
      (∀ y, (match xor y (xor a (xor b true)), y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
            (match xor a (xor b true), false with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11)) := by
    decide
  have hspec := h1 (op false false) (op false true) (op true false) (op true true) a b
  have hm : ∀ x y, (match x, y with
      | false, false => op false false | false, true => op false true
      | true, false => op true false | true, true => op true true) = op x y := by
    intro x y; cases x <;> cases y <;> rfl
  rcases hspec with h | h | h
  · exact Or.inl fun y => by simpa only [hm] using h y
  · exact Or.inr (Or.inl fun x => by simpa only [hm] using h x)
  · exact Or.inr (Or.inr fun y => by simpa only [hm] using h y)

/-- **Clean Case-2 `H ∈ acyc` Elimination Lemma:**
Assuming `AcycValid avail gs` and `∀ g ∈ gs, env g.id = .lit g.id false`, when `H ∈ gs` has both
inputs in `avail`, `simplifyOneGate env H = .elim (.const c_H)`, no other gate in `gs` reads
`r ∈ avail`, and no wire `w ≠ r` in `acycReadSet gs` maps to `.lit r _`:
then `simplifyAcyc env gs` deletes `≥ 1` gate, `r ∉ acycReadSet (simplifyAcyc env gs).1`, and
no wire `w ≠ r` in `acycReadSet gs ∪ ids(gs)` maps to `.lit r _` in the final env. -/
theorem simplifyAcyc_elim_const_gate_clean {avail : Finset ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (env : ℕ → SymVal) (H : AcycGate) (hH : H ∈ gs)
    (hH_l : ∀ x, H.left = .wire x → x ∈ avail) (hH_r : ∀ x, H.right = .wire x → x ∈ avail)
    (r : ℕ) (hr_av : r ∈ avail)
    (hbefore_id : ∀ g ∈ gs, env g.id = .lit g.id false)
    (hother_no_r : ∀ g ∈ gs, g ≠ H → r ∉ awireSet g.left ∧ r ∉ awireSet g.right)
    (hother_no_r_env : ∀ w ∈ acycReadSet gs, w ≠ r → ∀ neg, env w ≠ .lit r neg)
    (hH_const : ∃ c_H, simplifyOneGate env H = .elim (.const c_H)) :
    (simplifyAcyc env gs).1.length + 1 ≤ gs.length ∧
    r ∉ acycReadSet (simplifyAcyc env gs).1 ∧
    (∀ w ∈ acycReadSet gs ∪ (gs.map AcycGate.id).toFinset, w ≠ r → ∀ neg, (simplifyAcyc env gs).2 w ≠ .lit r neg) := by
  induction gs generalizing avail env with
  | nil => cases hH
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      rcases List.mem_cons.mp hH with hHg | hH_rest
      · subst H
        rcases hH_const with ⟨c_H, hstep⟩
        simp only [simplifyAcyc, hstep]
        let env' := Function.update env g.id (.const c_H)
        have hlen_le : (simplifyAcyc env' rest).1.length ≤ rest.length :=
          simplifyAcyc_length_le env' rest
        have hr_not_rest : r ∉ acycReadSet rest := by
          intro hmem
          obtain ⟨g', hg', hlr⟩ := mem_acycReadSet_iff_exists.mp hmem
          have hne_g' : g' ≠ g := fun heq => hgid_not_rest g' hg' (congrArg AcycGate.id heq)
          have hno := hother_no_r g' (List.mem_cons_of_mem g hg') hne_g'
          rcases hlr with hl | hr
          · exact hno.1 hl
          · exact hno.2 hr
        have h12 := simplifyAcyc_readSet_subset_of_env
          (avail := insert g.id avail) (gs := rest) (env := env')
          (P := fun u => u ≠ r) hrest
          (fun x hx u neg hxu => by
            by_cases hxg : x = g.id
            · subst hxg; simp [env'] at hxu
            · simp only [env', Function.update_of_ne hxg] at hxu
              intro hur; subst u
              have hxr : x ≠ r := fun h => hr_not_rest (h ▸ hx)
              exact hother_no_r_env x (by simp [acycReadSet, hx]) hxr neg hxu)
          (fun g' hg' u neg hgu => by
            simp only [env', Function.update_of_ne (hgid_not_rest g' hg'),
              hbefore_id g' (List.mem_cons_of_mem g hg')] at hgu
            injection hgu with hu _; subst hu
            exact acycValid_not_mem_rest_id hrest (Finset.mem_insert_of_mem hr_av) g' hg')
        refine ⟨by change (simplifyAcyc env' rest).1.length + 1 ≤ (g :: rest).length; simp only [List.length_cons]; omega,
          fun hmem => h12.1 r hmem (Finset.mem_insert_of_mem hr_av) rfl, ?_⟩
        intro w hw hwr neg hres
        by_cases hwg : w = g.id
        · subst hwg
          rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest] at hres
          simp at hres
        · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
          · exact h12.2 w hw_rest r neg hres (Finset.mem_insert_of_mem hr_av) rfl
          · have hnot_in_rest : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' heq =>
              hw_rest (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
            rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest, Function.update_of_ne hwg] at hres
            simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
              Finset.mem_insert] at hw
            rcases hw with ((hwl | hwr') | hwrest) | (rfl | hwids)
            · exact hother_no_r_env w (by simp [acycReadSet, hwl]) hwr neg hres
            · exact hother_no_r_env w (by simp [acycReadSet, hwr']) hwr neg hres
            · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
            · exact absurd rfl hwg
            · exact absurd (Finset.mem_union_right _ hwids) hw_rest
      · have hg_ne_H : g ≠ H := fun heq => hgid_not_rest H hH_rest (congrArg AcycGate.id heq).symm
        have hno_r_g := hother_no_r g List.mem_cons_self hg_ne_H
        have hread_not_r : ∀ aw, (aw = g.left ∨ aw = g.right) → ∀ neg, resolveAWire env aw ≠ .lit r neg := by
          intro aw haw neg hres
          cases haw' : aw with
          | const _ => simp [haw', resolveAWire] at hres
          | wire x =>
              simp only [haw', resolveAWire] at hres
              have hxr : x ≠ r := by
                rcases haw with rfl | rfl
                · intro h; exact hno_r_g.1 (by simp [haw', awireSet, h])
                · intro h; exact hno_r_g.2 (by simp [haw', awireSet, h])
              have hxmem : x ∈ acycReadSet (g :: rest) := by
                rcases haw with rfl | rfl
                · simp [acycReadSet, haw', awireSet]
                · simp [acycReadSet, haw', awireSet]
              exact hother_no_r_env x hxmem hxr neg hres
        have hH_unchanged : ∀ sv, simplifyOneGate (Function.update env g.id sv) H = simplifyOneGate env H := by
          intro sv
          have hrl : resolveAWire (Function.update env g.id sv) H.left = resolveAWire env H.left := by
            cases hl : H.left with
            | const _ => rfl
            | wire x =>
                have hne : x ≠ g.id := fun h => hg_ni (h ▸ hH_l x hl)
                simp [resolveAWire, Function.update_of_ne hne]
          have hrr : resolveAWire (Function.update env g.id sv) H.right = resolveAWire env H.right := by
            cases hr : H.right with
            | const _ => rfl
            | wire x =>
                have hne : x ≠ g.id := fun h => hg_ni (h ▸ hH_r x hr)
                simp [resolveAWire, Function.update_of_ne hne]
          simp only [simplifyOneGate, hrl, hrr]
        have hbefore_rest : ∀ sv, ∀ g' ∈ rest, Function.update env g.id sv g'.id = .lit g'.id false := by
          intro sv g' hg'
          rw [Function.update_of_ne (hgid_not_rest g' hg')]
          exact hbefore_id g' (List.mem_cons_of_mem g hg')
        have hother_rest : ∀ g' ∈ rest, g' ≠ H → r ∉ awireSet g'.left ∧ r ∉ awireSet g'.right :=
          fun g' hg' => hother_no_r g' (List.mem_cons_of_mem g hg')
        simp only [simplifyAcyc]
        cases hstep : simplifyOneGate env g with
        | elim sv =>
            have hsv_not_r : ∀ neg, sv ≠ .lit r neg := by
              intro neg hsv
              unfold simplifyOneGate at hstep
              cases hl : resolveAWire env g.left with
              | const a =>
                  cases hr : resolveAWire env g.right with
                  | const b => simp [hl, hr] at hstep; rw [← hstep] at hsv; cases hsv
                  | lit x nx =>
                      simp [hl, hr] at hstep; subst hstep
                      have hxr := symUnary_lit_eq hsv; rw [← hxr] at hr; exact hread_not_r g.right (Or.inr rfl) nx hr
              | lit x₁ nx₁ =>
                  cases hr : resolveAWire env g.right with
                  | const b =>
                      simp [hl, hr] at hstep; subst hstep
                      have hxr := symUnary_lit_eq hsv; rw [← hxr] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                  | lit x₂ nx₂ =>
                      simp only [hl, hr] at hstep
                      split_ifs at hstep with hxx hessen hdep
                      · injection hstep with hstep; subst hstep
                        have hxr := symUnary_lit_eq hsv; rw [← hxr] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                      · injection hstep with hstep; subst hstep
                        have hxr := symUnary_lit_eq hsv; rw [← hxr] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                      · injection hstep with hstep; subst hstep
                        have hxr := symUnary_lit_eq hsv; rw [← hxr] at hr; exact hread_not_r g.right (Or.inr rfl) nx₂ hr
            have hih := ih hrest (Function.update env g.id sv) hH_rest
              (fun x hx => Finset.mem_insert_of_mem (hH_l x hx))
              (fun x hx => Finset.mem_insert_of_mem (hH_r x hx))
              (Finset.mem_insert_of_mem hr_av) (hbefore_rest sv) hother_rest
              (fun w hw hwr neg hwu => by
                by_cases hwg : w = g.id
                · subst hwg; simp only [Function.update_self] at hwu; exact hsv_not_r neg hwu
                · rw [Function.update_of_ne hwg] at hwu
                  exact hother_no_r_env w (by simp [acycReadSet, hw]) hwr neg hwu)
              (by rcases hH_const with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unchanged, hc]⟩)
            refine ⟨by simp only [List.length_cons]; omega, hih.2.1, ?_⟩
            intro w hw hwr neg hres
            by_cases hwg : w = g.id
            · subst hwg
              rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hres
              exact hsv_not_r neg hres
            · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · exact hih.2.2 w hw_rest hwr neg hres
              · have hnot_in_rest : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' heq =>
                  hw_rest (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest, Function.update_of_ne hwg] at hres
                simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                  Finset.mem_insert] at hw
                rcases hw with ((hwl | hwr') | hwrest) | (rfl | hwids)
                · exact hother_no_r_env w (by simp [acycReadSet, hwl]) hwr neg hres
                · exact hother_no_r_env w (by simp [acycReadSet, hwr']) hwr neg hres
                · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
                · exact absurd rfl hwg
                · exact absurd (Finset.mem_union_right _ hwids) hw_rest
        | keep g' =>
            obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
              simplifyOneGate_keep_spec env g g' hstep
            have hw1_ne : w₁ ≠ r := fun h => hread_not_r g.left (Or.inl rfl) neg₁ (h ▸ hrl)
            have hw2_ne : w₂ ≠ r := fun h => hread_not_r g.right (Or.inr rfl) neg₂ (h ▸ hrr)
            have hgid_ne_r : g.id ≠ r := fun h => hg_ni (h ▸ hr_av)
            have hih := ih hrest (Function.update env g.id (.lit g.id false)) hH_rest
              (fun x hx => Finset.mem_insert_of_mem (hH_l x hx))
              (fun x hx => Finset.mem_insert_of_mem (hH_r x hx))
              (Finset.mem_insert_of_mem hr_av) (hbefore_rest (.lit g.id false)) hother_rest
              (fun w hw hwr neg hwu => by
                by_cases hwg : w = g.id
                · subst hwg; simp only [Function.update_self] at hwu
                  injection hwu with h1 _; exact hgid_ne_r h1
                · rw [Function.update_of_ne hwg] at hwu
                  exact hother_no_r_env w (by simp [acycReadSet, hw]) hwr neg hwu)
              (by rcases hH_const with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unchanged, hc]⟩)
            refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
            · simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union, Finset.mem_singleton]
              rintro ((h1 | h2) | h3)
              · exact hw1_ne h1.symm
              · exact hw2_ne h2.symm
              · exact hih.2.1 h3
            · intro w hw hwr neg hres
              by_cases hwg : w = g.id
              · subst hwg
                rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hres
                injection hres with h1 _; exact hgid_ne_r h1
              · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                · exact hih.2.2 w hw_rest hwr neg hres
                · have hnot_in_rest : ∀ g'' ∈ rest, g''.id ≠ w := fun g'' hg'' heq =>
                    hw_rest (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g'', hg'', heq⟩)))
                  rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest, Function.update_of_ne hwg] at hres
                  simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                    Finset.mem_insert] at hw
                  rcases hw with ((hwl | hwr') | hwrest) | (rfl | hwids)
                  · exact hother_no_r_env w (by simp [acycReadSet, hwl]) hwr neg hres
                  · exact hother_no_r_env w (by simp [acycReadSet, hwr']) hwr neg hres
                  · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
                  · exact absurd rfl hwg
                  · exact absurd (Finset.mem_union_right _ hwids) hw_rest

/-- If `¬ AcycNoDead outId gs` with `AcycValid avail gs`, there exists a dead non-output gate `g ∈ gs`
with `g.id ∉ acycReadSet gs` and `outId ≠ some g.id`! -/
theorem exists_dead_of_not_acycNoDead {avail : Finset ℕ} {outId : Option ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (hnd : ¬ AcycNoDead outId gs) :
    ∃ g ∈ gs, g.id ∉ acycReadSet gs ∧ outId ≠ some g.id := by
  induction gs generalizing avail with
  | nil => exact absurd trivial hnd
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      by_cases hlive : outId = some g.id ∨ g.id ∈ acycReadSet rest
      · have hnd_rest : ¬ AcycNoDead outId rest := fun h => hnd ⟨hlive, h⟩
        obtain ⟨g', hg', hdead', hout'⟩ := ih hrest hnd_rest
        have hnot_g_lr : g'.id ∉ awireSet g.left ∪ awireSet g.right := by
          intro hm
          have hmem_av : g'.id ∈ avail := by
            simp only [Finset.mem_union] at hm
            rcases hm with hl | hr
            · cases hh : g.left with
              | const _ => simp [hh, awireSet] at hl
              | wire x => simp [hh, awireSet] at hl; exact hl ▸ hgl x hh
            · cases hh : g.right with
              | const _ => simp [hh, awireSet] at hr
              | wire x => simp [hh, awireSet] at hr; exact hr ▸ hgr x hh
          exact acycValid_not_mem_rest_id hrest (Finset.mem_insert_of_mem hmem_av) g' hg' rfl
        refine ⟨g', List.mem_cons_of_mem g hg', ?_, hout'⟩
        simp only [acycReadSet, Finset.mem_union, not_or]
        exact ⟨not_or.mp (by simpa [Finset.mem_union] using hnot_g_lr), hdead'⟩
      · push Not at hlive
        have hnot_l : g.id ∉ awireSet g.left := by
          cases hh : g.left with
          | const _ => simp [awireSet]
          | wire x => simp [awireSet]; intro h; exact hg_ni (h ▸ hgl x hh)
        have hnot_r : g.id ∉ awireSet g.right := by
          cases hh : g.right with
          | const _ => simp [awireSet]
          | wire x => simp [awireSet]; intro h; exact hg_ni (h ▸ hgr x hh)
        refine ⟨g, List.mem_cons_self, ?_, hlive.1⟩
        simp only [acycReadSet, Finset.mem_union, not_or]
        exact ⟨⟨hnot_l, hnot_r⟩, hlive.2⟩

/-- A `FairState` is **normalized** when:
1. No dead non-output gates in `acyc` (`AcycNoDead (outIdOf S) S.acyc`);
2. Every affine equation in `eqs` has exact weight `3`;
3. If `acyc = g :: rest`, then the head gate `g` is an `AND`-type gate on two distinct wire inputs! -/
def IsNormalized {n : ℕ} (S : FairState n) : Prop :=
  AcycNoDead (outIdOf S) S.acyc ∧
  (∀ e ∈ S.eqs, e.vars.card = 3) ∧
  (∀ g rest, S.acyc = g :: rest →
    ∃ w₁ w₂, g.left = .wire w₁ ∧ g.right = .wire w₂ ∧ w₁ ≠ w₂ ∧ isAndTypeB2Op g.op = true)

/-- **Normalization Step Lemma:** Whenever `¬ S.IsNormalized`, there exists a strictly smaller state `S'`
in lex measure `(params.card + size, acyc.length)` with identical `pairs` and `activeDim`, and
non-increasing `potDK` AND `pot4n8d`! -/
theorem exists_normalize_step {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnn : ¬ S.IsNormalized) :
    ∃ S' : FairState n,
      S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
      (S'.params.card + S'.size < S.params.card + S.size ∨
        (S'.params.card + S'.size = S.params.card + S.size ∧ S'.acyc.length < S.acyc.length)) := by
  by_cases hnd : AcycNoDead (outIdOf S) S.acyc
  · by_cases hwt3 : ∀ e ∈ S.eqs, e.vars.card = 3
    · -- Head gate g of S.acyc must be degenerate or linear!
      have hhead_bad : ¬ (∀ g rest, S.acyc = g :: rest →
          ∃ w₁ w₂, g.left = .wire w₁ ∧ g.right = .wire w₂ ∧ w₁ ≠ w₂ ∧ isAndTypeB2Op g.op = true) :=
        fun h => hnn ⟨hnd, hwt3, h⟩
      push Not at hhead_bad
      rcases hhead_bad with ⟨g, rest, hacyc, hbad⟩
      cases hstep : simplifyOneGate idEnv g with
      | elim sv =>
          -- Syntactic D1 on head gate g!
          have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
          have hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs := by
            intro u neg hsu
            exact simplifyOneGate_elim_mapsTo (avail := S.params ∪ S.auxs) (src := S.params ∪ S.auxs)
              (env := idEnv) (g := g) (sv := sv) hv_all.2.1 hv_all.2.2.1
              (fun w hw x nx hwx => by simp only [idEnv] at hwx; injection hwx with h1 _; exact h1 ▸ hw)
              hstep u neg hsu
          have hsv_used : ∀ u neg, sv = .lit u neg → u ∈ S.params → S.wireUsed u := by
            intro u neg hsu _
            unfold simplifyOneGate at hstep
            cases hl : resolveAWire idEnv g.left with
            | const a =>
                cases hr : resolveAWire idEnv g.right with
                | const b => simp [hl, hr] at hstep; rw [← hstep] at hsu; cases hsu
                | lit x nx =>
                    simp [hl, hr] at hstep; subst hstep
                    have hux := symUnary_lit_eq hsu; rw [← hux] at hr
                    cases hgr : g.right with
                    | const _ => simp [hgr, resolveAWire] at hr
                    | wire w =>
                        simp [hgr, resolveAWire, idEnv] at hr
                        exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgr, awireSet, hr.1]))
            | lit x₁ nx₁ =>
                cases hr : resolveAWire idEnv g.right with
                | const b =>
                    simp [hl, hr] at hstep; subst hstep
                    have hux := symUnary_lit_eq hsu; rw [← hux] at hl
                    cases hgl : g.left with
                    | const _ => simp [hgl, resolveAWire] at hl
                    | wire w =>
                        simp [hgl, resolveAWire, idEnv] at hl
                        exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgl, awireSet, hl.1]))
                | lit x₂ nx₂ =>
                    simp only [hl, hr] at hstep
                    split_ifs at hstep with hxx hessen hdep
                    · injection hstep with hstep; subst hstep
                      have hux := symUnary_lit_eq hsu; rw [← hux] at hl
                      cases hgl : g.left with
                      | const _ => simp [hgl, resolveAWire] at hl
                      | wire w =>
                          simp [hgl, resolveAWire, idEnv] at hl
                          exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgl, awireSet, hl.1]))
                    · injection hstep with hstep; subst hstep
                      have hux := symUnary_lit_eq hsu; rw [← hux] at hl
                      cases hgl : g.left with
                      | const _ => simp [hgl, resolveAWire] at hl
                      | wire w =>
                          simp [hgl, resolveAWire, idEnv] at hl
                          exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgl, awireSet, hl.1]))
                    · injection hstep with hstep; subst hstep
                      have hux := symUnary_lit_eq hsu; rw [← hux] at hr
                      cases hgr : g.right with
                      | const _ => simp [hgr, resolveAWire] at hr
                      | wire w =>
                          simp [hgr, resolveAWire, idEnv] at hr
                          exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hgr, awireSet, hr.1]))
          have heval_g : ∀ u, inPairZeroSet S.pairs u →
              g.op (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.left)
                   (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.right) =
              sv.eval (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) := by
            intro u _
            let val0 := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
            have h1 := simplifyOneGate_elim_eval val0 idEnv g sv hstep
            have hl0 : evalAWire val0 g.left = (resolveAWire idEnv g.left).eval val0 := by
              cases g.left <;> simp [evalAWire, resolveAWire, idEnv, SymVal.eval]
            have hr0 : evalAWire val0 g.right = (resolveAWire idEnv g.right).eval val0 := by
              cases g.right <;> simp [evalAWire, resolveAWire, idEnv, SymVal.eval]
            rw [hl0, hr0]; exact h1.symm
          let S' := S.elimHeadAcyc g rest hacyc sv hsv
          have hcomp' : S'.Computes f := S.elimHeadAcyc_computes hcomp g rest hacyc sv hsv heval_g
          have hI' : S'.I ≤ S.I := S.elimHeadAcyc_I_le g rest hacyc sv hsv hsv_used
          have hsz' : S'.size < S.size := by
            have hle := simplifyAcyc_length_le (Function.update idEnv g.id sv) rest
            change S.eqs.length + (simplifyAcyc (Function.update idEnv g.id sv) rest).1.length <
              S.eqs.length + S.acyc.length
            rw [hacyc, List.length_cons]; omega
          refine ⟨S', hcomp', rfl, rfl, ?_, ?_, Or.inl ?_⟩
          · unfold potDK; omega
          · unfold pot4n8d; change S'.size + 2 * S.pairs.length + 4 * S'.I ≤ _; omega
          · change S.params.card + S'.size < S.params.card + S.size; omega
      | keep g' =>
          -- g has two distinct wire inputs w₁ ≠ w₂ and isEssentialB2Op g.op = true;
          -- since ¬ isAndTypeB2Op g.op, it MUST be linear! Apply MoveAff!
          obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, hne, _, _, hop', hess⟩ :=
            simplifyOneGate_keep_spec idEnv g g' hstep
          have hgl : g.left = .wire w₁ ∧ neg₁ = false := by
            cases h : g.left with
            | const _ => simp [h, resolveAWire] at hrl
            | wire x =>
                simp [h, resolveAWire, idEnv] at hrl
                exact ⟨congrArg AWire.wire hrl.1, hrl.2⟩
          have hgr : g.right = .wire w₂ ∧ neg₂ = false := by
            cases h : g.right with
            | const _ => simp [h, resolveAWire] at hrr
            | wire x =>
                simp [h, resolveAWire, idEnv] at hrr
                exact ⟨congrArg AWire.wire hrr.1, hrr.2⟩
          have hess_op : isEssentialB2Op g.op = true := by
            have hfl : g'.op = g.op := by
              rw [hop']; funext a b; simp [B2Op.flipInputs, hgl.2, hgr.2]
            rwa [hfl] at hess
          have hlin : isLinearB2Op g.op = true := by
            rcases (isEssentialB2Op_iff_linear_or_andType g.op).mp hess_op with hl | ha
            · exact hl
            · exact absurd ha (hbad w₁ w₂ hgl.1 hgr.1 hne)
          obtain ⟨cop, hcop⟩ := isLinearB2Op_spec g.op hlin
          let S' := S.applyMoveAff g rest hacyc w₁ w₂ hgl.1 hgr.1 hne cop hcop
          have hspec := S.applyMoveAff_spec hcomp g rest hacyc w₁ w₂ hgl.1 hgr.1 hne cop hcop
          have hcomp' : S'.Computes f := hspec.1
          have hsz' : S'.size = S.size := hspec.2.1
          have hact' : S'.activeDim = S.activeDim := hspec.2.2.2.1
          have hpar' : S'.pairs = S.pairs := hspec.2.2.2.2.1
          have hI' : S'.I = S.I := hspec.2.2.2.2.2
          refine ⟨S', hcomp', hpar', hact', ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
          · unfold potDK; omega
          · unfold pot4n8d; rw [hpar']; omega
          · change S.params.card + S'.size = S.params.card + S.size; omega
          · change rest.length < S.acyc.length; rw [hacyc, List.length_cons]; omega
    · -- Some equation has weight ≤ 2: apply D3!
      push Not at hwt3
      rcases hwt3 with ⟨e, he, hne3⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      let ifin : Fin S.eqs.length := ⟨i, hi⟩
      have hwt2 : (S.eqs[ifin]).vars.card ≤ 2 := by
        have hle := S.hEqs.hwt (S.eqs[ifin]) (List.getElem_mem hi)
        change (S.eqs[i]).vars.card ≤ 2
        have hle' : (S.eqs[i]).vars.card ≤ 3 := hle
        omega
      obtain ⟨S', hcomp', hpar, hpairs, hact, _, _, hsz, hI, _, _, _, _, _⟩ := S.applyD3 ifin hwt2
      refine ⟨S', hcomp' f hcomp, hpairs, hact, ?_, ?_, Or.inl ?_⟩
      · unfold potDK; omega
      · unfold pot4n8d; rw [hpairs]; omega
      · rw [hpar]; omega
  · -- Dead gate in S.acyc: apply D2a!
    obtain ⟨g, hg, hdead, hout_ne⟩ := exists_dead_of_not_acycNoDead S.hAcyc hnd
    have hnotout : S.outWire ≠ .wire g.id := by
      intro h; exact hout_ne (by simp [outIdOf, h])
    let S' := S.applyD2a g.id ⟨g, hg, rfl⟩ hdead hnotout
    have hspec := S.applyD2a_spec hcomp g.id ⟨g, hg, rfl⟩ hdead hnotout
    have hcomp' : S'.Computes f := hspec.1
    have hsz' : S'.size + 1 = S.size := hspec.2.1
    have hact' : S'.activeDim = S.activeDim := hspec.2.2.1
    have hpairs' : S'.pairs = S.pairs := hspec.2.2.2.1
    have hI' : S'.I ≤ S.I := hspec.2.2.2.2
    refine ⟨S', hcomp', hpairs', hact', ?_, ?_, Or.inl ?_⟩
    · unfold potDK; omega
    · unfold pot4n8d; rw [hpairs']; omega
    · change S.params.card + S'.size < S.params.card + S.size; omega

/-- **Head-AR Promotion Helper (`promoteHeadInputs`):**
Given a normalized state `S` with `S.acyc = g :: rest` and NO paired parameter in `S.eqs`,
either collapses `g` semantically via `elimHeadAcyc` (strictly reducing `size` at `ΔactiveDim = 0, Δq = 0, ΔI ≤ 0`),
OR produces a state `S₂` (after 0, 1, or 2 `applyAR` calls) with identical `eqs, acyc, pairs, outWire, size, activeDim`,
`S₂.I ≤ S.I`, and BOTH inputs `w₁ ≠ w₂` of `g` lying in `S₂.params`! -/
theorem promoteHeadInputs {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnorm : S.IsNormalized)
    (g : AcycGate) (rest : List AcycGate) (hacyc : S.acyc = g :: rest)
    (hno_pair_eq : ∀ e ∈ S.eqs, ∀ p ∈ pairedSet S.pairs, p ∉ e.vars) :
    (∃ S' : FairState n,
      S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
      S'.params.card + S'.size < S.params.card + S.size) ∨
    (∃ (S₂ : FairState n) (w₁ w₂ : ℕ),
      S₂.Computes f ∧ S₂.IsNormalized ∧ S₂.pairs = S.pairs ∧ S₂.eqs = S.eqs ∧
      S₂.acyc = S.acyc ∧ S₂.outWire = S.outWire ∧ S₂.activeDim = S.activeDim ∧
      S₂.params.card = S.params.card ∧ S₂.size = S.size ∧ S₂.I ≤ S.I ∧
      g.left = .wire w₁ ∧ g.right = .wire w₂ ∧ w₁ ≠ w₂ ∧ isAndTypeB2Op g.op = true ∧
      w₁ ∈ S₂.params ∧ w₂ ∈ S₂.params) := by
  obtain ⟨w₁, w₂, hgl, hgr, hne, hand⟩ := hnorm.2.2 g rest hacyc
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hw₁_av : w₁ ∈ S.params ∪ S.auxs := hv_all.2.1 w₁ hgl
  have hw₂_av : w₂ ∈ S.params ∪ S.auxs := hv_all.2.2.1 w₂ hgr
  -- Helper: semantic collapse of g when w₁ is constant or w₂ depends only on w₁
  have hcollapse_left_const : ∀ (T : FairState n), T.Computes f → T.pairs = S.pairs →
      T.eqs = S.eqs → T.acyc = g :: rest → T.activeDim = S.activeDim →
      T.params.card = S.params.card → T.size = S.size → T.I ≤ S.I →
      (∀ u ∈ T.params, solCoeff T.hDisjPA T.hEqs w₁ u = 0) →
      ∃ S' : FairState n, S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
        S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
        S'.params.card + S'.size < S.params.card + S.size := by
    intro T hTc hTp hTe hTa hTact hTpc hTsz hTI hzero1
    have hvT : AcycValid (T.params ∪ T.auxs) (g :: rest) := hTa ▸ T.hAcyc
    have hw1T : w₁ ∈ T.params ∪ T.auxs := hvT.2.1 w₁ hgl
    have hw2T : w₂ ∈ T.params ∪ T.auxs := hvT.2.2.1 w₂ hgr
    let c1 := solConst T.hDisjPA T.hEqs w₁
    let sv := symUnary (fun b => g.op (z2ToBool c1) b) w₂ false
    have hsv : ∀ u neg, sv = .lit u neg → u ∈ T.params ∪ T.auxs := by
      intro u neg hsu; rw [symUnary_lit_eq hsu]; exact hw2T
    have hsv_used : ∀ u neg, sv = .lit u neg → u ∈ T.params → T.wireUsed u := by
      intro u neg hsu _
      rw [symUnary_lit_eq hsu]
      exact Or.inr (Or.inl (by rw [hTa]; simp [acycReadSet, hgr, awireSet]))
    have hev : ∀ u, inPairZeroSet T.pairs u →
        g.op (evalAWire (fun w => z2ToBool (solAuxVal T.hDisjPA T.hEqs u w)) g.left)
             (evalAWire (fun w => z2ToBool (solAuxVal T.hDisjPA T.hEqs u w)) g.right) =
        sv.eval (fun w => z2ToBool (solAuxVal T.hDisjPA T.hEqs u w)) := by
      intro u _
      have h1 : solAuxVal T.hDisjPA T.hEqs u w₁ = c1 := by
        rw [solAuxVal_affine T.hDisjPA T.hEqs u w₁ hw1T]
        have hs : (∑ p ∈ T.params, u p * solCoeff T.hDisjPA T.hEqs w₁ p) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [hzero1 p hp, mul_zero]
        rw [hs, add_zero]
      simp only [hgl, hgr, evalAWire, h1, sv, symUnary_eval, Bool.false_xor]
    let S' := T.elimHeadAcyc g rest hTa sv hsv
    have hcomp' : S'.Computes f := T.elimHeadAcyc_computes hTc g rest hTa sv hsv hev
    have hI' : S'.I ≤ S.I := (T.elimHeadAcyc_I_le g rest hTa sv hsv hsv_used).trans hTI
    have hsz' : S'.size < S.size := by
      have hle := simplifyAcyc_length_le (Function.update idEnv g.id sv) rest
      have h1 : S'.size < T.size := by
        change T.eqs.length + (simplifyAcyc (Function.update idEnv g.id sv) rest).1.length <
          T.eqs.length + T.acyc.length
        rw [hTa, List.length_cons]; omega
      omega
    refine ⟨S', hcomp', hTp, hTact, ?_, ?_, ?_⟩
    · unfold potDK; omega
    · unfold pot4n8d; change S'.size + 2 * T.pairs.length + 4 * S'.I ≤ _; rw [hTp]; omega
    · change T.params.card + S'.size < S.params.card + S.size; omega
  -- Step 1: Promote w₁ into params (0 or 1 applyAR)
  have hstep1 : (∃ S' : FairState n, S'.Computes f ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.potDK ≤ S.potDK ∧ S'.pot4n8d ≤ S.pot4n8d ∧
      S'.params.card + S'.size < S.params.card + S.size) ∨
      (∃ S₁ : FairState n, S₁.Computes f ∧ S₁.IsNormalized ∧ S₁.pairs = S.pairs ∧ S₁.eqs = S.eqs ∧
        S₁.acyc = S.acyc ∧ S₁.outWire = S.outWire ∧ S₁.activeDim = S.activeDim ∧
        S₁.params.card = S.params.card ∧ S₁.size = S.size ∧ S₁.I ≤ S.I ∧ w₁ ∈ S₁.params) := by
    rcases Finset.mem_union.mp hw₁_av with hw1p | hw1a
    · exact Or.inr ⟨S, hcomp, hnorm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, hw1p⟩
    · by_cases hex1 : ∃ u₁ ∈ S.params, solCoeff S.hDisjPA S.hEqs w₁ u₁ = 1
      · rcases hex1 with ⟨u₁, hu1p, hcoeff1⟩
        have hu1_np : u₁ ∉ pairedSet S.pairs := by
          intro hmem
          obtain ⟨e, he, hu1e⟩ := exists_eq_of_solCoeff_eq_one S.hDisjPA S.hEqs hu1p hw1a hcoeff1
          exact hno_pair_eq e he u₁ hmem hu1e
        let S₁ := S.applyAR u₁ w₁ hu1p hu1_np hw1a hcoeff1
        obtain ⟨h1c, h1sz, h1p, h1e, h1a, h1o, h1pc, h1act, h1I⟩ :=
          S.applyAR_spec hcomp u₁ w₁ hu1p hu1_np hw1a hcoeff1
        have h1norm : S₁.IsNormalized := by
          refine ⟨?_, ?_, ?_⟩
          · change AcycNoDead (outIdOf S) S.acyc; exact hnorm.1
          · exact hnorm.2.1
          · exact hnorm.2.2
        exact Or.inr ⟨S₁, h1c, h1norm, h1p, h1e, h1a, h1o, h1act, h1pc, h1sz, h1I,
          Finset.mem_insert_self _ _⟩
      · push Not at hex1
        exact Or.inl (hcollapse_left_const S hcomp rfl rfl hacyc rfl rfl rfl le_rfl
          (fun u hu => z2_eq_zero_of_ne_one (hex1 u hu)))
  rcases hstep1 with hearly | ⟨S₁, h1c, h1norm, h1p, h1e, h1a, h1o, h1act, h1pc, h1sz, h1I, hw1_p1⟩
  · exact Or.inl hearly
  -- Step 2: Promote w₂ into S₁.params using u₂ ∈ S₁.params \ {w₁} (0 or 1 applyAR)
  have h1acyc : S₁.acyc = g :: rest := h1a.trans hacyc
  have hv1 : AcycValid (S₁.params ∪ S₁.auxs) (g :: rest) := h1acyc ▸ S₁.hAcyc
  have hw2_av1 : w₂ ∈ S₁.params ∪ S₁.auxs := hv1.2.2.1 w₂ hgr
  rcases Finset.mem_union.mp hw2_av1 with hw2_p1 | hw2_a1
  · exact Or.inr ⟨S₁, w₁, w₂, h1c, h1norm, h1p, h1e, h1a, h1o, h1act, h1pc, h1sz, h1I,
      hgl, hgr, hne, hand, hw1_p1, hw2_p1⟩
  · by_cases hex2 : ∃ u₂ ∈ S₁.params, u₂ ≠ w₁ ∧ solCoeff S₁.hDisjPA S₁.hEqs w₂ u₂ = 1
    · rcases hex2 with ⟨u₂, hu2p, hu2_ne, hcoeff2⟩
      have hu2_np : u₂ ∉ pairedSet S₁.pairs := by
        intro hmem
        obtain ⟨e, he, hu2e⟩ := exists_eq_of_solCoeff_eq_one S₁.hDisjPA S₁.hEqs hu2p hw2_a1 hcoeff2
        rw [h1e] at he; rw [h1p] at hmem
        exact hno_pair_eq e he u₂ hmem hu2e
      let S₂ := S₁.applyAR u₂ w₂ hu2p hu2_np hw2_a1 hcoeff2
      obtain ⟨h2c, h2sz, h2p, h2e, h2a, h2o, h2pc, h2act, h2I⟩ :=
        S₁.applyAR_spec h1c u₂ w₂ hu2p hu2_np hw2_a1 hcoeff2
      have h2norm : S₂.IsNormalized := by
        refine ⟨?_, ?_, ?_⟩
        · change AcycNoDead (outIdOf S₁) S₁.acyc; exact h1norm.1
        · exact h1norm.2.1
        · exact h1norm.2.2
      have hw1_p2 : w₁ ∈ S₂.params :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu2_ne.symm, hw1_p1⟩)
      exact Or.inr ⟨S₂, w₁, w₂, h2c, h2norm, h2p.trans h1p, h2e.trans h1e, h2a.trans h1a,
        h2o.trans h1o, h2act.trans h1act, h2pc.trans h1pc, h2sz.trans h1sz, h2I.trans h1I,
        hgl, hgr, hne, hand, hw1_p2, Finset.mem_insert_self _ _⟩
    · -- w₂ depends ONLY on w₁ (constant or affine in w₁) ⇒ collapse g on S₁!
      push Not at hex2
      let c2 := solConst S₁.hDisjPA S₁.hEqs w₂
      let α21 := solCoeff S₁.hDisjPA S₁.hEqs w₂ w₁
      let sv := symUnary (fun a => g.op a (z2ToBool (c2 + boolToZ2 a * α21))) w₁ false
      have hsv : ∀ u neg, sv = .lit u neg → u ∈ S₁.params ∪ S₁.auxs := by
        intro u neg hsu; rw [symUnary_lit_eq hsu]; exact Finset.mem_union_left _ hw1_p1
      have hsv_used : ∀ u neg, sv = .lit u neg → u ∈ S₁.params → S₁.wireUsed u := by
        intro u neg hsu _
        rw [symUnary_lit_eq hsu]
        exact Or.inr (Or.inl (by rw [h1acyc]; simp [acycReadSet, hgl, awireSet]))
      have hev : ∀ u, inPairZeroSet S₁.pairs u →
          g.op (evalAWire (fun w => z2ToBool (solAuxVal S₁.hDisjPA S₁.hEqs u w)) g.left)
               (evalAWire (fun w => z2ToBool (solAuxVal S₁.hDisjPA S₁.hEqs u w)) g.right) =
          sv.eval (fun w => z2ToBool (solAuxVal S₁.hDisjPA S₁.hEqs u w)) := by
        intro u _
        have hw1_val : solAuxVal S₁.hDisjPA S₁.hEqs u w₁ = u w₁ :=
          solAuxVal_param S₁.hDisjPA S₁.hEqs u hw1_p1
        have hw2_val : solAuxVal S₁.hDisjPA S₁.hEqs u w₂ = c2 + u w₁ * α21 := by
          rw [solAuxVal_affine S₁.hDisjPA S₁.hEqs u w₂ hw2_av1]
          rw [← Finset.add_sum_erase S₁.params (fun p => u p * solCoeff S₁.hDisjPA S₁.hEqs w₂ p) hw1_p1]
          have hs0 : (∑ p ∈ S₁.params.erase w₁, u p * solCoeff S₁.hDisjPA S₁.hEqs w₂ p) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              have h0 := z2_eq_zero_of_ne_one (hex2 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
              rw [h0, mul_zero]
          rw [hs0, add_zero]
        simp only [hgl, hgr, evalAWire, hw1_val, hw2_val, sv, symUnary_eval, Bool.false_xor,
          boolToZ2_z2ToBool]
      let S' := S₁.elimHeadAcyc g rest h1acyc sv hsv
      have hcomp' : S'.Computes f := S₁.elimHeadAcyc_computes h1c g rest h1acyc sv hsv hev
      have hI' : S'.I ≤ S.I := (S₁.elimHeadAcyc_I_le g rest h1acyc sv hsv hsv_used).trans h1I
      have hsz' : S'.size < S.size := by
        have hle := simplifyAcyc_length_le (Function.update idEnv g.id sv) rest
        have h1 : S'.size < S₁.size := by
          change S₁.eqs.length + (simplifyAcyc (Function.update idEnv g.id sv) rest).1.length <
            S₁.eqs.length + S₁.acyc.length
          rw [h1acyc, List.length_cons]; omega
        omega
      refine Or.inl ⟨S', hcomp', h1p, h1act, ?_, ?_, ?_⟩
      · unfold potDK; omega
      · unfold pot4n8d; change S'.size + 2 * S₁.pairs.length + 4 * S'.I ≤ _; rw [h1p]; omega
      · change S₁.params.card + S'.size < S.params.card + S.size; omega

theorem isAndTypeB2Op_spec (op : B2Op) (h : isAndTypeB2Op op = true) :
    ∃ a₁ a₂ c₀ : Bool,
      (∀ y, op a₁ y = c₀) ∧ (∀ x, op x a₂ = c₀) ∧
      (∀ x y, op x y = xor c₀ (and (xor x a₁) (xor y a₂))) := by
  have h1 : ∀ (f00 f01 f10 f11 : Bool),
      (xor (xor f00 f01) (xor f10 f11) = true) →
      ∃ a₁ a₂ c₀ : Bool,
        (∀ y, (match a₁, y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) = c₀) ∧
        (∀ x, (match x, a₂ with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) = c₀) ∧
        (∀ x y, (match x, y with | false, false => f00 | false, true => f01 | true, false => f10 | true, true => f11) =
          xor c₀ (and (xor x a₁) (xor y a₂))) := by
    decide
  have hxor : xor (xor (op false false) (op false true)) (xor (op true false) (op true true)) = true := by
    unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
    cases h00 : op false false <;> cases h01 : op false true <;>
      cases h10 : op true false <;> cases h11 : op true true <;> simp_all
  have hspec := h1 (op false false) (op false true) (op true false) (op true true) hxor
  have hm : ∀ x y, (match x, y with
      | false, false => op false false | false, true => op false true
      | true, false => op true false | true, true => op true true) = op x y := by
    intro x y; cases x <;> cases y <;> rfl
  rcases hspec with ⟨a₁, a₂, c₀, hL, hR, hF⟩
  exact ⟨a₁, a₂, c₀, fun y => by simpa only [hm] using hL y,
    fun x => by simpa only [hm] using hR x, fun x y => by simpa only [hm] using hF x y⟩

theorem simplifyOneGate_left_const_elim (env : ℕ → SymVal) (g : AcycGate) (w₁ : ℕ) (a₁ c₀ : Bool)
    (hgl : g.left = .wire w₁) (henv : env w₁ = .const a₁) (hann : ∀ y, g.op a₁ y = c₀) :
    simplifyOneGate env g = .elim (.const c₀) := by
  have hrl : resolveAWire env g.left = .const a₁ := by rw [hgl, resolveAWire, henv]
  unfold simplifyOneGate; rw [hrl]
  cases hr : resolveAWire env g.right with
  | const b => simp [hann b]
  | lit w neg => simp [symUnary, hann]

theorem simplifyOneGate_right_const_elim (env : ℕ → SymVal) (g : AcycGate) (w₂ : ℕ) (a₂ c₀ : Bool)
    (hgr : g.right = .wire w₂) (henv : env w₂ = .const a₂) (hann : ∀ x, g.op x a₂ = c₀) :
    simplifyOneGate env g = .elim (.const c₀) := by
  have hrr : resolveAWire env g.right = .const a₂ := by rw [hgr, resolveAWire, henv]
  unfold simplifyOneGate; rw [hrr]
  cases hl : resolveAWire env g.left with
  | const a => simp [hann a]
  | lit w neg => simp [symUnary, hann]

theorem acyc_nonempty_of_not_simple {n : ℕ} (S : FairState n) (hns : ¬ S.IsSimpleOutput) :
    ∃ g rest, S.acyc = g :: rest := by
  cases ha : S.acyc with
  | cons g rest => exact ⟨g, rest, rfl⟩
  | nil =>
      exfalso; apply hns
      cases how : S.outWire with
      | const b => exact Or.inl ⟨b, how⟩
      | wire w =>
          have hw := S.hOut w how
          rw [ha, acycFinalAvail] at hw
          exact Or.inr (Or.inl ⟨w, hw, how⟩)

theorem head_not_out_of_not_simple {n : ℕ} (S : FairState n) (hns : ¬ S.IsSimpleOutput)
    {g : AcycGate} {rest : List AcycGate} (hacyc : S.acyc = g :: rest) :
    S.outWire ≠ .wire g.id := by
  intro how
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  exact hns (Or.inr (Or.inr ⟨g, hacyc ▸ List.mem_cons_self, how, hv_all.2.1, hv_all.2.2.1⟩))

theorem param_not_out_of_not_simple {n : ℕ} (S : FairState n) (hns : ¬ S.IsSimpleOutput)
    {w : ℕ} (hw : w ∈ S.params) : S.outWire ≠ .wire w := by
  intro how
  exact hns (Or.inr (Or.inl ⟨w, Finset.mem_union_left _ hw, how⟩))

end FairState

end B2FourNFloor
