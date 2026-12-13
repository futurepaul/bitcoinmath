module

public import B2FourNFloor.Normalization

/-!
# Demenkov–Kulikov `3n - 4d` Full-`B_2` Lower Bound (`B2FourNFloor.DemenkovKulikov`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-! ## Section 3: Part 1 — Demenkov–Kulikov `3n - 4d` in Full 16-Gate `B_2` -/

/-- **Demenkov–Kulikov Potential Bound (`potDK_bound`):**
For every pair-free `FairState n` (`S.pairs = []`) computing a `d`-dimensional affine disperser `f`,
`4 * (S.activeDim - d) ≤ S.potDK` (`= S.size + S.I`). -/
theorem potDK_bound {n d : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsAffineDisperser f d) :
    ∀ (N M : ℕ) (S : FairState n),
      S.params.card + S.size ≤ N → S.acyc.length ≤ M →
      S.Computes f → S.pairs = [] →
      4 * (S.activeDim - d) ≤ S.potDK := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
      intro M
      induction M using Nat.strong_induction_on with
      | ind M ihM =>
          intro S hN hM hcomp hpairs
          by_cases hle : S.activeDim ≤ d
          · have h0 : S.activeDim - d = 0 := Nat.sub_eq_zero_of_le hle
            rw [h0]; omega
          · have hlt : d < S.activeDim := Nat.lt_of_not_ge hle
            by_cases hnorm : S.IsNormalized
            · have hns : ¬ S.IsSimpleOutput := fun hs => S.simple_output_contradiction hf hcomp hs hlt
              obtain ⟨g, rest, hacyc⟩ := S.acyc_nonempty_of_not_simple hns
              have hno_pair : ∀ e ∈ S.eqs, ∀ p ∈ pairedSet S.pairs, p ∉ e.vars := by
                intro e _ p hp; rw [hpairs] at hp; simp [pairedSet] at hp
              rcases S.promoteHeadInputs hcomp hnorm g rest hacyc hno_pair with
                ⟨S', hcomp', hpairs', hact', hpot', _, hmeas'⟩ |
                ⟨S₂, w₁, w₂, h2c, h2norm, h2p, _, h2a, _, h2act, h2pc, h2sz, h2I,
                  hgl, hgr, hne, hand, hw1_p, hw2_p⟩
              · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl
                  hcomp' (hpairs'.trans hpairs)
                rw [hact'] at hih; omega
              · -- S₂ is normalized, pair-free, head g = AND-type(w₁, w₂) with w₁, w₂ ∈ S₂.params!
                have h2p0 : S₂.pairs = [] := h2p.trans hpairs
                have h2acyc : S₂.acyc = g :: rest := h2a.trans hacyc
                have h2lt : d < S₂.activeDim := h2act.symm ▸ hlt
                have h2ns : ¬ S₂.IsSimpleOutput := fun hs => S₂.simple_output_contradiction hf h2c hs h2lt
                have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
                have hw1_nout : S₂.outWire ≠ .wire w₁ := S₂.param_not_out_of_not_simple h2ns hw1_p
                have hw2_nout : S₂.outWire ≠ .wire w₂ := S₂.param_not_out_of_not_simple h2ns hw2_p
                have hg_in_rest : g.id ∈ acycReadSet rest := by
                  have hnd_g := (h2acyc ▸ h2norm.1).1
                  refine hnd_g.resolve_left ?_
                  intro ho; apply hg_nout
                  cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho
                  subst ho; rfl
                have hpot2_le : S₂.potDK ≤ S.potDK := by unfold FairState.potDK; omega
                have hN2 : S₂.params.card + S₂.size ≤ N := by omega
                have hw1_unp : w₁ ∈ S₂.unpairedUsed := by
                  rw [FairState.mem_unpairedUsed_iff]
                  refine ⟨hw1_p, by simp [h2p0, pairedSet], Or.inr (Or.inl ?_)⟩
                  rw [h2acyc]; simp [acycReadSet, hgl, awireSet]
                have hw2_unp : w₂ ∈ S₂.unpairedUsed := by
                  rw [FairState.mem_unpairedUsed_iff]
                  refine ⟨hw2_p, by simp [h2p0, pairedSet], Or.inr (Or.inl ?_)⟩
                  rw [h2acyc]; simp [acycReadSet, hgr, awireSet]
                obtain ⟨a₁, a₂, c₀, hann₁, hann₂, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
                -- Reusable DK-1 handler for either x ∈ {w₁, w₂} having an extra child in eqs or rest
                have hDK1 : ∀ (x : ℕ) (hx : x ∈ S₂.params) (hx_unp : x ∈ S₂.unpairedUsed) (ax : Bool),
                    simplifyOneGate (FairState.constSetEnv {x} (fun _ => boolToZ2 ax)) g = .elim (.const c₀) →
                    ((∃ i : Fin S₂.eqs.length, x ∈ (S₂.eqs[i]).vars) ∨ x ∈ acycReadSet rest) →
                    4 * (S₂.activeDim - d) ≤ S₂.potDK := by
                  intro x hx hx_unp ax hhead_x hextra
                  let K : Finset ℕ := {x}
                  let cfn : ℕ → ZMod 2 := fun _ => boolToZ2 ax
                  have hK : K ⊆ S₂.params := Finset.singleton_subset_iff.mpr hx
                  let S₃ := S₂.applySubstConstSet K hK cfn [] trivial
                  have hpair_emb : ∀ u', inPairZeroSet [] u' →
                      inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
                    intro _ _ pr hpr; rw [h2p0] at hpr; cases hpr
                  obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
                    S₂.applySubstConstSet_spec h2c K hK cfn [] trivial hpair_emb
                  have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
                  have h3pcard' : S₃.params.card + 1 = S₂.params.card := by
                    simpa [K] using h3pcard
                  have h3act : S₃.activeDim + 1 = S₂.activeDim := by
                    change S₃.params.card - 0 + 1 = S₂.params.card - S₂.pairs.length
                    rw [h2p0]; simp; omega
                  have hd3 : d ≤ S₃.activeDim := by omega
                  have h3I : S₃.I + 1 ≤ S₂.I := by
                    have hsub : S₃.unpairedUsed ⊆ S₂.unpairedUsed.erase x := by
                      intro w hw
                      rw [FairState.mem_unpairedUsed_iff] at hw
                      rcases hw with ⟨hwp3, _, hwused3⟩
                      have hwx : w ≠ x := by
                        have := (Finset.mem_sdiff.mp hwp3).2; simpa [K] using this
                      refine Finset.mem_erase.mpr ⟨hwx, (FairState.mem_unpairedUsed_iff S₂).mpr ?_⟩
                      exact ⟨(Finset.mem_sdiff.mp hwp3).1, by simp [h2p0, pairedSet], h3used w hwp3 hwused3⟩
                    have h1 := Finset.card_le_card hsub
                    have h2 := Finset.card_erase_add_one hx_unp
                    change S₃.unpairedUsed.card + 1 ≤ S₂.unpairedUsed.card; omega
                  have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn [] trivial
                    h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead_x
                  rcases hextra with ⟨i, hxi⟩ | hxrest
                  · -- DK-1a: x ∈ S₂.eqs[i] ⇒ -2 acyc + D3(-1 eq) = -3 size, -1 I ⇒ -4 potDK!
                    have hacyc3 : S₃.acyc.length + 2 ≤ S₂.acyc.length := by
                      have h1 := hcol.1 {g.id} (fun s hs => by simp at hs; exact Or.inl hs)
                        (fun s hs => by simp at hs; exact hs ▸ hg_in_rest)
                      simpa using h1
                    let i3 : Fin S₃.eqs.length := ⟨i.val, h3eqlen.symm ▸ i.isLt⟩
                    have hwt2 : (S₃.eqs[i3]).vars.card ≤ 2 := by
                      have hget : S₃.eqs[i3] = FairState.substAffEqConstSet K cfn (S₂.eqs[i]) := by
                        dsimp only [S₃, FairState.applySubstConstSet]
                        exact List.getElem_map (f := FairState.substAffEqConstSet K cfn)
                      rw [hget]
                      change ((S₂.eqs[i]).vars \ {x}).card ≤ 2
                      have hcard3 : (S₂.eqs[i]).vars.card = 3 := h2norm.2.1 (S₂.eqs[i]) (List.getElem_mem i.isLt)
                      have hsdiff : ((S₂.eqs[i]).vars \ {x}).card = ((S₂.eqs[i]).vars.erase x).card := by
                        congr 1; ext z; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
                      rw [hsdiff, Finset.card_erase_of_mem hxi, hcard3]
                    obtain ⟨S₄, h4c, h4par, h4pairs, h4act, _, _, h4sz, h4I, _, _, _, _, _⟩ := S₃.applyD3 i3 hwt2
                    have h3sz : S₃.size + 2 ≤ S₂.size := by
                      unfold FairState.size; omega
                    have h4sz2 : S₄.size + 3 ≤ S₂.size := by omega
                    have h4par' : S₄.params.card + 1 = S₂.params.card := by rw [h4par]; exact h3pcard'
                    have h4act' : S₄.activeDim + 1 = S₂.activeDim := by rw [h4act]; exact h3act
                    have hih := ihN (S₄.params.card + S₄.size) (by omega) S₄.acyc.length S₄ le_rfl le_rfl
                      (h4c f h3c) h4pairs
                    unfold FairState.potDK at hih ⊢
                    omega
                  · -- DK-1b: x ∈ acycReadSet rest ⇒ collision on {g.id, x} gives -3 acyc, -1 I ⇒ -4 potDK!
                    have hgx : g.id ≠ x := fun h =>
                      (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hx)
                    have hacyc3 : S₃.acyc.length + 3 ≤ S₂.acyc.length := by
                      have h1 := hcol.1 {g.id, x}
                        (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                                        rcases hs with rfl | rfl
                                        · exact Or.inl rfl
                                        · exact Or.inr (by simp [K]))
                        (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                                        rcases hs with rfl | rfl
                                        · exact hg_in_rest
                                        · exact hxrest)
                      rw [Finset.card_pair hgx] at h1; exact h1
                    have h3sz : S₃.size + 3 ≤ S₂.size := by unfold FairState.size; omega
                    have hih := ihN (S₃.params.card + S₃.size) (by omega) S₃.acyc.length S₃ le_rfl le_rfl
                      h3c rfl
                    unfold FairState.potDK at hih ⊢
                    omega
                -- Now split: DK-1 on w₁, else DK-1 on w₂, else DK-2!
                have hhead1 : simplifyOneGate (FairState.constSetEnv {w₁} (fun _ => boolToZ2 a₁)) g = .elim (.const c₀) :=
                  FairState.simplifyOneGate_left_const_elim _ g w₁ a₁ c₀ hgl
                    (by simp [FairState.constSetEnv, z2ToBool_boolToZ2]) hann₁
                have hhead2 : simplifyOneGate (FairState.constSetEnv {w₂} (fun _ => boolToZ2 a₂)) g = .elim (.const c₀) :=
                  FairState.simplifyOneGate_right_const_elim _ g w₂ a₂ c₀ hgr
                    (by simp [FairState.constSetEnv, z2ToBool_boolToZ2]) hann₂
                by_cases hex1 : (∃ i : Fin S₂.eqs.length, w₁ ∈ (S₂.eqs[i]).vars) ∨ w₁ ∈ acycReadSet rest
                · have h := hDK1 w₁ hw1_p hw1_unp a₁ hhead1 hex1
                  rw [← h2act]; exact h.trans hpot2_le
                · by_cases hex2 : (∃ i : Fin S₂.eqs.length, w₂ ∈ (S₂.eqs[i]).vars) ∨ w₂ ∈ acycReadSet rest
                  · have h := hDK1 w₂ hw2_p hw2_unp a₂ hhead2 hex2
                    rw [← h2act]; exact h.trans hpot2_le
                  · -- Case DK-2: Neither w₁ nor w₂ appears in S₂.eqs or acycReadSet rest!
                    push Not at hex2
                    have hw2_noeq : ∀ e ∈ S₂.eqs, w₂ ∉ e.vars := by
                      intro e he
                      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
                      exact hex2.1 ⟨i, hi⟩
                    let K : Finset ℕ := {w₁}
                    let cfn : ℕ → ZMod 2 := fun _ => boolToZ2 a₁
                    have hK : K ⊆ S₂.params := Finset.singleton_subset_iff.mpr hw1_p
                    let S₃ := S₂.applySubstConstSet K hK cfn [] trivial
                    have hpair_emb : ∀ u', inPairZeroSet [] u' →
                        inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
                      intro _ _ pr hpr; rw [h2p0] at hpr; cases hpr
                    obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
                      S₂.applySubstConstSet_spec h2c K hK cfn [] trivial hpair_emb
                    have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
                    have h3pcard' : S₃.params.card + 1 = S₂.params.card := by simpa [K] using h3pcard
                    have h3act : S₃.activeDim + 1 = S₂.activeDim := by
                      change S₃.params.card - 0 + 1 = S₂.params.card - S₂.pairs.length
                      rw [h2p0]; simp; omega
                    have hd3 : d ≤ S₃.activeDim := by omega
                    have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn [] trivial
                      h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead1
                    have hacyc3 : S₃.acyc.length + 2 ≤ S₂.acyc.length := by
                      have h1 := hcol.1 {g.id} (fun s hs => by simp at hs; exact Or.inl hs)
                        (fun s hs => by simp at hs; exact hs ▸ hg_in_rest)
                      simpa using h1
                    have h3sz : S₃.size + 2 ≤ S₂.size := by unfold FairState.size; omega
                    have hw2_p3 : w₂ ∈ S₃.params := Finset.mem_sdiff.mpr ⟨hw2_p, by simp [K, hne.symm]⟩
                    have hw2_nused : ¬ S₃.wireUsed w₂ := hcol.2 w₂ hw2_p3 hw2_noeq hex2.2 hw2_nout
                    have h3I : S₃.I + 2 ≤ S₂.I := by
                      have hsub : S₃.unpairedUsed ⊆ (S₂.unpairedUsed.erase w₁).erase w₂ := by
                        intro w hw
                        rw [FairState.mem_unpairedUsed_iff] at hw
                        rcases hw with ⟨hwp3, _, hwused3⟩
                        have hw_ne2 : w ≠ w₂ := fun h => hw2_nused (h ▸ hwused3)
                        have hw_ne1 : w ≠ w₁ := by
                          have := (Finset.mem_sdiff.mp hwp3).2; simpa [K] using this
                        refine Finset.mem_erase.mpr ⟨hw_ne2, Finset.mem_erase.mpr ⟨hw_ne1, ?_⟩⟩
                        exact (FairState.mem_unpairedUsed_iff S₂).mpr
                          ⟨(Finset.mem_sdiff.mp hwp3).1, by simp [h2p0, pairedSet], h3used w hwp3 hwused3⟩
                      have h1 := Finset.card_le_card hsub
                      have hw2_in_er : w₂ ∈ S₂.unpairedUsed.erase w₁ :=
                        Finset.mem_erase.mpr ⟨hne.symm, hw2_unp⟩
                      have h2 := Finset.card_erase_add_one hw2_in_er
                      have h3 := Finset.card_erase_add_one hw1_unp
                      change S₃.unpairedUsed.card + 2 ≤ S₂.unpairedUsed.card; omega
                    have hih := ihN (S₃.params.card + S₃.size) (by omega) S₃.acyc.length S₃ le_rfl le_rfl
                      h3c rfl
                    unfold FairState.potDK at hih hpot2_le ⊢
                    rw [← h2act]; omega
            · -- Not normalized: take a normalization step!
              obtain ⟨S', hcomp', hpairs', hact', hpot', _, hlex⟩ := S.exists_normalize_step hcomp hnorm
              rcases hlex with hltN | ⟨heqN, hltM⟩
              · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl
                  hcomp' (hpairs'.trans hpairs)
                rw [hact'] at hih; omega
              · have hih := ihM S'.acyc.length (by omega) S' (by omega) le_rfl
                  hcomp' (hpairs'.trans hpairs)
                rw [hact'] at hih; omega

/-- **Demenkov–Kulikov (2011) `3n - 4d` in Full 16-Gate `B_2`:**
Every unrestricted `B_2` Boolean circuit computing a `d`-dimensional affine disperser
`f : (Fin n → Bool) → Bool` has size at least `3 * n - 4 * d` (`3 * n ≤ C.size + 4 * d`)! -/
theorem affineDisperser_b2_size_ge_3n {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    3 * n ≤ C.size + 4 * d := by
  let S₀ := b2CircuitToFairState C false
  have hcomp0 : S₀.Computes f := b2CircuitToFairState_computes C false (by simpa using hcomp)
  have hbound := potDK_bound hf (S₀.params.card + S₀.size) S₀.acyc.length S₀ le_rfl le_rfl hcomp0 rfl
  have hact : S₀.activeDim = n := b2CircuitToFairState_activeDim C false
  have hpot : S₀.potDK ≤ C.size + n := b2CircuitToFairState_potDK_le C false
  rw [hact] at hbound
  omega

end B2FourNFloor
