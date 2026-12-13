module

public import B2FourNFloor.DemenkovKulikov

/-!
# Tightened LP-Optimal `4n - 8d` and Mishra–Santhanam `4n - 10d` Full-`B_2` Bounds (`B2FourNFloor.FourNMinus8d`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-! ## Tightened LP-Optimal `4n - 8d` Full-`B_2` Lower Bound -/

section
open FairState

/-- Count of equations in `eqs` containing wire `u`. -/
def eqCount (u : ℕ) : List AffEq → ℕ
  | [] => 0
  | e :: rest => (if u ∈ e.vars then 1 else 0) + eqCount u rest

theorem eqCount_pos_iff {u : ℕ} {eqs : List AffEq} :
    0 < eqCount u eqs ↔ ∃ i : Fin eqs.length, u ∈ (eqs[i]).vars := by
  induction eqs with
  | nil =>
      constructor
      · intro h; simp [eqCount] at h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | cons e rest ih =>
      simp only [eqCount]
      by_cases h : u ∈ e.vars
      · simp only [h, ite_true]
        exact ⟨fun _ => ⟨⟨0, Nat.succ_pos _⟩, h⟩, fun _ => by omega⟩
      · simp only [h, ite_false, zero_add]
        rw [ih]
        constructor
        · rintro ⟨i, hi⟩; exact ⟨i.succ, hi⟩
        · rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact absurd hi h
          | succ i' => exact ⟨i', hi⟩

theorem eqCount_ge_two_iff {u : ℕ} {eqs : List AffEq} :
    2 ≤ eqCount u eqs ↔
      ∃ i₁ i₂ : Fin eqs.length, i₁ ≠ i₂ ∧ u ∈ (eqs[i₁]).vars ∧ u ∈ (eqs[i₂]).vars := by
  induction eqs with
  | nil =>
      constructor
      · intro h; simp [eqCount] at h
      · rintro ⟨i, _⟩; exact Fin.elim0 i
  | cons e rest ih =>
      simp only [eqCount]
      by_cases h : u ∈ e.vars
      · simp only [h, ite_true]
        constructor
        · intro hge
          have hpos : 0 < eqCount u rest := by omega
          obtain ⟨j, hj⟩ := eqCount_pos_iff.mp hpos
          exact ⟨⟨0, Nat.succ_pos _⟩, j.succ, (Fin.succ_ne_zero j).symm, h, hj⟩
        · rintro ⟨i₁, i₂, hne, h1, h2⟩
          cases i₁ using Fin.cases with
          | zero =>
              cases i₂ using Fin.cases with
              | zero => exact absurd rfl hne
              | succ j₂ =>
                  have hp : 0 < eqCount u rest := eqCount_pos_iff.mpr ⟨j₂, h2⟩
                  omega
          | succ j₁ =>
              have hp : 0 < eqCount u rest := eqCount_pos_iff.mpr ⟨j₁, h1⟩
              omega
      · simp only [h, ite_false, zero_add]
        rw [ih]
        constructor
        · rintro ⟨j₁, j₂, hne, h1, h2⟩
          exact ⟨j₁.succ, j₂.succ, fun heq => hne (Fin.succ_inj.mp heq), h1, h2⟩
        · rintro ⟨i₁, i₂, hne, h1, h2⟩
          cases i₁ using Fin.cases with
          | zero => exact absurd h1 h
          | succ j₁ =>
              cases i₂ using Fin.cases with
              | zero => exact absurd h2 h
              | succ j₂ =>
                  exact ⟨j₁, j₂, fun heq => hne (congrArg Fin.succ heq), h1, h2⟩

theorem eqCount_eq_one_unique {u : ℕ} {eqs : List AffEq} (h1 : eqCount u eqs = 1) :
    ∀ i₁ i₂ : Fin eqs.length, u ∈ (eqs[i₁]).vars → u ∈ (eqs[i₂]).vars → i₁ = i₂ := by
  intro i₁ i₂ h₁ h₂
  by_contra hne
  have hge : 2 ≤ eqCount u eqs := eqCount_ge_two_iff.mpr ⟨i₁, i₂, hne, h₁, h₂⟩
  omega

theorem acycReadCount_eq_one_spec {u : ℕ} {gs : List AcycGate} (h1 : acycReadCount u gs = 1) :
    ∃ H ∈ gs, (H.left = .wire u ∨ H.right = .wire u) ∧
      (∀ g ∈ gs, g ≠ H → u ∉ awireSet g.left ∧ u ∉ awireSet g.right) := by
  induction gs with
  | nil => simp [acycReadCount] at h1
  | cons g rest ih =>
      simp only [acycReadCount] at h1
      by_cases h : g.left = .wire u ∨ g.right = .wire u
      · simp only [h, ite_true] at h1
        have h0 : acycReadCount u rest = 0 := by omega
        have hnr : u ∉ acycReadSet rest := fun m => by
          have := acycReadCount_pos_iff.mpr m; omega
        refine ⟨g, List.mem_cons_self, h, fun g' hg' hne => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hrest
        · exact absurd rfl hne
        · constructor
          · intro hl; exact hnr (mem_acycReadSet_iff_exists.mpr ⟨g', hrest, Or.inl hl⟩)
          · intro hr; exact hnr (mem_acycReadSet_iff_exists.mpr ⟨g', hrest, Or.inr hr⟩)
      · simp only [h, ite_false, zero_add] at h1
        obtain ⟨H, hH, hHlr, hother⟩ := ih h1
        have hg_no : u ∉ awireSet g.left ∧ u ∉ awireSet g.right := by
          constructor
          · cases hl : g.left with
            | const _ => simp [awireSet]
            | wire x => simp [awireSet]; intro hx; exact h (Or.inl (by rw [hl, hx]))
          · cases hr : g.right with
            | const _ => simp [awireSet]
            | wire x => simp [awireSet]; intro hx; exact h (Or.inr (by rw [hr, hx]))
        refine ⟨H, List.mem_cons_of_mem g hH, hHlr, fun g' hg' hne => ?_⟩
        rcases List.mem_cons.mp hg' with rfl | hrest
        · exact hg_no
        · exact hother g' hrest hne

/-- A single productive step for the `4n - 8d` potential (`pot4n8d = size + 2*q + 4*I`):
strictly shrinks `params.card + size` while either keeping `activeDim` and `pot4n8d ≤`,
or dropping `activeDim` by `1` while dropping `pot4n8d` by at least `8`! -/
def GoodStep4n8d {n : ℕ} (f : (Fin n → Bool) → Bool) (S S' : FairState n) : Prop :=
  S'.Computes f ∧
  S'.params.card + S'.size < S.params.card + S.size ∧
  ((S'.activeDim = S.activeDim ∧ S'.pot4n8d ≤ S.pot4n8d) ∨
   (S'.activeDim + 1 = S.activeDim ∧ S'.pot4n8d + 8 ≤ S.pot4n8d))

/-- Helper: `S.pairs.length ≤ S.params.card` for any `FairState`. -/
theorem FairState.pairs_le_params {n : ℕ} (S : FairState n) : S.pairs.length ≤ S.params.card :=
  pairs_length_le_params S.hPairs

/-- **Case 1a:** An unused paired parameter `p ∈ pairedSet S.pairs` (`¬ S.wireUsed p`).
Fix its partner `r := b` via `PFConst`: `Δa = 0, Δq = -1, ΔI ≤ 0, Δs ≤ 0 ⇒ ΔW ≤ -2`! -/
theorem step4n8d_case1a {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f)
    (p : ℕ) (hp : p ∈ pairedSet S.pairs) (hnused : ¬ S.wireUsed p) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  obtain ⟨idx, r, a, b, hp_par, hr_par, hne, hp_ni, hr_ni, _, hval_r, _, hcase⟩ :=
    FairState.findPairPartner S.hPairs hp
  have hcase_r : (S.pairs[idx].p = r ∧ S.pairs[idx].r = p ∧ S.pairs[idx].a = b ∧ S.pairs[idx].b = a) ∨
      (S.pairs[idx].p = p ∧ S.pairs[idx].r = r ∧ S.pairs[idx].a = a ∧ S.pairs[idx].b = b) :=
    hcase.symm
  let S' := S.applySubstConst r hr_par b (S.pairs.eraseIdx idx.val) hval_r
  have hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S.pairs (Function.update u' r b) :=
    FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase_r hr_ni
  obtain ⟨hcomp', heqlen', hacyc', hused', _⟩ :=
    S.applySubstConst_spec hcomp r hr_par b (S.pairs.eraseIdx idx.val) hval_r hpair_emb
  have heqlen'' : S'.eqs.length = S.eqs.length := heqlen'
  have hacyc'' : acycReadCount r S.acyc + S'.acyc.length ≤ S.acyc.length := hacyc'
  have hp_card : S'.params.card + 1 = S.params.card := by
    change (S.params.erase r).card + 1 = S.params.card
    exact Finset.card_erase_add_one hr_par
  have hq_len : S'.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have hact' : S'.activeDim = S.activeDim := by
    unfold FairState.activeDim; omega
  have hsz' : S'.size ≤ S.size := by
    unfold FairState.size; omega
  have hI' : S'.I ≤ S.I := by
    refine Finset.card_le_card fun w hw => ?_
    rw [FairState.mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp', hwnp', hwused'⟩
    have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp'
    have hwr : w ≠ r := Finset.ne_of_mem_erase hwp'
    have hwused : S.wireUsed w := hused' w hwp' hwused'
    have hwp_ne : w ≠ p := fun h => hnused (h ▸ hwused)
    have hwnp : w ∉ pairedSet S.pairs := by
      intro hm
      obtain ⟨j, hmem_j⟩ : ∃ j : Fin S.pairs.length, w = (S.pairs[j]).p ∨ w = (S.pairs[j]).r := by
        clear hcomp' hcomp hpair_emb hused' hwused hwused' hact' hsz' hp_card hq_len hle_pq heqlen'' hacyc''
        have hgen : ∀ (ps : List PairEntry), w ∈ pairedSet ps →
            ∃ j : Fin ps.length, w = (ps[j]).p ∨ w = (ps[j]).r := by
          intro ps
          induction ps with
          | nil => intro h; simp [pairedSet] at h
          | cons hd tl ih =>
              intro h; simp only [pairedSet, Finset.mem_insert] at h
              rcases h with rfl | rfl | htl
              · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inl rfl⟩
              · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inr rfl⟩
              · obtain ⟨j, hj⟩ := ih htl; exact ⟨j.succ, hj⟩
        exact hgen S.pairs hm
      by_cases hji : j = idx
      · subst hji
        rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
        · rw [h1, h2] at hmem_j; exact hmem_j.elim hwp_ne hwr
        · rw [h1, h2] at hmem_j; exact hmem_j.elim hwr hwp_ne
      · have hmem_er : S.pairs[j] ∈ S.pairs.eraseIdx idx.val :=
          (mem_eraseIdx_iff_exists_ne idx).mpr ⟨j, hji, rfl⟩
        rcases hmem_j with rfl | rfl
        · exact hwnp' (mem_pairedSet_of_mem hmem_er)
        · exact hwnp' (mem_pairedSet_r_of_mem hmem_er)
    exact ⟨hwp, hwnp, hwused⟩
  refine ⟨S', hcomp', by omega, Or.inl ⟨hact', ?_⟩⟩
  unfold FairState.pot4n8d; omega

/-- Helper: `pairedSet ps \ pairedSet (ps.eraseIdx idx)` is contained in `{ps[idx].p, ps[idx].r}`! -/
theorem mem_pairedSet_of_not_mem_eraseIdx {ps : List PairEntry} (idx : Fin ps.length)
    {w : ℕ} (hw : w ∈ pairedSet ps) (hni : w ∉ pairedSet (ps.eraseIdx idx.val)) :
    w = (ps[idx]).p ∨ w = (ps[idx]).r := by
  have hgen : ∀ (l : List PairEntry) (w : ℕ), w ∈ pairedSet l →
      ∃ j : Fin l.length, w = (l[j]).p ∨ w = (l[j]).r := by
    intro l w
    induction l with
    | nil => intro h; simp [pairedSet] at h
    | cons hd tl ih =>
        intro h; simp only [pairedSet, Finset.mem_insert] at h
        rcases h with rfl | rfl | htl
        · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inl rfl⟩
        · exact ⟨⟨0, Nat.succ_pos _⟩, Or.inr rfl⟩
        · obtain ⟨j, hj⟩ := ih htl; exact ⟨j.succ, hj⟩
  obtain ⟨j, hj⟩ := hgen ps w hw
  by_cases hji : j = idx
  · exact hji ▸ hj
  · exfalso
    have hmem : ps[j] ∈ ps.eraseIdx idx.val := (mem_eraseIdx_iff_exists_ne idx).mpr ⟨j, hji, rfl⟩
    rcases hj with rfl | rfl
    · exact hni (mem_pairedSet_of_mem hmem)
    · exact hni (mem_pairedSet_r_of_mem hmem)

/-- **Case 1b:** A paired parameter `p ∈ pairedSet S.pairs` with `deg(p) ≥ 2` (`eqCount + acycReadCount ≥ 2`).
Fix `p := a` via `PFConst` (+ 0, 1, or 2 `D3` steps): `Δa = 0, Δq = -1, ΔI ≤ +1, Δs ≤ -2 ⇒ ΔW ≤ 0`! -/
theorem step4n8d_case1b {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnorm : S.IsNormalized)
    (p : ℕ) (hp : p ∈ pairedSet S.pairs)
    (hdeg : 2 ≤ eqCount p S.eqs + acycReadCount p S.acyc) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  obtain ⟨idx, r, a, b, hp_par, hr_par, hne, hp_ni, hr_ni, hval_p, _, _, hcase⟩ :=
    FairState.findPairPartner S.hPairs hp
  let S₁ := S.applySubstConst p hp_par a (S.pairs.eraseIdx idx.val) hval_p
  have hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S.pairs (Function.update u' p a) :=
    FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase hp_ni
  obtain ⟨h1c, h1eqlen, h1acyc, h1used, h1cards⟩ :=
    S.applySubstConst_spec hcomp p hp_par a (S.pairs.eraseIdx idx.val) hval_p hpair_emb
  have h1eqlen' : S₁.eqs.length = S.eqs.length := h1eqlen
  have h1acyc' : acycReadCount p S.acyc + S₁.acyc.length ≤ S.acyc.length := h1acyc
  have h1pcard : S₁.params.card + 1 = S.params.card := by
    change (S.params.erase p).card + 1 = S.params.card
    exact Finset.card_erase_add_one hp_par
  have h1qlen : S₁.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have h1act : S₁.activeDim = S.activeDim := by unfold FairState.activeDim; omega
  have h1I : S₁.I ≤ S.I + 1 := by
    have hsub : S₁.unpairedUsed ⊆ insert r S.unpairedUsed := by
      intro w hw
      rw [FairState.mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp1, hwnp1, hwused1⟩
      by_cases hwr : w = r
      · exact hwr ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ((FairState.mem_unpairedUsed_iff S).mpr ?_)
        have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp1
        have hwp_ne : w ≠ p := Finset.ne_of_mem_erase hwp1
        have hwnp : w ∉ pairedSet S.pairs := by
          intro hm
          rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp1 with h1 | h2
          · rcases hcase with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
          · rcases hcase with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
        exact ⟨hwp, hwnp, h1used w hwp1 hwused1⟩
    calc S₁.I ≤ (insert r S.unpairedUsed).card := Finset.card_le_card hsub
      _ ≤ S.unpairedUsed.card + 1 := Finset.card_insert_le _ _
  -- Split on acycReadCount p S.acyc ≥ 2, vs (≥ 1 and eqCount ≥ 1), vs eqCount ≥ 2!
  by_cases ha2 : 2 ≤ acycReadCount p S.acyc
  · have h1sz : S₁.size + 2 ≤ S.size := by unfold FairState.size; omega
    refine ⟨S₁, h1c, by omega, Or.inl ⟨h1act, ?_⟩⟩
    unfold FairState.pot4n8d; omega
  · by_cases ha1 : 1 ≤ acycReadCount p S.acyc
    · have he1 : 0 < eqCount p S.eqs := by omega
      obtain ⟨j, hj⟩ := eqCount_pos_iff.mp he1
      let j1 : Fin S₁.eqs.length := ⟨j.val, h1eqlen'.symm ▸ j.isLt⟩
      have hwt2 : (S₁.eqs[j1]).vars.card ≤ 2 := by
        have hc : (S₁.eqs[j1]).vars.card =
            if p ∈ (S.eqs[j]).vars then (S.eqs[j]).vars.card - 1 else (S.eqs[j]).vars.card := h1cards j
        have h3 : (S.eqs[j]).vars.card = 3 := hnorm.2.1 (S.eqs[j]) (List.getElem_mem j.isLt)
        rw [hc]; simp only [hj, ite_true, h3]; omega
      obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, _, _, _, _, _⟩ := S₁.applyD3 j1 hwt2
      have h1sz : S₁.size + 1 ≤ S.size := by unfold FairState.size; omega
      refine ⟨S₂, h2c f h1c, by rw [h2par]; omega, Or.inl ⟨h2act.trans h1act, ?_⟩⟩
      unfold FairState.pot4n8d; rw [h2pairs]; omega
    · have he2 : 2 ≤ eqCount p S.eqs := by omega
      obtain ⟨j₁, j₂, hjne, hj₁, hj₂⟩ := eqCount_ge_two_iff.mp he2
      let j1 : Fin S₁.eqs.length := ⟨j₁.val, h1eqlen'.symm ▸ j₁.isLt⟩
      let j2 : Fin S₁.eqs.length := ⟨j₂.val, h1eqlen'.symm ▸ j₂.isLt⟩
      have hj12_ne : j2 ≠ j1 := fun h => hjne (Fin.ext (congrArg Fin.val h).symm)
      have hwt_j1 : (S₁.eqs[j1]).vars.card ≤ 2 := by
        have hc : (S₁.eqs[j1]).vars.card =
            if p ∈ (S.eqs[j₁]).vars then (S.eqs[j₁]).vars.card - 1 else (S.eqs[j₁]).vars.card := h1cards j₁
        have h3 : (S.eqs[j₁]).vars.card = 3 := hnorm.2.1 (S.eqs[j₁]) (List.getElem_mem j₁.isLt)
        rw [hc]; simp only [hj₁, ite_true, h3]; omega
      have hwt_j2 : (S₁.eqs[j2]).vars.card ≤ 2 := by
        have hc : (S₁.eqs[j2]).vars.card =
            if p ∈ (S.eqs[j₂]).vars then (S.eqs[j₂]).vars.card - 1 else (S.eqs[j₂]).vars.card := h1cards j₂
        have h3 : (S.eqs[j₂]).vars.card = 3 := hnorm.2.1 (S.eqs[j₂]) (List.getElem_mem j₂.isLt)
        rw [hc]; simp only [hj₂, ite_true, h3]; omega
      obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, h2map, _, _, _, _⟩ := S₁.applyD3 j1 hwt_j1
      obtain ⟨e', he', he'card, _⟩ := h2map j2 hj12_ne
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he'
      let kfin : Fin S₂.eqs.length := ⟨k, hk⟩
      have hwt_k : (S₂.eqs[kfin]).vars.card ≤ 2 := he'card.trans hwt_j2
      obtain ⟨S₃, h3c, h3par, h3pairs, h3act, _, _, h3sz, h3I, _, _, _, _, _⟩ := S₂.applyD3 kfin hwt_k
      have h1sz : S₁.size ≤ S.size := by unfold FairState.size; omega
      refine ⟨S₃, h3c f (h2c f h1c), by rw [h3par, h2par]; omega, Or.inl ⟨(h3act.trans h2act).trans h1act, ?_⟩⟩
      unfold FairState.pot4n8d; rw [h3pairs, h2pairs]; omega

/-- **Case 2a (`H ∈ eqs`):** Pair `pr = S.pairs[idx]` has both `pr.p` and `pr.r` appearing in the
SAME equation `S.eqs[i]` (and nowhere else in `eqs`, `acyc`, or `outWire`).
`PFXor` cancels BOTH from `S.eqs[i]` (weight `3 → 1`), then `D3` deletes it while `pr.r` is unused! -/
theorem step4n8d_case2_eq {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hnorm : S.IsNormalized) (hns : ¬ S.IsSimpleOutput)
    (idx : Fin S.pairs.length) (i : Fin S.eqs.length)
    (hp_in : (S.pairs[idx]).p ∈ (S.eqs[i]).vars) (hr_in : (S.pairs[idx]).r ∈ (S.eqs[i]).vars)
    (hp_deg : eqCount (S.pairs[idx]).p S.eqs + acycReadCount (S.pairs[idx]).p S.acyc = 1)
    (hr_deg : eqCount (S.pairs[idx]).r S.eqs + acycReadCount (S.pairs[idx]).r S.acyc = 1) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  let pr := S.pairs[idx]
  have hp_in' : pr.p ∈ (S.eqs[i]).vars := hp_in
  have hr_in' : pr.r ∈ (S.eqs[i]).vars := hr_in
  have hp_deg' : eqCount pr.p S.eqs + acycReadCount pr.p S.acyc = 1 := hp_deg
  have hr_deg' : eqCount pr.r S.eqs + acycReadCount pr.r S.acyc = 1 := hr_deg
  have hpr_mem : pr ∈ S.pairs := List.getElem_mem idx.isLt
  have hp_par : pr.p ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_of_mem hpr_mem)
  have hr_par : pr.r ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_r_of_mem hpr_mem)
  have hne : pr.r ≠ pr.p := by
    have hgen : ∀ (ps : List PairEntry), PairsValid S.params ps → ∀ q ∈ ps, q.r ≠ q.p := by
      intro ps; induction ps with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
          rintro ⟨_, _, hne1, _, _, htl⟩ q hq
          rcases List.mem_cons.mp hq with rfl | ht
          · exact hne1.symm
          · exact ih htl q ht
    exact hgen S.pairs S.hPairs pr hpr_mem
  have hp_eq1 : eqCount pr.p S.eqs = 1 := by
    have := eqCount_pos_iff.mpr ⟨i, hp_in'⟩; omega
  have hr_eq1 : eqCount pr.r S.eqs = 1 := by
    have := eqCount_pos_iff.mpr ⟨i, hr_in'⟩; omega
  have hp_nread : pr.p ∉ acycReadSet S.acyc := fun m => by
    have := acycReadCount_pos_iff.mpr m; omega
  have hr_nread : pr.r ∉ acycReadSet S.acyc := fun m => by
    have := acycReadCount_pos_iff.mpr m; omega
  have hp_nout : S.outWire ≠ .wire pr.p := S.param_not_out_of_not_simple hns hp_par
  have hr_nout : S.outWire ≠ .wire pr.r := S.param_not_out_of_not_simple hns hr_par
  let S₁ := S.applyPFXor idx
  have h1c : S₁.Computes f := S.applyPFXor_computes hcomp idx
  let c : ZMod 2 := pr.a + pr.b + 1
  have h1eqlen : S₁.eqs.length = S.eqs.length := by simp [S₁, FairState.applyPFXor]
  have h1pcard : S₁.params.card + 1 = S.params.card := by
    change (S.params.erase pr.p).card + 1 = S.params.card
    exact Finset.card_erase_add_one hp_par
  have h1qlen : S₁.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have h1act : S₁.activeDim = S.activeDim := by unfold FairState.activeDim; omega
  have h1acyc_le : S₁.acyc.length ≤ S.acyc.length :=
    simplifyAcyc_length_le _ S.acyc
  -- Check that pr.r is completely unused in S₁!
  have hr_nused1 : ¬ S₁.wireUsed pr.r := by
    rintro (⟨e', he', hre'⟩ | hread | hout)
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      let jf : Fin S.eqs.length := ⟨j, hj⟩
      change pr.r ∈ (FairState.substAffEqLit pr.p pr.r c (S.eqs[jf])).vars at hre'
      by_cases hji : jf = i
      · subst hji
        unfold FairState.substAffEqLit at hre'
        simp only [hp_in', ite_true] at hre'
        rw [Finset.mem_symmDiff] at hre'
        rcases hre' with ⟨_, hnr⟩ | ⟨_, hne2⟩
        · exact hnr (Finset.mem_singleton_self _)
        · exact hne2 (Finset.mem_erase.mpr ⟨hne, hr_in'⟩)
      · have hp_nj : pr.p ∉ (S.eqs[jf]).vars := fun m => hji (eqCount_eq_one_unique hp_eq1 jf i m hp_in')
        have hr_nj : pr.r ∉ (S.eqs[jf]).vars := fun m => hji (eqCount_eq_one_unique hr_eq1 jf i m hr_in')
        unfold FairState.substAffEqLit at hre'
        simp only [hp_nj, ite_false] at hre'
        exact hr_nj hre'
    · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc)
        (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
        (P := fun x => x ≠ pr.r) S.hAcyc
        (fun x hx u neg hxu => by
          by_cases hxp : x = pr.p
          · exact absurd (hxp ▸ hx) hp_nread
          · simp only [Function.update_of_ne hxp, FairState.idEnv] at hxu
            injection hxu with hu _; subst hu; intro h; exact hr_nread (h ▸ hx))
        (fun g hg u neg hgu => by
          have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
          simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
          injection hgu with hu _; subst hu
          exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hr_par) g hg)
      exact h12.1 pr.r hread (Finset.mem_union_left _ hr_par) rfl
    · change (mapOutByEnv (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2
        S.outWire S.outNeg).1 = .wire pr.r at hout
      dsimp only [mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc)
                  (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
                  (P := fun u => u ≠ pr.r) S.hAcyc
                  (fun z hz u neg' hzu => by
                    by_cases hzp : z = pr.p
                    · exact absurd (hzp ▸ hz) hp_nread
                    · simp only [Function.update_of_ne hzp, FairState.idEnv] at hzu
                      injection hzu with hu _; subst hu; intro h; exact hr_nread (h ▸ hz))
                  (fun g hg u neg' hgu => by
                    have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
                    simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
                    injection hgu with hu _; subst hu
                    exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hr_par) g hg)
                exact h12.2 x hxr pr.r neg hres (Finset.mem_union_left _ hr_par) rfl
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxp : x = pr.p
                · exact hp_nout (hxp ▸ how)
                · simp only [Function.update_of_ne hxp, FairState.idEnv] at hres
                  injection hres with hx' _; exact hr_nout (hx' ▸ how)
  -- Every used wire in S₁ (other than pr.r, which is unused!) was already used in S!
  have h1I : S₁.I ≤ S.I := by
    refine Finset.card_le_card fun w hw => ?_
    rw [FairState.mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp1, hwnp1, hwused1⟩
    have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp1
    have hwp_ne : w ≠ pr.p := Finset.ne_of_mem_erase hwp1
    have hwr_ne : w ≠ pr.r := fun h => hr_nused1 (h ▸ hwused1)
    have hwnp : w ∉ pairedSet S.pairs := by
      intro hm
      rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp1 with h1 | h2
      · exact hwp_ne h1
      · exact hwr_ne h2
    refine ⟨hwp, hwnp, ?_⟩
    rcases hwused1 with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      rcases Finset.mem_insert.mp (FairState.substAffEqLit_vars_subset pr.p pr.r c e hne hwe') with rfl | h2
      · exact absurd rfl hwr_ne
      · exact Or.inl ⟨e, he, Finset.mem_of_mem_erase h2⟩
    · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc)
        (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
        (P := fun x => x = pr.r ∨ (x ∈ S.params → S.wireUsed x)) S.hAcyc
        (fun x hx u neg hxu => by
          by_cases hxp : x = pr.p
          · subst hxp; simp only [Function.update_self] at hxu; injection hxu with hu _; exact Or.inl hu.symm
          · simp only [Function.update_of_ne hxp, FairState.idEnv] at hxu
            injection hxu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hx))
        (fun g hg u neg hgu => by
          have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
          simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
          injection hgu with hu _; subst hu
          exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact (h12.1 w hread (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
    · change (mapOutByEnv (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2
        S.outWire S.outNeg).1 = .wire w at hout
      dsimp only [mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc)
                  (env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c)))
                  (P := fun u => u = pr.r ∨ (u ∈ S.params → S.wireUsed u)) S.hAcyc
                  (fun z hz u neg' hzu => by
                    by_cases hzp : z = pr.p
                    · subst hzp; simp only [Function.update_self] at hzu; injection hzu with hu _; exact Or.inl hu.symm
                    · simp only [Function.update_of_ne hzp, FairState.idEnv] at hzu
                      injection hzu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hz))
                  (fun g hg u neg' hgu => by
                    have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
                    simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
                    injection hgu with hu _; subst hu
                    exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact (h12.2 x hxr w neg hres (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxp : x = pr.p
                · subst hxp; simp only [Function.update_self] at hres; injection hres with hw' _
                  exact absurd hw'.symm hwr_ne
                · simp only [Function.update_of_ne hxp, FairState.idEnv] at hres
                  injection hres with hw' _; subst hw'; exact Or.inr (Or.inr how)
  -- Equation i in S₁ has weight ≤ 1 ≤ 2 ⇒ apply D3!
  let i1 : Fin S₁.eqs.length := ⟨i.val, h1eqlen.symm ▸ i.isLt⟩
  have hwt2 : (S₁.eqs[i1]).vars.card ≤ 2 := by
    have hget : S₁.eqs[i1] = FairState.substAffEqLit pr.p pr.r c (S.eqs[i]) := by
      dsimp only [S₁, FairState.applyPFXor]
      exact List.getElem_map (f := FairState.substAffEqLit pr.p pr.r c)
    rw [hget]
    unfold FairState.substAffEqLit
    simp only [hp_in', ite_true]
    have hsub : symmDiff ((S.eqs[i]).vars.erase pr.p) {pr.r} ⊆ ((S.eqs[i]).vars.erase pr.p).erase pr.r := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_erase.mpr ⟨by simpa using h2, h1⟩
      · exact absurd (Finset.mem_erase.mpr ⟨hne, hr_in'⟩) (by rwa [← Finset.mem_singleton.mp h1])
    have h3 : (S.eqs[i]).vars.card = 3 := hnorm.2.1 (S.eqs[i]) (List.getElem_mem i.isLt)
    have hr_er : pr.r ∈ (S.eqs[i]).vars.erase pr.p := Finset.mem_erase.mpr ⟨hne, hr_in⟩
    calc (symmDiff ((S.eqs[i]).vars.erase pr.p) {pr.r}).card
        ≤ (((S.eqs[i]).vars.erase pr.p).erase pr.r).card := Finset.card_le_card hsub
      _ = ((S.eqs[i]).vars.erase pr.p).card - 1 := Finset.card_erase_of_mem hr_er
      _ = (S.eqs[i]).vars.card - 1 - 1 := by rw [Finset.card_erase_of_mem hp_in]
      _ ≤ 2 := by omega
  obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, _, _, _, _, _⟩ := S₁.applyD3 i1 hwt2
  have h1sz : S₁.size ≤ S.size := by unfold FairState.size; omega
  refine ⟨S₂, h2c f h1c, by rw [h2par]; omega, Or.inl ⟨h2act.trans h1act, ?_⟩⟩
  unfold FairState.pot4n8d; rw [h2pairs]; omega

/-- **Case 2b (`H ∈ acyc`):** Pair `pr = S.pairs[idx]` has both `pr.p` and `pr.r` feeding ONLY
the single acyclic gate `H ∈ S.acyc` (and nowhere in `eqs` or `outWire`).
By `b2Op_pair_collapse`, one of `pr.p := pr.a`, `pr.r := pr.b`, or `PFXor` turns `H` into a constant
(`.elim (.const _)`) so `H` is deleted AND the surviving partner becomes unused (`ΔW ≤ -3`)! -/
theorem step4n8d_case2_acyc {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (hns : ¬ S.IsSimpleOutput)
    (idx : Fin S.pairs.length) (H : AcycGate) (hH : H ∈ S.acyc)
    (hp_inH : H.left = .wire (S.pairs[idx]).p ∨ H.right = .wire (S.pairs[idx]).p)
    (hr_inH : H.left = .wire (S.pairs[idx]).r ∨ H.right = .wire (S.pairs[idx]).r)
    (hp_deg : eqCount (S.pairs[idx]).p S.eqs + acycReadCount (S.pairs[idx]).p S.acyc = 1)
    (hr_deg : eqCount (S.pairs[idx]).r S.eqs + acycReadCount (S.pairs[idx]).r S.acyc = 1) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  let pr := S.pairs[idx]
  have hp_inH' : H.left = .wire pr.p ∨ H.right = .wire pr.p := hp_inH
  have hr_inH' : H.left = .wire pr.r ∨ H.right = .wire pr.r := hr_inH
  have hp_deg' : eqCount pr.p S.eqs + acycReadCount pr.p S.acyc = 1 := hp_deg
  have hr_deg' : eqCount pr.r S.eqs + acycReadCount pr.r S.acyc = 1 := hr_deg
  have hpr_mem : pr ∈ S.pairs := List.getElem_mem idx.isLt
  obtain ⟨idx', r', a', b', hp_par, hr'_par, hne', hp_ni', hr'_ni', hval_p', hval_r', _, hcase'⟩ :=
    FairState.findPairPartner S.hPairs (mem_pairedSet_of_mem hpr_mem)
  -- Recover idx' = idx, r' = pr.r, a' = pr.a, b' = pr.b directly!
  have hidx_eq : idx' = idx := by
    by_contra hne_i
    have hmem_er : S.pairs[idx] ∈ S.pairs.eraseIdx idx'.val :=
      (mem_eraseIdx_iff_exists_ne idx').mpr ⟨idx, Ne.symm hne_i, rfl⟩
    exact hp_ni' (mem_pairedSet_of_mem hmem_er)
  subst idx'
  have hpr_eq : r' = pr.r ∧ a' = pr.a ∧ b' = pr.b := by
    rcases hcase' with ⟨_, h1, h2, h3⟩ | ⟨h1, _, _, _⟩
    · exact ⟨h1.symm, h2.symm, h3.symm⟩
    · exact absurd h1 hne'
  rcases hpr_eq with ⟨rfl, rfl, rfl⟩
  have hne : pr.p ≠ pr.r := hne'
  have hp_eq0 : ∀ e ∈ S.eqs, pr.p ∉ e.vars := by
    intro e he hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hp1 : 0 < eqCount pr.p S.eqs := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hmem⟩
    have ha1 : 0 < acycReadCount pr.p S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hp_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hr_eq0 : ∀ e ∈ S.eqs, pr.r ∉ e.vars := by
    intro e he hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have hr1 : 0 < eqCount pr.r S.eqs := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hmem⟩
    have ha1 : 0 < acycReadCount pr.r S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hr_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hp_a1 : acycReadCount pr.p S.acyc = 1 := by
    have ha1 : 0 < acycReadCount pr.p S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hp_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hr_a1 : acycReadCount pr.r S.acyc = 1 := by
    have ha1 : 0 < acycReadCount pr.r S.acyc :=
      acycReadCount_pos_iff.mpr (mem_acycReadSet_iff_exists.mpr ⟨H, hH, by
        rcases hr_inH' with hl | hr
        · exact Or.inl (by simp [hl, awireSet])
        · exact Or.inr (by simp [hr, awireSet])⟩)
    omega
  have hp_other : ∀ g ∈ S.acyc, g ≠ H → pr.p ∉ awireSet g.left ∧ pr.p ∉ awireSet g.right := by
    obtain ⟨H', hH', hH'lr, hoth⟩ := acycReadCount_eq_one_spec hp_a1
    have hHH' : H = H' := by
      by_contra hneH
      have hno := hoth H hH hneH
      rcases hp_inH' with hl | hr
      · exact hno.1 (by simp [hl, awireSet])
      · exact hno.2 (by simp [hr, awireSet])
    exact hHH' ▸ hoth
  have hr_other : ∀ g ∈ S.acyc, g ≠ H → pr.r ∉ awireSet g.left ∧ pr.r ∉ awireSet g.right := by
    obtain ⟨H', hH', hH'lr, hoth⟩ := acycReadCount_eq_one_spec hr_a1
    have hHH' : H = H' := by
      by_contra hneH
      have hno := hoth H hH hneH
      rcases hr_inH' with hl | hr
      · exact hno.1 (by simp [hl, awireSet])
      · exact hno.2 (by simp [hr, awireSet])
    exact hHH' ▸ hoth
  have hH_lr : (H.left = .wire pr.p ∧ H.right = .wire pr.r) ∨ (H.left = .wire pr.r ∧ H.right = .wire pr.p) := by
    rcases hp_inH' with hl | hr <;> rcases hr_inH' with hl' | hr'
    · rw [hl] at hl'; injection hl' with e; exact absurd e hne
    · exact Or.inl ⟨hl, hr'⟩
    · exact Or.inr ⟨hl', hr⟩
    · rw [hr] at hr'; injection hr' with e; exact absurd e hne
  have hH_av_l : ∀ x, H.left = .wire x → x ∈ S.params ∪ S.auxs := by
    intro x hx
    rcases hH_lr with ⟨hl, _⟩ | ⟨hl, _⟩
    · rw [hl] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hp_par
    · rw [hl] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hr'_par
  have hH_av_r : ∀ x, H.right = .wire x → x ∈ S.params ∪ S.auxs := by
    intro x hx
    rcases hH_lr with ⟨_, hr⟩ | ⟨_, hr⟩
    · rw [hr] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hr'_par
    · rw [hr] at hx; injection hx with hx; exact hx ▸ Finset.mem_union_left _ hp_par
  have hp_nout : S.outWire ≠ .wire pr.p := S.param_not_out_of_not_simple hns hp_par
  have hr_nout : S.outWire ≠ .wire pr.r := S.param_not_out_of_not_simple hns hr'_par
  have hle_pq := S.pairs_le_params
  -- Helper for fixing one endpoint `u := val_u` when H becomes constant under `u := val_u`
  have hconst_branch : ∀ (u s : ℕ) (val_u : ZMod 2)
      (hu_par : u ∈ S.params) (hs_par : s ∈ S.params) (hus : u ≠ s)
      (hval_u : PairsValid (S.params.erase u) (S.pairs.eraseIdx idx.val))
      (hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
        inPairZeroSet S.pairs (Function.update u' u val_u))
      (hpair_eq : (pr.p = u ∧ pr.r = s) ∨ (pr.p = s ∧ pr.r = u))
      (hs_eq0 : ∀ e ∈ S.eqs, s ∉ e.vars) (hs_nout : S.outWire ≠ .wire s)
      (hs_other : ∀ g ∈ S.acyc, g ≠ H → s ∉ awireSet g.left ∧ s ∉ awireSet g.right)
      (hH_c : ∃ c_H, simplifyOneGate (Function.update FairState.idEnv u (.const (z2ToBool val_u))) H =
        .elim (.const c_H)),
      ∃ S' : FairState n, GoodStep4n8d f S S' := by
    intro u s val_u hu_par hs_par hus hval_u hpair_emb hpair_eq hs_eq0 hs_nout hs_other hH_c
    let S' := S.applySubstConst u hu_par val_u (S.pairs.eraseIdx idx.val) hval_u
    obtain ⟨hcomp', heqlen', _, hused', _⟩ :=
      S.applySubstConst_spec hcomp u hu_par val_u (S.pairs.eraseIdx idx.val) hval_u hpair_emb
    let env := Function.update FairState.idEnv u (.const (z2ToBool val_u))
    have hclean := FairState.simplifyAcyc_elim_const_gate_clean S.hAcyc env H hH hH_av_l hH_av_r
      s (Finset.mem_union_left _ hs_par)
      (fun g hg => by
        have hne_g : g.id ≠ u := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu_par) g hg
        simp [env, Function.update_of_ne hne_g, FairState.idEnv])
      hs_other
      (fun w _ hws neg hwu => by
        by_cases hwu' : w = u
        · subst hwu'; simp [env] at hwu
        · simp only [env, Function.update_of_ne hwu', FairState.idEnv] at hwu
          injection hwu with h1 _; exact hws h1)
      hH_c
    have hsz' : S'.size + 1 ≤ S.size := by
      have hlen : S'.acyc.length + 1 ≤ S.acyc.length := hclean.1
      have heq : S'.eqs.length = S.eqs.length := heqlen'
      unfold FairState.size; omega
    have hs_nused : ¬ S'.wireUsed s := by
      rintro (⟨e', he', hse'⟩ | hread | hout)
      · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        exact hs_eq0 e he (Finset.mem_of_mem_erase (FairState.substAffEqConst_vars_subset u val_u e hse'))
      · exact hclean.2.1 hread
      · change (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1 = .wire s at hout
        dsimp only [mapOutByEnv] at hout
        cases hres : resolveAWire (simplifyAcyc env S.acyc).2 S.outWire with
        | const _ => simp [hres] at hout
        | lit y neg =>
            simp only [hres] at hout; injection hout with hy; subst y
            cases how : S.outWire with
            | const _ => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                have hxs : x ≠ s := fun h => hs_nout (h ▸ how)
                by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
                · exact hclean.2.2 x hxr hxs neg hres
                · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                    hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                  rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                  by_cases hxu : x = u
                  · subst hxu; simp [env] at hres
                  · simp only [env, Function.update_of_ne hxu, FairState.idEnv] at hres
                    injection hres with hx' _; exact hxs hx'
    have hI' : S'.I ≤ S.I := by
      refine Finset.card_le_card fun w hw => ?_
      rw [FairState.mem_unpairedUsed_iff] at hw ⊢
      rcases hw with ⟨hwp', hwnp', hwused'⟩
      have hwu_ne : w ≠ u := Finset.ne_of_mem_erase hwp'
      have hws_ne : w ≠ s := fun h => hs_nused (h ▸ hwused')
      have hwnp : w ∉ pairedSet S.pairs := by
        intro hm
        rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp' with h1 | h2
        · rcases hpair_eq with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact hwu_ne (h1.trans e1)
          · exact hws_ne (h1.trans e1)
        · rcases hpair_eq with ⟨_, e2⟩ | ⟨_, e2⟩
          · exact hws_ne (h2.trans e2)
          · exact hwu_ne (h2.trans e2)
      exact ⟨Finset.mem_of_mem_erase hwp', hwnp, hused' w hwp' hwused'⟩
    have hp_card : S'.params.card + 1 = S.params.card := by
      change (S.params.erase u).card + 1 = S.params.card
      exact Finset.card_erase_add_one hu_par
    have hq_len : S'.pairs.length + 1 = S.pairs.length := by
      change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
      rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
    have hact' : S'.activeDim = S.activeDim := by unfold FairState.activeDim; omega
    refine ⟨S', hcomp', by omega, Or.inl ⟨hact', ?_⟩⟩
    unfold FairState.pot4n8d; omega
  -- Helper for the PFXor branch when H becomes constant under `pr.p := pr.r + (pr.a + pr.b + 1)`
  have hxor_branch : ∀ (hH_c : ∃ c_H,
      simplifyOneGate (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H =
        .elim (.const c_H)),
      ∃ S' : FairState n, GoodStep4n8d f S S' := by
    intro hH_c
    let c : ZMod 2 := pr.a + pr.b + 1
    let S' := S.applyPFXor idx
    have hcomp' : S'.Computes f := S.applyPFXor_computes hcomp idx
    let env := Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool c))
    -- Direct cleanup induction on `S.acyc` using that both `pr.p` and `pr.r` appear only in `H`.
    have hclean : (simplifyAcyc env S.acyc).1.length + 1 ≤ S.acyc.length ∧
        pr.r ∉ acycReadSet (simplifyAcyc env S.acyc).1 ∧
        (∀ w ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset,
          w ≠ pr.p → w ≠ pr.r → ∀ neg, (simplifyAcyc env S.acyc).2 w ≠ .lit pr.r neg) := by
      have hgen : ∀ (avail : Finset ℕ) (gs : List AcycGate),
          AcycValid avail gs → H ∈ gs →
          (∀ x, H.left = .wire x → x ∈ avail) → (∀ x, H.right = .wire x → x ∈ avail) →
          pr.p ∈ avail → pr.r ∈ avail →
          ∀ (e : ℕ → SymVal),
            (∀ g ∈ gs, e g.id = .lit g.id false) →
            (∀ g ∈ gs, g ≠ H → pr.p ∉ awireSet g.left ∧ pr.p ∉ awireSet g.right ∧
              pr.r ∉ awireSet g.left ∧ pr.r ∉ awireSet g.right) →
            (∀ w ∈ acycReadSet gs, w ≠ pr.p → w ≠ pr.r → ∀ neg, e w ≠ .lit pr.r neg) →
            (∃ c_H, simplifyOneGate e H = .elim (.const c_H)) →
            (simplifyAcyc e gs).1.length + 1 ≤ gs.length ∧
            pr.r ∉ acycReadSet (simplifyAcyc e gs).1 ∧
            (∀ w ∈ acycReadSet gs ∪ (gs.map AcycGate.id).toFinset,
              w ≠ pr.p → w ≠ pr.r → ∀ neg, (simplifyAcyc e gs).2 w ≠ .lit pr.r neg) := by
        intro avail gs
        induction gs generalizing avail with
        | nil => intro _ h; cases h
        | cons g rest ih =>
            intro hv hmem hHl hHr hpa hra e hbid hoth hne_e hHc
            rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
            have hgid_nr : ∀ g' ∈ rest, g'.id ≠ g.id :=
              fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
            rcases List.mem_cons.mp hmem with hHg | hH_rest
            · subst H
              rcases hHc with ⟨c_H, hstep⟩
              simp only [simplifyAcyc, hstep]
              let e' := Function.update e g.id (.const c_H)
              have hlen_le := simplifyAcyc_length_le e' rest
              have hpr_nr : pr.p ∉ acycReadSet rest ∧ pr.r ∉ acycReadSet rest := by
                constructor <;> intro hm <;>
                · obtain ⟨g', hg', hlr⟩ := mem_acycReadSet_iff_exists.mp hm
                  have hne_g' : g' ≠ g := fun eq => hgid_nr g' hg' (congrArg AcycGate.id eq)
                  have ho := hoth g' (List.mem_cons_of_mem g hg') hne_g'
                  rcases hlr with hl | hr
                  · first | exact ho.1 hl | exact ho.2.2.1 hl
                  · first | exact ho.2.1 hr | exact ho.2.2.2 hr
              have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                (avail := insert g.id avail) (gs := rest) (env := e') (P := fun u => u ≠ pr.r) hrest
                (fun x hx u neg hxu => by
                  by_cases hxg : x = g.id
                  · subst hxg; simp [e'] at hxu
                  · simp only [e', Function.update_of_ne hxg] at hxu
                    intro hur; subst u
                    exact hne_e x (by simp [acycReadSet, hx])
                      (fun h => hpr_nr.1 (h ▸ hx)) (fun h => hpr_nr.2 (h ▸ hx)) neg hxu)
                (fun g' hg' u neg hgu => by
                  simp only [e', Function.update_of_ne (hgid_nr g' hg'),
                    hbid g' (List.mem_cons_of_mem g hg')] at hgu
                  injection hgu with hu _; subst hu
                  exact acycValid_not_mem_rest_id hrest (Finset.mem_insert_of_mem hra) g' hg')
              refine ⟨by change (simplifyAcyc e' rest).1.length + 1 ≤ (g :: rest).length; simp only [List.length_cons]; omega,
                fun hm => h12.1 pr.r hm (Finset.mem_insert_of_mem hra) rfl, ?_⟩
              intro w hw hwp hwr neg hres
              by_cases hwg : w = g.id
              · subst hwg; rw [simplifyAcyc_env_unchanged _ rest hgid_nr] at hres; simp at hres
              · by_cases hw_r : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                · exact h12.2 w hw_r pr.r neg hres (Finset.mem_insert_of_mem hra) rfl
                · have hng : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' eq =>
                    hw_r (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', eq⟩)))
                  rw [simplifyAcyc_env_unchanged _ rest hng] at hres
                  simp only [Function.update_of_ne hwg] at hres
                  simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                    Finset.mem_insert] at hw
                  rcases hw with ((hwl | hwr') | hwrst) | (rfl | hwids)
                  · exact hne_e w (by simp [acycReadSet, hwl]) hwp hwr neg hres
                  · exact hne_e w (by simp [acycReadSet, hwr']) hwp hwr neg hres
                  · exact absurd (Finset.mem_union_left _ hwrst) hw_r
                  · exact absurd rfl hwg
                  · exact absurd (Finset.mem_union_right _ hwids) hw_r
            · have hg_ne_H : g ≠ H := fun eq => hgid_nr H hH_rest (congrArg AcycGate.id eq).symm
              have hno_g := hoth g List.mem_cons_self hg_ne_H
              have hread_not_r : ∀ aw, (aw = g.left ∨ aw = g.right) → ∀ neg, resolveAWire e aw ≠ .lit pr.r neg := by
                intro aw haw neg hres
                cases haw' : aw with
                | const _ => simp [haw', resolveAWire] at hres
                | wire x =>
                    simp only [haw', resolveAWire] at hres
                    have hxp : x ≠ pr.p := by
                      rcases haw with rfl | rfl
                      · intro h; exact hno_g.1 (by simp [haw', awireSet, h])
                      · intro h; exact hno_g.2.1 (by simp [haw', awireSet, h])
                    have hxr : x ≠ pr.r := by
                      rcases haw with rfl | rfl
                      · intro h; exact hno_g.2.2.1 (by simp [haw', awireSet, h])
                      · intro h; exact hno_g.2.2.2 (by simp [haw', awireSet, h])
                    have hxmem : x ∈ acycReadSet (g :: rest) := by
                      rcases haw with rfl | rfl <;> simp [acycReadSet, haw', awireSet]
                    exact hne_e x hxmem hxp hxr neg hres
              have hH_unch : ∀ sv, simplifyOneGate (Function.update e g.id sv) H = simplifyOneGate e H := by
                intro sv
                have hrl : resolveAWire (Function.update e g.id sv) H.left = resolveAWire e H.left := by
                  cases hl : H.left with
                  | const _ => rfl
                  | wire x =>
                      have hne_xg : x ≠ g.id := fun h => hg_ni (h ▸ hHl x hl)
                      simp [resolveAWire, Function.update_of_ne hne_xg]
                have hrr : resolveAWire (Function.update e g.id sv) H.right = resolveAWire e H.right := by
                  cases hr : H.right with
                  | const _ => rfl
                  | wire x =>
                      have hne_xg : x ≠ g.id := fun h => hg_ni (h ▸ hHr x hr)
                      simp [resolveAWire, Function.update_of_ne hne_xg]
                simp only [simplifyOneGate, hrl, hrr]
              have hbid_r : ∀ sv, ∀ g' ∈ rest, Function.update e g.id sv g'.id = .lit g'.id false := by
                intro sv g' hg'
                rw [Function.update_of_ne (hgid_nr g' hg')]
                exact hbid g' (List.mem_cons_of_mem g hg')
              simp only [simplifyAcyc]
              cases hstep : simplifyOneGate e g with
              | elim sv =>
                  have hsv_nr : ∀ neg, sv ≠ .lit pr.r neg := by
                    intro neg hsv
                    unfold simplifyOneGate at hstep
                    cases hl : resolveAWire e g.left with
                    | const a =>
                        cases hr : resolveAWire e g.right with
                        | const b => simp [hl, hr] at hstep; rw [← hstep] at hsv; cases hsv
                        | lit x nx =>
                            simp [hl, hr] at hstep; subst hstep
                            have h1 := symUnary_lit_eq hsv; rw [← h1] at hr; exact hread_not_r g.right (Or.inr rfl) nx hr
                    | lit x₁ nx₁ =>
                        cases hr : resolveAWire e g.right with
                        | const b =>
                            simp [hl, hr] at hstep; subst hstep
                            have h1 := symUnary_lit_eq hsv; rw [← h1] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                        | lit x₂ nx₂ =>
                            simp only [hl, hr] at hstep
                            split_ifs at hstep with hxx hessen hdep
                            · injection hstep with hstep; subst hstep
                              have h1 := symUnary_lit_eq hsv; rw [← h1] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                            · injection hstep with hstep; subst hstep
                              have h1 := symUnary_lit_eq hsv; rw [← h1] at hl; exact hread_not_r g.left (Or.inl rfl) nx₁ hl
                            · injection hstep with hstep; subst hstep
                              have h1 := symUnary_lit_eq hsv; rw [← h1] at hr; exact hread_not_r g.right (Or.inr rfl) nx₂ hr
                  have hih := ih (insert g.id avail) hrest hH_rest
                    (fun x hx => Finset.mem_insert_of_mem (hHl x hx))
                    (fun x hx => Finset.mem_insert_of_mem (hHr x hx))
                    (Finset.mem_insert_of_mem hpa) (Finset.mem_insert_of_mem hra)
                    (Function.update e g.id sv) (hbid_r sv)
                    (fun g' hg' => hoth g' (List.mem_cons_of_mem g hg'))
                    (fun w hw hwp hwr neg hwu => by
                      by_cases hwg : w = g.id
                      · subst hwg; simp only [Function.update_self] at hwu; exact hsv_nr neg hwu
                      · rw [Function.update_of_ne hwg] at hwu
                        exact hne_e w (by simp [acycReadSet, hw]) hwp hwr neg hwu)
                    (by rcases hHc with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unch, hc]⟩)
                  refine ⟨by simp only [List.length_cons]; omega, hih.2.1, ?_⟩
                  intro w hw hwp hwr neg hres
                  by_cases hwg : w = g.id
                  · subst hwg; rw [simplifyAcyc_env_unchanged _ rest hgid_nr, Function.update_self] at hres
                    exact hsv_nr neg hres
                  · by_cases hw_r : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                    · exact hih.2.2 w hw_r hwp hwr neg hres
                    · have hng : ∀ g' ∈ rest, g'.id ≠ w := fun g' hg' eq =>
                        hw_r (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', eq⟩)))
                      rw [simplifyAcyc_env_unchanged _ rest hng, Function.update_of_ne hwg] at hres
                      simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                        Finset.mem_insert] at hw
                      rcases hw with ((hwl | hwr') | hwrst) | (rfl | hwids)
                      · exact hne_e w (by simp [acycReadSet, hwl]) hwp hwr neg hres
                      · exact hne_e w (by simp [acycReadSet, hwr']) hwp hwr neg hres
                      · exact absurd (Finset.mem_union_left _ hwrst) hw_r
                      · exact absurd rfl hwg
                      · exact absurd (Finset.mem_union_right _ hwids) hw_r
              | keep g' =>
                  obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
                    simplifyOneGate_keep_spec e g g' hstep
                  have hw1_ne : w₁ ≠ pr.r := fun h => hread_not_r g.left (Or.inl rfl) neg₁ (h ▸ hrl)
                  have hw2_ne : w₂ ≠ pr.r := fun h => hread_not_r g.right (Or.inr rfl) neg₂ (h ▸ hrr)
                  have hgid_ne : g.id ≠ pr.r := fun h => hg_ni (h ▸ hra)
                  have hih := ih (insert g.id avail) hrest hH_rest
                    (fun x hx => Finset.mem_insert_of_mem (hHl x hx))
                    (fun x hx => Finset.mem_insert_of_mem (hHr x hx))
                    (Finset.mem_insert_of_mem hpa) (Finset.mem_insert_of_mem hra)
                    (Function.update e g.id (.lit g.id false)) (hbid_r (.lit g.id false))
                    (fun g'' hg'' => hoth g'' (List.mem_cons_of_mem g hg''))
                    (fun w hw hwp hwr neg hwu => by
                      by_cases hwg : w = g.id
                      · subst hwg; simp only [Function.update_self] at hwu; injection hwu with h1 _; exact hgid_ne h1
                      · rw [Function.update_of_ne hwg] at hwu
                        exact hne_e w (by simp [acycReadSet, hw]) hwp hwr neg hwu)
                    (by rcases hHc with ⟨c_H, hc⟩; exact ⟨c_H, by rw [hH_unch, hc]⟩)
                  refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
                  · simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union, Finset.mem_singleton]
                    rintro ((h1 | h2) | h3)
                    · exact hw1_ne h1.symm
                    · exact hw2_ne h2.symm
                    · exact hih.2.1 h3
                  · intro w hw hwp hwr neg hres
                    by_cases hwg : w = g.id
                    · subst hwg; rw [simplifyAcyc_env_unchanged _ rest hgid_nr, Function.update_self] at hres
                      injection hres with h1 _; exact hgid_ne h1
                    · by_cases hw_r : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
                      · exact hih.2.2 w hw_r hwp hwr neg hres
                      · have hng : ∀ g'' ∈ rest, g''.id ≠ w := fun g'' hg'' eq =>
                          hw_r (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g'', hg'', eq⟩)))
                        rw [simplifyAcyc_env_unchanged _ rest hng, Function.update_of_ne hwg] at hres
                        simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                          Finset.mem_insert] at hw
                        rcases hw with ((hwl | hwr') | hwrst) | (rfl | hwids)
                        · exact hne_e w (by simp [acycReadSet, hwl]) hwp hwr neg hres
                        · exact hne_e w (by simp [acycReadSet, hwr']) hwp hwr neg hres
                        · exact absurd (Finset.mem_union_left _ hwrst) hw_r
                        · exact absurd rfl hwg
                        · exact absurd (Finset.mem_union_right _ hwids) hw_r
      exact hgen (S.params ∪ S.auxs) S.acyc S.hAcyc hH hH_av_l hH_av_r
        (Finset.mem_union_left _ hp_par) (Finset.mem_union_left _ hr'_par) env
        (fun g hg => by
          have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
          simp [env, Function.update_of_ne hne_g, FairState.idEnv])
        (fun g hg hneH => ⟨(hp_other g hg hneH).1, (hp_other g hg hneH).2,
          (hr_other g hg hneH).1, (hr_other g hg hneH).2⟩)
        (fun w _ hwp hwr neg hwu => by
          simp only [env, Function.update_of_ne hwp, FairState.idEnv] at hwu
          injection hwu with h1 _; exact hwr h1)
        hH_c
    have hr_nused : ¬ S'.wireUsed pr.r := by
      rintro (⟨e', he', hre'⟩ | hread | hout)
      · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        change pr.r ∈ (FairState.substAffEqLit pr.p pr.r c e).vars at hre'
        unfold FairState.substAffEqLit at hre'
        simp only [hp_eq0 e he, ite_false] at hre'
        exact hr_eq0 e he hre'
      · exact hclean.2.1 hread
      · change (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1 = .wire pr.r at hout
        dsimp only [mapOutByEnv] at hout
        cases hres : resolveAWire (simplifyAcyc env S.acyc).2 S.outWire with
        | const _ => simp [hres] at hout
        | lit y neg =>
            simp only [hres] at hout; injection hout with hy; subst y
            cases how : S.outWire with
            | const _ => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                have hxp : x ≠ pr.p := fun h => hp_nout (h ▸ how)
                have hxr : x ≠ pr.r := fun h => hr_nout (h ▸ how)
                by_cases hxr' : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
                · exact hclean.2.2 x hxr' hxp hxr neg hres
                · have hng : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg eq =>
                    hxr' (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, eq⟩)))
                  rw [simplifyAcyc_env_unchanged _ S.acyc hng] at hres
                  simp only [env, Function.update_of_ne hxp, FairState.idEnv] at hres
                  injection hres with hx' _; exact hxr hx'
    have hI' : S'.I ≤ S.I := by
      refine Finset.card_le_card fun w hw => ?_
      rw [FairState.mem_unpairedUsed_iff] at hw ⊢
      rcases hw with ⟨hwp', hwnp', hwused'⟩
      have hwp : w ∈ S.params := Finset.mem_of_mem_erase hwp'
      have hwp_ne : w ≠ pr.p := Finset.ne_of_mem_erase hwp'
      have hwr_ne : w ≠ pr.r := fun h => hr_nused (h ▸ hwused')
      have hwnp : w ∉ pairedSet S.pairs := by
        intro hm
        rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp' with h1 | h2
        · exact hwp_ne h1
        · exact hwr_ne h2
      refine ⟨hwp, hwnp, ?_⟩
      rcases hwused' with ⟨e', he', hwe'⟩ | hread | hout
      · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
        rcases Finset.mem_insert.mp (FairState.substAffEqLit_vars_subset pr.p pr.r c e hne.symm hwe') with rfl | h2
        · exact absurd rfl hwr_ne
        · exact Or.inl ⟨e, he, Finset.mem_of_mem_erase h2⟩
      · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
          (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
          (P := fun x => x = pr.r ∨ (x ∈ S.params → S.wireUsed x)) S.hAcyc
          (fun x hx u neg hxu => by
            by_cases hxp : x = pr.p
            · subst hxp; simp only [env, Function.update_self] at hxu; injection hxu with hu _; exact Or.inl hu.symm
            · simp only [env, Function.update_of_ne hxp, FairState.idEnv] at hxu
              injection hxu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hx))
          (fun g hg u neg hgu => by
            have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
            simp only [env, Function.update_of_ne hne_g, FairState.idEnv] at hgu
            injection hgu with hu _; subst hu
            exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
              (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
        exact (h12.1 w hread (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
      · change (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1 = .wire w at hout
        dsimp only [mapOutByEnv] at hout
        cases hres : resolveAWire (simplifyAcyc env S.acyc).2 S.outWire with
        | const _ => simp [hres] at hout
        | lit y neg =>
            simp only [hres] at hout; injection hout with hy; subst y
            cases how : S.outWire with
            | const _ => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                by_cases hxr' : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
                · have h12 := FairState.simplifyAcyc_readSet_subset_of_env
                    (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
                    (P := fun u => u = pr.r ∨ (u ∈ S.params → S.wireUsed u)) S.hAcyc
                    (fun z hz u neg' hzu => by
                      by_cases hzp : z = pr.p
                      · subst hzp; simp only [env, Function.update_self] at hzu; injection hzu with hu _; exact Or.inl hu.symm
                      · simp only [env, Function.update_of_ne hzp, FairState.idEnv] at hzu
                        injection hzu with hu _; subst hu; exact Or.inr fun _ => Or.inr (Or.inl hz))
                    (fun g hg u neg' hgu => by
                      have hne_g : g.id ≠ pr.p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg
                      simp only [env, Function.update_of_ne hne_g, FairState.idEnv] at hgu
                      injection hgu with hu _; subst hu
                      exact Or.inr fun hgp => absurd (Finset.mem_union_left _ hgp)
                        (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                  exact (h12.2 x hxr' w neg hres (Finset.mem_union_left _ hwp)).resolve_left hwr_ne hwp
                · have hng : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg eq =>
                    hxr' (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, eq⟩)))
                  rw [simplifyAcyc_env_unchanged _ S.acyc hng] at hres
                  by_cases hxp : x = pr.p
                  · subst hxp; simp only [env, Function.update_self] at hres; injection hres with hw' _
                    exact absurd hw'.symm hwr_ne
                  · simp only [env, Function.update_of_ne hxp, FairState.idEnv] at hres
                    injection hres with hw' _; subst hw'; exact Or.inr (Or.inr how)
    have hsz' : S'.size + 1 ≤ S.size := by
      have hlen : S'.acyc.length + 1 ≤ S.acyc.length := hclean.1
      have heq : S'.eqs.length = S.eqs.length := by simp [S', FairState.applyPFXor]
      unfold FairState.size; omega
    have hp_card : S'.params.card + 1 = S.params.card := by
      change (S.params.erase pr.p).card + 1 = S.params.card
      exact Finset.card_erase_add_one hp_par
    have hq_len : S'.pairs.length + 1 = S.pairs.length := by
      change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
      rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
    have hact' : S'.activeDim = S.activeDim := by unfold FairState.activeDim; omega
    refine ⟨S', hcomp', by omega, Or.inl ⟨hact', ?_⟩⟩
    unfold FairState.pot4n8d; omega
  -- Now dispatch using b2Op_pair_collapse on H.op!
  have hz2c : z2ToBool (pr.a + pr.b + 1) = xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true) := by
    rw [z2ToBool_add, z2ToBool_add]; change xor (xor (z2ToBool pr.a) (z2ToBool pr.b)) true = _
    cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
  rcases hH_lr with ⟨hHl, hHr⟩ | ⟨hHl, hHr⟩
  · rcases FairState.b2Op_pair_collapse H.op (z2ToBool pr.a) (z2ToBool pr.b) with h1 | h2 | h3
    · refine hconst_branch pr.p pr.r pr.a hp_par hr'_par hne hval_p'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase' hp_ni') (Or.inl ⟨rfl, rfl⟩)
        hr_eq0 hr_nout hr_other ⟨H.op (z2ToBool pr.a) false, ?_⟩
      exact FairState.simplifyOneGate_left_const_elim _ H pr.p (z2ToBool pr.a) (H.op (z2ToBool pr.a) false)
        hHl (Function.update_self _ _ _) h1
    · refine hconst_branch pr.r pr.p pr.b hr'_par hp_par hne.symm hval_r'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase'.symm hr'_ni') (Or.inr ⟨rfl, rfl⟩)
        hp_eq0 hp_nout hp_other ⟨H.op false (z2ToBool pr.b), ?_⟩
      exact FairState.simplifyOneGate_right_const_elim _ H pr.r (z2ToBool pr.b) (H.op false (z2ToBool pr.b))
        hHr (Function.update_self _ _ _) h2
    · refine hxor_branch ⟨H.op (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) false, ?_⟩
      unfold simplifyOneGate
      have hrl : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.left =
          .lit pr.r (z2ToBool (pr.a + pr.b + 1)) := by
        rw [hHl, resolveAWire, Function.update_self]
      have hrr : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.right =
          .lit pr.r false := by
        rw [hHr, resolveAWire, Function.update_of_ne hne.symm, FairState.idEnv]
      rw [hrl, hrr]; simp only [ite_true]
      congr 1; unfold symUnary
      have hf : ∀ y, H.op y (z2ToBool (pr.a + pr.b + 1) ^^ (false ^^ y)) =
          H.op (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) false := by
        intro y
        have harg : (z2ToBool (pr.a + pr.b + 1) ^^ (false ^^ y)) =
            xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) := by
          rw [hz2c]; cases y <;> cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
        have hy_swap := h3 (xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)))
        have hsimp : xor (xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)))
            (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) = y := by
          cases y <;> cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
        rw [harg, ← hy_swap, hsimp]
      dsimp only; rw [hf _, hf _]; simp
  · rcases FairState.b2Op_pair_collapse (fun x y => H.op y x) (z2ToBool pr.a) (z2ToBool pr.b) with h1 | h2 | h3
    · refine hconst_branch pr.p pr.r pr.a hp_par hr'_par hne hval_p'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase' hp_ni') (Or.inl ⟨rfl, rfl⟩)
        hr_eq0 hr_nout hr_other ⟨H.op false (z2ToBool pr.a), ?_⟩
      exact FairState.simplifyOneGate_right_const_elim _ H pr.p (z2ToBool pr.a) (H.op false (z2ToBool pr.a))
        hHr (Function.update_self _ _ _) h1
    · refine hconst_branch pr.r pr.p pr.b hr'_par hp_par hne.symm hval_r'
        (FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase'.symm hr'_ni') (Or.inr ⟨rfl, rfl⟩)
        hp_eq0 hp_nout hp_other ⟨H.op (z2ToBool pr.b) false, ?_⟩
      exact FairState.simplifyOneGate_left_const_elim _ H pr.r (z2ToBool pr.b) (H.op (z2ToBool pr.b) false)
        hHl (Function.update_self _ _ _) h2
    · refine hxor_branch ⟨H.op false (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)), ?_⟩
      unfold simplifyOneGate
      have hrl : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.left =
          .lit pr.r false := by
        rw [hHl, resolveAWire, Function.update_of_ne hne.symm, FairState.idEnv]
      have hrr : resolveAWire (Function.update FairState.idEnv pr.p (.lit pr.r (z2ToBool (pr.a + pr.b + 1)))) H.right =
          .lit pr.r (z2ToBool (pr.a + pr.b + 1)) := by
        rw [hHr, resolveAWire, Function.update_self]
      rw [hrl, hrr]; simp only [ite_true]
      congr 1; unfold symUnary
      have hf : ∀ y, H.op y (false ^^ (z2ToBool (pr.a + pr.b + 1) ^^ y)) =
          H.op false (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) := by
        intro y
        have harg : (false ^^ (z2ToBool (pr.a + pr.b + 1) ^^ y)) =
            xor y (xor (z2ToBool pr.a) (xor (z2ToBool pr.b) true)) := by
          rw [hz2c]; cases y <;> cases z2ToBool pr.a <;> cases z2ToBool pr.b <;> rfl
        rw [harg]; exact h3 y
      dsimp only; rw [hf _, hf _]; simp

/-- **Case 3:** Some paired parameter `p ∈ pairedSet S.pairs` has unique child `S.eqs[i]`, while
its partner `r` has a DISTINCT unique child `H_r` (in `acyc` or `eqs[k]`, `k ≠ i`).
Fix `r := b` (deleting `H_r`, `-1` size), then `applyD4 p` deletes `S.eqs[i]` (`-1` size):
`Δa = 0, Δq = -1, ΔI ≤ +1, Δs ≤ -2 ⇒ ΔW ≤ 0`! -/
theorem step4n8d_case3 {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    (hnorm : S.IsNormalized) (hd : d < S.activeDim)
    (p : ℕ) (hp : p ∈ pairedSet S.pairs) (i : Fin S.eqs.length) (hp_in : p ∈ (S.eqs[i]).vars)
    (hdeg_all : ∀ w ∈ pairedSet S.pairs, eqCount w S.eqs + acycReadCount w S.acyc = 1)
    (hno_c2 : ∀ (j : Fin S.pairs.length) (k : Fin S.eqs.length),
      ¬((S.pairs[j]).p ∈ (S.eqs[k]).vars ∧ (S.pairs[j]).r ∈ (S.eqs[k]).vars)) :
    ∃ S' : FairState n, GoodStep4n8d f S S' := by
  obtain ⟨idx, r, a, b, hp_par, hr_par, hne, hp_ni, hr_ni, _, hval_r, _, hcase⟩ :=
    FairState.findPairPartner S.hPairs hp
  have hr_pair : r ∈ pairedSet S.pairs := by
    rcases hcase with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
    · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)
    · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx.isLt)
  have hp_deg := hdeg_all p hp
  have hr_deg := hdeg_all r hr_pair
  have hp_eq1 : eqCount p S.eqs = 1 := by
    have := eqCount_pos_iff.mpr ⟨i, hp_in⟩; omega
  have hp_nread : p ∉ acycReadSet S.acyc := fun m => by
    have := acycReadCount_pos_iff.mpr m; omega
  have hr_not_i : r ∉ (S.eqs[i]).vars := by
    intro hri
    rcases hcase with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · exact hno_c2 idx i ⟨h1.symm ▸ hp_in, h2.symm ▸ hri⟩
    · exact hno_c2 idx i ⟨h1.symm ▸ hri, h2.symm ▸ hp_in⟩
  let S₁ := S.applySubstConst r hr_par b (S.pairs.eraseIdx idx.val) hval_r
  have hpair_emb : ∀ u', inPairZeroSet (S.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S.pairs (Function.update u' r b) :=
    FairState.inPairZeroSet_eraseIdx_const S.hPairs idx hcase.symm hr_ni
  obtain ⟨h1c, h1eqlen, h1acyc, h1used, h1cards⟩ :=
    S.applySubstConst_spec hcomp r hr_par b (S.pairs.eraseIdx idx.val) hval_r hpair_emb
  have h1eqlen' : S₁.eqs.length = S.eqs.length := h1eqlen
  have h1acyc' : acycReadCount r S.acyc + S₁.acyc.length ≤ S.acyc.length := h1acyc
  have h1pcard : S₁.params.card + 1 = S.params.card := by
    change (S.params.erase r).card + 1 = S.params.card
    exact Finset.card_erase_add_one hr_par
  have h1qlen : S₁.pairs.length + 1 = S.pairs.length := by
    change (S.pairs.eraseIdx idx.val).length + 1 = S.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S.pairs_le_params
  have h1act : S₁.activeDim = S.activeDim := by unfold FairState.activeDim; omega
  have h1I : S₁.I ≤ S.I + 1 := by
    have hsub : S₁.unpairedUsed ⊆ insert p S.unpairedUsed := by
      intro w hw
      rw [FairState.mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp1, hwnp1, hwused1⟩
      by_cases hwp' : w = p
      · exact hwp' ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ((FairState.mem_unpairedUsed_iff S).mpr ?_)
        have hwr_ne : w ≠ r := Finset.ne_of_mem_erase hwp1
        have hwnp : w ∉ pairedSet S.pairs := by
          intro hm
          rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp1 with h1 | h2
          · rcases hcase with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
          · rcases hcase with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
        exact ⟨Finset.mem_of_mem_erase hwp1, hwnp, h1used w hwp1 hwused1⟩
    calc S₁.I ≤ (insert p S.unpairedUsed).card := Finset.card_le_card hsub
      _ ≤ S.unpairedUsed.card + 1 := Finset.card_insert_le _ _
  have hp_par1 : p ∈ S₁.params := Finset.mem_erase.mpr ⟨hne, hp_par⟩
  have hp_nread1 : p ∉ acycReadSet S₁.acyc := by
    intro hmem
    have h12 := FairState.simplifyAcyc_readSet_subset_of_env
      (avail := S.params ∪ S.auxs) (gs := S.acyc)
      (env := Function.update FairState.idEnv r (.const (z2ToBool b)))
      (P := fun x => x ≠ p) S.hAcyc
      (fun x hx u neg hxu => by
        by_cases hxr : x = r
        · subst hxr; simp at hxu
        · simp only [Function.update_of_ne hxr, FairState.idEnv] at hxu
          injection hxu with hu _; subst hu; intro h; exact hp_nread (h ▸ hx))
      (fun g hg u neg hgu => by
        have hne_g : g.id ≠ r := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hr_par) g hg
        simp only [Function.update_of_ne hne_g, FairState.idEnv] at hgu
        injection hgu with hu _; subst hu
        exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg)
    exact h12.1 p hmem (Finset.mem_union_left _ hp_par) rfl
  have hp_eq1_iff : ∀ j : Fin S.eqs.length,
      p ∈ (S₁.eqs[j.val]'(h1eqlen'.symm ▸ j.isLt)).vars ↔ p ∈ (S.eqs[j]).vars := by
    intro j
    have hget : S₁.eqs[j.val]'(h1eqlen'.symm ▸ j.isLt) = FairState.substAffEqConst r b (S.eqs[j]) := by
      dsimp only [S₁, FairState.applySubstConst]
      exact List.getElem_map (f := FairState.substAffEqConst r b)
    rw [hget]; unfold FairState.substAffEqConst
    split_ifs <;> simp [Finset.mem_erase, hne]
  have h1ns : ¬ S₁.IsSimpleOutput := fun hs => S₁.simple_output_contradiction hf h1c hs (h1act.symm ▸ hd)
  have hp_nout1 : S₁.outWire ≠ .wire p := S₁.param_not_out_of_not_simple h1ns hp_par1
  -- Split on whether r's unique child was in acyc or in eqs[k] (k ≠ i)!
  by_cases hr_ac : acycReadCount r S.acyc = 1
  · -- Subcase 3a: r was in acyc ⇒ S₁.size + 1 ≤ S.size; apply D4 on p directly in S₁!
    let i1 : Fin S₁.eqs.length := ⟨i.val, h1eqlen'.symm ▸ i.isLt⟩
    have hp_in1 : p ∈ (S₁.eqs[i1]).vars := (hp_eq1_iff i).mpr hp_in
    have hp_only1 : ∀ j : Fin S₁.eqs.length, j ≠ i1 → p ∉ (S₁.eqs[j]).vars := by
      intro j hji hmem
      let j0 : Fin S.eqs.length := ⟨j.val, h1eqlen' ▸ j.isLt⟩
      have hmem' : p ∈ (S₁.eqs[j0.val]'(h1eqlen'.symm ▸ j0.isLt)).vars := hmem
      have hmem0 : p ∈ (S.eqs[j0]).vars := (hp_eq1_iff j0).mp hmem'
      have hval : j0.val = i.val := congrArg Fin.val (eqCount_eq_one_unique hp_eq1 j0 i hmem0 hp_in)
      exact hji (Fin.ext hval)
    obtain ⟨S₂, h2c, h2sz, h2pairs, h2act, h2I⟩ :=
      S₁.applyD4 p hp_par1 hp_ni i1 hp_in1 hp_only1 hp_nread1 hp_nout1
    have h1sz : S₁.size + 1 ≤ S.size := by unfold FairState.size; omega
    have h2pcard : S₂.params.card = S₁.params.card := by
      have hle2 := S₂.pairs_le_params
      have hle1 := S₁.pairs_le_params
      unfold FairState.activeDim at h2act; rw [h2pairs] at h2act hle2; omega
    refine ⟨S₂, h2c f h1c, by omega, Or.inl ⟨h2act.trans h1act, ?_⟩⟩
    unfold FairState.pot4n8d; rw [h2pairs]; omega
  · -- Subcase 3b: r was in eqs[k] (k ≠ i) ⇒ apply D3 on k in S₁, then D4 on p in S₂!
    have hr_eq1 : 0 < eqCount r S.eqs := by omega
    obtain ⟨k, hk_in⟩ := eqCount_pos_iff.mp hr_eq1
    have hki : k ≠ i := fun h => hr_not_i (h ▸ hk_in)
    let k1 : Fin S₁.eqs.length := ⟨k.val, h1eqlen'.symm ▸ k.isLt⟩
    let i1 : Fin S₁.eqs.length := ⟨i.val, h1eqlen'.symm ▸ i.isLt⟩
    have hi1_ne_k1 : i1 ≠ k1 := fun h => hki (Fin.ext (congrArg Fin.val h).symm)
    have hp_not_k1 : p ∉ (S₁.eqs[k1]).vars := fun m =>
      hki (eqCount_eq_one_unique hp_eq1 k i ((hp_eq1_iff k).mp m) hp_in)
    have hwt_k1 : (S₁.eqs[k1]).vars.card ≤ 2 := by
      have hc : (S₁.eqs[k1]).vars.card =
          if r ∈ (S.eqs[k]).vars then (S.eqs[k]).vars.card - 1 else (S.eqs[k]).vars.card := h1cards k
      have h3 : (S.eqs[k]).vars.card = 3 := hnorm.2.1 (S.eqs[k]) (List.getElem_mem k.isLt)
      rw [hc]; simp only [hk_in, ite_true, h3]; omega
    obtain ⟨S₂, h2c, h2par, h2pairs, h2act, _, _, h2sz, h2I, h2map, h2nread, _, _, h2uniq⟩ :=
      S₁.applyD3 k1 hwt_k1
    obtain ⟨e', he', _, he'_iff⟩ := h2map i1 hi1_ne_k1
    have hp_in_e' : p ∈ e'.vars := (he'_iff p hp_not_k1).mpr ((hp_eq1_iff i).mpr hp_in)
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp he'
    let m2 : Fin S₂.eqs.length := ⟨m, hm⟩
    have hp_uniq1 : ∀ j₁ j₂ : Fin S₁.eqs.length, p ∈ (S₁.eqs[j₁]).vars → p ∈ (S₁.eqs[j₂]).vars → j₁ = j₂ := by
      intro j₁ j₂ h₁ h₂
      let j₁' : Fin S.eqs.length := ⟨j₁.val, h1eqlen' ▸ j₁.isLt⟩
      let j₂' : Fin S.eqs.length := ⟨j₂.val, h1eqlen' ▸ j₂.isLt⟩
      have h₁' : p ∈ (S₁.eqs[j₁'.val]'(h1eqlen'.symm ▸ j₁'.isLt)).vars := h₁
      have h₂' : p ∈ (S₁.eqs[j₂'.val]'(h1eqlen'.symm ▸ j₂'.isLt)).vars := h₂
      have hval : j₁'.val = j₂'.val := congrArg Fin.val (eqCount_eq_one_unique hp_eq1 j₁' j₂' ((hp_eq1_iff j₁').mp h₁') ((hp_eq1_iff j₂').mp h₂'))
      exact Fin.ext hval
    have hp_only2 : ∀ m' : Fin S₂.eqs.length, m' ≠ m2 → p ∉ (S₂.eqs[m']).vars :=
      fun m' hne' hm' => hne' (h2uniq p hp_not_k1 hp_uniq1 m' m2 hm' hp_in_e')
    obtain ⟨hp_nread2, hp_nout2⟩ := h2nread p hp_par1 hp_not_k1 hp_nread1 hp_nout1
    have hp_par2 : p ∈ S₂.params := h2par.symm ▸ hp_par1
    have hp_ni2 : p ∉ pairedSet S₂.pairs := h2pairs.symm ▸ hp_ni
    obtain ⟨S₃, h3c, h3sz, h3pairs, h3act, h3I⟩ :=
      S₂.applyD4 p hp_par2 hp_ni2 m2 hp_in_e' hp_only2 hp_nread2 hp_nout2
    have h1sz : S₁.size ≤ S.size := by unfold FairState.size; omega
    have h3pcard : S₃.params.card = S₂.params.card := by
      have hle3 := S₃.pairs_le_params
      have hle2 := S₂.pairs_le_params
      unfold FairState.activeDim at h3act; rw [h3pairs] at h3act hle3; omega
    refine ⟨S₃, h3c f (h2c f h1c), by rw [h3pcard, h2par]; omega,
      Or.inl ⟨(h3act.trans h2act).trans h1act, ?_⟩⟩
    unfold FairState.pot4n8d; rw [h3pairs, h2pairs]; omega

/-- **Case 4:** Head `AND`-type gate `g` has BOTH inputs `w₁, w₂ ∈ S₂.params` UNPAIRED!
`PC(w₁, a₁; w₂, a₂)` + `elimHeadAcyc(.const c₀)`: `Δa = -1, Δs ≤ -2, Δq = +1, ΔI ≤ -2 ⇒ ΔW ≤ -8`! -/
theorem step4n8d_case4 {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S₂ : FairState n) (h2c : S₂.Computes f) (h2norm : S₂.IsNormalized) (h2ns : ¬ S₂.IsSimpleOutput)
    (g : AcycGate) (rest : List AcycGate) (h2acyc : S₂.acyc = g :: rest)
    (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂) (hne : w₁ ≠ w₂)
    (hand : isAndTypeB2Op g.op = true)
    (hw1_p : w₁ ∈ S₂.params) (hw2_p : w₂ ∈ S₂.params)
    (hw1_np : w₁ ∉ pairedSet S₂.pairs) (hw2_np : w₂ ∉ pairedSet S₂.pairs) :
    ∃ S' : FairState n, GoodStep4n8d f S₂ S' := by
  obtain ⟨a₁, a₂, c₀, hann₁, hann₂, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
  have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
  have hg_in_rest : g.id ∈ acycReadSet rest := by
    refine (h2acyc ▸ h2norm.1).1.resolve_left ?_
    intro ho; apply hg_nout
    cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho; subst ho; rfl
  have hw1_unp : w₁ ∈ S₂.unpairedUsed := (FairState.mem_unpairedUsed_iff S₂).mpr
    ⟨hw1_p, hw1_np, Or.inr (Or.inl (by rw [h2acyc]; simp [acycReadSet, hgl, awireSet]))⟩
  have hw2_unp : w₂ ∈ S₂.unpairedUsed := (FairState.mem_unpairedUsed_iff S₂).mpr
    ⟨hw2_p, hw2_np, Or.inr (Or.inl (by rw [h2acyc]; simp [acycReadSet, hgr, awireSet]))⟩
  let S₃ := S₂.applyPC w₁ w₂ (boolToZ2 a₁) (boolToZ2 a₂) hw1_p hw2_p hne hw1_np hw2_np
  obtain ⟨h3c, h3sz, h3q, h3act, h3unp⟩ :=
    S₂.applyPC_spec h2c w₁ w₂ (boolToZ2 a₁) (boolToZ2 a₂) hw1_p hw2_p hne hw1_np hw2_np
  have heval_g : ∀ u, inPairZeroSet S₃.pairs u →
      g.op (evalAWire (fun w => z2ToBool (solAuxVal S₃.hDisjPA S₃.hEqs u w)) g.left)
           (evalAWire (fun w => z2ToBool (solAuxVal S₃.hDisjPA S₃.hEqs u w)) g.right) =
      (SymVal.const c₀).eval (fun w => z2ToBool (solAuxVal S₃.hDisjPA S₃.hEqs u w)) := by
    intro u hu
    have hpair := hu ⟨w₁, boolToZ2 a₁, w₂, boolToZ2 a₂⟩ List.mem_cons_self
    have h1 := solAuxVal_param S₃.hDisjPA S₃.hEqs u hw1_p
    have h2 := solAuxVal_param S₃.hDisjPA S₃.hEqs u hw2_p
    simp only [hgl, hgr, evalAWire, h1, h2, SymVal.eval]
    have hor : u w₁ + boolToZ2 a₁ = 0 ∨ u w₂ + boolToZ2 a₂ = 0 := mul_eq_zero.mp hpair
    rcases hor with hl | hr
    · have hu1 : u w₁ = boolToZ2 a₁ := by
        have := congrArg (· + boolToZ2 a₁) hl; simpa [add_assoc, z2_add_self] using this
      rw [hu1, z2ToBool_boolToZ2]; exact hann₁ _
    · have hu2 : u w₂ = boolToZ2 a₂ := by
        have := congrArg (· + boolToZ2 a₂) hr; simpa [add_assoc, z2_add_self] using this
      rw [hu2, z2ToBool_boolToZ2]; exact hann₂ _
  let S₄ := S₃.elimHeadAcyc g rest h2acyc (.const c₀) (fun _ _ h => by cases h)
  have h4c : S₄.Computes f := S₃.elimHeadAcyc_computes h3c g rest h2acyc (.const c₀) (fun _ _ h => by cases h) heval_g
  have h4I_le : S₄.I ≤ S₃.I := S₃.elimHeadAcyc_I_le g rest h2acyc (.const c₀) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have h3I : S₃.I + 2 = S₂.I := by
    change S₃.unpairedUsed.card + 2 = S₂.unpairedUsed.card
    rw [h3unp]
    have hw2_er : w₂ ∈ S₂.unpairedUsed.erase w₁ := Finset.mem_erase.mpr ⟨hne.symm, hw2_unp⟩
    have h1 := Finset.card_erase_add_one hw2_er
    have h2 := Finset.card_erase_add_one hw1_unp
    omega
  have h4acyc : S₄.acyc.length + 2 ≤ S₂.acyc.length := by
    have hv_rest : AcycValid (insert g.id (S₂.params ∪ S₂.auxs)) rest := (h2acyc ▸ S₂.hAcyc).2.2.2
    have hng : ∀ g' ∈ rest, g'.id ≠ g.id :=
      fun g' hg' => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
    have hrc := FairState.simplifyAcyc_elim_ge_readCount (Function.update FairState.idEnv g.id (.const c₀))
      rest g.id c₀ (Function.update_self _ _ _) hng
    have hpos : 0 < acycReadCount g.id rest := acycReadCount_pos_iff.mpr hg_in_rest
    change (simplifyAcyc (Function.update FairState.idEnv g.id (.const c₀)) rest).1.length + 2 ≤ S₂.acyc.length
    rw [h2acyc, List.length_cons]; omega
  have h4sz : S₄.size + 2 ≤ S₂.size := by
    change S₂.eqs.length + S₄.acyc.length + 2 ≤ S₂.eqs.length + S₂.acyc.length; omega
  refine ⟨S₄, h4c, by change S₂.params.card + S₄.size < S₂.params.card + S₂.size; omega,
    Or.inr ⟨h3act, ?_⟩⟩
  have h3q' : S₃.pairs.length = S₂.pairs.length + 1 := h3q
  unfold FairState.pot4n8d
  change S₄.size + 2 * S₃.pairs.length + 4 * S₄.I + 8 ≤ S₂.size + 2 * S₂.pairs.length + 4 * S₂.I
  omega

/-- **Case 5 (`k = 1`):** One input `x` of head `AND`-type gate `g` is unpaired, the other `y` is
paired with `r`. Fix `K = {x, r}` to `(a_x, b_r)` in ONE pass: collision on `{g.id, r}` deletes
`≥ 3` acyc gates, `y` becomes unused, `Δa = -1, Δs ≤ -3, Δq = -1, ΔI ≤ -1 ⇒ ΔW ≤ -9 ≤ -8`! -/
theorem step4n8d_case5_k1 {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S₂ : FairState n) (h2c : S₂.Computes f)
    (h2norm : S₂.IsNormalized) (hd : d < S₂.activeDim)
    (g : AcycGate) (rest : List AcycGate) (h2acyc : S₂.acyc = g :: rest)
    (x y : ℕ) (hxy : x ≠ y) (hglr : (g.left = .wire x ∧ g.right = .wire y) ∨ (g.left = .wire y ∧ g.right = .wire x))
    (ax c₀ : Bool)
    (hhead_ax : ∀ env : ℕ → SymVal, env x = .const ax → simplifyOneGate env g = .elim (.const c₀))
    (hx_p : x ∈ S₂.params) (hy_p : y ∈ S₂.params)
    (hx_np : x ∉ pairedSet S₂.pairs) (hy_pair : y ∈ pairedSet S₂.pairs)
    (hpair_eq0 : ∀ w ∈ pairedSet S₂.pairs, eqCount w S₂.eqs = 0)
    (hpair_ac1 : ∀ w ∈ pairedSet S₂.pairs, acycReadCount w S₂.acyc = 1) :
    ∃ S' : FairState n, GoodStep4n8d f S₂ S' := by
  have h2ns : ¬ S₂.IsSimpleOutput := fun hs => S₂.simple_output_contradiction hf h2c hs hd
  have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
  have hy_nout : S₂.outWire ≠ .wire y := S₂.param_not_out_of_not_simple h2ns hy_p
  have hg_in_rest : g.id ∈ acycReadSet rest := by
    refine (h2acyc ▸ h2norm.1).1.resolve_left ?_
    intro ho; apply hg_nout
    cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho; subst ho; rfl
  obtain ⟨idx, r, ay, br, _, hr_p, hyr, hy_ni, hr_ni, _, hval_r, _, hcase⟩ :=
    FairState.findPairPartner S₂.hPairs hy_pair
  have hr_pair : r ∈ pairedSet S₂.pairs := by
    rcases hcase with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
    · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)
    · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx.isLt)
  have hxr : x ≠ r := fun h => hx_np (h ▸ hr_pair)
  let K : Finset ℕ := {x, r}
  have hK : K ⊆ S₂.params := by
    intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hK_card : K.card = 2 := Finset.card_pair hxr
  let cfn : ℕ → ZMod 2 := fun z => if z = x then boolToZ2 ax else br
  have hpv' : PairsValid (S₂.params \ K) (S₂.pairs.eraseIdx idx.val) := by
    have hs : S₂.params \ K = (S₂.params.erase r).erase x := by
      ext z; simp only [K, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]; tauto
    rw [hs]
    exact pairsValid_erase hval_r (fun hm => hx_np (pairedSet_eraseIdx_subset S₂.pairs idx.val hm))
  let S₃ := S₂.applySubstConstSet K hK cfn (S₂.pairs.eraseIdx idx.val) hpv'
  have hpair_emb : ∀ u', inPairZeroSet (S₂.pairs.eraseIdx idx.val) u' →
      inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
    intro u' hu' q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    let jf : Fin S₂.pairs.length := ⟨j, hj⟩
    by_cases hji : jf = idx
    · subst hji
      have hr_val : (if r ∈ K then cfn r else u' r) = br := by
        simp [K, cfn, hxr.symm]
      change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
        ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
      rcases hcase with ⟨_, hr_e, _, hb_e⟩ | ⟨hp_e, _, ha_e, _⟩
      · rw [hr_e, hb_e, hr_val, z2_add_self, mul_zero]
      · rw [hp_e, ha_e, hr_val, z2_add_self, zero_mul]
    · have hmem_er : S₂.pairs[jf] ∈ S₂.pairs.eraseIdx idx.val :=
        (mem_eraseIdx_iff_exists_ne idx).mpr ⟨jf, hji, rfl⟩
      have hnp : (S₂.pairs[jf]).p ∉ K := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hx_np (h ▸ mem_pairedSet_of_mem (List.getElem_mem hj)),
          fun h => hr_ni (h ▸ mem_pairedSet_of_mem hmem_er)⟩
      have hnr : (S₂.pairs[jf]).r ∉ K := by
        simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hx_np (h ▸ mem_pairedSet_r_of_mem (List.getElem_mem hj)),
          fun h => hr_ni (h ▸ mem_pairedSet_r_of_mem hmem_er)⟩
      change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
        ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
      simp only [hnp, hnr, ite_false]
      exact hu' (S₂.pairs[jf]) hmem_er
  obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
    S₂.applySubstConstSet_spec h2c K hK cfn (S₂.pairs.eraseIdx idx.val) hpv' hpair_emb
  have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
  have h3pcard' : S₃.params.card + 2 = S₂.params.card := by rwa [hK_card] at h3pcard
  have h3qlen : S₃.pairs.length + 1 = S₂.pairs.length := by
    change (S₂.pairs.eraseIdx idx.val).length + 1 = S₂.pairs.length
    rw [List.length_eraseIdx_of_lt idx.isLt]; have := idx.isLt; omega
  have hle_pq := S₂.pairs_le_params
  have hle_pq3 := S₃.pairs_le_params
  have h3act : S₃.activeDim + 1 = S₂.activeDim := by unfold FairState.activeDim; omega
  have hd3 : d ≤ S₃.activeDim := by omega
  have hhead : simplifyOneGate (FairState.constSetEnv K cfn) g = .elim (.const c₀) :=
    hhead_ax _ (by simp [FairState.constSetEnv, K, cfn, z2ToBool_boolToZ2])
  have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn (S₂.pairs.eraseIdx idx.val) hpv'
    h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead
  -- r ∈ acycReadSet rest (since acycReadCount r (g :: rest) = 1 and g reads {x, y}, r ∉ {x, y})!
  have hr_in_rest : r ∈ acycReadSet rest := by
    have hr1 := hpair_ac1 r hr_pair
    rw [h2acyc, acycReadCount] at hr1
    have hnotg : ¬ (g.left = .wire r ∨ g.right = .wire r) := by
      rcases hglr with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · rw [hl, hr]; rintro (h | h) <;> injection h with h <;> first | exact hxr h | exact hyr h
      · rw [hl, hr]; rintro (h | h) <;> injection h with h <;> first | exact hyr h | exact hxr h
    simp only [hnotg, ite_false, zero_add] at hr1
    exact acycReadCount_pos_iff.mp (by omega)
  have hgr_ne : g.id ≠ r := fun h => (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hr_p)
  have h3acyc : S₃.acyc.length + 3 ≤ S₂.acyc.length := by
    have h1 := hcol.1 {g.id, r}
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (by simp [K]))
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl
                      · exact hg_in_rest
                      · exact hr_in_rest)
    rw [Finset.card_pair hgr_ne] at h1; exact h1
  have h3sz : S₃.size + 3 ≤ S₂.size := by unfold FairState.size; omega
  -- y is completely unused in S₃!
  have hy_p3 : y ∈ S₃.params := Finset.mem_sdiff.mpr ⟨hy_p, by simp [K, hxy.symm, hyr]⟩
  have hy_noeq : ∀ e ∈ S₂.eqs, y ∉ e.vars := by
    intro e he hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hm⟩
    have := hpair_eq0 y hy_pair; omega
  have hy_nrest : y ∉ acycReadSet rest := by
    have hy1 := hpair_ac1 y hy_pair
    rw [h2acyc, acycReadCount] at hy1
    have hgy : g.left = .wire y ∨ g.right = .wire y := by
      rcases hglr with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Or.inr hr
      · exact Or.inl hl
    simp only [hgy, ite_true] at hy1
    intro hm; have := acycReadCount_pos_iff.mpr hm; omega
  have hy_nused : ¬ S₃.wireUsed y := hcol.2 y hy_p3 hy_noeq hy_nrest hy_nout
  have hx_unp : x ∈ S₂.unpairedUsed := (FairState.mem_unpairedUsed_iff S₂).mpr
    ⟨hx_p, hx_np, Or.inr (Or.inl (by
      rw [h2acyc]
      rcases hglr with ⟨hl, _⟩ | ⟨_, hr⟩
      · simp [acycReadSet, hl, awireSet]
      · simp [acycReadSet, hr, awireSet]))⟩
  have h3I : S₃.I + 1 ≤ S₂.I := by
    have hsub : S₃.unpairedUsed ⊆ S₂.unpairedUsed.erase x := by
      intro w hw
      rw [FairState.mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp3, hwnp3, hwused3⟩
      have hwnK : w ∉ K := (Finset.mem_sdiff.mp hwp3).2
      have hwx : w ≠ x := fun h => hwnK (by simp [K, h])
      have hwr : w ≠ r := fun h => hwnK (by simp [K, h])
      have hwy : w ≠ y := fun h => hy_nused (h ▸ hwused3)
      have hwnp2 : w ∉ pairedSet S₂.pairs := by
        intro hm
        rcases mem_pairedSet_of_not_mem_eraseIdx idx hm hwnp3 with h1 | h2
        · rcases hcase with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
        · rcases hcase with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
      exact Finset.mem_erase.mpr ⟨hwx, (FairState.mem_unpairedUsed_iff S₂).mpr
        ⟨(Finset.mem_sdiff.mp hwp3).1, hwnp2, h3used w hwp3 hwused3⟩⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one hx_unp
    change S₃.unpairedUsed.card + 1 ≤ S₂.unpairedUsed.card; omega
  refine ⟨S₃, h3c, by omega, Or.inr ⟨h3act, ?_⟩⟩
  unfold FairState.pot4n8d; omega

/-- **Case 5 (`k = 2`):** BOTH inputs `w₁, w₂` of head `AND`-type gate `g` are paired (in DISTINCT
pairs `{w₁, r₁}` and `{w₂, r₂}` since Case 2 failed!). Fix `K = {w₁, r₁, r₂}` to `(a₁, b₁, b₂)`:
collision on `{g.id, r₁, r₂}` deletes `≥ 4` acyc gates, `w₂` becomes unused,
`Δa = -1, Δs ≤ -4, Δq = -2, ΔI ≤ 0 ⇒ ΔW ≤ -8`! -/
theorem step4n8d_case5_k2 {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S₂ : FairState n) (h2c : S₂.Computes f)
    (h2norm : S₂.IsNormalized) (hd : d < S₂.activeDim)
    (g : AcycGate) (rest : List AcycGate) (h2acyc : S₂.acyc = g :: rest)
    (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂) (hne : w₁ ≠ w₂)
    (hand : isAndTypeB2Op g.op = true)
    (hw1_pair : w₁ ∈ pairedSet S₂.pairs) (hw2_pair : w₂ ∈ pairedSet S₂.pairs)
    (hpair_eq0 : ∀ w ∈ pairedSet S₂.pairs, eqCount w S₂.eqs = 0)
    (hpair_ac1 : ∀ w ∈ pairedSet S₂.pairs, acycReadCount w S₂.acyc = 1)
    (hno_c2_ac : ∀ (j : Fin S₂.pairs.length) (H : AcycGate), H ∈ S₂.acyc →
      ¬((H.left = .wire (S₂.pairs[j]).p ∨ H.right = .wire (S₂.pairs[j]).p) ∧
        (H.left = .wire (S₂.pairs[j]).r ∨ H.right = .wire (S₂.pairs[j]).r))) :
    ∃ S' : FairState n, GoodStep4n8d f S₂ S' := by
  have h2ns : ¬ S₂.IsSimpleOutput := fun hs => S₂.simple_output_contradiction hf h2c hs hd
  have hg_nout : S₂.outWire ≠ .wire g.id := S₂.head_not_out_of_not_simple h2ns h2acyc
  have hg_in_rest : g.id ∈ acycReadSet rest := by
    refine (h2acyc ▸ h2norm.1).1.resolve_left ?_
    intro ho; apply hg_nout
    cases how : S₂.outWire <;> simp [FairState.outIdOf, how] at ho; subst ho; rfl
  obtain ⟨a₁, a₂, c₀, hann₁, _, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
  obtain ⟨idx₁, r₁, _, b₁, hw1_p, hr1_p, hw1_r1, hw1_ni1, hr1_ni1, _, _, hval1_both, hcase1⟩ :=
    FairState.findPairPartner S₂.hPairs hw1_pair
  have hr1_pair : r₁ ∈ pairedSet S₂.pairs := by
    rcases hcase1 with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
    · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx₁.isLt)
    · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx₁.isLt)
  have hw2_ne_r1 : w₂ ≠ r₁ := by
    intro h; subst h
    have hg_mem : g ∈ S₂.acyc := h2acyc ▸ List.mem_cons_self
    rcases hcase1 with ⟨hp, hr, _, _⟩ | ⟨hp, hr, _, _⟩
    · exact hno_c2_ac idx₁ g hg_mem ⟨Or.inl (hp ▸ hgl), Or.inr (hr ▸ hgr)⟩
    · exact hno_c2_ac idx₁ g hg_mem ⟨Or.inr (hp ▸ hgr), Or.inl (hr ▸ hgl)⟩
  let ps₁ := S₂.pairs.eraseIdx idx₁.val
  have hw2_in_ps1 : w₂ ∈ pairedSet ps₁ := by
    by_contra hni
    rcases mem_pairedSet_of_not_mem_eraseIdx idx₁ hw2_pair hni with h1 | h2
    · rcases hcase1 with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩
      · exact hne.symm (h1.trans e1)
      · exact hw2_ne_r1 (h1.trans e1)
    · rcases hcase1 with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩
      · exact hw2_ne_r1 (h2.trans e2)
      · exact hne.symm (h2.trans e2)
  obtain ⟨idx₂, r₂, _, b₂, hw2_p1, hr2_p1, hw2_r2, hw2_ni2, hr2_ni2, _, hval2_r2, _, hcase2⟩ :=
    FairState.findPairPartner hval1_both hw2_in_ps1
  have hw2_p : w₂ ∈ S₂.params := (Finset.mem_sdiff.mp hw2_p1).1
  have hr2_p : r₂ ∈ S₂.params := (Finset.mem_sdiff.mp hr2_p1).1
  have hr2_ne_w1 : r₂ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hr2_p1).2 (by simp [h])
  have hr2_ne_r1 : r₂ ≠ r₁ := fun h => (Finset.mem_sdiff.mp hr2_p1).2 (by simp [h])
  have hr2_pair : r₂ ∈ pairedSet S₂.pairs := by
    have hm1 : r₂ ∈ pairedSet ps₁ := by
      rcases hcase2 with ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
      · exact h2 ▸ mem_pairedSet_r_of_mem (List.getElem_mem idx₂.isLt)
      · exact h1 ▸ mem_pairedSet_of_mem (List.getElem_mem idx₂.isLt)
    exact pairedSet_eraseIdx_subset S₂.pairs idx₁.val hm1
  have hw2_nout : S₂.outWire ≠ .wire w₂ := S₂.param_not_out_of_not_simple h2ns hw2_p
  let ps₂ := ps₁.eraseIdx idx₂.val
  let K : Finset ℕ := {w₁, r₁, r₂}
  have hK : K ⊆ S₂.params := by
    intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hK_card : K.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hw1_r1, hr2_ne_w1.symm]), Finset.card_pair hr2_ne_r1.symm]
  have hpv2 : PairsValid (S₂.params \ K) ps₂ := by
    have hs : S₂.params \ K = (S₂.params \ {w₁, r₁}).erase r₂ := by
      ext z
      simp only [K, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
      exact ⟨fun ⟨hp, h1, h2, h3⟩ => ⟨h3, hp, h1, h2⟩, fun ⟨h3, hp, h1, h2⟩ => ⟨hp, h1, h2, h3⟩⟩
    rw [hs]; exact hval2_r2
  let cfn : ℕ → ZMod 2 := fun z => if z = w₁ then boolToZ2 a₁ else if z = r₁ then b₁ else b₂
  let S₃ := S₂.applySubstConstSet K hK cfn ps₂ hpv2
  have hsub_ps2_ps1 : pairedSet ps₂ ⊆ pairedSet ps₁ := pairedSet_eraseIdx_subset ps₁ idx₂.val
  have hpair_emb : ∀ u', inPairZeroSet ps₂ u' →
      inPairZeroSet S₂.pairs (fun z => if z ∈ K then cfn z else u' z) := by
    intro u' hu' q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    let jf : Fin S₂.pairs.length := ⟨j, hj⟩
    by_cases hji1 : jf = idx₁
    · subst hji1
      have hr1_val : (if r₁ ∈ K then cfn r₁ else u' r₁) = b₁ := by
        simp [K, cfn, hw1_r1.symm]
      change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
        ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
      rcases hcase1 with ⟨_, hr_e, _, hb_e⟩ | ⟨hp_e, _, ha_e, _⟩
      · rw [hr_e, hb_e, hr1_val, z2_add_self, mul_zero]
      · rw [hp_e, ha_e, hr1_val, z2_add_self, zero_mul]
    · have hmem1 : S₂.pairs[jf] ∈ ps₁ := (mem_eraseIdx_iff_exists_ne idx₁).mpr ⟨jf, hji1, rfl⟩
      obtain ⟨j', hj', hget'⟩ := List.mem_iff_getElem.mp hmem1
      let jf' : Fin ps₁.length := ⟨j', hj'⟩
      by_cases hji2 : jf' = idx₂
      · subst hji2
        have hr2_val : (if r₂ ∈ K then cfn r₂ else u' r₂) = b₂ := by
          simp [K, cfn, hr2_ne_w1, hr2_ne_r1]
        change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
          ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
        rw [← hget']
        change ((if (ps₁[jf']).p ∈ K then cfn (ps₁[jf']).p else u' (ps₁[jf']).p) + (ps₁[jf']).a) *
          ((if (ps₁[jf']).r ∈ K then cfn (ps₁[jf']).r else u' (ps₁[jf']).r) + (ps₁[jf']).b) = 0
        rcases hcase2 with ⟨_, hr_e, _, hb_e⟩ | ⟨hp_e, _, ha_e, _⟩
        · rw [hr_e, hb_e, hr2_val, z2_add_self, mul_zero]
        · rw [hp_e, ha_e, hr2_val, z2_add_self, zero_mul]
      · have hmem2 : S₂.pairs[jf] ∈ ps₂ := by
          rw [← hget']; exact (mem_eraseIdx_iff_exists_ne idx₂).mpr ⟨jf', hji2, rfl⟩
        have hnp : (S₂.pairs[jf]).p ∉ K := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hw1_ni1 (h ▸ mem_pairedSet_of_mem hmem1),
            fun h => hr1_ni1 (h ▸ mem_pairedSet_of_mem hmem1),
            fun h => hr2_ni2 (h ▸ mem_pairedSet_of_mem hmem2)⟩
        have hnr : (S₂.pairs[jf]).r ∉ K := by
          simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hw1_ni1 (h ▸ mem_pairedSet_r_of_mem hmem1),
            fun h => hr1_ni1 (h ▸ mem_pairedSet_r_of_mem hmem1),
            fun h => hr2_ni2 (h ▸ mem_pairedSet_r_of_mem hmem2)⟩
        change ((if (S₂.pairs[jf]).p ∈ K then cfn (S₂.pairs[jf]).p else u' (S₂.pairs[jf]).p) + (S₂.pairs[jf]).a) *
          ((if (S₂.pairs[jf]).r ∈ K then cfn (S₂.pairs[jf]).r else u' (S₂.pairs[jf]).r) + (S₂.pairs[jf]).b) = 0
        simp only [hnp, hnr, ite_false]
        exact hu' (S₂.pairs[jf]) hmem2
  obtain ⟨h3c, h3eqlen, h3pcard, h3used⟩ :=
    S₂.applySubstConstSet_spec h2c K hK cfn ps₂ hpv2 hpair_emb
  have h3eqlen' : S₃.eqs.length = S₂.eqs.length := h3eqlen
  have h3pcard' : S₃.params.card + 3 = S₂.params.card := by rwa [hK_card] at h3pcard
  have h3qlen : S₃.pairs.length + 2 = S₂.pairs.length := by
    have hl1 : ps₁.length + 1 = S₂.pairs.length := by
      change (S₂.pairs.eraseIdx idx₁.val).length + 1 = S₂.pairs.length
      rw [List.length_eraseIdx_of_lt idx₁.isLt]; have := idx₁.isLt; omega
    have hl2 : ps₂.length + 1 = ps₁.length := by
      change (ps₁.eraseIdx idx₂.val).length + 1 = ps₁.length
      have hlt2 : idx₂.val < ps₁.length := idx₂.isLt
      rw [List.length_eraseIdx_of_lt hlt2]; omega
    change ps₂.length + 2 = S₂.pairs.length; omega
  have hle_pq := S₂.pairs_le_params
  have hle_pq3 := S₃.pairs_le_params
  have h3act : S₃.activeDim + 1 = S₂.activeDim := by unfold FairState.activeDim; omega
  have hd3 : d ≤ S₃.activeDim := by omega
  have hhead : simplifyOneGate (FairState.constSetEnv K cfn) g = .elim (.const c₀) :=
    FairState.simplifyOneGate_left_const_elim _ g w₁ a₁ c₀ hgl
      (by simp [FairState.constSetEnv, K, cfn, z2ToBool_boolToZ2]) hann₁
  have hcol := S₂.applySubstConstSet_head_collision hf K hK cfn ps₂ hpv2
    h3c hd3 g rest h2acyc h2norm.1 hg_nout c₀ hhead
  -- Both r₁ and r₂ are in acycReadSet rest (and distinct from each other and g.id)!
  have hr1_in_rest : r₁ ∈ acycReadSet rest := by
    have hr1 := hpair_ac1 r₁ hr1_pair
    rw [h2acyc, acycReadCount] at hr1
    have hnotg : ¬ (g.left = .wire r₁ ∨ g.right = .wire r₁) := by
      rw [hgl, hgr]; rintro (h | h) <;> injection h with h
      · exact hw1_r1 h
      · exact hw2_ne_r1 h
    simp only [hnotg, ite_false, zero_add] at hr1
    exact acycReadCount_pos_iff.mp (by omega)
  have hr2_in_rest : r₂ ∈ acycReadSet rest := by
    have hr2 := hpair_ac1 r₂ hr2_pair
    rw [h2acyc, acycReadCount] at hr2
    have hnotg : ¬ (g.left = .wire r₂ ∨ g.right = .wire r₂) := by
      rw [hgl, hgr]; rintro (h | h) <;> injection h with h
      · exact hr2_ne_w1 h.symm
      · exact hw2_r2 h
    simp only [hnotg, ite_false, zero_add] at hr2
    exact acycReadCount_pos_iff.mp (by omega)
  have hgr1_ne : g.id ≠ r₁ := fun h => (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hr1_p)
  have hgr2_ne : g.id ≠ r₂ := fun h => (h2acyc ▸ S₂.hAcyc).1 (h ▸ Finset.mem_union_left _ hr2_p)
  have h3acyc : S₃.acyc.length + 4 ≤ S₂.acyc.length := by
    have h1 := hcol.1 {g.id, r₁, r₂}
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (by simp [K])
                      · exact Or.inr (by simp [K]))
      (fun s hs => by simp only [Finset.mem_insert, Finset.mem_singleton] at hs
                      rcases hs with rfl | rfl | rfl
                      · exact hg_in_rest
                      · exact hr1_in_rest
                      · exact hr2_in_rest)
    have hTcard : ({g.id, r₁, r₂} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hgr1_ne, hgr2_ne]), Finset.card_pair hr2_ne_r1.symm]
    rw [hTcard] at h1; exact h1
  have h3sz : S₃.size + 4 ≤ S₂.size := by unfold FairState.size; omega
  -- w₂ is completely unused in S₃!
  have hw2_p3 : w₂ ∈ S₃.params := Finset.mem_sdiff.mpr ⟨hw2_p, by simp [K, hne.symm, hw2_ne_r1, hw2_r2]⟩
  have hw2_noeq : ∀ e ∈ S₂.eqs, w₂ ∉ e.vars := by
    intro e he hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    have := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hm⟩
    have := hpair_eq0 w₂ hw2_pair; omega
  have hw2_nrest : w₂ ∉ acycReadSet rest := by
    have hw2_1 := hpair_ac1 w₂ hw2_pair
    rw [h2acyc, acycReadCount] at hw2_1
    have hgw2 : g.left = .wire w₂ ∨ g.right = .wire w₂ := Or.inr hgr
    simp only [hgw2, ite_true] at hw2_1
    intro hm; have := acycReadCount_pos_iff.mpr hm; omega
  have hw2_nused : ¬ S₃.wireUsed w₂ := hcol.2 w₂ hw2_p3 hw2_noeq hw2_nrest hw2_nout
  have h3I : S₃.I ≤ S₂.I := by
    refine Finset.card_le_card fun w hw => ?_
    rw [FairState.mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp3, hwnp3, hwused3⟩
    have hwnK : w ∉ K := (Finset.mem_sdiff.mp hwp3).2
    have hw_ne_w1 : w ≠ w₁ := fun h => hwnK (by simp [K, h])
    have hw_ne_r1 : w ≠ r₁ := fun h => hwnK (by simp [K, h])
    have hw_ne_r2 : w ≠ r₂ := fun h => hwnK (by simp [K, h])
    have hw_ne_w2 : w ≠ w₂ := fun h => hw2_nused (h ▸ hwused3)
    have hwnp2 : w ∉ pairedSet S₂.pairs := by
      intro hm
      by_cases hm1 : w ∈ pairedSet ps₁
      · rcases mem_pairedSet_of_not_mem_eraseIdx idx₂ hm1 hwnp3 with h1 | h2
        · rcases hcase2 with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
        · rcases hcase2 with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
      · rcases mem_pairedSet_of_not_mem_eraseIdx idx₁ hm hm1 with h1 | h2
        · rcases hcase1 with ⟨e1, _, _, _⟩ | ⟨e1, _, _, _⟩ <;> simp_all
        · rcases hcase1 with ⟨_, e2, _, _⟩ | ⟨_, e2, _, _⟩ <;> simp_all
    exact ⟨(Finset.mem_sdiff.mp hwp3).1, hwnp2, h3used w hwp3 hwused3⟩
  refine ⟨S₃, h3c, by omega, Or.inr ⟨h3act, ?_⟩⟩
  unfold FairState.pot4n8d; omega

/-- **Master `4n - 8d` Potential Bound (`pot4n8d_bound`):**
For EVERY `FairState n` computing a `d`-dimensional affine disperser `f`,
`8 * (S.activeDim - d) ≤ S.pot4n8d` (`= S.size + 2 * S.pairs.length + 4 * S.I`)! -/
theorem pot4n8d_bound {n d : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsAffineDisperser f d) :
    ∀ (N M : ℕ) (S : FairState n),
      S.params.card + S.size ≤ N → S.acyc.length ≤ M →
      S.Computes f →
      8 * (S.activeDim - d) ≤ S.pot4n8d := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
      intro M
      induction M using Nat.strong_induction_on with
      | ind M ihM =>
          intro S hN hM hcomp
          by_cases hle : S.activeDim ≤ d
          · have h0 : S.activeDim - d = 0 := Nat.sub_eq_zero_of_le hle
            rw [h0]; omega
          · have hlt : d < S.activeDim := Nat.lt_of_not_ge hle
            by_cases hnorm : S.IsNormalized
            · have hns : ¬ S.IsSimpleOutput := fun hs => S.simple_output_contradiction hf hcomp hs hlt
              -- Helper: finish immediately from any GoodStep4n8d!
              have hfinish : ∀ (S' : FairState n), GoodStep4n8d f S S' →
                  8 * (S.activeDim - d) ≤ S.pot4n8d := by
                rintro S' ⟨hcomp', hltN, ⟨hact', hpot'⟩ | ⟨hact', hpot'⟩⟩
                · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                  rw [hact'] at hih; omega
                · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                  omega
              -- Case 1a: unused paired param
              by_cases hc1a : ∃ p ∈ pairedSet S.pairs, ¬ S.wireUsed p
              · rcases hc1a with ⟨p, hp, hnu⟩
                obtain ⟨S', hg⟩ := step4n8d_case1a S hcomp p hp hnu
                exact hfinish S' hg
              · push Not at hc1a
                -- Case 1b: paired param of deg ≥ 2
                by_cases hc1b : ∃ p ∈ pairedSet S.pairs, 2 ≤ eqCount p S.eqs + acycReadCount p S.acyc
                · rcases hc1b with ⟨p, hp, hdeg⟩
                  obtain ⟨S', hg⟩ := step4n8d_case1b S hcomp hnorm p hp hdeg
                  exact hfinish S' hg
                · push Not at hc1b
                  have hdeg_all : ∀ w ∈ pairedSet S.pairs, eqCount w S.eqs + acycReadCount w S.acyc = 1 := by
                    intro w hw
                    have hlt2 := hc1b w hw
                    have hpar : w ∈ S.params := pairedSet_subset_params S.hPairs hw
                    have hnout : S.outWire ≠ .wire w := S.param_not_out_of_not_simple hns hpar
                    have hpos : 0 < eqCount w S.eqs + acycReadCount w S.acyc := by
                      rcases hc1a w hw with ⟨e, he, hwe⟩ | hread | hout
                      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
                        have := eqCount_pos_iff.mpr ⟨⟨j, hj⟩, hwe⟩; omega
                      · have := acycReadCount_pos_iff.mpr hread; omega
                      · exact absurd hout hnout
                    omega
                  -- Case 2a: pair sharing an equation
                  by_cases hc2e : ∃ (idx : Fin S.pairs.length) (i : Fin S.eqs.length),
                      (S.pairs[idx]).p ∈ (S.eqs[i]).vars ∧ (S.pairs[idx]).r ∈ (S.eqs[i]).vars
                  · rcases hc2e with ⟨idx, i, hpin, hrin⟩
                    obtain ⟨S', hg⟩ := step4n8d_case2_eq S hcomp hnorm hns idx i hpin hrin
                      (hdeg_all _ (mem_pairedSet_of_mem (List.getElem_mem idx.isLt)))
                      (hdeg_all _ (mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)))
                    exact hfinish S' hg
                  · push Not at hc2e
                    -- Case 2b: pair sharing an acyclic gate
                    by_cases hc2a : ∃ (idx : Fin S.pairs.length) (H : AcycGate), H ∈ S.acyc ∧
                        (H.left = .wire (S.pairs[idx]).p ∨ H.right = .wire (S.pairs[idx]).p) ∧
                        (H.left = .wire (S.pairs[idx]).r ∨ H.right = .wire (S.pairs[idx]).r)
                    · rcases hc2a with ⟨idx, H, hH, hpH, hrH⟩
                      obtain ⟨S', hg⟩ := step4n8d_case2_acyc S hcomp hns idx H hH hpH hrH
                        (hdeg_all _ (mem_pairedSet_of_mem (List.getElem_mem idx.isLt)))
                        (hdeg_all _ (mem_pairedSet_r_of_mem (List.getElem_mem idx.isLt)))
                      exact hfinish S' hg
                    · push Not at hc2a
                      -- Case 3: any paired param in S.eqs
                      by_cases hc3 : ∃ (p : ℕ) (_ : p ∈ pairedSet S.pairs) (i : Fin S.eqs.length),
                          p ∈ (S.eqs[i]).vars
                      · rcases hc3 with ⟨p, hp, i, hpi⟩
                        have hno_c2 : ∀ (j : Fin S.pairs.length) (k : Fin S.eqs.length),
                            ¬((S.pairs[j]).p ∈ (S.eqs[k]).vars ∧ (S.pairs[j]).r ∈ (S.eqs[k]).vars) :=
                          fun j k h => hc2e j k h.1 h.2
                        obtain ⟨S', hg⟩ := step4n8d_case3 hf S hcomp hnorm hlt p hp i hpi hdeg_all hno_c2
                        exact hfinish S' hg
                      · -- Cases 4 & 5: NO paired param in S.eqs; every paired param has acycReadCount = 1!
                        have hno_pair_eq : ∀ e ∈ S.eqs, ∀ p ∈ pairedSet S.pairs, p ∉ e.vars := by
                          intro e he p hp hpe
                          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
                          exact hc3 ⟨p, hp, ⟨i, hi⟩, hpe⟩
                        obtain ⟨g, rest, hacyc⟩ := S.acyc_nonempty_of_not_simple hns
                        rcases S.promoteHeadInputs hcomp hnorm g rest hacyc hno_pair_eq with
                          ⟨S', hcomp', _, hact', _, hpot', hmeas'⟩ |
                          ⟨S₂, w₁, w₂, h2c, h2norm, h2p, h2e, h2a, _, h2act, h2pc, h2sz, h2I,
                            hgl, hgr, hne, hand, hw1_p, hw2_p⟩
                        · exact hfinish S' ⟨hcomp', hmeas', Or.inl ⟨hact', hpot'⟩⟩
                        · have h2acyc : S₂.acyc = g :: rest := h2a.trans hacyc
                          have h2lt : d < S₂.activeDim := h2act.symm ▸ hlt
                          have h2ns : ¬ S₂.IsSimpleOutput :=
                            fun hs => S₂.simple_output_contradiction hf h2c hs h2lt
                          have hpot2_le : S₂.pot4n8d ≤ S.pot4n8d := by
                            unfold FairState.pot4n8d; rw [h2p]; omega
                          have hfinish2 : ∀ S', GoodStep4n8d f S₂ S' →
                              8 * (S.activeDim - d) ≤ S.pot4n8d := by
                            rintro S' ⟨hcomp', hlt2, ⟨hact', hpot'⟩ | ⟨hact', hpot'⟩⟩
                            · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                              rw [hact', h2act] at hih; omega
                            · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                              rw [h2act] at hact'; omega
                          have hpair_eq0 : ∀ w ∈ pairedSet S₂.pairs, eqCount w S₂.eqs = 0 := by
                            intro w hw
                            by_contra hnz
                            obtain ⟨i, hi⟩ := eqCount_pos_iff.mp (Nat.pos_of_ne_zero hnz)
                            have hmem : S₂.eqs[i] ∈ S.eqs := h2e ▸ List.getElem_mem i.isLt
                            exact hno_pair_eq (S₂.eqs[i]) hmem w (h2p ▸ hw) hi
                          have hpair_ac1 : ∀ w ∈ pairedSet S₂.pairs, acycReadCount w S₂.acyc = 1 := by
                            intro w hw
                            have h1 := hdeg_all w (h2p ▸ hw)
                            have h0 := hpair_eq0 w hw
                            rw [h2e] at h0; rw [h2a]; omega
                          obtain ⟨a₁, a₂, c₀, hann₁, hann₂, _⟩ := FairState.isAndTypeB2Op_spec g.op hand
                          by_cases hp1 : w₁ ∈ pairedSet S₂.pairs
                          · by_cases hp2 : w₂ ∈ pairedSet S₂.pairs
                            · -- Case 5, k = 2!
                              have hno_c2_ac : ∀ (j : Fin S₂.pairs.length) (H : AcycGate), H ∈ S₂.acyc →
                                  ¬((H.left = .wire (S₂.pairs[j]).p ∨ H.right = .wire (S₂.pairs[j]).p) ∧
                                    (H.left = .wire (S₂.pairs[j]).r ∨ H.right = .wire (S₂.pairs[j]).r)) := by
                                intro j H hH hboth
                                have hmem_j : S₂.pairs[j] ∈ S.pairs := h2p ▸ List.getElem_mem j.isLt
                                obtain ⟨j', hj', heqj⟩ := List.mem_iff_getElem.mp hmem_j
                                have hno := hc2a ⟨j', hj'⟩ H (h2a ▸ hH) (heqj ▸ hboth.1)
                                rcases heqj ▸ hboth.2 with hl | hr
                                · exact hno.1 hl
                                · exact hno.2 hr
                              obtain ⟨S', hg⟩ := step4n8d_case5_k2 hf S₂ h2c h2norm h2lt g rest h2acyc
                                w₁ w₂ hgl hgr hne hand hp1 hp2 hpair_eq0 hpair_ac1 hno_c2_ac
                              exact hfinish2 S' hg
                            · -- Case 5, k = 1 (w₂ unpaired, w₁ paired)!
                              obtain ⟨S', hg⟩ := step4n8d_case5_k1 hf S₂ h2c h2norm h2lt g rest h2acyc
                                w₂ w₁ hne.symm (Or.inr ⟨hgl, hgr⟩) a₂ c₀
                                (fun env he => FairState.simplifyOneGate_right_const_elim env g w₂ a₂ c₀ hgr he hann₂)
                                hw2_p hw1_p hp2 hp1 hpair_eq0 hpair_ac1
                              exact hfinish2 S' hg
                          · by_cases hp2 : w₂ ∈ pairedSet S₂.pairs
                            · -- Case 5, k = 1 (w₁ unpaired, w₂ paired)!
                              obtain ⟨S', hg⟩ := step4n8d_case5_k1 hf S₂ h2c h2norm h2lt g rest h2acyc
                                w₁ w₂ hne (Or.inl ⟨hgl, hgr⟩) a₁ c₀
                                (fun env he => FairState.simplifyOneGate_left_const_elim env g w₁ a₁ c₀ hgl he hann₁)
                                hw1_p hw2_p hp1 hp2 hpair_eq0 hpair_ac1
                              exact hfinish2 S' hg
                            · -- Case 4 (both w₁, w₂ unpaired)!
                              obtain ⟨S', hg⟩ := step4n8d_case4 S₂ h2c h2norm h2ns g rest h2acyc
                                w₁ w₂ hgl hgr hne hand hw1_p hw2_p hp1 hp2
                              exact hfinish2 S' hg
            · -- Not normalized: take a normalization step!
              obtain ⟨S', hcomp', _, hact', _, hpot', hlex⟩ := S.exists_normalize_step hcomp hnorm
              rcases hlex with hltN | ⟨heqN, hltM⟩
              · have hih := ihN (S'.params.card + S'.size) (by omega) S'.acyc.length S' le_rfl le_rfl hcomp'
                rw [hact'] at hih; omega
              · have hih := ihM S'.acyc.length (by omega) S' (by omega) le_rfl hcomp'
                rw [hact'] at hih; omega

end

/-- **Tightened `4n - 8d` Lower Bound in Full 16-Gate `B_2`:**
Every unrestricted `B_2` Boolean circuit computing a `d`-dimensional affine disperser
`f : (Fin n → Bool) → Bool` has size at least `4 * n - 8 * d` (`4 * n ≤ C.size + 8 * d`),
tightening Mishra–Santhanam's `4n - 10d` bound by `+2d` via `W = s + 2q + 4I` (and surpassing the
leading constants of Demenkov–Kulikov `3n`, FGHK16 `(3 + 1/86)n`, and Li–Yang `3.10n` in the
sublinear regime `d = o(n)`). -/
theorem affineDisperser_b2_size_ge_4n_minus_8d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 8 * d := by
  let S₀ := b2CircuitToFairState C false
  have hcomp0 : S₀.Computes f := b2CircuitToFairState_computes C false (by simpa using hcomp)
  have hbound := pot4n8d_bound hf (S₀.params.card + S₀.size) S₀.acyc.length S₀ le_rfl le_rfl hcomp0
  have hact : S₀.activeDim = n := b2CircuitToFairState_activeDim C false
  have hpot : S₀.pot4n8d ≤ C.size + 4 * n := b2CircuitToFairState_pot4n8d_le C false
  rw [hact] at hbound
  omega

/-- Immediate corollary recovering Mishra–Santhanam (2026) `4n - 10d` in full `B_2`. -/
theorem mishra_santhanam_4n_minus_10d {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 10 * d := by
  have h := affineDisperser_b2_size_ge_4n_minus_8d hf C hcomp
  omega

/-- **Bundled Beyond-`3n` Theorem (`affineDisperser_b2_size_ge_beyond_3n`):**
Simultaneously proves `4n - 8d`, `3n - 4d`, and strict breaking of `3n` whenever `8 * d < n`
(in fact `C.size > 3.5 * n` whenever `16 * d < n` and `C.size ≥ 4n - 8d` for all `d = o(n)`)! -/
theorem affineDisperser_b2_size_ge_beyond_3n {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = f x) :
    4 * n ≤ C.size + 8 * d ∧
    3 * n ≤ C.size + 4 * d ∧
    (8 * d < n → 3 * n < C.size) := by
  have h4 := affineDisperser_b2_size_ge_4n_minus_8d hf C hcomp
  have h3 := affineDisperser_b2_size_ge_3n hf C hcomp
  exact ⟨h4, h3, fun hd => by omega⟩

end B2FourNFloor
