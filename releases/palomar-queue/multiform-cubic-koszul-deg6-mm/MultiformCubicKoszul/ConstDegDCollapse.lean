module

public import MultiformCubicKoszul.AllSKDichotomy

/-!
# Front B: All-Degree Boolean Derivative Bridge & Constant-Degree-`D` Unstructured `(2, d - 2)` Collapse

Exact `(p, q)` Boolean derivative product law (`f2DerivIter_mul_eq_wedgeAlt`), surjective ANF
realization (`exists_isDegLe_with_topFormOn`), uniqueness (`linear_quad_sum_unique`), zero-cut
downward Koszul collapse (`downward_koszul_collapse_to_deg3`), and constant-degree-`D` unstructured
`(2, d - 2)` circuit collapse and `MM_n`/`f2MatSq` extraction headlines.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ============================================================================
    SECTION 3 (FRONT B): ALL-DEGREE BOOLEAN DERIVATIVE BRIDGE & CONSTANT-DEGREE-D
    UNSTRUCTURED `(2, d - 2)` KOSZUL PEELING FOR `MM_n` AND `f2MatSq n`
    ============================================================================ -/

section FrontBConstDegDPeeling

/-! ### 3.1 Exact All-Degree Boolean Derivative Bridge (`f2DerivIter (p + q) (f * g) = top_p f ∧ top_q g`) -/

open Classical in
/-- Count of gates `g` in `P` with `¬ IsGoodDeg3Gate P g` (i.e., having no earlier-wire degree-`≤ 3`
factorization). -/
noncomputable def nonDeg3GateCount {N m : ℕ} (P : MCProgram N m) : ℕ :=
  (Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g).card

/-- Constant-degree-`D` unstructured `(2, d - 2)` program: every gate `g` satisfies either
`IsGoodDeg3Gate P g` or an earlier-wire product `L₁ * L₂` with one factor in `IsDegLe 2` and the
other in `IsDegLe (D - 2)` (no rank cap on either operand; either branch is allowed regardless of
output degree). -/
def IsDeg3OrUnstructured2DProgram (D : ℕ) {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ g : Fin m, IsGoodDeg3Gate P g ∨
    ∃ L₁ L₂ : MCAffine (N + g.1),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      ((IsDegLe 2 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe (D - 2) (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe (D - 2) (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 2 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)))


private lemma fin_succ_succAbove_zero {k : ℕ} (j : Fin (k + 1)) : j.succ.succAbove 0 = 0 := by
  unfold Fin.succAbove; split_ifs with h
  · rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_succ] at h; omega

private lemma fin_succ_succAbove_succ {k : ℕ} (j : Fin (k + 1)) (r : Fin k) :
    j.succ.succAbove r.succ = (j.succAbove r).succ := by
  unfold Fin.succAbove; split_ifs with h1 h2 h2
  · exact Fin.ext rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  · exact Fin.ext rfl

/-- Pulling the `i`-th direction out to the front of an iterated `𝔽₂` directional derivative. -/
lemma f2DerivIter_eq_f2Deriv_succAbove {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (i : Fin (k + 1)) (dirs : Fin (k + 1) → E) (f : E → ZMod 2), f2DerivIter dirs f = f2Deriv (dirs i) (f2DerivIter (dirs ∘ i.succAbove) f)
  | 0, i, _, _ => by have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
  | k + 1, i, dirs, f => by
      refine Fin.cases rfl (fun j => ?_) i
      change f2Deriv (dirs 0) (f2DerivIter (fun r => dirs r.succ) f) =
        f2Deriv (dirs j.succ) (f2Deriv (dirs (j.succ.succAbove 0))
          (f2DerivIter (fun r => dirs (j.succ.succAbove r.succ)) f))
      have hs : (fun r : Fin k => dirs (j.succ.succAbove r.succ)) = (fun r : Fin (k + 1) => dirs r.succ) ∘ j.succAbove := funext fun r => congrArg dirs (fin_succ_succAbove_succ j r)
      rw [fin_succ_succAbove_zero j, hs, f2Deriv_comm, ← f2DerivIter_eq_f2Deriv_succAbove j (fun r => dirs r.succ) f]

/-- Iterated `𝔽₂` directional derivative is invariant under arbitrary reindexing of directions. -/
lemma f2DerivIter_comp_equiv {E : Type*} [AddCommGroup E] : ∀ {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (dirs : Fin k₂ → E) (f : E → ZMod 2), f2DerivIter (dirs ∘ e) f = f2DerivIter dirs f
  | 0, k₂, e, _, _ => by
      have hk : k₂ = 0 := by have h := Fintype.card_congr e; simp at h; exact h.symm
      subst hk; rfl
  | k₁ + 1, k₂, e, dirs, f => by
      cases k₂ with
      | zero => exact Fin.elim0 (e 0)
      | succ k₂' =>
          have hcard : k₁ = k₂' := by have h := Fintype.card_congr e; simp at h; omega
          let i : Fin (k₂' + 1) := e 0; have hsub : ∀ r : Fin k₁, ∃ r' : Fin k₂', i.succAbove r' = e r.succ := fun r => Fin.exists_succAbove_eq (fun h => Fin.succ_ne_zero r (e.injective h))
          choose g hg using hsub; have hg_inj : Function.Injective g := fun r₁ r₂ h => Fin.succ_injective _ (e.injective (by rw [← hg r₁, ← hg r₂, h]))
          have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard]⟩
          let e' : Fin k₁ ≃ Fin k₂' := Equiv.ofBijective g hg_bij; change f2Deriv (dirs i) (f2DerivIter (fun r => dirs (e r.succ)) f) = _; rw [f2DerivIter_eq_f2Deriv_succAbove i dirs f]
          have hfn : (fun r : Fin k₁ => dirs (e r.succ)) = (dirs ∘ i.succAbove) ∘ e' :=
            funext fun r => by dsimp only [Function.comp_apply, e', Equiv.ofBijective_apply]; rw [hg r]
          rw [hfn, f2DerivIter_comp_equiv e' (dirs ∘ i.succAbove) f]

lemma f2DerivIter_eq_zero_of_isDegLe_lt {E : Type*} [AddCommGroup E] {d : ℕ}
    {f : E → ZMod 2} (hf : IsDegLe d f) :
    ∀ {k : ℕ}, d < k → ∀ (dirs : Fin k → E) (x : E), f2DerivIter dirs f x = 0
  | 0, hk, _, _ => by omega
  | k + 1, hk, dirs, x => by
      by_cases hkd : k = d
      · subst hkd; exact hf dirs x
      · change f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f) x = 0
        dsimp only [f2Deriv]; rw [f2DerivIter_eq_zero_of_isDegLe_lt hf (by omega), f2DerivIter_eq_zero_of_isDegLe_lt hf (by omega), add_zero]

lemma f2DerivIter_base_indep {E : Type*} [AddCommGroup E] {k : ℕ}
    {f : E → ZMod 2} (hf : IsDegLe k f) (dirs : Fin k → E) (x : E) :
    f2DerivIter dirs f x = f2DerivIter dirs f 0 := by
  have h0 : f2Deriv x (f2DerivIter dirs f) 0 = 0 := hf (Fin.cons x dirs) 0; simp only [f2Deriv, zero_add] at h0
  calc f2DerivIter dirs f x
      = (f2DerivIter dirs f x + f2DerivIter dirs f 0) + f2DerivIter dirs f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = f2DerivIter dirs f 0 := by rw [h0, zero_add]

private lemma f2Deriv_add_dir {E : Type*} [AddCommGroup E] (u v : E) (g : E → ZMod 2) (x : E) :
    f2Deriv (u + v) g x = f2Deriv u g x + f2Deriv v g x + f2Deriv u (f2Deriv v g) x := by
  simp only [f2Deriv]; have h1 : x + (u + v) = x + u + v := (add_assoc x u v).symm; rw [h1]
  calc g (x + u + v) + g x
      = g (x + u + v) + g x + (g (x + u) + g (x + u)) + (g (x + v) + g (x + v)) + (g x + g x) := by simp [zmod2_add_self]
    _ = g (x + u) + g x + (g (x + v) + g x) + (g (x + u + v) + g (x + u) + (g (x + v) + g x)) := by ring


lemma topFormOn_apply {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (k : ℕ) (f : E → ZMod 2) (hf : IsDegLe k f) (dirs : Fin k → E) :
    topFormOn k f hf dirs = f2DerivIter dirs f 0 := rfl

lemma topFormOn_two_eq {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (q : E → ZMod 2) (hq : IsDegLe 2 q) (B : Alt2FormOn E)
    (hB : ∀ x y, B.bilin x y = polarForm q x y) :
    topFormOn 2 q hq = alt2ToAltForm B := by
  ext v; change f2Deriv (v 0) (f2Deriv (v 1) q) 0 = B.bilin (v 0) (v 1); rw [f2Deriv_two_eq, hB]; simp [polarForm]

lemma topFormOn_one_eq_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (h : IsDegLe 1 (fun x => L x + c)) :
    topFormOn 1 (fun x => L x + c) h = linToAlt1 L := by
  ext v; change f2Deriv (v 0) (fun x => L x + c) 0 = L (v 0); simp only [f2Deriv, zero_add, map_zero, zero_add]; rw [add_assoc, zmod2_add_self, add_zero]

private lemma orderEmbOfFin_eq_comp_finCongr {α : Type*} [LinearOrder α] {S : Finset α} {k : ℕ}
    (h : S.card = k) (r : Fin k) : S.orderEmbOfFin h r = S.orderEmbOfFin rfl (finCongr h.symm r) := by
  subst h; rfl

/-- Exact all-order Boolean Leibniz expansion of `f2DerivIter dirs (f * g)` with NO degree assumptions. -/
lemma f2DerivIter_mul_sum {E : Type*} [AddCommGroup E] :
    ∀ {n : ℕ} (dirs : Fin n → E) (f g : E → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f z * g z) x = ∑ S : Finset (Fin n), f2DerivIter (dirs ∘ S.orderEmbOfFin rfl) f x * f2DerivIter (dirs ∘ Sᶜ.orderEmbOfFin rfl) g (x + ∑ i ∈ S, dirs i)
  | 0, dirs, f, g, x => by
      have h0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim S ∅
      have h1 : (∅ : Finset (Fin 0))ᶜ = ∅ := Subsingleton.elim _ _; rw [h0, Finset.sum_singleton, h1]; simp [f2DerivIter]
  | n + 1, dirs, f, g, x => by
      let dirs' : Fin n → E := fun i => dirs i.succ
      have hIH : f2DerivIter dirs' (fun z => f z * g z) = fun y =>
          ∑ T : Finset (Fin n), f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f y * f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (y + ∑ j ∈ T, dirs' j) :=
        funext fun y => f2DerivIter_mul_sum dirs' f g y
      change f2Deriv (dirs 0) (f2DerivIter dirs' (fun z => f z * g z)) x = _; rw [hIH]
      have hsum_d : f2Deriv (dirs 0) (fun y => ∑ T : Finset (Fin n), f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f y * f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (y + ∑ j ∈ T, dirs' j)) x =
          (∑ T : Finset (Fin n), f2Deriv (dirs 0) (f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f) x * f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (x + dirs 0 + ∑ j ∈ T, dirs' j)) +
          (∑ T : Finset (Fin n), f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f x *
            f2Deriv (dirs 0) (f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g) (x + ∑ j ∈ T, dirs' j)) := by
        dsimp only [f2Deriv]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hshift : x + dirs 0 + ∑ j ∈ T, dirs' j = (x + ∑ j ∈ T, dirs' j) + dirs 0 := by abel
        have hm := f2Deriv_mul (dirs 0)
          (f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f)
          (fun y => f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (y + ∑ j ∈ T, dirs' j)) x
        simp only [f2Deriv] at hm; rw [hshift] at hm ⊢; exact hm
      rw [hsum_d]
      have hsplit : (Finset.univ : Finset (Finset (Fin (n + 1)))) = (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S) ∪
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S) := by ext S; simp [em]
      have hdisj : Disjoint (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S)
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have hmap_equiv : ∀ (T : Finset (Fin n)) (U : Finset (Fin (n + 1))), U = T.map (Fin.succEmb n) →
          ∀ h : E → ZMod 2, f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) h = f2DerivIter (dirs ∘ U.orderEmbOfFin rfl) h := by
        intro T U hU h; subst hU; let succOrd : Fin n ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
        let emb : Fin T.card ↪o Fin (n + 1) := (T.orderEmbOfFin rfl).trans succOrd; have hcard : (T.map (Fin.succEmb n)).card = T.card := Finset.card_map _
        have hEq : emb = (T.map (Fin.succEmb n)).orderEmbOfFin hcard := Finset.orderEmbOfFin_unique' _ fun i => Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem rfl i, rfl⟩
        have hcast : ∀ (r : Fin T.card), emb r = (T.map (Fin.succEmb n)).orderEmbOfFin rfl (finCongr hcard.symm r) := fun r => by
          rw [congrArg (fun φ : Fin T.card ↪o Fin (n + 1) => φ r) hEq]; exact orderEmbOfFin_eq_comp_finCongr hcard r
        have hfun : dirs' ∘ T.orderEmbOfFin rfl = (dirs ∘ (T.map (Fin.succEmb n)).orderEmbOfFin rfl) ∘ finCongr hcard.symm := funext fun r => congrArg dirs (hcast r); rw [hfun, f2DerivIter_comp_equiv]
      have hins_equiv : ∀ (T : Finset (Fin n)) (U : Finset (Fin (n + 1))), U = insert 0 (T.map (Fin.succEmb n)) →
          ∀ h : E → ZMod 2,
            f2Deriv (dirs 0) (f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) h) =
              f2DerivIter (dirs ∘ U.orderEmbOfFin rfl) h := by
        intro T U hU h; subst hU; have h0_not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
        have hcard : (insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n))).card = T.card + 1 := by rw [Finset.card_insert_of_notMem h0_not, Finset.card_map]
        let fEmb : Fin (T.card + 1) → Fin (n + 1) := Fin.cons 0 (Fin.succ ∘ T.orderEmbOfFin rfl)
        have hfMono : StrictMono fEmb := fun a b hab => by
          revert hab
          refine Fin.cases (fun h => by
              revert h; refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun _ _ => Fin.succ_pos _) b)
            (fun a' h => by
              revert h; refine Fin.cases (fun h => absurd h (not_lt.mpr (Fin.zero_le _)))
                (fun b' h => Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp h))) b) a
        let emb : Fin (T.card + 1) ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono fEmb hfMono
        have hEq : emb = (insert 0 (T.map (Fin.succEmb n))).orderEmbOfFin hcard :=
          Finset.orderEmbOfFin_unique' _ fun r => Fin.cases (Finset.mem_insert_self _ _)
            (fun r' => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem rfl r', rfl⟩)) r
        have hcast : ∀ (r : Fin (T.card + 1)), emb r = (insert 0 (T.map (Fin.succEmb n))).orderEmbOfFin rfl (finCongr hcard.symm r) := fun r => by
          rw [congrArg (fun φ : Fin (T.card + 1) ↪o Fin (n + 1) => φ r) hEq]; exact orderEmbOfFin_eq_comp_finCongr hcard r
        have hfun : dirs ∘ fEmb = (dirs ∘ (insert 0 (T.map (Fin.succEmb n))).orderEmbOfFin rfl) ∘ finCongr hcard.symm := funext fun r => congrArg dirs (hcast r)
        change f2DerivIter (dirs ∘ fEmb) h = _; rw [hfun, f2DerivIter_comp_equiv]
      congr 1
      · refine Finset.sum_bij (fun T _ => insert 0 (T.map (Fin.succEmb n)))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
          (fun T₁ _ T₂ _ hEq => by
            ext j; have hmem : j.succ ∈ insert (0 : Fin (n + 1)) (T₁.map (Fin.succEmb n)) ↔
              j.succ ∈ insert (0 : Fin (n + 1)) (T₂.map (Fin.succEmb n)) := by rw [hEq]
            simpa [Fin.succ_ne_zero] using hmem)
          (fun S hS => ⟨Finset.univ.filter fun j : Fin n => j.succ ∈ S, Finset.mem_univ _, by
            ext i; refine Fin.cases (by simp [(Finset.mem_filter.mp hS).2]) (fun j => by simp [Fin.succ_ne_zero]) i⟩)
          (fun T _ => by
            have hcompl : (insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)))ᶜ = Tᶜ.map (Fin.succEmb n) := by
              ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.succ_ne_zero]) i
            have h0_not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
            have hsum_eq : ∑ i ∈ insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)), dirs i = dirs 0 + ∑ j ∈ T, dirs' j := by rw [Finset.sum_insert h0_not, Finset.sum_map]; rfl
            rw [hins_equiv T _ rfl f, congrFun (hmap_equiv Tᶜ _ hcompl g) _, hsum_eq, add_assoc])
      · refine Finset.sum_bij (fun T _ => T.map (Fin.succEmb n))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun T₁ _ T₂ _ hEq => by ext j; have := congrArg (fun U => j.succ ∈ U) hEq; simpa using this)
          (fun S hS => ⟨Finset.univ.filter fun j : Fin n => j.succ ∈ S, Finset.mem_univ _, by
            ext i; refine Fin.cases (by simp [(Finset.mem_filter.mp hS).2]) (fun j => by simp) i⟩)
          (fun T _ => by
            have hcompl : (T.map (Fin.succEmb n))ᶜ = insert 0 (Tᶜ.map (Fin.succEmb n)) := by
              ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.succ_ne_zero]) i
            have hsum_eq : ∑ i ∈ T.map (Fin.succEmb n), dirs i = ∑ j ∈ T, dirs' j := by rw [Finset.sum_map]; rfl
            rw [congrFun (hmap_equiv T _ rfl f) x, hins_equiv Tᶜ _ hcompl g, hsum_eq])

/-- **Universal All-`(p, q)` Boolean Derivative Product Law:**
For ANY `p, q : ℕ`, `f ∈ IsDegLe p`, `g ∈ IsDegLe q`, and `dirs : Fin (p + q) → E`:
$$(\Delta_{\mathrm{dirs}}(f \cdot g))(x) = (\mathrm{topForm}_p(f) \wedge \mathrm{topForm}_q(g))(\mathrm{dirs}).$$ -/
theorem f2DerivIter_mul_eq_wedgeAlt {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {p q : ℕ} {f g : E → ZMod 2} (hf : IsDegLe p f) (hg : IsDegLe q g)
    (dirs : Fin (p + q) → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x =
      wedgeAlt (topFormOn p f hf) (topFormOn q g hg) dirs := by
  rw [f2DerivIter_mul_sum dirs f g x, wedgeAlt_apply]
  have hsub : (∑ S : Finset (Fin (p + q)), f2DerivIter (dirs ∘ S.orderEmbOfFin rfl) f x * f2DerivIter (dirs ∘ Sᶜ.orderEmbOfFin rfl) g (x + ∑ i ∈ S, dirs i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin (p + q))).powersetCard p, f2DerivIter (dirs ∘ S.orderEmbOfFin rfl) f x *
        f2DerivIter (dirs ∘ Sᶜ.orderEmbOfFin rfl) g (x + ∑ i ∈ S, dirs i) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_; have hne : S.card ≠ p := fun h => hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩); rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcq : q < Sᶜ.card := by have := Finset.card_compl S; simp at this; omega
      rw [f2DerivIter_eq_zero_of_isDegLe_lt hg hcq, mul_zero]
    · rw [f2DerivIter_eq_zero_of_isDegLe_lt hf hgt, zero_mul]
  rw [hsub, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hSc : S.1.card = p := (Finset.mem_powersetCard.mp S.2).2; have hScc : S.1ᶜ.card = q := card_compl_of_card_eq hSc
  have hcast : ∀ {a : ℕ} (U : Finset (Fin (p + q))) (hab : U.card = a) (h : E → ZMod 2) (y : E),
      f2DerivIter (dirs ∘ U.orderEmbOfFin rfl) h y =
        f2DerivIter (dirs ∘ U.orderEmbOfFin hab) h y := fun U hab h y => by
    subst hab; rfl
  rw [hcast S.1 hSc f x, hcast S.1ᶜ hScc g _, f2DerivIter_base_indep hf _ x, f2DerivIter_base_indep hg _ _]; rfl

/-- All-degree ANF realization: EVERY alternating `m`-form on a finite-dimensional `𝔽₂`-space `E`
is realized as `topFormOn m f hf` of an explicit Boolean polynomial `f : E → ZMod 2` of degree `≤ m`. -/
theorem exists_isDegLe_with_topFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (m : ℕ) (A : AltFormOn E m) :
    ∃ (f : E → ZMod 2) (hf : IsDegLe m f), topFormOn m f hf = A := by
  let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let AF : AltFormOn (Fin N → ZMod 2) m := A.compLinearMap e.symm.toLinearMap; let mon : Finset (Fin N) → (Fin N → ZMod 2) → ZMod 2 := fun S x => ∏ i ∈ S, x i
  have hmon_deg : ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k → IsDegLe k (mon S) := by
    intro k; induction k with
    | zero => intro S hS; have hSe := Finset.card_eq_zero.mp hS; subst hSe; simpa [mon] using isDegLe_const 0 (1 : ZMod 2)
    | succ k ih =>
        intro S hS; obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S' := S.erase a; have hS'c : S'.card = k := by rw [Finset.card_erase_of_mem ha, hS]; omega
        rw [show mon S = fun x => x a * mon S' x from funext fun x => (Finset.mul_prod_erase S x ha).symm]
        have hlin : IsDegLe 1 (fun x : Fin N → ZMod 2 => x a) := isDegLe_linear 1 (le_refl 1) (coordLin a); have hm := isDegLe_mul hlin (ih S' hS'c); rwa [add_comm] at hm
  have hmon_top : ∀ (k : ℕ) (S : Finset (Fin N)) (hS : S.card = k),
      toExtAlg (topFormOn k (mon S) (hmon_deg k S hS)) = ExtAlg.basisElem S := by
    intro k; induction k with
    | zero =>
        intro S hS; have hSe := Finset.card_eq_zero.mp hS; subst hSe; ext U; simp only [toExtAlg, ExtAlg.basisElem, topFormOn, f2DerivIter, mon, Finset.prod_empty]
        by_cases hU : U = ∅
        · subst hU; simp
        · have hc : U.card ≠ 0 := fun h => hU (Finset.card_eq_zero.mp h); simp [hU, hc]
    | succ k ih =>
        intro S hS; obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S' := S.erase a; have hS'c : S'.card = k := by rw [Finset.card_erase_of_mem ha, hS]; omega
        have ha_not : a ∉ S' := Finset.notMem_erase a S; have hEq : mon S = fun x => x a * mon S' x := funext fun x => (Finset.mul_prod_erase S x ha).symm
        have hlin : IsDegLe 1 (fun x : Fin N → ZMod 2 => x a) := isDegLe_linear 1 (le_refl 1) (coordLin a)
        have htop_eq : topFormOn (k + 1) (mon S) (hmon_deg (k + 1) S hS) =
            (wedgeAlt (topFormOn 1 (fun x : Fin N → ZMod 2 => x a) hlin)
              (topFormOn k (mon S') (hmon_deg k S' hS'c))).domDomCongr (finCongr (by omega)) := by
          ext dirs; simp only [AlternatingMap.domDomCongr_apply, topFormOn_apply]; rw [hEq, ← f2DerivIter_mul_eq_wedgeAlt hlin (hmon_deg k S' hS'c) (dirs ∘ finCongr (by omega)) 0, f2DerivIter_comp_equiv]
        rw [htop_eq, toExtAlg_domDomCongr, toExtAlg_wedgeAlt, ih S' hS'c]
        have h1 : toExtAlg (topFormOn 1 (fun x : Fin N → ZMod 2 => x a) hlin) = ExtAlg.basisElem ({a} : Finset (Fin N)) := by
          ext U; simp only [toExtAlg, ExtAlg.basisElem, topFormOn, f2DerivIter, f2Deriv]
          by_cases hU : U = {a}
          · subst hU; have hc : ({a} : Finset (Fin N)).card = 1 := Finset.card_singleton a
            simp [hc]
          · simp only [hU, ↓reduceIte]; split_ifs with hc
            · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
              have hba : b ≠ a := fun h => hU (by rw [h]); simp [Pi.single_eq_of_ne hba.symm]
            · rfl
        rw [h1, ExtAlg.basisElem_mul_basisElem]; simp only [Finset.disjoint_singleton_left, ha_not, not_false_eq_true, ↓reduceIte, Finset.singleton_union]; dsimp only [S']; rw [Finset.insert_erase ha]
  let fF : (Fin N → ZMod 2) → ZMod 2 := fun x => ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m, (toExtAlg AF).coeff S * mon S x
  have hfF : IsDegLe m fF := isDegLe_sum _ _ fun S hS => isDegLe_smul _ (hmon_deg m S (Finset.mem_powersetCard.mp hS).2)
  have htopF : topFormOn m fF hfF = AF := by
    have hExt : toExtAlg (topFormOn m fF hfF) = toExtAlg AF := by
      have hsum_top : topFormOn m fF hfF =
          ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).attach,
            (toExtAlg AF).coeff S.1 • topFormOn m (mon S.1) (hmon_deg m S.1 (Finset.mem_powersetCard.mp S.2).2) := by
        ext dirs; simp only [topFormOn_apply, altFormOn_sum_apply, smul_apply, smul_eq_mul]; dsimp only [fF]; rw [f2DerivIter_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun S _ => by rw [f2DerivIter_smul]
      rw [hsum_top, toExtAlg_sum]; ext U; rw [ExtAlg.coeff_sum]
      have hterm : ∀ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).attach,
          (toExtAlg ((toExtAlg AF).coeff S.1 • topFormOn m (mon S.1) (hmon_deg m S.1 (Finset.mem_powersetCard.mp S.2).2))).coeff U =
            if U = S.1 then (toExtAlg AF).coeff S.1 else 0 := fun S _ => by
        rw [toExtAlg_smul, hmon_top m S.1 (Finset.mem_powersetCard.mp S.2).2]; change (toExtAlg AF).coeff S.1 * (if U = S.1 then 1 else 0) = _
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_attach (f := fun S => if U = S then (toExtAlg AF).coeff S else 0)]
      by_cases hU : U.card = m
      · rw [Finset.sum_eq_single U]
        · simp
        · intro S _ hSU; simp [Ne.symm hSU]
        · intro hm; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hm
      · rw [Finset.sum_eq_zero fun S hS => by
          have : U ≠ S := fun h => hU (h ▸ (Finset.mem_powersetCard.mp hS).2)
          simp [this]]
        symm; by_contra hne; exact hU (toExtAlg_isHomog AF U hne)
    rw [← ofExtAlg_toExtAlg (topFormOn m fF hfF), hExt, ofExtAlg_toExtAlg]
  refine ⟨fun x => fF (e x), isDegLe_comp_linear e.toLinearMap hfF, ?_⟩
  ext v; change f2DerivIter v (fun x => fF (e x)) 0 = A v; rw [f2DerivIter_comp_add (fun x => e x) (fun x y => map_add e x y) v fF 0, map_zero]
  have := congrArg (fun B : AltFormOn (Fin N → ZMod 2) m => B (fun i => e (v i))) htopF; simpa [topFormOn_apply, AF, Function.comp_def] using this

/-! ### 3.2 Zero-Cut Downward Koszul Collapse to Degree `≤ 3` -/

lemma linear_quad_sum_unique {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2)
    (h0 : ∀ x : E, ∑ i : Fin s, (L i x + d i) * q i x = 0) :
    (∀ i, L i = 0) ∧ (∀ i, d i = 0) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hL_deg2 : IsDegLe 2 (fun x => ∑ i : Fin s, L i x * q i x) := by
    have heq : (fun x => ∑ i : Fin s, L i x * q i x) = fun x => ∑ i : Fin s, d i * q i x := funext fun x => by
      have hx := h0 x
      have hsp : ∑ i : Fin s, (L i x + d i) * q i x = (∑ i, L i x * q i x) + (∑ i, d i * q i x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsp] at hx
      calc ∑ i, L i x * q i x = (∑ i, L i x * q i x + ∑ i, d i * q i x) + ∑ i, d i * q i x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hx, zero_add]
    rw [heq]; exact isDegLe_sum Finset.univ _ fun i _ => isDegLe_smul (d i) (hq i)
  have hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (linToAlt1 (L i)) = 0 := by
    ext dirs; rw [altFormOn_sum_apply]; simp only [zero_apply]
    have h3 : f2DerivIter dirs (fun x => ∑ i : Fin s, q i x * L i x) 0 = 0 := by
      rw [show (fun x => ∑ i : Fin s, q i x * L i x) = fun x => ∑ i : Fin s, L i x * q i x from
        funext fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _]; exact hL_deg2 dirs 0
    rw [f2DerivIter_sum] at h3; rw [← h3]; refine Finset.sum_congr rfl fun i _ => ?_; have hLi1 : IsDegLe 1 (fun x => L i x + 0) := isDegLe_add (isDegLe_linear 1 (le_refl 1) (L i)) (isDegLe_const 1 0)
    rw [show (fun x => q i x * L i x) = fun x => q i x * (L i x + 0) from funext fun x => by simp,
        f2DerivIter_mul_eq_wedgeAlt (hq i) hLi1 dirs 0, topFormOn_two_eq (q i) (hq i) (ω i) (hω i),
        topFormOn_one_eq_linear (L i) 0 hLi1]
  have hL0_alt := (exterior_kform_koszul_rigidity_all_s_k (k := 1) hs (le_refl 1) ω (by simpa using hrk)
    (fun i => linToAlt1 (L i)) hsyz).1 rfl
  have hL0 : ∀ i, L i = 0 := fun i => LinearMap.ext fun x => by
    have := congrArg (fun f : AltFormOn E 1 => f ![x]) (hL0_alt i); simpa [linToAlt1] using this
  have hd0 : ∀ i, d i = 0 := by
    by_contra hne; push Not at hne
    have hdn0 : d ≠ 0 := fun h => by obtain ⟨i, hi⟩ := hne; exact hi (congrFun h i)
    have hsum0 : (fun x => ∑ i : Fin s, d i * q i x) = 0 := funext fun x => by simpa [hL0] using h0 x
    have hbilin0 : ∑ i : Fin s, d i • (ω i).bilin = 0 := by
      ext x y; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, hω]
      have hpf : (∑ i : Fin s, d i * polarForm (q i) x y) = polarForm (fun z => ∑ i : Fin s, d i * q i z) x y := by
        rw [polarForm_sum_fn]; exact Finset.sum_congr rfl fun i _ => (polarForm_smul_fn (d i) (q i) x y).symm
      rw [hpf, hsum0]; exact polarForm_const 0 x y
    have hrk_pos := hrk d hdn0; rw [hbilin0, LinearMap.range_zero, finrank_bot] at hrk_pos; omega
  exact ⟨hL0, hd0⟩

/-- **Zero-Cut Inductive Downward Koszul Collapse (`D → D - 1 → ⋯ → 3`):** -/
theorem downward_koszul_collapse_to_deg3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s D : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * (D - 2) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    ∀ (k : ℕ), k ≤ D - 2 →
      ∀ (P : Fin s → E → ZMod 2), (∀ i, IsDegLe k (P i)) → IsDegLe 3 (fun x => ∑ i : Fin s, q i x * P i x) →
        ∃ (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2),
          ∀ x : E, ∑ i : Fin s, q i x * P i x = ∑ i : Fin s, (L i x + d i) * q i x := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hkD P hP hdeg3; rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact ⟨Fin.elim0, Fin.elim0, fun _ => rfl⟩
      by_cases hk1 : k ≤ 1
      · choose L d hLd using fun i => (isDegLe_one_iff_affine (P i)).mp (isDegLe_mono hk1 (hP i))
        exact ⟨L, d, fun x => Finset.sum_congr rfl fun i _ => by rw [hLd i x, mul_comm]⟩
      · have hk2 : 2 ≤ k := by omega
        have hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (topFormOn k (P i) (hP i)) = 0 := by
          ext dirs; rw [altFormOn_sum_apply]; simp only [zero_apply]; have h0 : f2DerivIter dirs (fun x => ∑ i : Fin s, q i x * P i x) 0 = 0 := f2DerivIter_eq_zero_of_isDegLe_lt hdeg3 (by omega) dirs 0
          rw [f2DerivIter_sum] at h0; rw [← h0]
          refine Finset.sum_congr rfl fun i _ => by rw [f2DerivIter_mul_eq_wedgeAlt (hq i) (hP i) dirs 0, topFormOn_two_eq (q i) (hq i) (ω i) (hω i)]
        have hrk_k : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) := fun c hc =>
          le_trans (by have := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hkD); omega) (hrk c hc)
        obtain ⟨A, hAsym, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k hs (by omega : 1 ≤ k) ω hrk_k
          (fun i => topFormOn k (P i) (hP i)) hsyz).2 hk2
        choose fRaw hfRaw_deg hfRaw_top using fun (i j : Fin s) => exists_isDegLe_with_topFormOn (k - 2) (A i j)
        let f : Fin s → Fin s → E → ZMod 2 := fun i j => if i ≤ j then fRaw i j else fRaw j i
        have hf_sym : ∀ i j, f i j = f j i := fun i j => by
          dsimp only [f]; by_cases hij : i ≤ j
          · by_cases hji : j ≤ i
            · have heq := le_antisymm hij hji; subst heq; simp
            · simp [hij, hji]
          · simp [hij, le_of_not_ge hij]
        have hf_deg : ∀ i j, IsDegLe (k - 2) (f i j) := fun i j => by dsimp only [f]; split_ifs <;> exact hfRaw_deg _ _
        have hf_top : ∀ i j, topFormOn (k - 2) (f i j) (hf_deg i j) = A i j := fun i j => by
          dsimp only [f]; split_ifs with hij
          · exact hfRaw_top i j
          · rw [hfRaw_top j i, hAsym j i]
        let P' : Fin s → E → ZMod 2 := fun i x => P i x + (∑ j : Fin s, f i j x * q j x) + f i i x
        have hsum_eq : ∀ x : E, ∑ i : Fin s, q i x * P' i x = ∑ i : Fin s, q i x * P i x := fun x => by
          have hexp : ∑ i : Fin s, q i x * P' i x = (∑ i, q i x * P i x) +
              ((∑ i, ∑ j, f i j x * (q i x * q j x)) + ∑ i, f i i x * q i x) := by
            have hstep : ∀ i : Fin s, q i x * P' i x =
                q i x * P i x + ((∑ j : Fin s, f i j x * (q i x * q j x)) + f i i x * q i x) := fun i => by
              dsimp only [P']; rw [mul_add, mul_add, Finset.mul_sum, add_assoc]; congr 1; congr 1; · exact Finset.sum_congr rfl fun j _ => by ring
              · ring
            simp_rw [hstep, Finset.sum_add_distrib]
          rw [hexp]
          have hsplit : ∑ i : Fin s, ∑ j : Fin s, f i j x * (q i x * q j x) =
              (∑ i, f i i x * q i x) + ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≠ p.2),
                f p.1 p.2 x * (q p.1 x * q p.2 x) := by
            rw [← Finset.sum_product', Finset.univ_product_univ]
            have hu : (Finset.univ : Finset (Fin s × Fin s)) = (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
                (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2) := by ext p; simp [em]
            have hd : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
                (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            conv_lhs => rw [hu]
            rw [Finset.sum_union hd]; congr 1
            refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
              (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
              (fun i _ => ⟨(i, i), by simp, rfl⟩)
              (fun p hp => by
                rw [(Finset.mem_filter.mp hp).2]; have hsq : q p.2 x * q p.2 x = q p.2 x := by rcases zmod2_eq_zero_or_one (q p.2 x) with h | h <;> simp [h]
                rw [hsq])
          have hoff0 : ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≠ p.2),
              f p.1 p.2 x * (q p.1 x * q p.2 x) = 0 := by
            have hu : (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2) = (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
                (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; exact ne_iff_lt_or_gt
            have hd : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
                (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            rw [hu, Finset.sum_union hd]
            have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1), f p.1 p.2 x * (q p.1 x * q p.2 x) =
                ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2), f p.1 p.2 x * (q p.1 x * q p.2 x) :=
              Finset.sum_bij (fun p _ => (p.2, p.1))
                (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
                (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
                (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
                (fun p _ => by dsimp only; rw [hf_sym p.1 p.2, mul_comm (q p.1 x) (q p.2 x)])
            rw [hsw, zmod2_add_self]
          rw [hsplit, hoff0, add_zero, zmod2_add_self, add_zero]
        have hP'_deg_k : ∀ i, IsDegLe k (P' i) := fun i =>
          isDegLe_add (isDegLe_add (hP i) (isDegLe_sum Finset.univ _ fun j _ => by
            simpa [Nat.sub_add_cancel hk2] using isDegLe_mul (hf_deg i j) (hq j)))
            (isDegLe_mono (by omega) (hf_deg i i))
        have hP'_drop : ∀ i, IsDegLe (k - 1) (P' i) := fun i => by
          have hk_eq : k - 1 + 1 = k := by omega
          have htop0 : topFormOn k (P' i) (hP'_deg_k i) = 0 := by
            ext dirs; simp only [topFormOn_apply, zero_apply]
            have hadd : f2DerivIter dirs (P' i) 0 = f2DerivIter dirs (P i) 0 +
                (∑ j : Fin s, f2DerivIter dirs (fun x => f i j x * q j x) 0) + f2DerivIter dirs (f i i) 0 := by
              change f2DerivIter dirs ((P i + fun x => ∑ j, f i j x * q j x) + f i i) 0 = _; rw [f2DerivIter_add, f2DerivIter_add, Pi.add_apply, Pi.add_apply, f2DerivIter_sum]
            rw [hadd, f2DerivIter_eq_zero_of_isDegLe_lt (hf_deg i i) (by omega), add_zero]; have hPi_val := congrArg (fun B : AltFormOn E k => B dirs) (hA i)
            rw [topFormOn_apply] at hPi_val; rw [hPi_val, AlternatingMap.domDomCongr_apply, altFormOn_sum_apply]
            have hsum_eq' : ∑ j : Fin s, f2DerivIter dirs (fun x => f i j x * q j x) 0 = ∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j)) (dirs ∘ finCongr (by omega)) :=
              Finset.sum_congr rfl fun j _ => by
                rw [← f2DerivIter_comp_equiv (finCongr (by omega : k - 2 + 2 = k)) dirs, f2DerivIter_mul_eq_wedgeAlt (hf_deg i j) (hq j), hf_top i j, topFormOn_two_eq (q j) (hq j) (ω j) (hω j)]
            rw [hsum_eq', zmod2_add_self]
          intro dirs x; have h1 := congrArg (fun B : AltFormOn E k => B (dirs ∘ finCongr hk_eq.symm)) htop0
          simp only [topFormOn_apply, zero_apply] at h1; rw [congrFun (f2DerivIter_comp_equiv (finCongr hk_eq.symm) dirs (P' i)) 0] at h1
          have h2 := f2DerivIter_base_indep (hP'_deg_k i) (dirs ∘ finCongr hk_eq.symm) x
          rw [congrFun (f2DerivIter_comp_equiv (finCongr hk_eq.symm) dirs (P' i)) x, congrFun (f2DerivIter_comp_equiv (finCongr hk_eq.symm) dirs (P' i)) 0] at h2; rw [h2, h1]
        have hdeg3' : IsDegLe 3 (fun x => ∑ i : Fin s, q i x * P' i x) := by
          rwa [show (fun x => ∑ i, q i x * P' i x) = fun x => ∑ i, q i x * P i x from funext hsum_eq]
        obtain ⟨L, d, hLd⟩ := ih (k - 1) (by omega) (by omega) P' hP'_drop hdeg3'; exact ⟨L, d, fun x => by rw [← hsum_eq x, hLd x]⟩

/-! ### 3.3 Arbitrary Constant-Degree-`D` Unstructured `(2, d - 2)` Circuit Collapse & Headlines -/


private lemma card_filter_not_good_eq {N m : ℕ} (P : MCProgram N m)
    [DecidablePred fun g : Fin m => ¬ IsGoodDeg3Gate P g] :
    (Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g).card = nonDeg3GateCount P := by
  unfold nonDeg3GateCount; congr 1; ext g; simp


private def IsGoodWire {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m)) : Prop := if _ : j.1 < N then True else IsGoodDeg3Gate P ⟨j.1 - N, by omega⟩

private lemma isGoodWire_deg3 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m)) (hj : IsGoodWire P j) :
    IsDegLe 3 (P.wireZ2 j) := by
  dsimp only [IsGoodWire] at hj; split_ifs at hj with h
  · rw [show P.wireZ2 j = coordLin ⟨j.1, h⟩ from funext fun x => mcProgram_input_wire_eq P ⟨j.1, h⟩ x]
    exact isDegLe_linear 3 (by omega) _
  · obtain ⟨_, _, _, h3, _, _⟩ := hj
    have hj_eq : j = ⟨N + (j.1 - N), by omega⟩ := Fin.ext (by dsimp only; omega)
    rwa [hj_eq]

private lemma build_wire_rep_on_W1 {N m D K s : ℕ} (P : MCProgram N m)
    (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (G_hi : Finset (Fin m)) (hG_mem : ∀ g : Fin m, g ∈ G_hi ↔ ¬ IsGoodDeg3Gate P g)
    (eG : Fin K ↪o Fin m) (hG_surj : ∀ g ∈ G_hi, ∃ κ, eG κ = g)
    (Lp : ∀ κ : Fin K, MCAffine (N + (eG κ).1))
    (qOp pOp : Fin K → (Fin N → ZMod 2) → ZMod 2)
    (hpOp_def : ∀ κ x, pOp κ x = boolToZ2 (Lp κ).const + ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hgate_hi : ∀ κ x, P.wireZ2 ⟨N + (eG κ).1, by omega⟩ x = qOp κ x * pOp κ x)
    (hp_deg : ∀ κ, IsDegLe (D - 2) (pOp κ))
    (J : Finset (Fin K)) (eJ : Fin s ≃ J) (qJ : Fin s → W₁ → ZMod 2) (hqJ : ∀ r x, qJ r x = qOp (eJ r).1 x.1)
    (ctail : Fin K → ZMod 2) (lam : Fin K → Fin K → ZMod 2)
    (hlam_supp : ∀ κ a, a ∈ J → lam κ a ≠ 0 → a ≤ κ)
    (hq_W₁ : ∀ κ (x : W₁), qOp κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * qOp a x.1) :
    ∀ (idx : ℕ) (hidx : idx < N + m),
      ∃ (rc : ZMod 2) (rvec : Fin (N + m) → ZMod 2) (Pmat : Fin s → W₁ → ZMod 2), (∀ i, rvec i ≠ 0 → i.1 ≤ idx ∧ IsGoodWire P i) ∧ (∀ r, IsDegLe (D - 2) (Pmat r)) ∧
        (∀ r, idx < N + (eG (eJ r).1).1 → Pmat r = 0) ∧ (IsGoodWire P ⟨idx, hidx⟩ → ∀ r, Pmat r = 0) ∧
        (∀ x : W₁, P.wireZ2 ⟨idx, hidx⟩ x.1 = rc + (∑ i, rvec i * P.wireZ2 i x.1) + ∑ r, qJ r x * Pmat r x) := by
  intro idx; induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro hidx; by_cases hgd : IsGoodWire P ⟨idx, hidx⟩
      · exact ⟨0, Pi.single ⟨idx, hidx⟩ 1, fun _ _ => 0,
          fun i hi => by have heq : i = ⟨idx, hidx⟩ := by by_contra hne; exact hi (Pi.single_eq_of_ne hne 1)
                         subst heq; exact ⟨le_refl _, hgd⟩,
          fun _ => isDegLe_const _ 0, fun _ _ => rfl, fun _ _ => rfl, fun x => by simp [Pi.single_apply]⟩
      · have hgeN : ¬ idx < N := fun h => hgd (by simp [IsGoodWire, h])
        let g : Fin m := ⟨idx - N, by omega⟩
        have hg_mem : g ∈ G_hi := (hG_mem g).mpr fun hg => hgd (by simp [IsGoodWire, hgeN, g, hg]); obtain ⟨κ, hκ_eq⟩ := hG_surj g hg_mem; have hκ_val : (eG κ).1 = idx - N := congrArg Fin.val hκ_eq
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + (eG κ).1, by omega⟩ := Fin.ext (by dsimp only; omega)
        choose rcj rvj pmj hrvj hpmj_deg hpmj_supp _ hwirej using
          fun j : Fin (N + (eG κ).1) => ih j.1 (by have := j.isLt; omega) (by omega)
        refine ⟨ctail κ * (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j),
          fun i => ctail κ * ∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i,
          fun r x => ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) + lam κ (eJ r).1 * pOp κ x.1,
          ?_, ?_, ?_, fun h => absurd h hgd, ?_⟩
        · intro i hi
          have hsum_ne : ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * rvj j i ≠ 0 := fun h0 => hi (by dsimp only; rw [h0, mul_zero])
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne; obtain ⟨hle, hgi⟩ := hrvj j i (fun h0 => hj (by rw [h0, mul_zero])); exact ⟨by have := j.isLt; omega, hgi⟩
        · intro r
          exact isDegLe_add (isDegLe_smul _ (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmj_deg j r)))
            (isDegLe_smul _ (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hp_deg κ)))
        · intro r hlt; funext x
          have hj0 : ∀ j : Fin (N + (eG κ).1), pmj j r x = 0 := fun j => congrFun (hpmj_supp j r (by have := j.isLt; omega)) x
          have hlam0 : lam κ (eJ r).1 = 0 := by
            by_contra hne; have hle_g : (eG (eJ r).1).1 ≤ (eG κ).1 := eG.monotone (hlam_supp κ (eJ r).1 (eJ r).2 hne)
            omega
          simp [hj0, hlam0]
        · intro x; rw [hidx_eq, hgate_hi κ x.1, hq_W₁ κ x, add_mul, Finset.sum_mul]
          have hsumJ : ∑ a ∈ J, lam κ a * qOp a x.1 * pOp κ x.1 = ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1) := by
            rw [← Finset.sum_attach J]; exact (Fintype.sum_equiv eJ _ _ fun r => by rw [hqJ]; ring).symm
          have hp_exp : pOp κ x.1 = (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) + (∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
              (∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) := by
            rw [hpOp_def κ x.1]
            have hw : ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
                (∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
                (∑ j, ∑ i, boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) +
                (∑ j, ∑ r, boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)) := by
              have hterm : ∀ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
                  (boolToZ2 ((Lp κ).mask j) * rcj j + ∑ i, boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) +
                  ∑ r, boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x) := fun j => by
                rw [hwirej j x, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
              simp_rw [hterm, Finset.sum_add_distrib]
            rw [hw, Finset.sum_comm (f := fun j i => boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)),
                Finset.sum_comm (f := fun j r => boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x))]
            have hrv_pull : (∑ i : Fin (N + m), ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) = ∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
            have hq_pull : (∑ r : Fin s, ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)) = ∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [hrv_pull, hq_pull]; ring
          rw [hsumJ]; conv_lhs => arg 1; rw [hp_exp]
          have hcomb : ctail κ * (∑ r : Fin s, qJ r x * ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * pmj j r x) + (∑ r : Fin s, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)) =
              ∑ r : Fin s, qJ r x * (ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) + lam κ (eJ r).1 * pOp κ x.1) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
          calc ctail κ * ((boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
                (∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
                ∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) +
                ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)
              = ctail κ * (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) + (∑ i, ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
                (ctail κ * (∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) +
                  ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)) := by
                  rw [mul_add, mul_add, Finset.mul_sum]; simp_rw [← mul_assoc]; ring
            _ = _ := by rw [hcomb]

private structure WireRepW1 {N m : ℕ} (D t : ℕ) (P : MCProgram N m) where
  W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)
  s : ℕ
  gIdx : Fin s → Fin m
  qJ : Fin s → W₁ → ZMod 2
  ωJ : Fin s → Alt2FormOn W₁
  LqJ : ∀ r : Fin s, MCAffine (N + (gIdx r).1)
  rcW : Fin (N + m) → ZMod 2
  rvW : Fin (N + m) → Fin (N + m) → ZMod 2
  pmW : Fin (N + m) → Fin s → W₁ → ZMod 2
  hcod : N - finrank (ZMod 2) W₁ ≤ (D - 2) * (t * (t + 1) / 2) + t ^ 2 + t
  hs_le : s ≤ t
  hqJ_deg : ∀ r, IsDegLe 2 (qJ r)
  hqJ_aff : ∀ r (x : W₁), qJ r x = boolToZ2 (LqJ r).const + ∑ j : Fin (N + (gIdx r).1), boolToZ2 ((LqJ r).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
  hωJ_eq : ∀ r (x y : W₁), (ωJ r).bilin x y = polarForm (qJ r) x y
  hrk_W₁ : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * (D - 2) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin))
  hrvW_supp : ∀ j i, rvW j i ≠ 0 → i.1 ≤ j.1 ∧ IsGoodWire P i
  hpmW_deg : ∀ j r, IsDegLe (D - 2) (pmW j r)
  hpmW_supp : ∀ j r, j.1 < N + (gIdx r).1 → pmW j r = 0
  hpmW_good : ∀ j, IsGoodWire P j → ∀ r, pmW j r = 0
  hwireW : ∀ j (x : W₁), P.wireZ2 j x.1 = rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) + ∑ r, qJ r x * pmW j r x

/-- Helper 1 (Steps 1–3): Peel quadratic operands and construct the chronological wire representation on `W₁`. -/
private lemma unstructured_2D_wire_rep_on_W1 {N m D t : ℕ} (P : MCProgram N m)
    (h2D : IsDeg3OrUnstructured2DProgram D P) (hcnt : nonDeg3GateCount P ≤ t) :
    Nonempty (WireRepW1 D t P) := by
  classical
  let G_hi : Finset (Fin m) := Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g; have hG_card : G_hi.card ≤ t := by rw [card_filter_not_good_eq]; exact hcnt
  let eG : Fin G_hi.card ↪o Fin m := G_hi.orderEmbOfFin rfl
  have hhi_ops : ∀ κ : Fin G_hi.card, ∃ (Lq Lp : MCAffine (N + (eG κ).1)),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + (eG κ).1, by omega⟩ x =
        (boolToZ2 Lq.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lq.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 Lp.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lp.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 2 (fun x => boolToZ2 Lq.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lq.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe (D - 2) (fun x => boolToZ2 Lp.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lp.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) := fun κ => by
    rcases (h2D (eG κ)).resolve_left (Finset.mem_filter.mp (G_hi.orderEmbOfFin_mem rfl κ)).2 with ⟨L₁, L₂, hgt, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨L₁, L₂, hgt, h1, h2⟩
    · exact ⟨L₂, L₁, fun x => by rw [hgt x, mul_comm], h2, h1⟩
  choose Lq Lp hgate_hi hq_deg hp_deg using hhi_ops
  let qOp : Fin G_hi.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Lq κ).const + ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lq κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let pOp : Fin G_hi.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Lp κ).const + ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  choose BopRaw hBopRaw using fun κ : Fin G_hi.card => polarForm_bilinear (hq_deg κ)
  let Bop : Fin G_hi.card → Alt2FormOn (Fin N → ZMod 2) := fun κ => ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩
  let s₀ := finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun κ : Fin G_hi.card => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin))
  have hs₀_le : s₀ ≤ t :=
    le_trans (finrank_span_range_le_card (fun κ : Fin G_hi.card =>
      ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin)) hG_card
  obtain ⟨Vstar, _, hVstar_codim, hVstar_min⟩ := peel_alt2_span_to_min_rank_add Bop (D - 2) t s₀ ⊤ rfl; rw [finrank_top, Module.finrank_fin_fun] at hVstar_codim
  obtain ⟨J, hJ_li, hJ_span, hJ_card⟩ := chronological_basis_subset (K := ZMod 2) (fun κ : Fin G_hi.card => ((Bop κ).restrict Vstar).bilin)
  choose lam hlam_supp hlam_eq using hJ_span
  have hex_aff : ∀ κ : Fin G_hi.card, ∃ (L : Vstar →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      ∀ z : Vstar, qOp κ z.1 = L z + c + ∑ a ∈ J, lam κ a * qOp a z.1 := fun κ => by
    let diff : Vstar → ZMod 2 := fun z => qOp κ z.1 + ∑ a ∈ J, lam κ a * qOp a z.1
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp fun x y => by
      have h1 : polarForm diff x y = polarForm (fun z : Vstar => qOp κ z.1) x y + ∑ a ∈ J, lam κ a * polarForm (fun z : Vstar => qOp a z.1) x y := by
        change polarForm ((fun z : Vstar => qOp κ z.1) + fun z : Vstar => ∑ a ∈ J, lam κ a * qOp a z.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]; congr 1; exact Finset.sum_congr rfl fun a _ => polarForm_smul_fn _ _ _ _
      rw [h1]; simp_rw [show ∀ k, polarForm (fun z : Vstar => qOp k z.1) x y = ((Bop k).restrict Vstar).bilin x y from fun k => (hBopRaw k x.1 y.1).symm]
      have hl := LinearMap.congr_fun (LinearMap.congr_fun (hlam_eq κ) x) y; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hl; rw [hl, zmod2_add_self]
    exact ⟨L, c, fun z => by
      have hz := hLc z; dsimp only [diff] at hz
      calc qOp κ z.1 = (qOp κ z.1 + ∑ a ∈ J, lam κ a * qOp a z.1) + ∑ a ∈ J, lam κ a * qOp a z.1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hz]⟩
  choose Ltail ctail htail using hex_aff; let W1_V : Submodule (ZMod 2) Vstar := ⨅ κ : Fin G_hi.card, LinearMap.ker (Ltail κ)
  let W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := W1_V.map Vstar.subtype; have hW₁_le : W₁ ≤ Vstar := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₁_codim : finrank (ZMod 2) Vstar - finrank (ZMod 2) W₁ ≤ G_hi.card := by
    rw [Submodule.finrank_map_subtype_eq Vstar W1_V]
    let φ : Vstar →ₗ[ZMod 2] (Fin G_hi.card → ZMod 2) :=
      { toFun := fun z κ => Ltail κ z, map_add' := fun x y => funext fun κ => map_add _ x y,
        map_smul' := fun c x => funext fun κ => map_smul _ c x }
    have hker : LinearMap.ker φ = W1_V := by ext z; simp [W1_V, φ, Submodule.mem_iInf, funext_iff]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hker] at hrn
    have hrg : finrank (ZMod 2) (LinearMap.range φ) ≤ G_hi.card := by have := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_fin_fun] at this
    omega
  have hq_W₁ : ∀ (κ : Fin G_hi.card) (x : W₁), qOp κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * qOp a x.1 := fun κ x => by
    rcases x.2 with ⟨z, hz, hzx⟩; have h := htail κ z; have hL0 : Ltail κ z = 0 := (Submodule.mem_iInf _).mp hz κ; have hzx' : z.1 = x.1 := hzx; rw [hL0, zero_add, hzx'] at h; exact h
  let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (by simp)).symm; let qJ : Fin J.card → W₁ → ZMod 2 := fun r x => qOp (eJ r).1 x.1
  let ωJ : Fin J.card → Alt2FormOn W₁ := fun r => (Bop (eJ r).1).restrict W₁
  have hrk_W₁ : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * (D - 2) * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin)) := fun c hc => by
    let ΩV := ∑ r : Fin J.card, c r • ((Bop (eJ r).1).restrict Vstar).bilin
    have hΩV_ne : ΩV ≠ 0 := fun h0 => hc (funext fun r => by
      have hlin := Fintype.linearIndependent_iff.mp hJ_li (fun a : J => c (eJ.symm a))
      simpa using hlin (by rw [← h0]; exact Fintype.sum_equiv eJ.symm _ _ fun r => by simp) (eJ r))
    have hminV := hVstar_min ΩV (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ r).1, rfl⟩)) hΩV_ne; rw [← hJ_card] at hminV
    let eW : W1_V ≃ₗ[ZMod 2] W₁ := Submodule.equivMapOfInjective Vstar.subtype Subtype.val_injective W1_V
    have hrk_eq : finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin)) =
        finrank (ZMod 2) (LinearMap.range (restrictBilin ΩV W1_V)) := by
      let Φ : (W₁ →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (W1_V →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun f => f.comp eW.toLinearMap, invFun := fun g => g.comp eW.symm.toLinearMap,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          left_inv := fun f => LinearMap.ext fun x => by simp,
          right_inv := fun g => LinearMap.ext fun x => by simp }
      have hmap : (LinearMap.range (∑ r, c r • (ωJ r).bilin)).map Φ.toLinearMap =
          LinearMap.range (restrictBilin ΩV W1_V) := by
        ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨eW.symm x, LinearMap.ext fun y => ?_⟩
          have hx : (eW.symm x).1.1 = x.1 := congrArg Subtype.val (eW.apply_symm_apply x); simp [Φ, ΩV, ωJ, Alt2FormOn.restrict, restrictBilin, hx]; rfl
        · rintro ⟨x, rfl⟩; refine ⟨(∑ r, c r • (ωJ r).bilin) (eW x), ⟨eW x, rfl⟩, LinearMap.ext fun y => ?_⟩
          simp [Φ, ΩV, ωJ, Alt2FormOn.restrict, restrictBilin]; rfl
      rw [← hmap, Φ.finrank_map_eq]
    have hdrop := finrank_range_restrict_ge ΩV W1_V; have hdim_eq : finrank (ZMod 2) W₁ = finrank (ZMod 2) W1_V := Submodule.finrank_map_subtype_eq Vstar W1_V
    have hmul : 2 * ((D - 2) * J.card) = 2 * (D - 2) * J.card := by ring
    rw [hrk_eq]; omega
  have hrep := build_wire_rep_on_W1 P W₁ G_hi (fun g => by simp [G_hi]) eG
    (fun g hg => ⟨(G_hi.orderIsoOfFin rfl).symm ⟨g, hg⟩, Subtype.ext_iff.mp ((G_hi.orderIsoOfFin rfl).apply_symm_apply ⟨g, hg⟩)⟩)
    Lp qOp pOp (fun _ _ => rfl) hgate_hi hp_deg J eJ qJ (fun _ _ => rfl) ctail lam (fun κ a _ h => (hlam_supp κ a h).2) hq_W₁
  choose rcW rvW pmW hrvW_supp hpmW_deg hpmW_supp hpmW_good hwireW using fun j : Fin (N + m) => hrep j.1 j.isLt
  have hcod_tot : N - finrank (ZMod 2) W₁ ≤ (D - 2) * (t * (t + 1) / 2) + t ^ 2 + t := by
    have htri := Nat.mul_le_mul_left (D - 2) (Nat.div_le_div_right (c := 2) (Nat.mul_le_mul hs₀_le (by omega) : s₀ * (s₀ + 1) ≤ t * (t + 1)))
    have hts : t * s₀ ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left t hs₀_le
    have h1 : finrank (ZMod 2) Vstar ≤ N := by have := Submodule.finrank_le Vstar; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₁ ≤ finrank (ZMod 2) Vstar := Submodule.finrank_mono hW₁_le; omega
  have hJ_le : J.card ≤ t := le_trans (by have := Finset.card_le_univ J; simpa using this) hG_card
  exact ⟨⟨W₁, J.card, fun r => eG (eJ r).1, qJ, ωJ, fun r => Lq (eJ r).1, rcW, rvW, pmW, hcod_tot, hJ_le, fun r => isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hq_deg (eJ r).1),
    fun _ _ => rfl, fun r x y => hBopRaw (eJ r).1 x.1 y.1, hrk_W₁,
    hrvW_supp, hpmW_deg, hpmW_supp, hpmW_good, hwireW⟩⟩

/-- Helper 2 (Steps 4–5): Cut `W₂ ≤ W₁` (`codim ≤ t²`) killing all Koszul linear terms and prove chronological elimination! -/
private lemma unstructured_2D_chron_elim_on_W2 {N m D t : ℕ} (hD : 4 ≤ D) (P : MCProgram N m)
    (hcnt : nonDeg3GateCount P ≤ t) (R : WireRepW1 D t P) :
    ∃ W₂ : Submodule (ZMod 2) (Fin N → ZMod 2), W₂ ≤ R.W₁ ∧ finrank (ZMod 2) R.W₁ - finrank (ZMod 2) W₂ ≤ t ^ 2 ∧
      ∀ (idx : ℕ), idx ≤ N + m → ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2), (∀ j, α j ≠ 0 → j.1 < idx) → IsDegLe 3 (fun x : R.W₁ => c₀ + ∑ j, α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2), (∀ j, β j ≠ 0 → j.1 < idx ∧ IsGoodWire P j) ∧
          ∀ x : W₂, c₀ + ∑ j, α j * P.wireZ2 j x.1 = c' + ∑ j, β j * P.wireZ2 j x.1 := by
  classical
  rcases R with ⟨W₁, s, gIdx, qJ, ωJ, LqJ, rcW, rvW, pmW, _, hs_le, hqJ_deg, hqJ_aff, hωJ_eq, hrk_W₁, hrvW_supp, hpmW_deg, hpmW_supp, hpmW_good, hwireW⟩
  let Kdeg3 : Submodule (ZMod 2) (Fin (N + m) → ZMod 2) :=
    { carrier := {α | IsDegLe 3 (fun x : W₁ => ∑ j : Fin (N + m), α j * P.wireZ2 j x.1)}
      zero_mem' := by simpa using isDegLe_const 3 (0 : ZMod 2)
      add_mem' := fun {α β} hα hβ => by
        change IsDegLe 3 (fun x : W₁ => ∑ j, (α + β) j * P.wireZ2 j x.1)
        rw [show (fun x : W₁ => ∑ j, (α + β) j * P.wireZ2 j x.1) = (fun x => ∑ j, α j * P.wireZ2 j x.1) +
          (fun x => ∑ j, β j * P.wireZ2 j x.1) from funext fun x => by simp [add_mul, Finset.sum_add_distrib]]
        exact isDegLe_add hα hβ
      smul_mem' := fun c {α} hα => by
        change IsDegLe 3 (fun x : W₁ => ∑ j, (c • α) j * P.wireZ2 j x.1)
        rw [show (fun x : W₁ => ∑ j, (c • α) j * P.wireZ2 j x.1) = fun x => c * ∑ j, α j * P.wireZ2 j x.1 from
          funext fun x => by simp [Finset.mul_sum, mul_assoc]]
        exact isDegLe_smul c hα }
  have hcollapse_K : ∀ α : Kdeg3, ∃ (L : Fin s → W₁ →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2),
      ∀ x : W₁, ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x) = ∑ r, (L r x + d r) * qJ r x := fun α => by
    have hsum_deg3 : IsDegLe 3 (fun x : W₁ => ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x)) := by
      rw [show (fun x : W₁ => ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x)) = (fun x : W₁ => ∑ j, α.1 j * P.wireZ2 j x.1) +
          (fun x : W₁ => (∑ j, α.1 j * rcW j) + ∑ j, ∑ i, (α.1 j * rvW j i) * P.wireZ2 i x.1) from funext fun x => by
        have h1 : ∑ j, α.1 j * P.wireZ2 j x.1 = ((∑ j, α.1 j * rcW j) + ∑ j, ∑ i, (α.1 j * rvW j i) * P.wireZ2 i x.1) +
            (∑ r, qJ r x * ∑ j, α.1 j * pmW j r x) := by
          calc ∑ j, α.1 j * P.wireZ2 j x.1 = ∑ j, α.1 j * (rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) + ∑ r, qJ r x * pmW j r x) :=
                Finset.sum_congr rfl fun j _ => by rw [hwireW j x]
            _ = _ := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; congr 1
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
        dsimp only [Pi.add_apply]; rw [h1, add_comm _ (∑ r, _), add_assoc, zmod2_add_self, add_zero]]
      refine isDegLe_add α.2 (isDegLe_add (isDegLe_const 3 _) (isDegLe_sum Finset.univ _ fun j _ =>
        isDegLe_sum Finset.univ _ fun i _ => ?_))
      by_cases hrv : rvW j i = 0
      · simp [hrv, isDegLe_const 3 0]
      · exact isDegLe_smul _ (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (isGoodWire_deg3 P i (hrvW_supp j i hrv).2))
    exact downward_koszul_collapse_to_deg3 qJ hqJ_deg ωJ hωJ_eq hrk_W₁ (D - 2) (le_refl _)
      (fun r x => ∑ j, α.1 j * pmW j r x) (fun r => isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmW_deg j r)) hsum_deg3
  choose LK dK hLK using hcollapse_K
  have hrk_2s : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin)) := fun c hc => by
    have h1 := hrk_W₁ c hc
    have h2 : 2 * s ≤ 2 * (D - 2) * s := by
      calc 2 * s = 2 * 1 * s := by ring
        _ ≤ 2 * (D - 2) * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (by omega))
    omega
  have hLK_uniq : ∀ (α : Kdeg3) (L' : Fin s → W₁ →ₗ[ZMod 2] ZMod 2) (d' : Fin s → ZMod 2), (∀ x : W₁, ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x) = ∑ r, (L' r x + d' r) * qJ r x) →
      (∀ r, L' r = LK α r) ∧ (∀ r, d' r = dK α r) := fun α L' d' h' => by
    have hdiff := linear_quad_sum_unique qJ hqJ_deg ωJ hωJ_eq hrk_2s (fun r => L' r + LK α r) (fun r => d' r + dK α r) fun x => by
      have h1 : ∑ r, (L' r x + LK α r x + (d' r + dK α r)) * qJ r x = (∑ r, (L' r x + d' r) * qJ r x) + (∑ r, (LK α r x + dK α r) * qJ r x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      change ∑ r, (L' r x + LK α r x + (d' r + dK α r)) * qJ r x = 0; rw [h1, ← h' x, ← hLK α x, zmod2_add_self]
    refine ⟨fun r => LinearMap.ext fun x => ?_, fun r => ?_⟩
    · have h0 := LinearMap.congr_fun (hdiff.1 r) x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at h0
      calc L' r x = (L' r x + LK α r x) + LK α r x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [h0, zero_add]
    · have h0 := hdiff.2 r
      calc d' r = (d' r + dK α r) + dK α r := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [h0, zero_add]
  let ΦL : Fin s → Kdeg3 →ₗ[ZMod 2] (W₁ →ₗ[ZMod 2] ZMod 2) := fun r =>
    { toFun := fun α => LK α r
      map_add' := fun α β => (hLK_uniq (α + β) (fun r' => LK α r' + LK β r') (fun r' => dK α r' + dK β r') fun x => by
        have hL : ∑ r', qJ r' x * ∑ j, (α + β).1 j * pmW j r' x =
            (∑ r', qJ r' x * ∑ j, α.1 j * pmW j r' x) + (∑ r', qJ r' x * ∑ j, β.1 j * pmW j r' x) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r' _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]; refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_); change (α.1 j + β.1 j) * pmW j r' x = _; ring
        rw [hL, hLK α x, hLK β x, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r' _ => by simp only [LinearMap.add_apply]; ring).1 r |>.symm
      map_smul' := fun c α => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, map_zero]; exact ((hLK_uniq 0 (fun _ => 0) (fun _ => 0) fun x => by simp).1 r).symm
        · simp }
  let G_hi : Finset (Fin m) := Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g; have hG_card : G_hi.card ≤ t := by rw [card_filter_not_good_eq]; exact hcnt
  let projHi : Kdeg3 →ₗ[ZMod 2] (G_hi → ZMod 2) := { toFun := fun α g => α.1 ⟨N + g.1.1, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker_le : ∀ r : Fin s, LinearMap.ker projHi ≤ LinearMap.ker (ΦL r) := fun r α hα => by
    have hpm0 : ∀ r' x, ∑ j, α.1 j * pmW j r' x = 0 := fun r' x => Finset.sum_eq_zero fun j _ => by
      by_cases hgd : IsGoodWire P j
      · rw [hpmW_good j hgd r']; simp
      · have hgeN : ¬ j.1 < N := fun h => hgd (by simp [IsGoodWire, h])
        let g : Fin m := ⟨j.1 - N, by omega⟩
        have hg_mem : g ∈ G_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hg => hgd (by simp [IsGoodWire, hgeN, g, hg])⟩
        have hα0 : α.1 j = 0 := by rw [show j = ⟨N + g.1, by omega⟩ from Fin.ext (by dsimp only [g]; omega)]; exact congrFun hα ⟨g, hg_mem⟩
        rw [hα0, zero_mul]
    exact ((hLK_uniq α (fun _ => 0) (fun _ => 0) fun x => by simp [hpm0]).1 r).symm
  let d := finrank (ZMod 2) (LinearMap.range projHi)
  have hd_le : d ≤ t := by
    have h1 : d ≤ G_hi.card := by have := Submodule.finrank_le (LinearMap.range projHi); rw [Module.finrank_pi_fintype] at this; simpa [d] using this
    exact le_trans h1 hG_card
  let bRange := Module.finBasis (ZMod 2) (LinearMap.range projHi); choose αBasis hαBasis using fun i : Fin d => (LinearMap.mem_range.mp (bRange i).2)
  let evalBasis : W₁ →ₗ[ZMod 2] (Fin s × Fin d → ZMod 2) :=
    { toFun := fun z p => ΦL p.1 (αBasis p.2) z
      map_add' := fun x y => funext fun p => map_add _ x y
      map_smul' := fun c x => funext fun p => map_smul _ c x }
  let W₂ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker evalBasis).map W₁.subtype; have hW₂_le : W₂ ≤ W₁ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₂_codim : finrank (ZMod 2) W₁ - finrank (ZMod 2) W₂ ≤ t ^ 2 := by
    rw [Submodule.finrank_map_subtype_eq W₁ (LinearMap.ker evalBasis)]; have hrn := LinearMap.finrank_range_add_finrank_ker evalBasis
    have hrg : finrank (ZMod 2) (LinearMap.range evalBasis) ≤ s * d := by have := Submodule.finrank_le (LinearMap.range evalBasis); rw [Module.finrank_pi_fintype] at this; simpa using this
    have hsd : s * d ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs_le hd_le
    omega
  have hLK_W₂ : ∀ (α : Kdeg3) (r : Fin s) (x : W₂), LK α r ⟨x.1, hW₂_le x.2⟩ = 0 := fun α r x => by
    rcases x.2 with ⟨z, hz, hzx⟩; rw [show (⟨x.1, hW₂_le x.2⟩ : W₁) = z from Subtype.ext hzx.symm]; let y : LinearMap.range projHi := ⟨projHi α, ⟨α, rfl⟩⟩; let c : Fin d → ZMod 2 := bRange.repr y
    have hy_eq : projHi α = ∑ i : Fin d, c i • projHi (αBasis i) := by
      have h1 := congrArg Subtype.val (bRange.sum_repr y).symm; simp only [y, Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
      rw [h1]; exact Finset.sum_congr rfl fun i _ => by rw [hαBasis i]
    have hker_diff : α + ∑ i : Fin d, c i • αBasis i ∈ LinearMap.ker projHi := by
      change projHi (α + ∑ i, c i • αBasis i) = 0; rw [map_add, map_sum]; simp_rw [map_smul]; rw [← hy_eq]; exact funext fun g => zmod2_add_self _
    have hΦ_diff : ΦL r (α + ∑ i : Fin d, c i • αBasis i) = 0 := hker_le r hker_diff; rw [map_add, map_sum] at hΦ_diff; simp_rw [map_smul] at hΦ_diff
    have hev := LinearMap.congr_fun hΦ_diff z; simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hev
    have hzero : ∀ i : Fin d, ΦL r (αBasis i) z = 0 := fun i => congrFun hz (r, i); simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero] at hev; exact hev
  refine ⟨W₂, hW₂_le, hW₂_codim, ?_⟩
  intro idx; induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro hidx c₀ α hα_supp hα_deg3
      have hα_mem : α ∈ Kdeg3 := by
        rw [show α ∈ Kdeg3 ↔ IsDegLe 3 (fun x : W₁ => ∑ j, α j * P.wireZ2 j x.1) from Iff.rfl,
            show (fun x : W₁ => ∑ j, α j * P.wireZ2 j x.1) = (fun _ => c₀) + fun x => c₀ + ∑ j, α j * P.wireZ2 j x.1 from
              funext fun x => by dsimp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]]
        exact isDegLe_add (isDegLe_const 3 c₀) hα_deg3
      let αK : Kdeg3 := ⟨α, hα_mem⟩; let Rlt : Finset (Fin s) := Finset.univ.filter fun r => N + (gIdx r).1 < idx
      have hpm_lt : ∀ r ∉ Rlt, ∀ x : W₁, ∑ j, α j * pmW j r x = 0 := fun r hr x => Finset.sum_eq_zero fun j _ => by
        by_cases hαj : α j = 0
        · rw [hαj, zero_mul]
        · have hjlt := hα_supp j hαj
          have hnot : ¬ N + (gIdx r).1 < idx := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); rw [hpmW_supp j r (by omega)]; simp
      let eR : Fin Rlt.card ≃ Rlt := (Fintype.equivFinOfCardEq (by simp)).symm
      have hrk_R : ∀ c : Fin Rlt.card → ZMod 2, c ≠ 0 →
          2 * (D - 2) * Rlt.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ u, c u • (ωJ (eR u).1).bilin)) := fun c hc => by
        let cExt : Fin s → ZMod 2 := fun r => if h : r ∈ Rlt then c (eR.symm ⟨r, h⟩) else 0
        have hcExt : cExt ≠ 0 := fun h0 => hc (funext fun u => by have := congrFun h0 (eR u).1; simp [cExt, (eR u).2] at this; exact this)
        have hsum_eq : ∑ u, c u • (ωJ (eR u).1).bilin = ∑ r, cExt r • (ωJ r).bilin := by
          symm; calc ∑ r, cExt r • (ωJ r).bilin = ∑ r ∈ Rlt, cExt r • (ωJ r).bilin := by symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [cExt, hr]
            _ = ∑ r ∈ Rlt.attach, c (eR.symm r) • (ωJ r.1).bilin := by rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun r _ => by simp [cExt, r.2]
            _ = _ := (Fintype.sum_equiv eR _ _ fun u => by simp).symm
        rw [hsum_eq]; have hRle : Rlt.card ≤ s := by have := Finset.card_le_univ Rlt; simpa using this
        have := hrk_W₁ cExt hcExt; have := Nat.mul_le_mul_left (2 * (D - 2)) hRle; omega
      have hsum_R : ∀ x : W₁, ∑ u : Fin Rlt.card, qJ (eR u).1 x * (∑ j, α j * pmW j (eR u).1 x) = ∑ r, qJ r x * (∑ j, α j * pmW j r x) := fun x => by
        symm; calc ∑ r, qJ r x * (∑ j, α j * pmW j r x) = ∑ r ∈ Rlt, qJ r x * (∑ j, α j * pmW j r x) := by symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by rw [hpm_lt r hr x, mul_zero]
          _ = ∑ r ∈ Rlt.attach, qJ r.1 x * (∑ j, α j * pmW j r.1 x) := (Finset.sum_attach _ _).symm
          _ = _ := (Fintype.sum_equiv eR _ _ fun _ => rfl).symm
      obtain ⟨LR, dR, hLR⟩ := downward_koszul_collapse_to_deg3 (fun u => qJ (eR u).1) (fun u => hqJ_deg _)
        (fun u => ωJ (eR u).1) (fun u => hωJ_eq _) hrk_R (D - 2) (le_refl _)
        (fun u x => ∑ j, α j * pmW j (eR u).1 x) (fun u => isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmW_deg j _))
        (by rw [show (fun x : W₁ => ∑ u : Fin Rlt.card, qJ (eR u).1 x * (∑ j, α j * pmW j (eR u).1 x)) =
              fun x : W₁ => ∑ r, (LK αK r x + dK αK r) * qJ r x from funext fun x => by rw [hsum_R x, hLK αK x]]
            exact isDegLe_sum Finset.univ _ fun r _ => isDegLe_mul (isDegLe_add (isDegLe_linear 1 (le_refl 1) (LK αK r)) (isDegLe_const 1 _)) (hqJ_deg r))
      let Lext : Fin s → W₁ →ₗ[ZMod 2] ZMod 2 := fun r => if h : r ∈ Rlt then LR (eR.symm ⟨r, h⟩) else 0; let dext : Fin s → ZMod 2 := fun r => if h : r ∈ Rlt then dR (eR.symm ⟨r, h⟩) else 0
      have hdK_eq : ∀ r, dext r = dK αK r := (hLK_uniq αK Lext dext fun x => by
        rw [← hsum_R x, hLR x]; symm
        calc ∑ r, (Lext r x + dext r) * qJ r x = ∑ r ∈ Rlt, (Lext r x + dext r) * qJ r x := by symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [Lext, dext, hr]
          _ = ∑ r ∈ Rlt.attach, (LR (eR.symm r) x + dR (eR.symm r)) * qJ r.1 x := by rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun r _ => by simp [Lext, dext, r.2]
          _ = _ := (Fintype.sum_equiv eR _ _ fun u => by simp).symm).2
      have hq_elim : ∀ r : Rlt, ∃ (cq : ZMod 2) (βq : Fin (N + m) → ZMod 2), (∀ j, βq j ≠ 0 → j.1 < idx ∧ IsGoodWire P j) ∧
          ∀ x : W₂, qJ r.1 ⟨x.1, hW₂_le x.2⟩ = cq + ∑ j, βq j * P.wireZ2 j x.1 := fun r => by
        have hlt : N + (gIdx r.1).1 < idx := (Finset.mem_filter.mp r.2).2; let αq : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + (gIdx r.1).1 then boolToZ2 ((LqJ r.1).mask ⟨j.1, h⟩) else 0
        have hq_eq : ∀ x : W₁, qJ r.1 x = boolToZ2 (LqJ r.1).const + ∑ j, αq j * P.wireZ2 j x.1 := fun x => by
          rw [hqJ_aff r.1 x]; congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + (gIdx r.1).1), αq j * P.wireZ2 j x.1 := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αq, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αq, (Finset.mem_filter.mp hj).2])
        obtain ⟨cq, βq, hβs, hβeq⟩ := ih (N + (gIdx r.1).1) hlt (by omega) (boolToZ2 (LqJ r.1).const) αq
          (fun j hj => by by_contra hge; exact hj (by simp [αq, hge]))
          (by rw [show (fun x : W₁ => boolToZ2 (LqJ r.1).const + ∑ j, αq j * P.wireZ2 j x.1) = qJ r.1 from funext fun x => (hq_eq x).symm]
              exact isDegLe_mono (by omega : 2 ≤ 3) (hqJ_deg r.1))
        exact ⟨cq, βq, fun j hj => ⟨lt_trans (hβs j hj).1 hlt, (hβs j hj).2⟩, fun x => by rw [hq_eq ⟨x.1, hW₂_le x.2⟩, hβeq x]⟩
      choose cq βq hβq_s hβq_eq using hq_elim
      refine ⟨c₀ + (∑ j, α j * rcW j) + ∑ r : Rlt, dK αK r.1 * cq r,
        fun i => (∑ j, α j * rvW j i) + ∑ r : Rlt, dK αK r.1 * βq r i, ?_, ?_⟩
      · intro i hi
        have hne_or : (∑ j, α j * rvW j i) ≠ 0 ∨ (∑ r : Rlt, dK αK r.1 * βq r i) ≠ 0 := by
          by_contra h; push Not at h; exact hi (by dsimp only; rw [h.1, h.2, add_zero])
        rcases hne_or with h1 | h2
        · obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
          exact ⟨lt_of_le_of_lt (hrvW_supp j i (fun h => hj (by simp [h]))).1 (hα_supp j (fun h => hj (by simp [h]))), (hrvW_supp j i (fun h => hj (by simp [h]))).2⟩
        · obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2; exact hβq_s r i fun h => hr (by simp [h])
      · intro x
        have hstep1 : c₀ + ∑ j, α j * P.wireZ2 j x.1 = (c₀ + ∑ j, α j * rcW j) +
            (∑ i, (∑ j, α j * rvW j i) * P.wireZ2 i x.1) + ∑ r, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ := by
          calc c₀ + ∑ j, α j * P.wireZ2 j x.1
              = c₀ + ∑ j, α j * (rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) + ∑ r, qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩) := by
                  congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hwireW j ⟨x.1, hW₂_le x.2⟩]
            _ = (c₀ + ∑ j, α j * rcW j) + (∑ i, (∑ j, α j * rvW j i) * P.wireZ2 i x.1) +
                ∑ r, qJ r ⟨x.1, hW₂_le x.2⟩ * ∑ j, α j * pmW j r ⟨x.1, hW₂_le x.2⟩ := by
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  rw [Finset.sum_comm (f := fun j i => α j * (rvW j i * P.wireZ2 i x.1)),
                      Finset.sum_comm (f := fun j r => α j * (qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩))]
                  simp_rw [show ∀ r, ∑ j, α j * (qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩) =
                    ∑ j, qJ r ⟨x.1, hW₂_le x.2⟩ * (α j * pmW j r ⟨x.1, hW₂_le x.2⟩) from fun r => Finset.sum_congr rfl fun j _ => by ring]; ring
            _ = _ := by congr 1; rw [hLK αK ⟨x.1, hW₂_le x.2⟩]; exact Finset.sum_congr rfl fun r _ => by rw [hLK_W₂ αK r x, zero_add]
        have hsumR : ∑ r, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ = ∑ r : Rlt, dK αK r.1 * (cq r + ∑ i, βq r i * P.wireZ2 i x.1) := by
          calc ∑ r, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ = ∑ r ∈ Rlt, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ := by
                symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by rw [← hdK_eq r]; simp [dext, hr]
            _ = ∑ r ∈ Rlt.attach, dK αK r.1 * qJ r.1 ⟨x.1, hW₂_le x.2⟩ := (Finset.sum_attach _ _).symm
            _ = _ := Finset.sum_congr rfl fun r _ => by rw [← hβq_eq r x]
        rw [hstep1, hsumR]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm (f := fun (r : Rlt) (i : Fin (N + m)) => dK αK r.1 * (βq r i * P.wireZ2 i x.1))]; ring

/-- **Master Constant-Degree-`D` Unstructured `(2, d - 2)` Collapse to Pure Degree-`≤ 3`:** -/
theorem unstructured_const_deg_D_collapse_to_deg3 {N m D t : ℕ} (hD : 4 ≤ D)
    (P : MCProgram N m) (h2D : IsDeg3OrUnstructured2DProgram D P) (hcnt : nonDeg3GateCount P ≤ t) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m), N - finrank (ZMod 2) W₂ ≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t ∧ (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2), IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  obtain ⟨R⟩ := unstructured_2D_wire_rep_on_W1 P h2D hcnt; obtain ⟨W₂, hW₂_le, hW₂_cod, hchron_elim⟩ := unstructured_2D_chron_elim_on_W2 hD P hcnt R; let W₁ := R.W₁; have hW₁_cod := R.hcod
  have hgate_rebuild : ∀ (g : ℕ) (hg : g < m), ∃ gate' : MCGate N g,
      (IsGoodDeg3Gate P ⟨g, hg⟩ →
        (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsGoodWire P ⟨j.1, by omega⟩) ∧
        (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsGoodWire P ⟨j.1, by omega⟩) ∧
        ∀ x : W₂, P.wireZ2 ⟨N + g, by omega⟩ x.1 =
          (boolToZ2 gate'.lhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 gate'.rhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      (¬ IsGoodDeg3Gate P ⟨g, hg⟩ → gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := fun g hg => by
    by_cases hgd : IsGoodDeg3Gate P ⟨g, hg⟩
    · have ⟨L₁, L₂, hgt, _, hu3, hv3⟩ := hgd
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x : Fin N → ZMod 2 => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g), (∀ j : Fin (N + g), L'.mask j = true → IsGoodWire P ⟨j.1, by omega⟩) ∧
            ∀ x : W₂, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun L hL3 => by
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
            boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβs, hβeq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by simp [αL, hge]))
          (by rw [show (fun x : W₁ => boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x.1) =
              fun x : W₁ => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 from funext fun x => (hL_eq x.1).symm]
              exact isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβs ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x.1, hβeq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [show β' j = 0 by by_contra hne; exact hj (hβs j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', h1m, h1e⟩ := elimAff L₁ hu3; obtain ⟨L₂', h2m, h2e⟩ := elimAff L₂ hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨h1m, h2m, fun x => by rw [hgt x.1, h1e x, h2e x]⟩, fun h => absurd hgd h⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h => absurd h hgd, fun _ => rfl⟩
  choose gates' hg_good hg_bad using hgate_rebuild; let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₂), (IsGoodWire P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsGoodWire P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx x; by_cases hin : idx < N
        · exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1, mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1],
            fun h => absurd (by simp [IsGoodWire, hin]) h⟩
        · let g : ℕ := idx - N; have hg : g < m := by omega
          have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
          rw [hidx_eq, show IsGoodWire P ⟨N + g, by omega⟩ ↔ IsGoodDeg3Gate P ⟨g, hg⟩ by simp [IsGoodWire]]
          constructor
          · intro hgd; obtain ⟨h1m, h2m, hgt⟩ := hg_good g hg hgd
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgt x]; congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun j _ => ?_)
            · cases hm : (gates' g hg).lhs.mask j; · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (h1m j hm)]
            · cases hm : (gates' g hg).rhs.mask j; · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (h2m j hm)]
          · intro hbad; rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hg_bad g hg hbad]; simp [boolToZ2]
  have hP'_eq0 : ∀ i, (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0) := fun i =>
    if h : IsGoodWire P i then Or.inl fun x => (hP'_wires i.1 i.isLt x).1 h else Or.inr fun x => (hP'_wires i.1 i.isLt x).2 h
  have hP'_deg3 : ∀ i, IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1) := fun i => by
    by_cases h : IsGoodWire P i
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun x => P.wireZ2 i x.1 from funext fun x => (hP'_wires i.1 i.isLt x).1 h]
      exact isDegLe_comp_add (fun x : W₂ => x.1) (fun _ _ => rfl) (isGoodWire_deg3 P i h)
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun _ => 0 from funext fun x => (hP'_wires i.1 i.isLt x).2 h]
      exact isDegLe_const 3 0
  have hW₂_tot : N - finrank (ZMod 2) W₂ ≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t := by
    have h1 : finrank (ZMod 2) W₁ ≤ N := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  have hdim_le : degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 := by
    let res : ((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) →ₗ[ZMod 2] (W₂ → ZMod 2) :=
      { toFun := fun f x => f ⟨x.1, trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let qMap := Submodule.mapQ (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2) (degLeSubmodule W₂ 2) res
      (fun f hf => isDegLe_comp_add (fun x : W₂ => (⟨x.1, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))) (fun _ _ => rfl) hf)
    have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => (degLeSubmodule W₂ 2).mkQ (fun x : W₂ => P'.wireZ2 i x.1)) ≤
        Submodule.map qMap (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2).mkQ (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1))) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      rcases hP'_eq0 i with heq | hzero
      · exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, congrArg (degLeSubmodule W₂ 2).mkQ (funext fun x => (heq x).symm)⟩
      · dsimp only; rw [show (fun x : W₂ => P'.wireZ2 i x.1) = 0 from funext hzero, map_zero]; exact Submodule.zero_mem _
    exact le_trans (Submodule.finrank_mono hle) (Submodule.finrank_map_le qMap _)
  refine ⟨W₂, P', hW₂_tot, hP'_deg3, hP'_eq0, hdim_le, fun c₀ α h3 => ?_⟩
  obtain ⟨c', β, hβs, hβeq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt)
    (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) h3)
  exact ⟨c', β, fun x => by
    rw [hβeq x]; congr 1; exact Finset.sum_congr rfl fun j _ => by
      by_cases hβj : β j = 0; · simp [hβj]
      · rw [(hP'_wires j.1 j.isLt x).1 (hβs j hβj).2]⟩

/-- **`[FRONT B HEADLINE 1 — CONSTANT-DEGREE-D UNSTRUCTURED (2, d - 2) MM_n VIA degQuotDim 2]`:** -/
theorem track39_const_deg_D_unstructured_mm {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ := unstructured_const_deg_D_collapse_to_deg3 hD C.program h2D hcnt
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ := deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n + n * n - finrank (ZMod 2) W₂ ≤ degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n + n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot G H fun i j => ?_
  have hout_eq : ∀ x : Fin (n * n + n * n) → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j; rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1, ← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _; simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) = (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
      funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) := Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- **`[FRONT B HEADLINE 2 — CONSTANT-DEGREE-D UNSTRUCTURED (2, d - 2) MATRIX SQUARING AT SHARP 5/4 n²]`:** -/
theorem track39_const_deg_D_unstructured_matsq_quarter_nsq {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ := unstructured_const_deg_D_collapse_to_deg3 hD C.program h2D hcnt
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ := deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n - finrank (ZMod 2) W₂ ≤ degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₂ hW₂_tot G H (fun i j => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    rw [← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]; change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) = (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
      funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) := Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

end FrontBConstDegDPeeling

end MultiformCubicKoszul.Proofs
