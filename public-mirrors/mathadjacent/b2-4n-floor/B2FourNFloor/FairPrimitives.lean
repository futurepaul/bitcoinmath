module

public import B2FourNFloor.FairState

/-!
# Core `FairState` Simplification and Pairing Primitives (`B2FourNFloor.FairPrimitives`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-! ### 2.4 Core `FairState` Primitives (`Simplify/D1`, `MoveAff`, `D2a`, `D2b`, `D3`, `AR`, `D4`, `UF`, `PC`, `PF`) -/

namespace FairState

/-- Identity symbolic environment `w ↦ .lit w false`. -/
def idEnv : ℕ → SymVal := fun w => .lit w false

/-- Substitute `v ↦ c` into an `AffEq`. -/
def substAffEqConst (v : ℕ) (c : ZMod 2) (e : AffEq) : AffEq :=
  if v ∈ e.vars then ⟨e.vars.erase v, e.rhs + c⟩ else e

/-- Substitute `v ↦ w + c` (`w ≠ v`) into an `AffEq`. -/
def substAffEqLit (v w : ℕ) (c : ZMod 2) (e : AffEq) : AffEq :=
  if v ∈ e.vars then ⟨symmDiff (e.vars.erase v) {w}, e.rhs + c⟩ else e

theorem substAffEqConst_eval (v : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq (substAffEqConst v c e) val + (if v ∈ e.vars then c else 0) =
      evalAffEq e (Function.update val v c) := by
  unfold substAffEqConst evalAffEq
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true]
    rw [← Finset.add_sum_erase e.vars (Function.update val v c) hv, Function.update_self]
    have hcongr : (∑ x ∈ e.vars.erase v, val x) =
        ∑ x ∈ e.vars.erase v, Function.update val v c x :=
      Finset.sum_congr rfl fun x hx => (Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _).symm
    rw [hcongr, add_comm]
  · simp only [hv, ite_false, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    exact (Function.update_of_ne hne _ _).symm

theorem substAffEqConst_sat (v : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) :
    evalAffEq (substAffEqConst v c e) val = (substAffEqConst v c e).rhs ↔
    evalAffEq e (Function.update val v c) = e.rhs := by
  have h := substAffEqConst_eval v c e val
  unfold substAffEqConst at h ⊢
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true] at h ⊢
    constructor
    · intro h1; rw [← h, h1, add_assoc, z2_add_self, add_zero]
    · intro h2
      have := congrArg (· + c) h
      rw [h2, add_assoc, z2_add_self, add_zero] at this
      exact this
  · simp only [hv, ite_false, add_zero] at h ⊢
    rw [← h]

theorem substAffEqConst_card_le (v : ℕ) (c : ZMod 2) (e : AffEq) :
    (substAffEqConst v c e).vars.card ≤ e.vars.card := by
  unfold substAffEqConst
  split_ifs
  · exact Finset.card_erase_le
  · exact le_rfl

theorem substAffEqConst_card_lt (v : ℕ) (c : ZMod 2) (e : AffEq) (hv : v ∈ e.vars) :
    (substAffEqConst v c e).vars.card + 1 = e.vars.card := by
  simp only [substAffEqConst, hv, ite_true]
  exact Finset.card_erase_add_one hv

theorem substAffEqConst_vars_subset (v : ℕ) (c : ZMod 2) (e : AffEq) :
    (substAffEqConst v c e).vars ⊆ e.vars.erase v := by
  unfold substAffEqConst
  split_ifs with hv
  · exact Finset.Subset.refl _
  · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hx), hx⟩

theorem substAffEqLit_eval (v w : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2)
    (_hne : w ≠ v) :
    evalAffEq (substAffEqLit v w c e) val + (if v ∈ e.vars then c else 0) =
      evalAffEq e (Function.update val v (val w + c)) := by
  unfold substAffEqLit evalAffEq
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true]
    rw [z2_sum_symmDiff, Finset.sum_singleton]
    rw [← Finset.add_sum_erase e.vars (Function.update val v (val w + c)) hv, Function.update_self]
    have hcongr : (∑ x ∈ e.vars.erase v, val x) =
        ∑ x ∈ e.vars.erase v, Function.update val v (val w + c) x :=
      Finset.sum_congr rfl fun x hx => (Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _).symm
    rw [hcongr]
    abel
  · simp only [hv, ite_false, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    exact (Function.update_of_ne hxv _ _).symm

theorem substAffEqLit_sat (v w : ℕ) (c : ZMod 2) (e : AffEq) (val : ℕ → ZMod 2) (hne : w ≠ v) :
    evalAffEq (substAffEqLit v w c e) val = (substAffEqLit v w c e).rhs ↔
    evalAffEq e (Function.update val v (val w + c)) = e.rhs := by
  have h := substAffEqLit_eval v w c e val hne
  unfold substAffEqLit at h ⊢
  by_cases hv : v ∈ e.vars
  · simp only [hv, ite_true] at h ⊢
    constructor
    · intro h1; rw [← h, h1, add_assoc, z2_add_self, add_zero]
    · intro h2
      have := congrArg (· + c) h
      rw [h2, add_assoc, z2_add_self, add_zero] at this
      exact this
  · simp only [hv, ite_false, add_zero] at h ⊢
    rw [← h]

theorem substAffEqLit_card_le (v w : ℕ) (c : ZMod 2) (e : AffEq) :
    (substAffEqLit v w c e).vars.card ≤ e.vars.card := by
  unfold substAffEqLit
  split_ifs with hv
  · have hsub : symmDiff (e.vars.erase v) {w} ⊆ insert w (e.vars.erase v) := by
      intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Finset.mem_insert_of_mem h1
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h1))
    calc (symmDiff (e.vars.erase v) {w}).card
        ≤ (insert w (e.vars.erase v)).card := Finset.card_le_card hsub
      _ ≤ (e.vars.erase v).card + 1 := Finset.card_insert_le _ _
      _ = e.vars.card := Finset.card_erase_add_one hv
  · exact le_rfl

theorem substAffEqLit_vars_subset (v w : ℕ) (c : ZMod 2) (e : AffEq) (_hne : w ≠ v) :
    (substAffEqLit v w c e).vars ⊆ insert w (e.vars.erase v) := by
  unfold substAffEqLit
  split_ifs with hv
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.mem_insert_of_mem h1
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h1))
  · intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hx), hx⟩)

theorem substAffEqLit_not_mem_v (v w : ℕ) (c : ZMod 2) (e : AffEq) (hne : w ≠ v) :
    v ∉ (substAffEqLit v w c e).vars := by
  intro hmem
  have := substAffEqLit_vars_subset v w c e hne hmem
  rcases Finset.mem_insert.mp this with rfl | h2
  · exact hne rfl
  · exact (Finset.mem_erase.mp h2).1 rfl

/-- Update output `(outWire, outNeg)` via a `SymVal` environment `env`. -/
def mapOutByEnv (env : ℕ → SymVal) (ow : AWire) (on : Bool) : AWire × Bool :=
  match resolveAWire env ow with
  | .const b => (.const (xor on b), false)
  | .lit w neg => (.wire w, xor on neg)

theorem mapOutByEnv_eval (env : ℕ → SymVal) (ow : AWire) (on : Bool) (val : ℕ → Bool) :
    xor (mapOutByEnv env ow on).2 (evalAWire val (mapOutByEnv env ow on).1) =
      xor on ((resolveAWire env ow).eval val) := by
  unfold mapOutByEnv
  cases h : resolveAWire env ow with
  | const b => simp [evalAWire, SymVal.eval]
  | lit w neg =>
      simp only [evalAWire, SymVal.eval]
      cases on <;> cases neg <;> cases val w <;> rfl

/-- **Primitive 1 (`simplifyWithEnv`):** Run `simplifyAcyc env` on `S.acyc` (keeping `params, auxs,
pairs, eqs, Φ` fixed!). Used for syntactic `D1`, linear-dependence `D1`, and pair-killed `D1`. -/
def simplifyWithEnv {n : ℕ} (S : FairState n) (env : ℕ → SymVal)
    (henv : EnvMapsTo (S.params ∪ S.auxs) (S.params ∪ S.auxs) env) : FairState n :=
  let res := simplifyAcyc env S.acyc
  let out' := mapOutByEnv res.2 S.outWire S.outNeg
  have hv := simplifyAcyc_valid_and_env (S.params ∪ S.auxs) (S.params ∪ S.auxs) env S.acyc
    S.hAcyc henv (fun g hg => fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl)
  { params := S.params
    auxs := S.auxs
    pairs := S.pairs
    eqs := S.eqs
    acyc := res.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := S.hDisjPA
    hPairs := S.hPairs
    hEqs := S.hEqs
    hAcyc := hv.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire res.2 S.outWire with
      | const b => simp [hres] at hw
      | lit u neg =>
          simp only [hres] at hw
          injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              exact hv.2.1 x (S.hOut x how) u neg hres
    hPhiInj := S.hPhiInj }

theorem simplifyWithEnv_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (env : ℕ → SymVal)
    (henv : EnvMapsTo (S.params ∪ S.auxs) (S.params ∪ S.auxs) env)
    (hagree : ∀ u, inPairZeroSet S.pairs u → ∀ w ∈ S.params ∪ S.auxs,
      z2ToBool (solAuxVal S.hDisjPA S.hEqs u w) =
        (env w).eval (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u x))) :
    (S.simplifyWithEnv env henv).Computes f := by
  intro u hu
  let S' := S.simplifyWithEnv env henv
  have hphi_eq : S'.phiMap u = S.phiMap u := rfl
  change S'.eval u = f (z2VecToBool (S'.phiMap u))
  rw [hphi_eq, ← hcomp u hu]
  let val0 : ℕ → Bool := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
  have hsol_eq : (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w)) = val0 := rfl
  have hsnd := simplifyAcyc_sound (S.params ∪ S.auxs) (S.params ∪ S.auxs) env S.acyc val0 val0
    S.hAcyc henv (fun g hg => fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl)
    (hagree u hu)
  show xor S'.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w))
    S'.acyc) S'.outWire) = xor S.outNeg (evalAWire (evalAcyc val0 S.acyc) S.outWire)
  rw [hsol_eq]
  change xor (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).2
    (evalAWire (evalAcyc val0 (simplifyAcyc env S.acyc).1)
      (mapOutByEnv (simplifyAcyc env S.acyc).2 S.outWire S.outNeg).1) = _
  rw [mapOutByEnv_eval]
  congr 1
  cases how : S.outWire with
  | const b => rfl
  | wire x => exact (hsnd x (S.hOut x how)).symm

/-- Delete the HEAD gate `g` of `S.acyc = g :: rest` using an exact semantic replacement `sv`
(which only references wires in `S.params ∪ S.auxs`), then run `simplifyAcyc` on `rest`! -/
def elimHeadAcyc {n : ℕ} (S : FairState n) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (sv : SymVal)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs) : FairState n :=
  let env := Function.update idEnv g.id sv
  let res := simplifyAcyc env rest
  let out' := mapOutByEnv res.2 S.outWire S.outNeg
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
  have henv : EnvMapsTo (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs) env := by
    intro w hw u neg hwu
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · simp only [env, Function.update_self] at hwu
      exact hsv u neg hwu
    · have hne : w ≠ g.id := fun h => hv_all.1 (h ▸ hmem)
      simp only [env, Function.update_of_ne hne, idEnv] at hwu
      injection hwu with hu _; exact hu ▸ hmem
  have hdisj : ∀ g' ∈ rest, g'.id ∉ S.params ∪ S.auxs :=
    fun g' hg' hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl
  have hv := simplifyAcyc_valid_and_env (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs)
    env rest hv_rest henv hdisj
  { params := S.params
    auxs := S.auxs
    pairs := S.pairs
    eqs := S.eqs
    acyc := res.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := S.hDisjPA
    hPairs := S.hPairs
    hEqs := S.hEqs
    hAcyc := hv.1
    hOut := by
      intro w hw
      dsimp only [out', mapOutByEnv] at hw
      cases hres : resolveAWire res.2 S.outWire with
      | const b => simp [hres] at hw
      | lit u neg =>
          simp only [hres] at hw
          injection hw with hw; subst hw
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              have hx : x ∈ acycFinalAvail (insert g.id (S.params ∪ S.auxs)) rest := by
                have := S.hOut x how; rwa [hacyc, acycFinalAvail] at this
              exact hv.2.1 x hx u neg hres
    hPhiInj := S.hPhiInj }

theorem elimHeadAcyc_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (sv : SymVal)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs)
    (heval_g : ∀ u, inPairZeroSet S.pairs u →
      g.op (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.left)
           (evalAWire (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) g.right) =
      sv.eval (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))) :
    (S.elimHeadAcyc g rest hacyc sv hsv).Computes f := by
  intro u hu
  let S' := S.elimHeadAcyc g rest hacyc sv hsv
  have hphi_eq : S'.phiMap u = S.phiMap u := rfl
  change S'.eval u = f (z2VecToBool (S'.phiMap u))
  rw [hphi_eq, ← hcomp u hu]
  let val0 : ℕ → Bool := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
  let gv := g.op (evalAWire val0 g.left) (evalAWire val0 g.right)
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
  have henv : EnvMapsTo (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs)
      (Function.update idEnv g.id sv) := by
    intro w hw u' neg hwu
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · simp only [Function.update_self] at hwu; exact hsv u' neg hwu
    · have hne : w ≠ g.id := fun h => hv_all.1 (h ▸ hmem)
      simp only [Function.update_of_ne hne, idEnv] at hwu
      injection hwu with hu' _; exact hu' ▸ hmem
  have hdisj : ∀ g' ∈ rest, g'.id ∉ S.params ∪ S.auxs :=
    fun g' hg' hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl
  have hagree : ∀ w ∈ insert g.id (S.params ∪ S.auxs),
      Function.update val0 g.id gv w = (Function.update idEnv g.id sv w).eval val0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hmem
    · simp only [Function.update_self]; exact heval_g u hu
    · have hne : w ≠ g.id := fun h => hv_all.1 (h ▸ hmem)
      simp [Function.update_of_ne hne, idEnv, SymVal.eval]
  have hsnd := simplifyAcyc_sound (insert g.id (S.params ∪ S.auxs)) (S.params ∪ S.auxs)
    (Function.update idEnv g.id sv) rest (Function.update val0 g.id gv) val0 hv_rest henv hdisj hagree
  show xor S'.outNeg (evalAWire (evalAcyc val0 S'.acyc) S'.outWire) =
    xor S.outNeg (evalAWire (evalAcyc val0 S.acyc) S.outWire)
  change xor (mapOutByEnv (simplifyAcyc (Function.update idEnv g.id sv) rest).2 S.outWire S.outNeg).2
    (evalAWire (evalAcyc val0 (simplifyAcyc (Function.update idEnv g.id sv) rest).1)
      (mapOutByEnv (simplifyAcyc (Function.update idEnv g.id sv) rest).2 S.outWire S.outNeg).1) = _
  rw [mapOutByEnv_eval]
  congr 1
  cases how : S.outWire with
  | const b => rfl
  | wire x =>
      have hx : x ∈ acycFinalAvail (insert g.id (S.params ∪ S.auxs)) rest := by
        have := S.hOut x how; rwa [hacyc, acycFinalAvail] at this
      have h1 := (hsnd x hx).symm
      rw [hacyc]
      simpa [evalAcyc, evalAWire, resolveAWire, gv] using h1

/-- Helper: if `env` maps every wire in `avail` either to `.const _` or to `.lit u _` with
`u ∈ avail` and `u` already `S.wireUsed` whenever `u ≠ w`, then `simplifyAcyc` never creates new
used wires in `S.params`. -/
theorem simplifyAcyc_readSet_subset_of_env {avail : Finset ℕ} {gs : List AcycGate}
    {env : ℕ → SymVal} {P : ℕ → Prop}
    (hv : AcycValid avail gs)
    (henvP : ∀ w ∈ acycReadSet gs, ∀ u neg, env w = .lit u neg → P u)
    (hgateP : ∀ g ∈ gs, ∀ u neg, env g.id = .lit u neg → P u) :
    (∀ w ∈ acycReadSet (simplifyAcyc env gs).1, (w ∈ avail → P w)) ∧
    (∀ w ∈ acycReadSet gs ∪ (gs.map AcycGate.id).toFinset, ∀ u neg,
      (simplifyAcyc env gs).2 w = .lit u neg → (u ∈ avail → P u)) := by
  induction gs generalizing avail env P with
  | nil =>
      refine ⟨fun w hw => by simp [simplifyAcyc, acycReadSet] at hw,
        fun w hw => by simp [acycReadSet] at hw⟩
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hread_g : ∀ aw, (aw = g.left ∨ aw = g.right) → ∀ x nx,
          resolveAWire env aw = .lit x nx → P x := by
        intro aw haw x nx hrx
        cases haw' : aw with
        | const _ => simp [haw', resolveAWire] at hrx
        | wire lx =>
            simp only [haw', resolveAWire] at hrx
            have hlx_mem : lx ∈ acycReadSet (g :: rest) := by
              simp only [acycReadSet, Finset.mem_union]
              rcases haw with rfl | rfl
              · exact Or.inl (Or.inl (by simp [haw', awireSet]))
              · exact Or.inl (Or.inr (by simp [haw', awireSet]))
            exact henvP lx hlx_mem x nx hrx
      have hsub_rest : ∀ w ∈ acycReadSet rest, w ∈ acycReadSet (g :: rest) :=
        fun w hw => by simp [acycReadSet, hw]
      have hgid_not_rest : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hrest (Finset.mem_insert_self g.id avail) g' hg'
      simp only [simplifyAcyc]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          have hsvP : ∀ u neg, sv = .lit u neg → P u := by
            intro u neg hsu
            unfold simplifyOneGate at hstep
            cases hl : resolveAWire env g.left with
            | const a =>
                cases hr : resolveAWire env g.right with
                | const b => simp [hl, hr] at hstep; subst hstep; simp at hsu
                | lit x nx =>
                    simp [hl, hr] at hstep; subst hstep
                    rw [symUnary_lit_eq hsu]; exact hread_g g.right (Or.inr rfl) x nx hr
            | lit x₁ nx₁ =>
                cases hr : resolveAWire env g.right with
                | const b =>
                    simp [hl, hr] at hstep; subst hstep
                    rw [symUnary_lit_eq hsu]; exact hread_g g.left (Or.inl rfl) x₁ nx₁ hl
                | lit x₂ nx₂ =>
                    simp only [hl, hr] at hstep
                    split_ifs at hstep with hxx hessen hdep
                    · injection hstep with hstep; subst hstep
                      rw [symUnary_lit_eq hsu]; exact hread_g g.left (Or.inl rfl) x₁ nx₁ hl
                    · injection hstep with hstep; subst hstep
                      rw [symUnary_lit_eq hsu]; exact hread_g g.left (Or.inl rfl) x₁ nx₁ hl
                    · injection hstep with hstep; subst hstep
                      rw [symUnary_lit_eq hsu]; exact hread_g g.right (Or.inr rfl) x₂ nx₂ hr
          have henvP' : ∀ w ∈ acycReadSet rest, ∀ u neg,
              Function.update env g.id sv w = .lit u neg → P u := by
            intro w hw u neg hwu
            by_cases hwg : w = g.id
            · subst hwg; simp only [Function.update_self] at hwu; exact hsvP u neg hwu
            · rw [Function.update_of_ne hwg] at hwu; exact henvP w (hsub_rest w hw) u neg hwu
          have hgateP' : ∀ g' ∈ rest, ∀ u neg,
              Function.update env g.id sv g'.id = .lit u neg → P u := by
            intro g' hg' u neg hwu
            rw [Function.update_of_ne (hgid_not_rest g' hg')] at hwu
            exact hgateP g' (List.mem_cons_of_mem g hg') u neg hwu
          obtain ⟨h1, h2⟩ := ih hrest henvP' hgateP'
          refine ⟨fun w hw haw => h1 w hw (Finset.mem_insert_of_mem haw), ?_⟩
          intro w hw u neg hwu huav
          by_cases hwg : w = g.id
          · subst hwg
            rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hwu
            exact hsvP u neg hwu
          · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
            · exact h2 w hw_rest u neg hwu (Finset.mem_insert_of_mem huav)
            · have hnot_in_rest_id : ∀ g' ∈ rest, g'.id ≠ w := by
                intro g' hg' heq
                exact hw_rest (Finset.mem_union_right _
                  (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
              rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest_id, Function.update_of_ne hwg] at hwu
              simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                Finset.mem_insert] at hw
              rcases hw with ((hwl | hwr) | hwrest) | (rfl | hwids)
              · exact henvP w (by simp [acycReadSet, hwl]) u neg hwu
              · exact henvP w (by simp [acycReadSet, hwr]) u neg hwu
              · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
              · exact absurd rfl hwg
              · exact absurd (Finset.mem_union_right _ hwids) hw_rest
      | keep g' =>
          obtain ⟨hid, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          have hP1 : P w₁ := hread_g g.left (Or.inl rfl) w₁ neg₁ hrl
          have hP2 : P w₂ := hread_g g.right (Or.inr rfl) w₂ neg₂ hrr
          have henvP' : ∀ w ∈ acycReadSet rest, ∀ u neg,
              Function.update env g.id (.lit g.id false) w = .lit u neg → (u ∈ avail → P u) := by
            intro w hw u neg hwu huav
            by_cases hwg : w = g.id
            · subst hwg; simp only [Function.update_self] at hwu
              injection hwu with hu _; exact absurd (hu ▸ huav) hg_ni
            · rw [Function.update_of_ne hwg] at hwu; exact henvP w (hsub_rest w hw) u neg hwu
          -- Notice we only need P u when u ∈ avail! Strengthen P to (fun u => u ∈ avail → P u) cleanly:
          have h12 := ih (P := fun u => u ∈ avail → P u) hrest henvP' (fun g'' hg'' u neg hwu _ => by
            rw [Function.update_of_ne (hgid_not_rest g'' hg'')] at hwu
            exact hgateP g'' (List.mem_cons_of_mem g hg'') u neg hwu)
          refine ⟨?_, ?_⟩
          · intro w hw haw
            simp only [acycReadSet, hgl', hgr', awireSet, Finset.mem_union, Finset.mem_singleton] at hw
            rcases hw with (rfl | rfl) | hwr
            · exact hP1
            · exact hP2
            · exact h12.1 w hwr (Finset.mem_insert_of_mem haw) haw
          · intro w hw u neg hwu huav
            by_cases hwg : w = g.id
            · subst hwg
              rw [simplifyAcyc_env_unchanged _ rest hgid_not_rest, Function.update_self] at hwu
              injection hwu with hu _; exact absurd (hu ▸ huav) hg_ni
            · by_cases hw_rest : w ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · exact h12.2 w hw_rest u neg hwu (Finset.mem_insert_of_mem huav) huav
              · have hnot_in_rest_id : ∀ g'' ∈ rest, g''.id ≠ w := by
                  intro g'' hg'' heq
                  exact hw_rest (Finset.mem_union_right _
                    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g'', hg'', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest_id, Function.update_of_ne hwg] at hwu
                simp only [acycReadSet, List.map_cons, List.toFinset_cons, Finset.mem_union,
                  Finset.mem_insert] at hw
                rcases hw with ((hwl | hwr) | hwrest) | (rfl | hwids)
                · exact henvP w (by simp [acycReadSet, hwl]) u neg hwu
                · exact henvP w (by simp [acycReadSet, hwr]) u neg hwu
                · exact absurd (Finset.mem_union_left _ hwrest) hw_rest
                · exact absurd rfl hwg
                · exact absurd (Finset.mem_union_right _ hwids) hw_rest

theorem acycFinalAvail_subset_union_ids {avail : Finset ℕ} {gs : List AcycGate} :
    acycFinalAvail avail gs ⊆ avail ∪ (gs.map AcycGate.id).toFinset := by
  induction gs generalizing avail with
  | nil => simp [acycFinalAvail]
  | cons g rest ih =>
      intro w hw
      have h1 := ih (avail := insert g.id avail) hw
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at h1 ⊢
      tauto

theorem elimHeadAcyc_I_le {n : ℕ} (S : FairState n) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (sv : SymVal)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ S.params ∪ S.auxs)
    (hsv_used : ∀ u neg, sv = .lit u neg → u ∈ S.params → S.wireUsed u) :
    (S.elimHeadAcyc g rest hacyc sv hsv).I ≤ S.I := by
  let S' := S.elimHeadAcyc g rest hacyc sv hsv
  have hsub : S'.unpairedUsed ⊆ S.unpairedUsed := by
    intro w hw
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, hwused⟩
    refine ⟨hwp, hwnp, ?_⟩
    rcases hwused with heq | hread | hout
    · exact Or.inl heq
    · have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
      have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
      have hne_g : ∀ g' ∈ rest, g'.id ≠ g.id :=
        fun g' hg' => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
      have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest)
        (env := Function.update idEnv g.id sv)
        (P := fun u => u ∈ S.params → S.wireUsed u) hv_rest
        (fun x hx u neg hxu hup => by
          by_cases hxg : x = g.id
          · subst hxg; simp only [Function.update_self] at hxu; exact hsv_used u neg hxu hup
          · rw [Function.update_of_ne hxg] at hxu
            simp only [idEnv] at hxu; injection hxu with hu _; subst hu
            exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hx])))
        (fun g' hg' u neg hgu hup => by
          rw [Function.update_of_ne (hne_g g' hg')] at hgu
          simp only [idEnv] at hgu; injection hgu with hu _; subst hu
          exact absurd (Finset.mem_union_left _ hup)
            (fun hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl))
      exact h12.1 w hread (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) hwp
    · -- S'.outWire = .wire w came from mapOutByEnv on S.outWire
      dsimp only [S', elimHeadAcyc, mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update idEnv g.id sv) rest).2 S.outWire with
      | const b => simp [hres] at hout
      | lit u neg =>
          simp only [hres] at hout
          injection hout with hu; subst hu
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet rest ∪ (rest.map AcycGate.id).toFinset
              · have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
                have hv_rest : AcycValid (insert g.id (S.params ∪ S.auxs)) rest := hv_all.2.2.2
                have hne_g : ∀ g' ∈ rest, g'.id ≠ g.id :=
                  fun g' hg' => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_self g.id _) g' hg'
                have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := insert g.id (S.params ∪ S.auxs)) (gs := rest)
                  (env := Function.update idEnv g.id sv)
                  (P := fun u => u ∈ S.params → S.wireUsed u) hv_rest
                  (fun y hy u' neg' hyu hup => by
                    by_cases hyg : y = g.id
                    · subst hyg; simp only [Function.update_self] at hyu; exact hsv_used u' neg' hyu hup
                    · rw [Function.update_of_ne hyg] at hyu
                      simp only [idEnv] at hyu; injection hyu with hu' _; subst hu'
                      exact Or.inr (Or.inl (by rw [hacyc]; simp [acycReadSet, hy])))
                  (fun g' hg' u' neg' hgu hup => by
                    rw [Function.update_of_ne (hne_g g' hg')] at hgu
                    simp only [idEnv] at hgu; injection hgu with hu' _; subst hu'
                    exact absurd (Finset.mem_union_left _ hup)
                      (fun hm => acycValid_not_mem_rest_id hv_rest (Finset.mem_insert_of_mem hm) g' hg' rfl))
                exact h12.2 x hxr u neg hres (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwp)) hwp
              · have hnot_in_rest : ∀ g' ∈ rest, g'.id ≠ x := fun g' hg' heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g', hg', heq⟩)))
                rw [simplifyAcyc_env_unchanged _ rest hnot_in_rest] at hres
                by_cases hxg : x = g.id
                · subst hxg; simp only [Function.update_self] at hres; exact hsv_used u neg hres hwp
                · rw [Function.update_of_ne hxg] at hres
                  simp only [idEnv] at hres; injection hres with hu _; subst hu
                  exact Or.inr (Or.inr how)
  exact Finset.card_le_card hsub

/-- **Primitive 2 (`applyMoveAff`):** Move a linear (`XOR`/`XNOR`) HEAD gate `g` of `S.acyc = g :: rest`
with two distinct inputs `w₁ ≠ w₂` in `S.params ∪ S.auxs` into `auxs` + `eqs` (`Δs = 0`, `ΔI = 0`,
strictly decreasing `acyc.length` by `1`)! -/
def applyMoveAff {n : ℕ} (S : FairState n) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂)
    (hne : w₁ ≠ w₂) (cop : Bool) (_hop : ∀ a b, g.op a b = xor cop (xor a b)) : FairState n :=
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hg_ni : g.id ∉ S.params ∪ S.auxs := hv_all.1
  have hw₁ : w₁ ∈ S.params ∪ S.auxs := hv_all.2.1 w₁ hgl
  have hw₂ : w₂ ∈ S.params ∪ S.auxs := hv_all.2.2.1 w₂ hgr
  have hg_np : g.id ∉ S.params := fun h => hg_ni (Finset.mem_union_left _ h)
  have hg_na : g.id ∉ S.auxs := fun h => hg_ni (Finset.mem_union_right _ h)
  let e_new : AffEq := ⟨{g.id, w₁, w₂}, boolToZ2 cop⟩
  { params := S.params
    auxs := insert g.id S.auxs
    pairs := S.pairs
    eqs := e_new :: S.eqs
    acyc := rest
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_insert_right.mpr ⟨hg_np, S.hDisjPA⟩
    hPairs := S.hPairs
    hEqs :=
      { hlen := by simp [S.hEqs.hlen, Finset.card_insert_of_notMem hg_na]
        hsub := by
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · intro x hx
            simp only [e_new, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.mp hw₁ with hp | ha
              · exact Finset.mem_union_left _ hp
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
            · rcases Finset.mem_union.mp hw₂ with hp | ha
              · exact Finset.mem_union_left _ hp
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
          · intro x hx
            rcases Finset.mem_union.mp (S.hEqs.hsub e hmem hx) with hp | ha
            · exact Finset.mem_union_left _ hp
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
        hwt := by
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          · exact S.hEqs.hwt e hmem
        hFair := by
          intro val hpar heqs0 w hw
          have hold : ∀ x ∈ S.auxs, val x = 0 :=
            S.hEqs.hFair val hpar (fun e he => heqs0 e (List.mem_cons_of_mem _ he))
          have hzero_old : ∀ x ∈ S.params ∪ S.auxs, val x = 0 := fun x hx =>
            (Finset.mem_union.mp hx).elim (hpar x) (hold x)
          rcases Finset.mem_insert.mp hw with rfl | hmem
          · have he0 := heqs0 e_new List.mem_cons_self
            have hg_ne1 : g.id ≠ w₁ := fun h => hg_ni (h ▸ hw₁)
            have hg_ne2 : g.id ≠ w₂ := fun h => hg_ni (h ▸ hw₂)
            have h12 : g.id ∉ ({w₁, w₂} : Finset ℕ) := by simp [hg_ne1, hg_ne2]
            simp only [evalAffEq, e_new, Finset.sum_insert h12,
              Finset.sum_pair hne, hzero_old w₁ hw₁, hzero_old w₂ hw₂, add_zero] at he0
            exact he0
          · exact hold w hmem }
    hAcyc := by
      have h_eq : S.params ∪ insert g.id S.auxs = insert g.id (S.params ∪ S.auxs) := by
        ext x; simp
      rw [h_eq]; exact hv_all.2.2.2
    hOut := by
      intro w hw
      have h_eq : S.params ∪ insert g.id S.auxs = insert g.id (S.params ∪ S.auxs) := by
        ext x; simp
      rw [h_eq]
      have := S.hOut w hw
      rwa [hacyc, acycFinalAvail] at this
    hPhiInj := S.hPhiInj }

theorem applyMoveAff_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (g : AcycGate) (rest : List AcycGate)
    (hacyc : S.acyc = g :: rest) (w₁ w₂ : ℕ) (hgl : g.left = .wire w₁) (hgr : g.right = .wire w₂)
    (hne : w₁ ≠ w₂) (cop : Bool) (hop : ∀ a b, g.op a b = xor cop (xor a b)) :
    let S' := S.applyMoveAff g rest hacyc w₁ w₂ hgl hgr hne cop hop
    S'.Computes f ∧ S'.size = S.size ∧ S'.acyc.length + 1 = S.acyc.length ∧
    S'.activeDim = S.activeDim ∧ S'.pairs = S.pairs ∧ S'.I = S.I := by
  let S' := S.applyMoveAff g rest hacyc w₁ w₂ hgl hgr hne cop hop
  have hv_all : AcycValid (S.params ∪ S.auxs) (g :: rest) := hacyc ▸ S.hAcyc
  have hg_ni : g.id ∉ S.params ∪ S.auxs := hv_all.1
  have hw₁ : w₁ ∈ S.params ∪ S.auxs := hv_all.2.1 w₁ hgl
  have hw₂ : w₂ ∈ S.params ∪ S.auxs := hv_all.2.2.1 w₂ hgr
  have hg_ne1 : g.id ≠ w₁ := fun h => hg_ni (h ▸ hw₁)
  have hg_ne2 : g.id ≠ w₂ := fun h => hg_ni (h ▸ hw₂)
  have h12 : g.id ∉ ({w₁, w₂} : Finset ℕ) := by simp [hg_ne1, hg_ne2]
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    let v0 := solAuxVal S.hDisjPA S.hEqs u
    let gv_z2 : ZMod 2 := boolToZ2 cop + v0 w₁ + v0 w₂
    let v_ext := Function.update v0 g.id gv_z2
    have hv_eq : ∀ w ∈ S'.params ∪ S'.auxs, v_ext w = solAuxVal S'.hDisjPA S'.hEqs u w := by
      refine solAuxVal_unique S'.hDisjPA S'.hEqs u v_ext ?_ ?_
      · intro w hw
        have hwg : w ≠ g.id := fun h => hg_ni (Finset.mem_union_left _ (h ▸ hw))
        simp [v_ext, Function.update_of_ne hwg, v0, solAuxVal_param S.hDisjPA S.hEqs u hw]
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · simp only [evalAffEq, Finset.sum_insert h12, Finset.sum_pair hne, v_ext,
            Function.update_self, Function.update_of_ne hg_ne1.symm, Function.update_of_ne hg_ne2.symm, gv_z2]
          calc (boolToZ2 cop + v0 w₁ + v0 w₂) + (v0 w₁ + v0 w₂)
              = boolToZ2 cop + ((v0 w₁ + v0 w₁) + (v0 w₂ + v0 w₂)) := by abel
            _ = boolToZ2 cop := by simp [z2_add_self]
        · have hcongr : evalAffEq e v_ext = evalAffEq e v0 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne' : x ≠ g.id := fun h => hg_ni (h ▸ S.hEqs.hsub e hmem hx)
            simp [v_ext, Function.update_of_ne hne']
          rw [hcongr]; exact solAuxVal_eq S.hDisjPA S.hEqs u e hmem
    have hcongr_b : ∀ w ∈ insert g.id (S.params ∪ S.auxs),
        z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w) =
          Function.update (fun x => z2ToBool (v0 x)) g.id
            (g.op (evalAWire (fun x => z2ToBool (v0 x)) g.left)
                  (evalAWire (fun x => z2ToBool (v0 x)) g.right)) w := by
      intro w hw
      have hw' : w ∈ S'.params ∪ S'.auxs := by
        rcases Finset.mem_insert.mp hw with rfl | hm
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp hm with hp | ha
          · exact Finset.mem_union_left _ hp
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem ha)
      rw [← hv_eq w hw']
      rcases Finset.mem_insert.mp hw with rfl | hm
      · simp only [v_ext, Function.update_self, gv_z2, hgl, hgr, evalAWire, hop]
        rw [z2ToBool_add, z2ToBool_add, z2ToBool_boolToZ2, Bool.xor_assoc]
      · have hwg : w ≠ g.id := fun h => hg_ni (h ▸ hm)
        simp [v_ext, Function.update_of_ne hwg]
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w)) rest) S.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (v0 w)) S.acyc) S.outWire)
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x =>
        have hx : x ∈ acycFinalAvail (insert g.id (S.params ∪ S.auxs)) rest := by
          have := S.hOut x how; rwa [hacyc, acycFinalAvail] at this
        have := evalAcyc_congr hv_all.2.2.2 hcongr_b x hx
        simpa [hacyc, evalAcyc, evalAWire] using this
  · simp [applyMoveAff, size, hacyc]; omega
  · simp [applyMoveAff, hacyc]
  · unfold I
    congr 1
    ext w
    rw [mem_unpairedUsed_iff, mem_unpairedUsed_iff]
    simp only [applyMoveAff, wireUsed, List.mem_cons, exists_eq_or_imp, hacyc, acycReadSet,
      hgl, hgr, awireSet, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨hwp, hwnp, (hwg | heq) | hrest | hout⟩
      · rcases hwg with rfl | rfl | rfl
        · exact absurd (Finset.mem_union_left _ hwp) hg_ni
        · exact ⟨hwp, hwnp, Or.inr (Or.inl (Or.inl (Or.inl rfl)))⟩
        · exact ⟨hwp, hwnp, Or.inr (Or.inl (Or.inl (Or.inr rfl)))⟩
      · exact ⟨hwp, hwnp, Or.inl heq⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inl (Or.inr hrest))⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩
    · rintro ⟨hwp, hwnp, heq | ((rfl | rfl) | hrest) | hout⟩
      · exact ⟨hwp, hwnp, Or.inl (Or.inr heq)⟩
      · exact ⟨hwp, hwnp, Or.inl (Or.inl (Or.inr (Or.inl rfl)))⟩
      · exact ⟨hwp, hwnp, Or.inl (Or.inl (Or.inr (Or.inr rfl)))⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inl hrest)⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩

/-- Helper to delete a dead gate at list position from `gs` (preserves `AcycValid` & evaluation of all other wires!). -/
def eraseDeadAcyc (targetId : ℕ) : List AcycGate → List AcycGate
  | [] => []
  | g :: rest => if g.id = targetId then rest else g :: eraseDeadAcyc targetId rest

theorem eraseDeadAcyc_spec (avail : Finset ℕ) (targetId : ℕ) (gs : List AcycGate)
    (hv : AcycValid avail gs) (hmem : ∃ g ∈ gs, g.id = targetId)
    (hdead : ∀ g ∈ gs, g.id = targetId → targetId ∉ acycReadSet gs) :
    AcycValid avail (eraseDeadAcyc targetId gs) ∧
    (eraseDeadAcyc targetId gs).length + 1 = gs.length ∧
    acycReadSet (eraseDeadAcyc targetId gs) ⊆ acycReadSet gs ∧
    (∀ w ∈ acycFinalAvail avail gs, w ≠ targetId →
      w ∈ acycFinalAvail avail (eraseDeadAcyc targetId gs)) ∧
    (∀ (val : ℕ → Bool) (w : ℕ), w ≠ targetId →
      evalAcyc val (eraseDeadAcyc targetId gs) w = evalAcyc val gs w) := by
  induction gs generalizing avail with
  | nil => rcases hmem with ⟨g, hg, _⟩; cases hg
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      by_cases heq : g.id = targetId
      · subst heq
        have hnot_rest : g.id ∉ acycReadSet rest := by
          have h := hdead g List.mem_cons_self rfl
          intro hr; exact h (by simp [acycReadSet, hr])
        -- Since g.id is never read in rest, AcycValid avail rest holds!
        have hv_drop : ∀ (a : Finset ℕ) (l : List AcycGate),
            AcycValid (insert g.id a) l → g.id ∉ acycReadSet l →
            AcycValid a l ∧
            (∀ w ∈ acycFinalAvail (insert g.id a) l, w ≠ g.id → w ∈ acycFinalAvail a l) ∧
            (∀ (val : ℕ → Bool) (gv : Bool) (w : ℕ), w ≠ g.id →
              evalAcyc val l w = evalAcyc (Function.update val g.id gv) l w) := by
          intro a l
          induction l generalizing a with
          | nil =>
              intro _ _
              refine ⟨trivial, fun w hw hne => by
                simp only [acycFinalAvail, Finset.mem_insert] at hw
                exact hw.resolve_left hne, fun val gv w hne => by
                simp [evalAcyc, Function.update_of_ne hne]⟩
          | cons h tl ihl =>
              rintro ⟨hni, hl, hr, htl⟩ hnr
              have hnr_l : g.id ∉ awireSet h.left := fun m => hnr (by simp [acycReadSet, m])
              have hnr_r : g.id ∉ awireSet h.right := fun m => hnr (by simp [acycReadSet, m])
              have hnr_tl : g.id ∉ acycReadSet tl := fun m => hnr (by simp [acycReadSet, m])
              have hne_hg : h.id ≠ g.id := fun e => hni (Finset.mem_insert.mpr (Or.inl e))
              have hswap : insert h.id (insert g.id a) = insert g.id (insert h.id a) := Finset.insert_comm _ _ _
              obtain ⟨h1, h2, h3⟩ := ihl (insert h.id a) (hswap ▸ htl) hnr_tl
              refine ⟨⟨fun m => hni (Finset.mem_insert_of_mem m), ?_, ?_, h1⟩, ?_, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp (hl x hx) with rfl | ma
                · exact absurd (by simp [hx, awireSet]) hnr_l
                · exact ma
              · intro x hx
                rcases Finset.mem_insert.mp (hr x hx) with rfl | ma
                · exact absurd (by simp [hx, awireSet]) hnr_r
                · exact ma
              · intro w hw hne
                exact h2 w (by simpa [acycFinalAvail, hswap] using hw) hne
              · intro val gv w hne
                have hl_eq : evalAWire val h.left = evalAWire (Function.update val g.id gv) h.left := by
                  cases hh : h.left with
                  | const _ => rfl
                  | wire lx =>
                      have hne' : lx ≠ g.id := fun e => hnr_l (by simp [hh, awireSet, e])
                      simp [evalAWire, Function.update_of_ne hne']
                have hr_eq : evalAWire val h.right = evalAWire (Function.update val g.id gv) h.right := by
                  cases hh : h.right with
                  | const _ => rfl
                  | wire rx =>
                      have hne' : rx ≠ g.id := fun e => hnr_r (by simp [hh, awireSet, e])
                      simp [evalAWire, Function.update_of_ne hne']
                simp only [evalAcyc, hl_eq, hr_eq]
                rw [h3 _ gv w hne, Function.update_comm hne_hg.symm]
        obtain ⟨hv1, hv2, hv3⟩ := hv_drop avail rest hrest hnot_rest
        refine ⟨by simpa [eraseDeadAcyc] using hv1, by simp [eraseDeadAcyc], ?_, ?_, ?_⟩
        · simp only [eraseDeadAcyc, ite_true]
          intro x hx; simp [acycReadSet, hx]
        · intro w hw hne; simp only [eraseDeadAcyc, ite_true]
          exact hv2 w hw hne
        · intro val w hne; simp only [eraseDeadAcyc, ite_true, evalAcyc]
          exact hv3 val _ w hne
      · have hmem_rest : ∃ g' ∈ rest, g'.id = targetId := by
          rcases hmem with ⟨g', hg', hid⟩
          rcases List.mem_cons.mp hg' with rfl | hr
          · exact absurd hid heq
          · exact ⟨g', hr, hid⟩
        have hdead_rest : ∀ g' ∈ rest, g'.id = targetId → targetId ∉ acycReadSet rest := by
          intro g' hg' hid hr
          exact hdead g' (List.mem_cons_of_mem g hg') hid (by simp [acycReadSet, hr])
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (insert g.id avail) hrest hmem_rest hdead_rest
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [eraseDeadAcyc, heq, ite_false]
          exact ⟨hg_ni, hgl, hgr, h1⟩
        · simp only [eraseDeadAcyc, heq, ite_false, List.length_cons]; omega
        · simp only [eraseDeadAcyc, heq, ite_false, acycReadSet]
          intro x hx
          simp only [Finset.mem_union] at hx ⊢
          rcases hx with hlr | hr
          · exact Or.inl hlr
          · exact Or.inr (h3 hr)
        · intro w hw hne
          simp only [eraseDeadAcyc, heq, ite_false, acycFinalAvail] at hw ⊢
          exact h4 w hw hne
        · intro val w hne
          simp only [eraseDeadAcyc, heq, ite_false, evalAcyc]
          exact h5 _ w hne

/-- **Primitive 3 (`applyD2a`):** Delete a dead non-output gate `g ∈ S.acyc` (`g.id ∉ acycReadSet S.acyc`
and `S.outWire ≠ .wire g.id`), giving `size' = S.size - 1`, `I' ≤ S.I`! -/
def applyD2a {n : ℕ} (S : FairState n) (targetId : ℕ)
    (hmem : ∃ g ∈ S.acyc, g.id = targetId)
    (hdead : targetId ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire targetId) : FairState n :=
  have hsp := eraseDeadAcyc_spec (S.params ∪ S.auxs) targetId S.acyc S.hAcyc hmem (fun _ _ _ => hdead)
  { params := S.params
    auxs := S.auxs
    pairs := S.pairs
    eqs := S.eqs
    acyc := eraseDeadAcyc targetId S.acyc
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := S.hDisjPA
    hPairs := S.hPairs
    hEqs := S.hEqs
    hAcyc := hsp.1
    hOut := by
      intro w hw
      have hne : w ≠ targetId := fun h => hnotout (h ▸ hw)
      exact hsp.2.2.2.1 w (S.hOut w hw) hne
    hPhiInj := S.hPhiInj }

theorem applyD2a_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (targetId : ℕ)
    (hmem : ∃ g ∈ S.acyc, g.id = targetId)
    (hdead : targetId ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire targetId) :
    let S' := S.applyD2a targetId hmem hdead hnotout
    S'.Computes f ∧ S'.size + 1 = S.size ∧ S'.activeDim = S.activeDim ∧
    S'.pairs = S.pairs ∧ S'.I ≤ S.I := by
  let S' := S.applyD2a targetId hmem hdead hnotout
  have hsp := eraseDeadAcyc_spec (S.params ∪ S.auxs) targetId S.acyc S.hAcyc hmem (fun _ _ _ => hdead)
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))
      (eraseDeadAcyc targetId S.acyc)) S.outWire) = _
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire w =>
        have hne : w ≠ targetId := fun h => hnotout (h ▸ how)
        exact hsp.2.2.2.2 _ w hne
  · simp [applyD2a, size]; omega
  · refine Finset.card_le_card fun w hw => ?_
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, heq | hread | hout⟩
    · exact ⟨hwp, hwnp, Or.inl heq⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inl (hsp.2.2.1 hread))⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩

/-- Helper: drop `v ∈ avail` with `v ∉ acycReadSet gs` from `avail` in `AcycValid` and `acycFinalAvail`. -/
theorem acycValid_erase_unused {avail : Finset ℕ} {v : ℕ} {gs : List AcycGate}
    (hv : AcycValid avail gs) (hv_mem : v ∈ avail) (hnot : v ∉ acycReadSet gs) :
    AcycValid (avail.erase v) gs ∧
    (∀ w ∈ acycFinalAvail avail gs, w ≠ v → w ∈ acycFinalAvail (avail.erase v) gs) ∧
    (∀ (val₁ val₂ : ℕ → Bool), (∀ x ∈ avail.erase v, val₁ x = val₂ x) →
      ∀ w ∈ acycFinalAvail avail gs, w ≠ v → evalAcyc val₁ gs w = evalAcyc val₂ gs w) := by
  induction gs generalizing avail with
  | nil =>
      refine ⟨trivial, fun w hw hne => Finset.mem_erase.mpr ⟨hne, hw⟩,
        fun val₁ val₂ h w hw hne => h w (Finset.mem_erase.mpr ⟨hne, hw⟩)⟩
  | cons g rest ih =>
      rcases hv with ⟨hg_ni, hgl, hgr, hrest⟩
      have hnl : v ∉ awireSet g.left := fun m => hnot (by simp [acycReadSet, m])
      have hnr : v ∉ awireSet g.right := fun m => hnot (by simp [acycReadSet, m])
      have hnrest : v ∉ acycReadSet rest := fun m => hnot (by simp [acycReadSet, m])
      have hne_gv : g.id ≠ v := fun h => hg_ni (h ▸ hv_mem)
      have hcomm : (insert g.id avail).erase v = insert g.id (avail.erase v) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]; constructor
        · rintro ⟨hxv, rfl | hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxv, hx⟩
        · rintro (rfl | ⟨hxv, hx⟩)
          · exact ⟨hne_gv, Or.inl rfl⟩
          · exact ⟨hxv, Or.inr hx⟩
      obtain ⟨h1, h2, h3⟩ := ih hrest (Finset.mem_insert_of_mem hv_mem) hnrest
      rw [hcomm] at h1 h2
      refine ⟨⟨fun hm => hg_ni (Finset.mem_of_mem_erase hm), ?_, ?_, h1⟩, ?_, ?_⟩
      · intro x hx
        have hxv : x ≠ v := fun h => hnl (by simp [hx, awireSet, h])
        exact Finset.mem_erase.mpr ⟨hxv, hgl x hx⟩
      · intro x hx
        have hxv : x ≠ v := fun h => hnr (by simp [hx, awireSet, h])
        exact Finset.mem_erase.mpr ⟨hxv, hgr x hx⟩
      · intro w hw hne; exact h2 w hw hne
      · intro val₁ val₂ heq w hw hne
        have hl_eq : evalAWire val₁ g.left = evalAWire val₂ g.left := by
          cases hh : g.left with
          | const _ => rfl
          | wire lx =>
              have hne' : lx ≠ v := fun h => hnl (by simp [hh, awireSet, h])
              exact heq lx (Finset.mem_erase.mpr ⟨hne', hgl lx hh⟩)
        have hr_eq : evalAWire val₁ g.right = evalAWire val₂ g.right := by
          cases hh : g.right with
          | const _ => rfl
          | wire rx =>
              have hne' : rx ≠ v := fun h => hnr (by simp [hh, awireSet, h])
              exact heq rx (Finset.mem_erase.mpr ⟨hne', hgr rx hh⟩)
        simp only [evalAcyc, hl_eq, hr_eq]
        refine h3 _ _ (fun x hx => ?_) w hw hne
        rw [hcomm] at hx
        rcases Finset.mem_insert.mp hx with rfl | hxm
        · simp
        · by_cases hxg : x = g.id
          · subst hxg; simp
          · simp [Function.update_of_ne hxg, heq x hxm]

/-- Helper: exact characterization of membership in `l.eraseIdx i.val`. -/
theorem mem_eraseIdx_imp_mem {α : Type*} {l : List α} {i : ℕ} {x : α}
    (hx : x ∈ l.eraseIdx i) : x ∈ l :=
  List.mem_of_mem_eraseIdx hx

theorem mem_eraseIdx_iff_exists_ne {α : Type*} {l : List α} (i : Fin l.length) {x : α} :
    x ∈ l.eraseIdx i.val ↔ ∃ j : Fin l.length, j ≠ i ∧ l[j] = x := by
  have hlen : (l.eraseIdx i.val).length = l.length - 1 := List.length_eraseIdx_of_lt i.isLt
  constructor
  · intro hx
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_eraseIdx] at hk_eq
    by_cases hki : k < i.val
    · simp only [hki, dite_true] at hk_eq
      exact ⟨⟨k, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), hk_eq⟩
    · simp only [hki, dite_false] at hk_eq
      exact ⟨⟨k + 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), hk_eq⟩
  · rintro ⟨j, hji, rfl⟩
    by_cases hlt : j.val < i.val
    · refine List.mem_iff_getElem.mpr ⟨j.val, by omega, ?_⟩
      rw [List.getElem_eraseIdx]; simp [hlt]
    · have hgt : i.val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hji).symm
      refine List.mem_iff_getElem.mpr ⟨j.val - 1, by omega, ?_⟩
      rw [List.getElem_eraseIdx]
      have hnl : ¬ (j.val - 1 < i.val) := by omega
      simp only [hnl, dite_false]
      have hsub1 : j.val - 1 + 1 = j.val := by omega
      simp [hsub1]

/-- **Primitive 4 (`applyD2b`):** Delete a dead auxiliary variable `v ∈ S.auxs` (`S.outWire ≠ .wire v`,
`v ∉ acycReadSet S.acyc`) that appears ONLY in equation `eqs[i]` (`v ∈ eqs[i].vars`, and
`∀ j ≠ i, v ∉ eqs[j].vars`)! Gives `size' = S.size - 1`, `I' ≤ S.I`! -/
def applyD2b {n : ℕ} (S : FairState n) (v : ℕ) (hv : v ∈ S.auxs)
    (i : Fin S.eqs.length) (hv_in : v ∈ (S.eqs[i]).vars)
    (hv_only : ∀ j : Fin S.eqs.length, j ≠ i → v ∉ (S.eqs[j]).vars)
    (hdead : v ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire v) : FairState n :=
  have hv_np : v ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hv
  have hunion : S.params ∪ S.auxs.erase v = (S.params ∪ S.auxs).erase v := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hp | ⟨hne, ha⟩)
      · exact ⟨fun h => hv_np (h ▸ hp), Or.inl hp⟩
      · exact ⟨hne, Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hne, ha⟩
  have hac := acycValid_erase_unused S.hAcyc (Finset.mem_union_right _ hv) hdead
  have hnot_in_rest : ∀ e ∈ S.eqs.eraseIdx i.val, v ∉ e.vars := by
    intro e he
    obtain ⟨j, hji, rfl⟩ := (mem_eraseIdx_iff_exists_ne i).mp he
    exact hv_only j hji
  { params := S.params
    auxs := S.auxs.erase v
    pairs := S.pairs
    eqs := S.eqs.eraseIdx i.val
    acyc := S.acyc
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_of_subset_right (Finset.erase_subset v S.auxs) S.hDisjPA
    hPairs := S.hPairs
    hEqs :=
      { hlen := by
          rw [List.length_eraseIdx_of_lt i.isLt, S.hEqs.hlen, Finset.card_erase_of_mem hv]
        hsub := by
          intro e he x hx
          have hmem := mem_eraseIdx_imp_mem he
          have hxv : x ≠ v := fun h => hnot_in_rest e he (h ▸ hx)
          rw [hunion]; exact Finset.mem_erase.mpr ⟨hxv, S.hEqs.hsub e hmem hx⟩
        hwt := fun e he => S.hEqs.hwt e (mem_eraseIdx_imp_mem he)
        hFair := by
          intro val hpar heqs0 w hw
          let vval : ZMod 2 := ∑ x ∈ (S.eqs[i]).vars.erase v, val x
          let val' := Function.update val v vval
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            have hne : x ≠ v := fun h => hv_np (h ▸ hx)
            simp [val', Function.update_of_ne hne, hpar x hx]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
            let jf : Fin S.eqs.length := ⟨j, hj⟩
            by_cases hji : jf = i
            · subst hji
              change evalAffEq (S.eqs[jf]) val' = 0
              unfold evalAffEq
              rw [← Finset.add_sum_erase (S.eqs[jf]).vars val' hv_in]
              have hself : val' v = vval := Function.update_self v vval val
              have hcongr : (∑ x ∈ (S.eqs[jf]).vars.erase v, val' x) = vval :=
                Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
              rw [hself, hcongr, z2_add_self]
            · have hmem_er : S.eqs[jf] ∈ S.eqs.eraseIdx i.val :=
                (mem_eraseIdx_iff_exists_ne i).mpr ⟨jf, hji, rfl⟩
              have hnv : v ∉ (S.eqs[jf]).vars := hv_only jf hji
              have hcongr : evalAffEq (S.eqs[jf]) val' = evalAffEq (S.eqs[jf]) val := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hxv : x ≠ v := fun h => hnv (h ▸ hx)
                exact Function.update_of_ne hxv _ _
              change evalAffEq (S.eqs[jf]) val' = 0
              rw [hcongr]; exact heqs0 _ hmem_er
          have h0 := S.hEqs.hFair val' hpar' heqs' w (Finset.mem_of_mem_erase hw)
          have hupd : val' w = val w := Function.update_of_ne (Finset.ne_of_mem_erase hw) vval val
          exact hupd.symm.trans h0 }
    hAcyc := hunion.symm ▸ hac.1
    hOut := by
      intro w hw
      have hne : w ≠ v := fun h => hnotout (h ▸ hw)
      rw [hunion]; exact hac.2.1 w (S.hOut w hw) hne
    hPhiInj := S.hPhiInj }

theorem applyD2b_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (v : ℕ) (hv : v ∈ S.auxs)
    (i : Fin S.eqs.length) (hv_in : v ∈ (S.eqs[i]).vars)
    (hv_only : ∀ j : Fin S.eqs.length, j ≠ i → v ∉ (S.eqs[j]).vars)
    (hdead : v ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire v) :
    let S' := S.applyD2b v hv i hv_in hv_only hdead hnotout
    S'.Computes f ∧ S'.size + 1 = S.size ∧ S'.activeDim = S.activeDim ∧
    S'.pairs = S.pairs ∧ S'.I ≤ S.I := by
  let S' := S.applyD2b v hv i hv_in hv_only hdead hnotout
  have hv_np : v ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hv
  have hunion : S.params ∪ S.auxs.erase v = (S.params ∪ S.auxs).erase v := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hp | ⟨hne, ha⟩)
      · exact ⟨fun h => hv_np (h ▸ hp), Or.inl hp⟩
      · exact ⟨hne, Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hne, ha⟩
  have hac := acycValid_erase_unused S.hAcyc (Finset.mem_union_right _ hv) hdead
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    have hsol_agree : ∀ x ∈ (S.params ∪ S.auxs).erase v,
        solAuxVal S'.hDisjPA S'.hEqs u x = solAuxVal S.hDisjPA S.hEqs u x := by
      have huniq := solAuxVal_unique S'.hDisjPA S'.hEqs u (solAuxVal S.hDisjPA S.hEqs u)
        (fun w hw => solAuxVal_param S.hDisjPA S.hEqs u hw)
        (fun e he => solAuxVal_eq S.hDisjPA S.hEqs u e (mem_eraseIdx_imp_mem he))
      intro x hx
      exact (huniq x (hunion.symm ▸ hx)).symm
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u w))
      S.acyc) S.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))
        S.acyc) S.outWire)
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire w =>
        have hne : w ≠ v := fun h => hnotout (h ▸ how)
        exact hac.2.2 _ _ (fun x hx => by simp [hsol_agree x hx]) w (S.hOut w how) hne
  · simp only [applyD2b, size, List.length_eraseIdx_of_lt i.isLt]
    have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    omega
  · refine Finset.card_le_card fun w hw => ?_
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, ⟨e, he, hwe⟩ | hread | hout⟩
    · exact ⟨hwp, hwnp, Or.inl ⟨e, mem_eraseIdx_imp_mem he, hwe⟩⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inl hread)⟩
    · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩

/-- Helper: substitute wire `v ↦ sv` (`sv` in `src` or constant) directly into an `AcycGate` list
via `simplifyAcyc`, deleting `v` from `avail` (with `src = avail.erase v`)! -/
theorem applySubstWireAcyc {avail : Finset ℕ} {v : ℕ} {sv : SymVal} {gs : List AcycGate}
    (hv : AcycValid avail gs) (hv_mem : v ∈ avail)
    (hsv : ∀ u neg, sv = .lit u neg → u ∈ avail.erase v) :
    let env := Function.update idEnv v sv
    let res := simplifyAcyc env gs
    AcycValid (avail.erase v) res.1 ∧
    res.1.length ≤ gs.length ∧
    EnvMapsTo (acycFinalAvail avail gs) (acycFinalAvail (avail.erase v) res.1) res.2 ∧
    (∀ (valOrig valNew : ℕ → Bool),
      (∀ x ∈ avail.erase v, valOrig x = valNew x) →
      valOrig v = sv.eval valNew →
      ∀ w ∈ acycFinalAvail avail gs,
        evalAcyc valOrig gs w = (res.2 w).eval (evalAcyc valNew res.1)) := by
  intro env res
  have henv : EnvMapsTo avail (avail.erase v) env := by
    intro w hw u neg hwu
    by_cases hwv : w = v
    · subst hwv; simp only [env, Function.update_self] at hwu; exact hsv u neg hwu
    · simp only [env, Function.update_of_ne hwv, idEnv] at hwu
      injection hwu with hu _; subst hu; exact Finset.mem_erase.mpr ⟨hwv, hw⟩
  have hdisj : ∀ g ∈ gs, g.id ∉ avail.erase v :=
    fun g hg hm => acycValid_not_mem_rest_id hv (Finset.mem_of_mem_erase hm) g hg rfl
  have hv_res := simplifyAcyc_valid_and_env avail (avail.erase v) env gs hv henv hdisj
  refine ⟨hv_res.1, simplifyAcyc_length_le env gs, hv_res.2.1, ?_⟩
  intro valOrig valNew hagree hv_eq
  refine simplifyAcyc_sound avail (avail.erase v) env gs valOrig valNew hv henv hdisj ?_
  intro w hw
  by_cases hwv : w = v
  · subst hwv; simp only [env, Function.update_self]; exact hv_eq
  · simp only [env, Function.update_of_ne hwv, idEnv, SymVal.eval, Bool.false_xor]
    exact hagree w (Finset.mem_erase.mpr ⟨hwv, hw⟩)

/-- If `env p = .lit p false` and `p` is read in `gs` (with no gate ID equal to `p`), then
`simplifyAcyc env gs` EITHER deletes at least one gate OR preserves `p ∈ acycReadSet`! -/
theorem simplifyAcyc_keep_preserves_read {env : ℕ → SymVal} {gs : List AcycGate} {p : ℕ}
    (hp_id : env p = .lit p false) (hnot_gid : ∀ g ∈ gs, g.id ≠ p)
    (hread : p ∈ acycReadSet gs) :
    (simplifyAcyc env gs).1.length < gs.length ∨ p ∈ acycReadSet (simplifyAcyc env gs).1 := by
  induction gs generalizing env with
  | nil => simp [acycReadSet] at hread
  | cons g rest ih =>
      have hgp : g.id ≠ p := hnot_gid g List.mem_cons_self
      have hrest_gid : ∀ g' ∈ rest, g'.id ≠ p := fun g' hg' => hnot_gid g' (List.mem_cons_of_mem g hg')
      simp only [simplifyAcyc]
      cases hstep : simplifyOneGate env g with
      | elim sv =>
          left
          have := simplifyAcyc_length_le (Function.update env g.id sv) rest
          simp only [List.length_cons]; omega
      | keep g' =>
          obtain ⟨_, w₁, w₂, neg₁, neg₂, hrl, hrr, _, hgl', hgr', _, _⟩ :=
            simplifyOneGate_keep_spec env g g' hstep
          simp only [acycReadSet, Finset.mem_union] at hread
          rcases hread with (hl | hr) | hrest
          · right
            cases h : g.left with
            | const _ => simp [h, awireSet] at hl
            | wire lx =>
                simp [h, awireSet] at hl; subst hl
                simp [h, resolveAWire, hp_id] at hrl
                rcases hrl with ⟨rfl, _⟩
                simp [acycReadSet, hgl', awireSet]
          · right
            cases h : g.right with
            | const _ => simp [h, awireSet] at hr
            | wire rx =>
                simp [h, awireSet] at hr; subst hr
                simp [h, resolveAWire, hp_id] at hrr
                rcases hrr with ⟨rfl, _⟩
                simp [acycReadSet, hgr', awireSet]
          · have hp' : Function.update env g.id (.lit g.id false) p = .lit p false := by
              rw [Function.update_of_ne hgp.symm, hp_id]
            rcases ih hp' hrest_gid hrest with hlt | hmem
            · left; simp only [List.length_cons]; omega
            · right; simp [acycReadSet, hmem]

/-- Core helper for `applyD3` parameterized explicitly by `otherOpt : Option ℕ` (`none` for
`e₀.vars = {v}`, `some w` for `e₀.vars = {v, w}`). -/
def applyD3Core {n : ℕ} (S : FairState n) (i : Fin S.eqs.length)
    (v : ℕ) (hv_aux : v ∈ S.auxs) (hv_in : v ∈ (S.eqs[i]).vars)
    (otherOpt : Option ℕ)
    (hother : match otherOpt with
      | none => (S.eqs[i]).vars = {v}
      | some w => w ≠ v ∧ (S.eqs[i]).vars = {v, w}) :
    { S' : FairState n //
      (∀ f, S.Computes f → S'.Computes f) ∧
      S'.params = S.params ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.eqs.length + 1 = S.eqs.length ∧ S'.acyc.length ≤ S.acyc.length ∧
      S'.size + 1 ≤ S.size ∧ S'.I ≤ S.I ∧
      (∀ j : Fin S.eqs.length, j ≠ i →
        ∃ e' ∈ S'.eqs,
          e'.vars.card ≤ (S.eqs[j]).vars.card ∧
          (∀ p, p ∉ (S.eqs[i]).vars → (p ∈ e'.vars ↔ p ∈ (S.eqs[j]).vars))) ∧
      (∀ p ∈ S.params, p ∉ (S.eqs[i]).vars → p ∉ acycReadSet S.acyc → S.outWire ≠ .wire p →
        p ∉ acycReadSet S'.acyc ∧ S'.outWire ≠ .wire p) ∧
      (∀ p, p ∉ (S.eqs[i]).vars → ∀ e' ∈ S'.eqs, p ∈ e'.vars →
        ∃ j : Fin S.eqs.length, j ≠ i ∧ p ∈ (S.eqs[j]).vars) ∧
      (∀ p ∈ S.params, p ∈ acycReadSet S.acyc → p ∉ (S.eqs[i]).vars →
        (S'.acyc.length < S.acyc.length ∨ p ∈ acycReadSet S'.acyc)) ∧
      (∀ p, p ∉ (S.eqs[i]).vars →
        (∀ j₁ j₂ : Fin S.eqs.length, p ∈ (S.eqs[j₁]).vars → p ∈ (S.eqs[j₂]).vars → j₁ = j₂) →
        ∀ m₁ m₂ : Fin S'.eqs.length, p ∈ (S'.eqs[m₁]).vars → p ∈ (S'.eqs[m₂]).vars → m₁ = m₂) } := by
  let e₀ := S.eqs[i]
  have he₀_mem : e₀ ∈ S.eqs := List.getElem_mem i.isLt
  have hv_np : v ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hv_aux
  have hunion : S.params ∪ S.auxs.erase v = (S.params ∪ S.auxs).erase v := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hp | ⟨hne, ha⟩)
      · exact ⟨fun h => hv_np (h ▸ hp), Or.inl hp⟩
      · exact ⟨hne, Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hne, ha⟩
  let substEq : AffEq → AffEq :=
    match otherOpt with
    | none => substAffEqConst v e₀.rhs
    | some w => substAffEqLit v w e₀.rhs
  let sv : SymVal :=
    match otherOpt with
    | none => .const (z2ToBool e₀.rhs)
    | some w => .lit w (z2ToBool e₀.rhs)
  have hother_w : ∀ w, otherOpt = some w → w ∈ e₀.vars ∧ w ≠ v ∧ e₀.vars = {v, w} ∧ w ∈ (S.params ∪ S.auxs).erase v := by
    intro w hw; subst hw
    rcases hother with ⟨hwne, hveq⟩
    have hw_in : w ∈ e₀.vars := by change w ∈ (S.eqs[i]).vars; rw [hveq]; simp
    exact ⟨hw_in, hwne, hveq, Finset.mem_erase.mpr ⟨hwne, S.hEqs.hsub e₀ he₀_mem hw_in⟩⟩
  have hsv_maps : ∀ u neg, sv = .lit u neg → u ∈ (S.params ∪ S.auxs).erase v := by
    cases otherOpt with
    | none => intro u neg h; simp [sv] at h
    | some w =>
        intro u neg h; simp only [sv] at h; injection h with hu _; subst hu
        exact (hother_w w rfl).2.2.2
  have hsv_in_e0 : ∀ u neg, sv = .lit u neg → u ∈ e₀.vars := by
    cases otherOpt with
    | none => intro u neg h; simp [sv] at h
    | some w =>
        intro u neg h; simp only [sv] at h; injection h with hu _; subst hu
        exact (hother_w w rfl).1
  let eqs' := (S.eqs.eraseIdx i.val).map substEq
  let env := Function.update idEnv v sv
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_right _ hv_aux) hsv_maps
  let vvalSat (val : ℕ → ZMod 2) : ZMod 2 := Option.elim otherOpt e₀.rhs (fun w => val w + e₀.rhs)
  let vvalHom (val : ℕ → ZMod 2) : ZMod 2 := Option.elim otherOpt 0 val
  have hsubst_sat : ∀ (val : ℕ → ZMod 2),
      evalAffEq e₀ (Function.update val v (vvalSat val)) = e₀.rhs ∧
      (∀ e, evalAffEq (substEq e) val = (substEq e).rhs ↔
        evalAffEq e (Function.update val v (vvalSat val)) = e.rhs) := by
    cases otherOpt with
    | none =>
        intro val
        refine ⟨?_, fun e => substAffEqConst_sat v e₀.rhs e val⟩
        have hv1 : e₀.vars = {v} := hother
        simp [evalAffEq, hv1, vvalSat]
    | some w =>
        intro val
        obtain ⟨_, hwne, hveq, _⟩ := hother_w w rfl
        refine ⟨?_, fun e => substAffEqLit_sat v w e₀.rhs e val hwne⟩
        simp only [evalAffEq, hveq, Finset.sum_pair hwne.symm, Function.update_self,
          Function.update_of_ne hwne, vvalSat, Option.elim_some]
        calc (val w + e₀.rhs) + val w = e₀.rhs + (val w + val w) := by abel
          _ = e₀.rhs := by rw [z2_add_self, add_zero]
  have hsubst_hom : ∀ (val : ℕ → ZMod 2),
      evalAffEq e₀ (Function.update val v (vvalHom val)) = 0 ∧
      (∀ e, evalAffEq (substEq e) val = 0 ↔
        evalAffEq e (Function.update val v (vvalHom val)) = 0) := by
    cases otherOpt with
    | none =>
        intro val
        have hv1 : e₀.vars = {v} := hother
        refine ⟨by simp [evalAffEq, hv1, vvalHom], fun e => ?_⟩
        have h1 := substAffEqConst_eval v 0 e val
        unfold substAffEqConst at h1
        by_cases hve : v ∈ e.vars
        · simp only [hve, ite_true, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq ⟨e.vars.erase v, e.rhs⟩ val := by
            simp [substEq, substAffEqConst, hve, evalAffEq]
          rw [hsame, h1]; rfl
        · simp only [hve, ite_false, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq e val := by
            simp [substEq, substAffEqConst, hve]
          rw [hsame, h1]; rfl
    | some w =>
        intro val
        obtain ⟨_, hwne, hveq, _⟩ := hother_w w rfl
        refine ⟨by simp [evalAffEq, hveq, Finset.sum_pair hwne.symm, Function.update_of_ne hwne, vvalHom, z2_add_self], fun e => ?_⟩
        have h1 := substAffEqLit_eval v w 0 e val hwne
        unfold substAffEqLit at h1
        by_cases hve : v ∈ e.vars
        · simp only [hve, ite_true, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq ⟨symmDiff (e.vars.erase v) {w}, e.rhs⟩ val := by
            simp [substEq, substAffEqLit, hve, evalAffEq]
          rw [hsame, h1]; rfl
        · simp only [hve, ite_false, add_zero] at h1
          have hsame : evalAffEq (substEq e) val = evalAffEq e val := by
            simp [substEq, substAffEqLit, hve]
          rw [hsame, h1]; rfl
  have hsubst_vars : ∀ e ∈ S.eqs, (substEq e).vars ⊆ S.params ∪ S.auxs.erase v := by
    cases otherOpt with
    | none =>
        intro e he x hx; rw [hunion]
        have h1 := substAffEqConst_vars_subset v e₀.rhs e hx
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h1, S.hEqs.hsub e he (Finset.mem_of_mem_erase h1)⟩
    | some w =>
        intro e he x hx; rw [hunion]
        obtain ⟨_, hwne, _, hw_er⟩ := hother_w w rfl
        have h1 := substAffEqLit_vars_subset v w e₀.rhs e hwne hx
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact hw_er
        · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h2, S.hEqs.hsub e he (Finset.mem_of_mem_erase h2)⟩
  have hsubst_card : ∀ e, (substEq e).vars.card ≤ e.vars.card := by
    cases otherOpt with
    | none => exact substAffEqConst_card_le v e₀.rhs
    | some w => exact substAffEqLit_card_le v w e₀.rhs
  let S' : FairState n :=
    { params := S.params
      auxs := S.auxs.erase v
      pairs := S.pairs
      eqs := eqs'
      acyc := acycRes.1
      outWire := out'.1
      outNeg := out'.2
      phiConst := S.phiConst
      phiCol := S.phiCol
      hDisjPA := Finset.disjoint_of_subset_right (Finset.erase_subset v S.auxs) S.hDisjPA
      hPairs := S.hPairs
      hEqs :=
        { hlen := by
            simp only [eqs', List.length_map, List.length_eraseIdx_of_lt i.isLt,
              S.hEqs.hlen, Finset.card_erase_of_mem hv_aux]
          hsub := by
            intro e' he'
            rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
            exact hsubst_vars e (mem_eraseIdx_imp_mem he_er)
          hwt := by
            intro e' he'
            rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
            exact (hsubst_card e).trans (S.hEqs.hwt e (mem_eraseIdx_imp_mem he_er))
          hFair := by
            intro val hpar heqs0 x hx
            let val' := Function.update val v (vvalHom val)
            have hpar' : ∀ y ∈ S.params, val' y = 0 := by
              intro y hy
              have hne : y ≠ v := fun h => hv_np (h ▸ hy)
              simp [val', Function.update_of_ne hne, hpar y hy]
            have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
              intro e he
              obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
              let jf : Fin S.eqs.length := ⟨j, hj⟩
              by_cases hji : jf = i
              · subst hji; exact (hsubst_hom val).1
              · have hmem_er : S.eqs[jf] ∈ S.eqs.eraseIdx i.val :=
                  (mem_eraseIdx_iff_exists_ne i).mpr ⟨jf, hji, rfl⟩
                exact ((hsubst_hom val).2 (S.eqs[jf])).mp
                  (heqs0 _ (List.mem_map.mpr ⟨S.eqs[jf], hmem_er, rfl⟩))
            have h0 := S.hEqs.hFair val' hpar' heqs' x (Finset.mem_of_mem_erase hx)
            have hupd : val' x = val x := Function.update_of_ne (Finset.ne_of_mem_erase hx) (vvalHom val) val
            exact hupd.symm.trans h0 }
      hAcyc := hunion.symm ▸ hac.1
      hOut := by
        intro w hw
        dsimp only [out', mapOutByEnv] at hw
        cases hres : resolveAWire acycRes.2 S.outWire with
        | const b => simp [hres] at hw
        | lit u neg =>
            simp only [hres] at hw
            injection hw with hw; subst hw
            cases how : S.outWire with
            | const b => simp [how, resolveAWire] at hres
            | wire x =>
                simp only [how, resolveAWire] at hres
                rw [hunion]; exact hac.2.2.1 x (S.hOut x how) u neg hres
      hPhiInj := S.hPhiInj }
  refine ⟨S', ?_, rfl, rfl, rfl, ?_, hac.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Computes f
    intro f hcomp u hu
    have hphi_eq : S'.phiMap u = S.phiMap u := rfl
    change S'.eval u = f (z2VecToBool (S'.phiMap u))
    rw [hphi_eq, ← hcomp u hu]
    let valNew := solAuxVal S'.hDisjPA S'.hEqs u
    let valExt := Function.update valNew v (vvalSat valNew)
    have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u x := by
      refine solAuxVal_unique S.hDisjPA S.hEqs u valExt ?_ ?_
      · intro x hx
        have hne : x ≠ v := fun h => hv_np (h ▸ hx)
        simp [valExt, Function.update_of_ne hne, valNew, solAuxVal_param S'.hDisjPA S'.hEqs u hx]
      · intro e he
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        let jf : Fin S.eqs.length := ⟨j, hj⟩
        by_cases hji : jf = i
        · subst hji; exact (hsubst_sat valNew).1
        · have hmem_er : S.eqs[jf] ∈ S.eqs.eraseIdx i.val :=
            (mem_eraseIdx_iff_exists_ne i).mpr ⟨jf, hji, rfl⟩
          exact ((hsubst_sat valNew).2 (S.eqs[jf])).mp
            (solAuxVal_eq S'.hDisjPA S'.hEqs u _ (List.mem_map.mpr ⟨S.eqs[jf], hmem_er, rfl⟩))
    have hagree : ∀ x ∈ (S.params ∪ S.auxs).erase v,
        z2ToBool (solAuxVal S.hDisjPA S.hEqs u x) = z2ToBool (valNew x) := by
      intro x hx
      rw [← hsol_ext x (Finset.mem_of_mem_erase hx)]
      simp [valExt, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hv_bool : z2ToBool (solAuxVal S.hDisjPA S.hEqs u v) = sv.eval (fun x => z2ToBool (valNew x)) := by
      rw [← hsol_ext v (Finset.mem_union_right _ hv_aux)]
      cases otherOpt with
      | none => simp [valExt, vvalSat, sv, SymVal.eval]
      | some w => simp [valExt, vvalSat, sv, SymVal.eval, z2ToBool_add, Bool.xor_comm]
    have hsnd := hac.2.2.2 (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u x))
      (fun x => z2ToBool (valNew x)) hagree hv_bool
    show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) acycRes.1) S'.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u x)) S.acyc) S.outWire)
    change xor (mapOutByEnv acycRes.2 S.outWire S.outNeg).2
      (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) acycRes.1)
        (mapOutByEnv acycRes.2 S.outWire S.outNeg).1) = _
    rw [mapOutByEnv_eval]
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x => exact (hsnd x (S.hOut x how)).symm
  · simp only [S', eqs', List.length_map, List.length_eraseIdx_of_lt i.isLt]
    have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    omega
  · simp only [S', size, eqs', List.length_map, List.length_eraseIdx_of_lt i.isLt]
    have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hle : acycRes.1.length ≤ S.acyc.length := hac.2.1
    omega
  · refine Finset.card_le_card fun w hw => ?_
    rw [mem_unpairedUsed_iff] at hw ⊢
    rcases hw with ⟨hwp, hwnp, hwused⟩
    refine ⟨hwp, hwnp, ?_⟩
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
      cases otherOpt with
      | none =>
          exact Or.inl ⟨e, mem_eraseIdx_imp_mem he_er,
            Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs e hwe')⟩
      | some w₀ =>
          obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
          rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs e hw0_ne hwe') with rfl | h2
          · exact Or.inl ⟨e₀, he₀_mem, hw0_e⟩
          · exact Or.inl ⟨e, mem_eraseIdx_imp_mem he_er, Finset.mem_of_mem_erase h2⟩
    · have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
        (P := fun u => u ∈ S.params → S.wireUsed u) S.hAcyc
        (fun x hx u neg hxu hup => by
          by_cases hxv : x = v
          · subst hxv; simp only [env, Function.update_self] at hxu
            exact Or.inl ⟨e₀, he₀_mem, hsv_in_e0 u neg hxu⟩
          · simp only [env, Function.update_of_ne hxv, idEnv] at hxu
            injection hxu with hu _; subst hu; exact Or.inr (Or.inl hx))
        (fun g hg u neg hgu hup => by
          have hne : g.id ≠ v := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_right _ hv_aux) g hg
          simp only [env, Function.update_of_ne hne, idEnv] at hgu
          injection hgu with hu _; subst hu
          exact absurd (Finset.mem_union_left _ hup)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact h12.1 w hread (Finset.mem_union_left _ hwp) hwp
    · dsimp only [S', out', mapOutByEnv] at hout
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hout
      | lit u neg =>
          simp only [hres] at hout; injection hout with hu; subst hu
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
                  (P := fun u => u ∈ S.params → S.wireUsed u) S.hAcyc
                  (fun y hy u' neg' hyu hup => by
                    by_cases hyv : y = v
                    · subst hyv; simp only [env, Function.update_self] at hyu
                      exact Or.inl ⟨e₀, he₀_mem, hsv_in_e0 u' neg' hyu⟩
                    · simp only [env, Function.update_of_ne hyv, idEnv] at hyu
                      injection hyu with hu' _; subst hu'; exact Or.inr (Or.inl hy))
                  (fun g hg u' neg' hgu hup => by
                    have hne : g.id ≠ v := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_right _ hv_aux) g hg
                    simp only [env, Function.update_of_ne hne, idEnv] at hgu
                    injection hgu with hu' _; subst hu'
                    exact absurd (Finset.mem_union_left _ hup)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact h12.2 x hxr u neg hres (Finset.mem_union_left _ hwp) hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxv : x = v
                · subst hxv; simp only [env, Function.update_self] at hres
                  exact Or.inl ⟨e₀, he₀_mem, hsv_in_e0 u neg hres⟩
                · simp only [env, Function.update_of_ne hxv, idEnv] at hres
                  injection hres with hu _; subst hu; exact Or.inr (Or.inr how)
  · intro j hji
    have hmem_er : S.eqs[j] ∈ S.eqs.eraseIdx i.val := (mem_eraseIdx_iff_exists_ne i).mpr ⟨j, hji, rfl⟩
    refine ⟨substEq (S.eqs[j]), List.mem_map.mpr ⟨S.eqs[j], hmem_er, rfl⟩, hsubst_card _, ?_⟩
    intro p hp_not
    have hp_ne_v : p ≠ v := fun h => hp_not (h ▸ hv_in)
    cases otherOpt with
    | none =>
        simp only [substEq, substAffEqConst]
        split_ifs <;> simp [hp_ne_v]
    | some w₀ =>
        obtain ⟨hw0_e, _, _, _⟩ := hother_w w₀ rfl
        have hp_ne_w : p ≠ w₀ := fun h => hp_not (h ▸ hw0_e)
        simp only [substEq, substAffEqLit]
        split_ifs
        · simp [Finset.mem_symmDiff, hp_ne_v, hp_ne_w]
        · rfl
  · intro p hp_par hp_not hp_nread hp_nout
    have h12 := simplifyAcyc_readSet_subset_of_env
      (avail := S.params ∪ S.auxs) (gs := S.acyc) (env := env)
      (P := fun u => u ≠ p) S.hAcyc
      (fun x hx u neg hxu => by
        by_cases hxv : x = v
        · subst hxv; simp only [env, Function.update_self] at hxu
          intro heq; exact hp_not (heq ▸ hsv_in_e0 u neg hxu)
        · simp only [env, Function.update_of_ne hxv, idEnv] at hxu
          injection hxu with hu _; subst hu; intro heq; exact hp_nread (heq ▸ hx))
      (fun g hg u neg hgu => by
        have hne : g.id ≠ v := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_right _ hv_aux) g hg
        simp only [env, Function.update_of_ne hne, idEnv] at hgu
        injection hgu with hu _; subst hu
        exact acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par) g hg)
    constructor
    · intro hmem; exact h12.1 p hmem (Finset.mem_union_left _ hp_par) rfl
    · intro hout
      dsimp only [S', out', mapOutByEnv] at hout
      cases hres : resolveAWire acycRes.2 S.outWire with
      | const b => simp [hres] at hout
      | lit u neg =>
          simp only [hres] at hout; injection hout with hu
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              rw [hu] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · exact h12.2 x hxr p neg hres (Finset.mem_union_left _ hp_par) rfl
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxv : x = v
                · subst hxv; simp only [env, Function.update_self] at hres
                  exact hp_not (hsv_in_e0 p neg hres)
                · simp only [env, Function.update_of_ne hxv, idEnv] at hres
                  injection hres with hu' _; subst hu'; exact hp_nout how
  · intro p hp_not e' he' hpe'
    rcases List.mem_map.mp he' with ⟨e, he_er, rfl⟩
    obtain ⟨j, hji, rfl⟩ := (mem_eraseIdx_iff_exists_ne i).mp he_er
    have hpe : p ∈ (S.eqs[j]).vars := by
      cases otherOpt with
      | none => exact Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs _ hpe')
      | some w₀ =>
          obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
          rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs _ hw0_ne hpe') with rfl | h2
          · exact absurd hw0_e hp_not
          · exact Finset.mem_of_mem_erase h2
    exact ⟨j, hji, hpe⟩
  · intro p hp_par hp_read hp_not
    have hp_ne_v : p ≠ v := fun h => hp_not (h ▸ hv_in)
    have hp_env : env p = .lit p false := by simp [env, Function.update_of_ne hp_ne_v, idEnv]
    have hp_ngid : ∀ g ∈ S.acyc, g.id ≠ p := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hp_par)
    exact simplifyAcyc_keep_preserves_read hp_env hp_ngid hp_read
  · intro p hp_not huniq m₁ m₂ hm₁ hm₂
    have hpull : ∀ m : Fin S'.eqs.length, p ∈ (S'.eqs[m]).vars →
        ∃ j : Fin S.eqs.length, j.val = (if m.val < i.val then m.val else m.val + 1) ∧ p ∈ (S.eqs[j]).vars := by
      intro m hm
      have hget1 : S'.eqs[m] = substEq ((S.eqs.eraseIdx i.val)[m.val]'(by
          have hlt := m.isLt; simp only [S', eqs', List.length_map] at hlt; exact hlt)) := by
        dsimp only [S', eqs']
        exact List.getElem_map (f := substEq)
      rw [hget1] at hm
      have hlen_er : m.val < (S.eqs.eraseIdx i.val).length := by
        have hlt := m.isLt; simp only [S', eqs', List.length_map] at hlt; exact hlt
      have hget2 := List.getElem_eraseIdx (l := S.eqs) (i := i.val) (j := m.val) hlen_er
      rw [hget2] at hm
      have hj_lt : (if m.val < i.val then m.val else m.val + 1) < S.eqs.length := by
        rw [List.length_eraseIdx_of_lt i.isLt] at hlen_er
        split_ifs <;> omega
      have hpe : p ∈ (S.eqs[if m.val < i.val then m.val else m.val + 1]'hj_lt).vars := by
        split_ifs at hm ⊢ with hlt
        · cases otherOpt with
          | none => exact Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs _ hm)
          | some w₀ =>
              obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
              rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs _ hw0_ne hm) with rfl | h2
              · exact absurd hw0_e hp_not
              · exact Finset.mem_of_mem_erase h2
        · cases otherOpt with
          | none => exact Finset.mem_of_mem_erase (substAffEqConst_vars_subset v e₀.rhs _ hm)
          | some w₀ =>
              obtain ⟨hw0_e, hw0_ne, _, _⟩ := hother_w w₀ rfl
              rcases Finset.mem_insert.mp (substAffEqLit_vars_subset v w₀ e₀.rhs _ hw0_ne hm) with rfl | h2
              · exact absurd hw0_e hp_not
              · exact Finset.mem_of_mem_erase h2
      exact ⟨⟨if m.val < i.val then m.val else m.val + 1, hj_lt⟩, rfl, hpe⟩
    obtain ⟨j₁, hj₁, hp₁⟩ := hpull m₁ hm₁
    obtain ⟨j₂, hj₂, hp₂⟩ := hpull m₂ hm₂
    have heq := huniq j₁ j₂ hp₁ hp₂
    have hval : j₁.val = j₂.val := congrArg Fin.val heq
    rw [hj₁, hj₂] at hval
    apply Fin.ext
    split_ifs at hval <;> omega

/-- **Primitive 5 (`applyD3`):** Eliminate an affine equation `e₀ = S.eqs[i]` of weight `≤ 2`! -/
noncomputable def applyD3 {n : ℕ} (S : FairState n) (i : Fin S.eqs.length)
    (hwt2 : (S.eqs[i]).vars.card ≤ 2) :=
  let he₀_mem : S.eqs[i] ∈ S.eqs := List.getElem_mem i.isLt
  let hex_v := eqsValid_exists_aux_in_eq S.hDisjPA S.hEqs he₀_mem
  let v := Classical.choose hex_v
  let hv_spec : v ∈ S.auxs ∧ v ∈ (S.eqs[i]).vars := Classical.choose_spec hex_v
  letI := Classical.dec ((S.eqs[i]).vars.erase v).Nonempty
  if hne : ((S.eqs[i]).vars.erase v).Nonempty then
    let w := Classical.choose hne
    have hw_mem : w ∈ (S.eqs[i]).vars.erase v := Classical.choose_spec hne
    have hw_ne : w ≠ v := Finset.ne_of_mem_erase hw_mem
    have hveq : (S.eqs[i]).vars = {v, w} := by
      have her_card : ((S.eqs[i]).vars.erase v).card = 1 := by
        have h1 := Finset.card_erase_add_one hv_spec.2
        have hpos := Finset.card_pos.mpr hne
        omega
      have heq_er : (S.eqs[i]).vars.erase v = {w} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw_mem)
          (by rw [Finset.card_singleton, her_card])).symm
      rw [← Finset.insert_erase hv_spec.2, heq_er]
    S.applyD3Core i v hv_spec.1 hv_spec.2 (some w) ⟨hw_ne, hveq⟩
  else
    have hveq : (S.eqs[i]).vars = {v} := by
      have hem : (S.eqs[i]).vars.erase v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [← Finset.insert_erase hv_spec.2, hem]; rfl
    S.applyD3Core i v hv_spec.1 hv_spec.2 none hveq

/-- Count of gates in `gs` that directly read wire `u` (as `left` or `right`). -/
def acycReadCount (u : ℕ) : List AcycGate → ℕ
  | [] => 0
  | g :: rest =>
      (if g.left = .wire u ∨ g.right = .wire u then 1 else 0) + acycReadCount u rest

theorem acycReadCount_pos_iff {u : ℕ} {gs : List AcycGate} :
    0 < acycReadCount u gs ↔ u ∈ acycReadSet gs := by
  induction gs with
  | nil => simp [acycReadCount, acycReadSet]
  | cons g rest ih =>
      simp only [acycReadCount, acycReadSet, Finset.mem_union]
      have hlr : (g.left = .wire u ∨ g.right = .wire u) ↔ (u ∈ awireSet g.left ∨ u ∈ awireSet g.right) := by
        cases g.left <;> cases g.right <;> simp [awireSet, eq_comm]
      by_cases h : g.left = .wire u ∨ g.right = .wire u
      · have hm := hlr.mp h
        simp only [h, ite_true, hm, true_or, iff_true]
        omega
      · have hnr : ¬(u ∈ awireSet g.left ∨ u ∈ awireSet g.right) := fun m => h (hlr.mpr m)
        simp only [h, ite_false, zero_add, hnr, false_or, ih]

/-- Every gate directly reading a wire `u` mapped to `.const _` by `env` is eliminated by
`simplifyAcyc`, assuming no gate in `gs` redefines `u` (`∀ g ∈ gs, g.id ≠ u`). -/
theorem simplifyAcyc_elim_ge_readCount (env : ℕ → SymVal) (gs : List AcycGate) (u : ℕ) (b : Bool)
    (hu : env u = .const b) (hng : ∀ g ∈ gs, g.id ≠ u) :
    acycReadCount u gs + (simplifyAcyc env gs).1.length ≤ gs.length := by
  induction gs generalizing env with
  | nil => simp [acycReadCount, simplifyAcyc]
  | cons g rest ih =>
      have hgu : g.id ≠ u := hng g List.mem_cons_self
      have hrest : ∀ g' ∈ rest, g'.id ≠ u := fun g' hg' => hng g' (List.mem_cons_of_mem g hg')
      simp only [acycReadCount, simplifyAcyc]
      by_cases hr : g.left = .wire u ∨ g.right = .wire u
      · have helim : ∃ sv, simplifyOneGate env g = .elim sv := by
          rcases hr with hl | hr'
          · have hl' : resolveAWire env g.left = .const b := by rw [hl, resolveAWire, hu]
            unfold simplifyOneGate; rw [hl']
            cases resolveAWire env g.right <;> exact ⟨_, rfl⟩
          · have hr'' : resolveAWire env g.right = .const b := by rw [hr', resolveAWire, hu]
            unfold simplifyOneGate; rw [hr'']
            cases resolveAWire env g.left <;> exact ⟨_, rfl⟩
        rcases helim with ⟨sv, hstep⟩
        rw [hstep]
        dsimp only
        have hu' : Function.update env g.id sv u = .const b := by
          rw [Function.update_of_ne hgu.symm, hu]
        have hih := ih (Function.update env g.id sv) hu' hrest
        simp only [hr, ite_true, List.length_cons]
        omega
      · simp only [hr, ite_false, zero_add, List.length_cons]
        cases hstep : simplifyOneGate env g with
        | elim sv =>
            dsimp only
            have hu' : Function.update env g.id sv u = .const b := by
              rw [Function.update_of_ne hgu.symm, hu]
            have hih := ih (Function.update env g.id sv) hu' hrest
            omega
        | keep g' =>
            dsimp only
            have hu' : Function.update env g.id (.lit g.id false) u = .const b := by
              rw [Function.update_of_ne hgu.symm, hu]
            have hih := ih (Function.update env g.id (.lit g.id false)) hu' hrest
            simp only [List.length_cons]
            omega

theorem mem_pairedSet_r_of_mem {ps : List PairEntry} {pr : PairEntry} (h : pr ∈ ps) :
    pr.r ∈ pairedSet ps := by
  induction ps with
  | nil => cases h
  | cons hd tl ih =>
      rcases List.mem_cons.mp h with rfl | htl
      · simp [pairedSet]
      · simp [pairedSet, ih htl]

theorem pairedSet_eraseIdx_subset (ps : List PairEntry) (k : ℕ) :
    pairedSet (ps.eraseIdx k) ⊆ pairedSet ps := by
  induction ps generalizing k with
  | nil => simp [pairedSet]
  | cons hd tl ih =>
      cases k with
      | zero =>
          intro w hw
          simp only [List.eraseIdx_zero, List.tail_cons] at hw
          simp [pairedSet, hw]
      | succ k' =>
          intro w hw
          simp only [List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert] at hw ⊢
          rcases hw with rfl | rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (ih k' hm))

/-- If `solCoeff q u = 1` (`u ∈ params`, `q ∈ auxs`), then `u` MUST appear in at least one `e ∈ eqs`! -/
theorem exists_eq_of_solCoeff_eq_one {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {u q : ℕ} (hu : u ∈ params) (hq : q ∈ auxs)
    (h1 : solCoeff hdisj heq q u = 1) :
    ∃ e ∈ eqs, u ∈ e.vars := by
  by_contra hnone
  push Not at hnone
  let v0 := solAuxVal hdisj heq (fun _ => 0)
  let v1 := Function.update v0 u 1
  have hv1_eq : ∀ w ∈ params ∪ auxs, v1 w = solAuxVal hdisj heq (fun x => if x = u then 1 else 0) w := by
    refine solAuxVal_unique hdisj heq (fun x => if x = u then 1 else 0) v1 ?_ ?_
    · intro w hw
      by_cases hwu : w = u
      · subst hwu; simp [v1]
      · simp [v1, v0, solAuxVal_param hdisj heq _ hw, hwu]
    · intro e he
      have hcongr : evalAffEq e v1 = evalAffEq e v0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxu : x ≠ u := fun h => hnone e he (h ▸ hx)
        simp [v1, Function.update_of_ne hxu]
      rw [hcongr]; exact solAuxVal_eq hdisj heq (fun _ => 0) e he
  have hqu : q ≠ u := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hq)
  have hq_same : solAuxVal hdisj heq (fun x => if x = u then 1 else 0) q = solConst hdisj heq q := by
    rw [← hv1_eq q (Finset.mem_union_right _ hq)]
    simp [v1, Function.update_of_ne hqu, v0, solConst]
  unfold solCoeff at h1
  rw [hq_same, z2_add_self] at h1
  exact zero_ne_one h1

/-- **Primitive 6 (`applyAR`):** Affine Reparametrization swapping unpaired `u ∈ S.params` with
`q ∈ S.auxs` whenever `solCoeff q u = 1`! Leaves `eqs`, `acyc`, `pairs`, `outWire`, `outNeg`,
`size`, `activeDim` IDENTICAL and preserves `Computes f` and `S'.I ≤ S.I`! -/
noncomputable def applyAR {n : ℕ} (S : FairState n) (u q : ℕ)
    (hu : u ∈ S.params) (hu_np : u ∉ pairedSet S.pairs)
    (hq : q ∈ S.auxs) (hcoeff : solCoeff S.hDisjPA S.hEqs q u = 1) : FairState n :=
  have hu_na : u ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hu
  have hq_np : q ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hq
  have hqu : q ≠ u := fun h => hq_np (h ▸ hu)
  have hunion : insert q (S.params.erase u) ∪ insert u (S.auxs.erase q) = S.params ∪ S.auxs := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨_, hp⟩) | (rfl | ⟨_, ha⟩))
      · exact Or.inr hq
      · exact Or.inl hp
      · exact Or.inl hu
      · exact Or.inr ha
    · rintro (hp | ha)
      · by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · exact Or.inl (Or.inr ⟨hxu, hp⟩)
      · by_cases hxq : x = q
        · exact Or.inl (Or.inl hxq)
        · exact Or.inr (Or.inr ⟨hxq, ha⟩)
  let c_q := solConst S.hDisjPA S.hEqs q
  let α : ℕ → ZMod 2 := fun w => solCoeff S.hDisjPA S.hEqs q w
  { params := insert q (S.params.erase u)
    auxs := insert u (S.auxs.erase q)
    pairs := S.pairs
    eqs := S.eqs
    acyc := S.acyc
    outWire := S.outWire
    outNeg := S.outNeg
    phiConst := S.phiConst + c_q • S.phiCol u
    phiCol := fun w => if w = q then S.phiCol u else S.phiCol w + α w • S.phiCol u
    hDisjPA := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_erase] at hx1 hx2
      rcases hx1 with rfl | ⟨hxu, hxp⟩
      · rcases hx2 with hqu' | ⟨hqq, _⟩
        · exact hqu hqu'
        · exact hqq rfl
      · rcases hx2 with rfl | ⟨_, hxa⟩
        · exact hxu rfl
        · exact Finset.disjoint_left.mp S.hDisjPA hxp hxa
    hPairs := pairsValid_mono (Finset.subset_insert q _) (pairsValid_erase S.hPairs hu_np)
    hEqs :=
      { hlen := by
          have hu_ni : u ∉ S.auxs.erase q := fun h => hu_na (Finset.mem_of_mem_erase h)
          rw [S.hEqs.hlen, Finset.card_insert_of_notMem hu_ni, Finset.card_erase_add_one hq]
        hsub := fun e he => by rw [hunion]; exact S.hEqs.hsub e he
        hwt := S.hEqs.hwt
        hFair := by
          intro val hpar' heqs0 w hw
          have hhom := solAuxVal_hom S.hDisjPA S.hEqs val heqs0
          have hq_val : val q = ∑ p ∈ S.params, val p * α p := hhom q (Finset.mem_union_right _ hq)
          have hq0 : val q = 0 := hpar' q (Finset.mem_insert_self _ _)
          have hsum_er : (∑ p ∈ S.params.erase u, val p * α p) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            rw [hpar' p (Finset.mem_insert_of_mem hp), zero_mul]
          rw [← Finset.add_sum_erase S.params (fun p => val p * α p) hu, hsum_er, add_zero] at hq_val
          simp only [α, hcoeff, mul_one] at hq_val
          have hu0 : val u = 0 := hq_val.symm.trans hq0
          have hpar_old : ∀ p ∈ S.params, val p = 0 := by
            intro p hp
            by_cases hpu : p = u
            · exact hpu ▸ hu0
            · exact hpar' p (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpu, hp⟩))
          rcases Finset.mem_insert.mp hw with rfl | hwa
          · exact hu0
          · exact S.hEqs.hFair val hpar_old heqs0 w (Finset.mem_of_mem_erase hwa) }
    hAcyc := hunion.symm ▸ S.hAcyc
    hOut := fun w hw => hunion.symm ▸ S.hOut w hw
    hPhiInj := by
      intro u' hsum w hw
      have hq_ni : q ∉ S.params.erase u := fun h => hq_np (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hq_ni] at hsum
      simp only [ite_true] at hsum
      have hrest_eq : (∑ x ∈ S.params.erase u, u' x • (if x = q then S.phiCol u else S.phiCol x + α x • S.phiCol u)) =
          (∑ x ∈ S.params.erase u, u' x • S.phiCol x) +
          (∑ x ∈ S.params.erase u, (u' x * α x) • S.phiCol u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxq : x ≠ q := fun h => hq_ni (h ▸ hx)
        simp only [hxq, ite_false, smul_add, mul_smul]
      rw [hrest_eq, ← Finset.sum_smul] at hsum
      let u_val : ZMod 2 := u' q + ∑ x ∈ S.params.erase u, u' x * α x
      let u_old : ℕ → ZMod 2 := Function.update u' u u_val
      have hsum_old : (∑ x ∈ S.params, u_old x • S.phiCol x) = 0 := by
        rw [← Finset.add_sum_erase S.params (fun x => u_old x • S.phiCol x) hu]
        have hu_self : u_old u = u_val := Function.update_self u u_val u'
        rw [hu_self]
        have hcongr : (∑ x ∈ S.params.erase u, u_old x • S.phiCol x) =
            ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
          Finset.sum_congr rfl fun x hx => by simp [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hcongr]
        calc u_val • S.phiCol u + ∑ x ∈ S.params.erase u, u' x • S.phiCol x
            = u' q • S.phiCol u + ((∑ x ∈ S.params.erase u, u' x • S.phiCol x) +
                (∑ x ∈ S.params.erase u, u' x * α x) • S.phiCol u) := by
                  simp only [u_val, add_smul]; abel
          _ = 0 := hsum
      have hzero := S.hPhiInj u_old hsum_old
      have hzero_er : ∀ x ∈ S.params.erase u, u' x = 0 := by
        intro x hx
        have h1 := hzero x (Finset.mem_of_mem_erase hx)
        simpa [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hx)] using h1
      rcases Finset.mem_insert.mp hw with rfl | hwer
      · have hu0 := hzero u hu
        simp only [u_old, Function.update_self, u_val] at hu0
        have hs0 : (∑ x ∈ S.params.erase u, u' x * α x) = 0 :=
          Finset.sum_eq_zero fun x hx => by rw [hzero_er x hx, zero_mul]
        simpa [hs0] using hu0
      · exact hzero_er w hwer }

theorem applyAR_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (u q : ℕ)
    (hu : u ∈ S.params) (hu_np : u ∉ pairedSet S.pairs)
    (hq : q ∈ S.auxs) (hcoeff : solCoeff S.hDisjPA S.hEqs q u = 1) :
    let S' := S.applyAR u q hu hu_np hq hcoeff
    S'.Computes f ∧ S'.size = S.size ∧ S'.pairs = S.pairs ∧
    S'.eqs = S.eqs ∧ S'.acyc = S.acyc ∧ S'.outWire = S.outWire ∧
    S'.params.card = S.params.card ∧ S'.activeDim = S.activeDim ∧ S'.I ≤ S.I := by
  let S' := S.applyAR u q hu hu_np hq hcoeff
  have hq_np : q ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hq
  have hq_ni : q ∉ S.params.erase u := fun h => hq_np (Finset.mem_of_mem_erase h)
  have hcard : S'.params.card = S.params.card := by
    change (insert q (S.params.erase u)).card = S.params.card
    rw [Finset.card_insert_of_notMem hq_ni, Finset.card_erase_add_one hu]
  have hused_u : S.wireUsed u := Or.inl (exists_eq_of_solCoeff_eq_one S.hDisjPA S.hEqs hu hq hcoeff)
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, hcard, by unfold activeDim; rw [hcard]; rfl, ?_⟩
  · -- Computes f
    intro u' hu'
    let c_q := solConst S.hDisjPA S.hEqs q
    let α : ℕ → ZMod 2 := fun w => solCoeff S.hDisjPA S.hEqs q w
    let u_val : ZMod 2 := c_q + u' q + ∑ x ∈ S.params.erase u, u' x * α x
    let u_old : ℕ → ZMod 2 := Function.update u' u u_val
    have hu_old_pair : inPairZeroSet S.pairs u_old := by
      intro pr hpr
      have hpr_p_ne : pr.p ≠ u := fun h => hu_np (h ▸ mem_pairedSet_of_mem hpr)
      have hpr_r_ne : pr.r ≠ u := fun h => hu_np (h ▸ mem_pairedSet_r_of_mem hpr)
      simp only [u_old, Function.update_of_ne hpr_p_ne, Function.update_of_ne hpr_r_ne]
      exact hu' pr hpr
    have hphi_eq : S'.phiMap u' = S.phiMap u_old := by
      unfold phiMap
      dsimp only [S', applyAR]
      rw [Finset.sum_insert hq_ni]
      simp only [ite_true]
      have hrest_eq : (∑ x ∈ S.params.erase u, u' x • (if x = q then S.phiCol u else S.phiCol x + α x • S.phiCol u)) =
          (∑ x ∈ S.params.erase u, u' x • S.phiCol x) +
          (∑ x ∈ S.params.erase u, u' x * α x) • S.phiCol u := by
        rw [Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxq : x ≠ q := fun h => hq_ni (h ▸ hx)
        simp only [hxq, ite_false, smul_add, mul_smul]
      rw [hrest_eq]
      rw [← Finset.add_sum_erase S.params (fun x => u_old x • S.phiCol x) hu]
      have hu_self : u_old u = u_val := Function.update_self u u_val u'
      rw [hu_self]
      have hcongr : (∑ x ∈ S.params.erase u, u_old x • S.phiCol x) =
          ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
        Finset.sum_congr rfl fun x hx => by simp [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hcongr]
      simp only [u_val, add_smul]
      abel
    have hsol_eq : ∀ w ∈ S'.params ∪ S'.auxs,
        solAuxVal S.hDisjPA S.hEqs u_old w = solAuxVal S'.hDisjPA S'.hEqs u' w := by
      refine solAuxVal_unique S'.hDisjPA S'.hEqs u' (solAuxVal S.hDisjPA S.hEqs u_old) ?_ ?_
      · intro w hw
        rcases Finset.mem_insert.mp hw with hwq | hwer
        · rw [hwq]
          rw [solAuxVal_affine S.hDisjPA S.hEqs u_old q (Finset.mem_union_right _ hq)]
          change c_q + ∑ p ∈ S.params, u_old p * α p = u' q
          rw [← Finset.add_sum_erase S.params (fun p => u_old p * α p) hu]
          have hu_self : u_old u = u_val := Function.update_self u u_val u'
          rw [hu_self]
          simp only [α, hcoeff, mul_one]
          have hcongr : (∑ p ∈ S.params.erase u, u_old p * α p) =
              ∑ p ∈ S.params.erase u, u' p * α p :=
            Finset.sum_congr rfl fun p hp => by simp [u_old, Function.update_of_ne (Finset.ne_of_mem_erase hp)]
          rw [hcongr]
          simp only [u_val]
          calc c_q + (c_q + u' q + ∑ p ∈ S.params.erase u, u' p * α p + ∑ p ∈ S.params.erase u, u' p * α p)
              = u' q + ((c_q + c_q) + ((∑ p ∈ S.params.erase u, u' p * α p) +
                  ∑ p ∈ S.params.erase u, u' p * α p)) := by abel
            _ = u' q := by simp [z2_add_self]
        · rw [solAuxVal_param S.hDisjPA S.hEqs u_old (Finset.mem_of_mem_erase hwer)]
          exact Function.update_of_ne (Finset.ne_of_mem_erase hwer) _ _
      · exact solAuxVal_eq S.hDisjPA S.hEqs u_old
    rw [hphi_eq, ← hcomp u_old hu_old_pair]
    show xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S'.hDisjPA S'.hEqs u' w)) S.acyc) S.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_old w)) S.acyc) S.outWire)
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x =>
        exact (evalAcyc_congr S'.hAcyc (fun w hw => by rw [hsol_eq w hw]) x (S'.hOut x how)).symm
  · -- S'.I ≤ S.I
    have hsub : S'.unpairedUsed ⊆ insert q (S.unpairedUsed.erase u) := by
      intro w hw
      rw [mem_unpairedUsed_iff] at hw
      rcases hw with ⟨hwp', hwnp, hwused⟩
      change w ∈ insert q (S.params.erase u) at hwp'
      rcases Finset.mem_insert.mp hwp' with rfl | hwer
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hwer, ?_⟩)
        rw [mem_unpairedUsed_iff]
        exact ⟨Finset.mem_of_mem_erase hwer, hwnp, hwused⟩
    have hu_in_I : u ∈ S.unpairedUsed := (mem_unpairedUsed_iff S).mpr ⟨hu, hu_np, hused_u⟩
    calc S'.I = S'.unpairedUsed.card := rfl
      _ ≤ (insert q (S.unpairedUsed.erase u)).card := Finset.card_le_card hsub
      _ ≤ (S.unpairedUsed.erase u).card + 1 := Finset.card_insert_le _ _
      _ = S.unpairedUsed.card := Finset.card_erase_add_one hu_in_I

/-- **Primitive 7 (`applyD4`):** Eliminate an unpaired parameter `u ∈ S.params` (`u ∉ pairedSet S.pairs`,
`S.outWire ≠ .wire u`, `u ∉ acycReadSet S.acyc`) that appears ONLY in equation `S.eqs[i]`!
Composed directly from `applyAR` + `applyD2b` (`size' = S.size - 1`, `I' ≤ S.I`)! -/
noncomputable def applyD4 {n : ℕ} (S : FairState n) (u : ℕ)
    (hu : u ∈ S.params) (hu_np : u ∉ pairedSet S.pairs)
    (i : Fin S.eqs.length) (hu_in : u ∈ (S.eqs[i]).vars)
    (hu_only : ∀ j : Fin S.eqs.length, j ≠ i → u ∉ (S.eqs[j]).vars)
    (hdead : u ∉ acycReadSet S.acyc)
    (hnotout : S.outWire ≠ .wire u) :
    { S' : FairState n //
      (∀ f, S.Computes f → S'.Computes f) ∧
      S'.size + 1 = S.size ∧ S'.pairs = S.pairs ∧ S'.activeDim = S.activeDim ∧
      S'.I ≤ S.I } := by
  have he₀_mem : S.eqs[i] ∈ S.eqs := List.getElem_mem i.isLt
  have huniq : ∀ e ∈ S.eqs, u ∈ e.vars → e = S.eqs[i] := by
    intro e he hue
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    let jf : Fin S.eqs.length := ⟨j, hj⟩
    by_cases hji : jf = i
    · subst hji; rfl
    · exact absurd hue (hu_only jf hji)
  have hex_q := eqsValid_exists_ar_partner_of_unique_eq S.hDisjPA S.hEqs hu he₀_mem hu_in huniq
  let q := Classical.choose hex_q
  have hq_spec : q ∈ S.auxs ∧ solCoeff S.hDisjPA S.hEqs q u = 1 := Classical.choose_spec hex_q
  let S₁ := S.applyAR u q hu hu_np hq_spec.1 hq_spec.2
  have hu_aux1 : u ∈ S₁.auxs := Finset.mem_insert_self _ _
  let S₂ := S₁.applyD2b u hu_aux1 i hu_in hu_only hdead hnotout
  refine ⟨S₂, ?_, ?_, rfl, ?_, ?_⟩
  · intro f hcomp
    have h1 := (S.applyAR_spec hcomp u q hu hu_np hq_spec.1 hq_spec.2).1
    exact (S₁.applyD2b_spec h1 u hu_aux1 i hu_in hu_only hdead hnotout).1
  · have hsz1 : S₁.size = S.size := rfl
    have hsz2 : S₂.size + 1 = S₁.size := by
      change (S.eqs.eraseIdx i.val).length + S.acyc.length + 1 = S.eqs.length + S.acyc.length
      rw [List.length_eraseIdx_of_lt i.isLt]
      have hpos : 0 < S.eqs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
    omega
  · have hq_np : q ∉ S.params := Finset.disjoint_right.mp S.hDisjPA hq_spec.1
    have hq_ni : q ∉ S.params.erase u := fun h => hq_np (Finset.mem_of_mem_erase h)
    change (insert q (S.params.erase u)).card - S.pairs.length = S.params.card - S.pairs.length
    rw [Finset.card_insert_of_notMem hq_ni, Finset.card_erase_add_one hu]
  · -- S₂.I ≤ S₁.I ≤ S.I (directly without Computes f!)
    have h2 : S₂.I ≤ S₁.I := by
      refine Finset.card_le_card fun w hw => ?_
      rw [mem_unpairedUsed_iff] at hw ⊢
      rcases hw with ⟨hwp, hwnp, ⟨e, he, hwe⟩ | hread | hout⟩
      · exact ⟨hwp, hwnp, Or.inl ⟨e, mem_eraseIdx_imp_mem he, hwe⟩⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inl hread)⟩
      · exact ⟨hwp, hwnp, Or.inr (Or.inr hout)⟩
    have h1 : S₁.I ≤ S.I := by
      have hused_u : S.wireUsed u := Or.inl ⟨S.eqs[i], he₀_mem, hu_in⟩
      have hsub : S₁.unpairedUsed ⊆ insert q (S.unpairedUsed.erase u) := by
        intro w hw
        rw [mem_unpairedUsed_iff] at hw
        rcases hw with ⟨hwp', hwnp, hwused⟩
        change w ∈ insert q (S.params.erase u) at hwp'
        rcases Finset.mem_insert.mp hwp' with rfl | hwer
        · exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hwer, ?_⟩)
          rw [mem_unpairedUsed_iff]
          exact ⟨Finset.mem_of_mem_erase hwer, hwnp, hwused⟩
      have hu_in_I : u ∈ S.unpairedUsed := (mem_unpairedUsed_iff S).mpr ⟨hu, hu_np, hused_u⟩
      calc S₁.I ≤ (insert q (S.unpairedUsed.erase u)).card := Finset.card_le_card hsub
        _ ≤ (S.unpairedUsed.erase u).card + 1 := Finset.card_insert_le _ _
        _ = S.unpairedUsed.card := Finset.card_erase_add_one hu_in_I
    exact h2.trans h1

/-- **Unified Constant-Substitution Primitive (`applySubstConst`):**
Simultaneously removes `u ∈ S.params`, fixes `u := c`, updates `pairs` to any valid `pairs'`
whose zero set embeds via `Function.update · u c` into `Z(S.pairs)`, substitutes `u ↦ c` into
`eqs` and simplifies `acyc` via `simplifyAcyc`! Handles BOTH `UF` and `PFConst` in one primitive! -/
def applySubstConst {n : ℕ} (S : FairState n) (u : ℕ) (hu : u ∈ S.params) (c : ZMod 2)
    (pairs' : List PairEntry) (hp' : PairsValid (S.params.erase u) pairs') : FairState n :=
  have hu_na : u ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hu
  have hunion : S.params.erase u ∪ S.auxs = (S.params ∪ S.auxs).erase u := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (⟨hne, hp⟩ | ha)
      · exact ⟨hne, Or.inl hp⟩
      · exact ⟨fun h => hu_na (h ▸ ha), Or.inr ha⟩
    · rintro ⟨hne, hp | ha⟩
      · exact Or.inl ⟨hne, hp⟩
      · exact Or.inr ha
  let env := Function.update idEnv u (.const (z2ToBool c))
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hu)
    (v := u) (sv := .const (z2ToBool c)) (fun _ _ h => by cases h)
  { params := S.params.erase u
    auxs := S.auxs
    pairs := pairs'
    eqs := S.eqs.map (substAffEqConst u c)
    acyc := acycRes.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst + c • S.phiCol u
    phiCol := S.phiCol
    hDisjPA := Finset.disjoint_of_subset_left (Finset.erase_subset u S.params) S.hDisjPA
    hPairs := hp'
    hEqs :=
      { hlen := by simp [S.hEqs.hlen]
        hsub := by
          intro e' he' x hx
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          rw [hunion]
          have h1 := substAffEqConst_vars_subset u c e hx
          exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h1, S.hEqs.hsub e he (Finset.mem_of_mem_erase h1)⟩
        hwt := by
          intro e' he'
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          exact (substAffEqConst_card_le u c e).trans (S.hEqs.hwt e he)
        hFair := by
          intro val hpar heqs0 w hw
          let val' := Function.update val u 0
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            by_cases hxu : x = u
            · subst hxu; simp [val']
            · simp [val', Function.update_of_ne hxu, hpar x (Finset.mem_erase.mpr ⟨hxu, hx⟩)]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            have h1 := substAffEqConst_eval u 0 e val
            unfold substAffEqConst at h1
            have h0 := heqs0 (substAffEqConst u c e) (List.mem_map.mpr ⟨e, he, rfl⟩)
            by_cases hue : u ∈ e.vars
            · simp only [hue, ite_true, add_zero] at h1
              have hsame : evalAffEq (substAffEqConst u c e) val =
                  evalAffEq ⟨e.vars.erase u, e.rhs⟩ val := by
                simp [substAffEqConst, hue, evalAffEq]
              rw [hsame, h1] at h0; exact h0
            · simp only [hue, ite_false, add_zero] at h1
              have hsame : evalAffEq (substAffEqConst u c e) val = evalAffEq e val := by
                simp [substAffEqConst, hue]
              rw [hsame, h1] at h0; exact h0
          have h0 := S.hEqs.hFair val' hpar' heqs' w hw
          have hwu : w ≠ u := fun h => hu_na (h ▸ hw)
          have hupd : val' w = val w := Function.update_of_ne hwu 0 val
          exact hupd.symm.trans h0 }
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
              rw [hunion]; exact hac.2.2.1 y (S.hOut y how) x neg hres
    hPhiInj := by
      intro u' hsum w hw
      let u_ext := Function.update u' u 0
      have hsum_ext : (∑ x ∈ S.params, u_ext x • S.phiCol x) = 0 := by
        rw [← Finset.add_sum_erase S.params (fun x => u_ext x • S.phiCol x) hu]
        have hu0 : u_ext u = 0 := Function.update_self u 0 u'
        rw [hu0, zero_smul, zero_add]
        have hcongr : (∑ x ∈ S.params.erase u, u_ext x • S.phiCol x) =
            ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
          Finset.sum_congr rfl fun x hx => by simp [u_ext, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hcongr]; exact hsum
      have h0 := S.hPhiInj u_ext hsum_ext w (Finset.mem_of_mem_erase hw)
      simpa [u_ext, Function.update_of_ne (Finset.ne_of_mem_erase hw)] using h0 }

theorem applySubstConst_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (u : ℕ) (hu : u ∈ S.params) (c : ZMod 2)
    (pairs' : List PairEntry) (hp' : PairsValid (S.params.erase u) pairs')
    (hpair_emb : ∀ u', inPairZeroSet pairs' u' → inPairZeroSet S.pairs (Function.update u' u c)) :
    let S' := S.applySubstConst u hu c pairs' hp'
    S'.Computes f ∧ S'.eqs.length = S.eqs.length ∧
    acycReadCount u S.acyc + S'.acyc.length ≤ S.acyc.length ∧
    (∀ w ∈ S'.params, S'.wireUsed w → S.wireUsed w) ∧
    (∀ j : Fin S.eqs.length, (S'.eqs[j]'(by simp [S', applySubstConst])).vars.card =
      if u ∈ (S.eqs[j]).vars then (S.eqs[j]).vars.card - 1 else (S.eqs[j]).vars.card) := by
  let S' := S.applySubstConst u hu c pairs' hp'
  have hu_na : u ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hu
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hu)
    (v := u) (sv := .const (z2ToBool c)) (fun _ _ h => by cases h)
  refine ⟨?_, by simp [applySubstConst], ?_, ?_, ?_⟩
  · -- Computes f
    intro u' hu'
    let u_orig := Function.update u' u c
    have hphi : S'.phiMap u' = S.phiMap u_orig := by
      unfold phiMap; dsimp only [S', applySubstConst]
      rw [← Finset.add_sum_erase S.params (fun x => u_orig x • S.phiCol x) hu]
      have huc : u_orig u = c := Function.update_self u c u'
      rw [huc]
      have hcongr : (∑ x ∈ S.params.erase u, u_orig x • S.phiCol x) =
          ∑ x ∈ S.params.erase u, u' x • S.phiCol x :=
        Finset.sum_congr rfl fun x hx => by simp [u_orig, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hcongr]; abel
    rw [hphi, ← hcomp u_orig (hpair_emb u' hu')]
    let valNew := solAuxVal S'.hDisjPA S'.hEqs u'
    let valExt := Function.update valNew u c
    have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u_orig x := by
      refine solAuxVal_unique S.hDisjPA S.hEqs u_orig valExt ?_ ?_
      · intro x hx
        by_cases hxu : x = u
        · subst hxu; simp [valExt, u_orig]
        · simp [valExt, u_orig, Function.update_of_ne hxu, valNew,
            solAuxVal_param S'.hDisjPA S'.hEqs u' (Finset.mem_erase.mpr ⟨hxu, hx⟩)]
      · intro e he
        exact (substAffEqConst_sat u c e valNew).mp
          (solAuxVal_eq S'.hDisjPA S'.hEqs u' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    have hagree : ∀ x ∈ (S.params ∪ S.auxs).erase u,
        z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x) = z2ToBool (valNew x) := by
      intro x hx
      rw [← hsol_ext x (Finset.mem_of_mem_erase hx)]
      simp [valExt, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hu_bool : z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig u) =
        (SymVal.const (z2ToBool c)).eval (fun x => z2ToBool (valNew x)) := by
      rw [← hsol_ext u (Finset.mem_union_left _ hu)]
      simp [valExt, SymVal.eval]
    have hsnd := hac.2.2.2 (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x))
      (fun x => z2ToBool (valNew x)) hagree hu_bool
    show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) S'.acyc) S'.outWire) =
      xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x)) S.acyc) S.outWire)
    change xor (mapOutByEnv (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).2
      (evalAWire (evalAcyc (fun x => z2ToBool (valNew x))
        (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).1)
        (mapOutByEnv (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).1) = _
    rw [mapOutByEnv_eval]
    congr 1
    cases how : S.outWire with
    | const b => rfl
    | wire x => exact (hsnd x (S.hOut x how)).symm
  · -- acycReadCount u S.acyc + S'.acyc.length ≤ S.acyc.length
    exact simplifyAcyc_elim_ge_readCount (Function.update idEnv u (.const (z2ToBool c))) S.acyc
      u (z2ToBool c) (Function.update_self _ _ _)
      (acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu))
  · -- wireUsed monotonicity
    intro w hw hwused
    have hwu : w ≠ u := Finset.ne_of_mem_erase hw
    have hwp : w ∈ S.params := Finset.mem_of_mem_erase hw
    rcases hwused with ⟨e', he', hwe'⟩ | hread | hout
    · rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
      exact Or.inl ⟨e, he, Finset.mem_of_mem_erase (substAffEqConst_vars_subset u c e hwe')⟩
    · have h12 := simplifyAcyc_readSet_subset_of_env
        (avail := S.params ∪ S.auxs) (gs := S.acyc)
        (env := Function.update idEnv u (.const (z2ToBool c)))
        (P := fun x => x ∈ S.params → S.wireUsed x) S.hAcyc
        (fun x hx y neg hxy hyp => by
          by_cases hxu : x = u
          · subst hxu; simp at hxy
          · rw [Function.update_of_ne hxu] at hxy; simp only [idEnv] at hxy
            injection hxy with hy _; subst hy; exact Or.inr (Or.inl hx))
        (fun g hg y neg hgy hyp => by
          have hne : g.id ≠ u := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu) g hg
          rw [Function.update_of_ne hne] at hgy; simp only [idEnv] at hgy
          injection hgy with hy _; subst hy
          exact absurd (Finset.mem_union_left _ hyp)
            (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
      exact h12.1 w hread (Finset.mem_union_left _ hwp) hwp
    · dsimp only [S', applySubstConst, mapOutByEnv] at hout
      cases hres : resolveAWire (simplifyAcyc (Function.update idEnv u (.const (z2ToBool c))) S.acyc).2 S.outWire with
      | const b => simp [hres] at hout
      | lit y neg =>
          simp only [hres] at hout; injection hout with hy; subst y
          cases how : S.outWire with
          | const b => simp [how, resolveAWire] at hres
          | wire x =>
              simp only [how, resolveAWire] at hres
              by_cases hxr : x ∈ acycReadSet S.acyc ∪ (S.acyc.map AcycGate.id).toFinset
              · have h12 := simplifyAcyc_readSet_subset_of_env
                  (avail := S.params ∪ S.auxs) (gs := S.acyc)
                  (env := Function.update idEnv u (.const (z2ToBool c)))
                  (P := fun z => z ∈ S.params → S.wireUsed z) S.hAcyc
                  (fun z hz y' neg' hzy hyp => by
                    by_cases hzu : z = u
                    · subst hzu; simp at hzy
                    · rw [Function.update_of_ne hzu] at hzy; simp only [idEnv] at hzy
                      injection hzy with hy' _; subst hy'; exact Or.inr (Or.inl hz))
                  (fun g hg y' neg' hgy hyp => by
                    have hne : g.id ≠ u := acycValid_not_mem_rest_id S.hAcyc (Finset.mem_union_left _ hu) g hg
                    rw [Function.update_of_ne hne] at hgy; simp only [idEnv] at hgy
                    injection hgy with hy' _; subst hy'
                    exact absurd (Finset.mem_union_left _ hyp)
                      (fun hm => acycValid_not_mem_rest_id S.hAcyc hm g hg rfl))
                exact h12.2 x hxr w neg hres (Finset.mem_union_left _ hwp) hwp
              · have hnot_g : ∀ g ∈ S.acyc, g.id ≠ x := fun g hg heq =>
                  hxr (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, heq⟩)))
                rw [simplifyAcyc_env_unchanged _ S.acyc hnot_g] at hres
                by_cases hxu : x = u
                · subst hxu; simp at hres
                · rw [Function.update_of_ne hxu] at hres; simp only [idEnv] at hres
                  injection hres with hy _; subst hy; exact Or.inr (Or.inr how)
  · intro j
    have hget : (S'.eqs[j]'(by simp [S', applySubstConst])) = substAffEqConst u c (S.eqs[j]) := by
      dsimp only [S', applySubstConst]
      exact List.getElem_map (f := substAffEqConst u c) (l := S.eqs) (i := j.val)
    rw [hget]
    unfold substAffEqConst
    split_ifs with h
    · exact Finset.card_erase_of_mem h
    · rfl

/-- **Primitive 8a (`applyPC`):** Pair Creation `⟨x, a, y, b⟩ :: S.pairs` on two distinct unpaired
parameters `x, y ∈ S.params`! Leaves `eqs, acyc, outWire, outNeg, Φ` identical! -/
def applyPC {n : ℕ} (S : FairState n) (x y : ℕ) (a b : ZMod 2)
    (hx : x ∈ S.params) (hy : y ∈ S.params) (hne : x ≠ y)
    (hx_np : x ∉ pairedSet S.pairs) (hy_np : y ∉ pairedSet S.pairs) : FairState n :=
  { S with
    pairs := ⟨x, a, y, b⟩ :: S.pairs
    hPairs := ⟨hx, hy, hne, hx_np, hy_np, S.hPairs⟩ }

theorem applyPC_spec {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (x y : ℕ) (a b : ZMod 2)
    (hx : x ∈ S.params) (hy : y ∈ S.params) (hne : x ≠ y)
    (hx_np : x ∉ pairedSet S.pairs) (hy_np : y ∉ pairedSet S.pairs) :
    let S' := S.applyPC x y a b hx hy hne hx_np hy_np
    S'.Computes f ∧ S'.size = S.size ∧ S'.pairs.length = S.pairs.length + 1 ∧
    S'.activeDim + 1 = S.activeDim ∧
    S'.unpairedUsed = (S.unpairedUsed.erase x).erase y := by
  let S' := S.applyPC x y a b hx hy hne hx_np hy_np
  have hle_pairs : S.pairs.length + 1 ≤ S.params.card := by
    have := pairs_length_le_params S'.hPairs
    simpa [S', applyPC] using this
  have hwu : ∀ w, S'.wireUsed w ↔ S.wireUsed w := fun _ => Iff.rfl
  refine ⟨fun u hu => hcomp u (fun pr hpr => hu pr (List.mem_cons_of_mem _ hpr)), rfl, rfl, ?_, ?_⟩
  · change S.params.card - (S.pairs.length + 1) + 1 = S.params.card - S.pairs.length
    omega
  · ext w
    simp only [mem_unpairedUsed_iff, Finset.mem_erase, applyPC, pairedSet, Finset.mem_insert,
      not_or]
    tauto

/-- **Primitive 8b (`applyPFXor`):** Remove pair `pr = S.pairs[idx]` and substitute
`pr.p := pr.r + (pr.a + pr.b + 1)` into `eqs`, `acyc`, `outWire`, and `Φ`!
Used in Case 2 (`H ∈ eqs` or `H ∈ acyc` with opposite polarities). -/
def applyPFXor {n : ℕ} (S : FairState n) (idx : Fin S.pairs.length) : FairState n :=
  let pr := S.pairs[idx]
  let c : ZMod 2 := pr.a + pr.b + 1
  have hpr_info : pr.p ∈ S.params ∧ pr.r ∈ S.params ∧ pr.p ≠ pr.r ∧
      pr.p ∉ pairedSet (S.pairs.eraseIdx idx.val) ∧
      PairsValid (S.params.erase pr.p) (S.pairs.eraseIdx idx.val) := by
    have hgen : ∀ (ps : List PairEntry) (k : Fin ps.length), PairsValid S.params ps →
        let q := ps[k]
        q.p ∈ S.params ∧ q.r ∈ S.params ∧ q.p ≠ q.r ∧
        q.p ∉ pairedSet (ps.eraseIdx k.val) ∧
        PairsValid (S.params.erase q.p) (ps.eraseIdx k.val) := by
      intro ps
      induction ps with
      | nil => intro k; exact Fin.elim0 k
      | cons hd tl ih =>
          intro k hpv
          rcases hpv with ⟨hp1, hr1, hne1, hpni, hrni, htl⟩
          cases k using Fin.cases with
          | zero =>
              refine ⟨hp1, hr1, hne1, hpni, pairsValid_erase htl hpni⟩
          | succ k' =>
              obtain ⟨hp2, hr2, hne2, hpni2, hval2⟩ := ih k' htl
              have hq_mem : tl[k'] ∈ tl := List.getElem_mem k'.isLt
              have hqp_in_tl : (tl[k']).p ∈ pairedSet tl := mem_pairedSet_of_mem hq_mem
              have hqp_ne_hdp : (tl[k']).p ≠ hd.p := fun h => hpni (h ▸ hqp_in_tl)
              have hqp_ne_hdr : (tl[k']).p ≠ hd.r := fun h => hrni (h ▸ hqp_in_tl)
              have hsub_ps : pairedSet (tl.eraseIdx k'.val) ⊆ pairedSet tl :=
                pairedSet_eraseIdx_subset tl k'.val
              refine ⟨hp2, hr2, hne2, ?_, ?_⟩
              · simp only [Fin.val_succ, List.eraseIdx_cons_succ, pairedSet, Finset.mem_insert, not_or]
                exact ⟨hqp_ne_hdp, hqp_ne_hdr, hpni2⟩
              · simp only [Fin.val_succ, List.eraseIdx_cons_succ, PairsValid]
                exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hqp_ne_hdp, hp1⟩,
                  Finset.mem_erase.mpr ⟨Ne.symm hqp_ne_hdr, hr1⟩,
                  hne1, fun m => hpni (hsub_ps m), fun m => hrni (hsub_ps m), hval2⟩
    exact hgen S.pairs idx S.hPairs
  have hp_in : pr.p ∈ S.params := hpr_info.1
  have hr_in : pr.r ∈ S.params := hpr_info.2.1
  have hne : pr.r ≠ pr.p := hpr_info.2.2.1.symm
  have hp_na : pr.p ∉ S.auxs := Finset.disjoint_left.mp S.hDisjPA hp_in
  have hunion : S.params.erase pr.p ∪ S.auxs = (S.params ∪ S.auxs).erase pr.p := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (⟨h1, h2⟩ | ha)
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨fun h => hp_na (h ▸ ha), Or.inr ha⟩
    · rintro ⟨h1, hp | ha⟩
      · exact Or.inl ⟨h1, hp⟩
      · exact Or.inr ha
  let env := Function.update idEnv pr.p (.lit pr.r (z2ToBool c))
  let acycRes := simplifyAcyc env S.acyc
  let out' := mapOutByEnv acycRes.2 S.outWire S.outNeg
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hp_in)
    (v := pr.p) (sv := .lit pr.r (z2ToBool c))
    (fun u _ h => by injection h with hu _; subst hu; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hr_in⟩)
  { params := S.params.erase pr.p
    auxs := S.auxs
    pairs := S.pairs.eraseIdx idx.val
    eqs := S.eqs.map (substAffEqLit pr.p pr.r c)
    acyc := acycRes.1
    outWire := out'.1
    outNeg := out'.2
    phiConst := S.phiConst + c • S.phiCol pr.p
    phiCol := Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p)
    hDisjPA := Finset.disjoint_of_subset_left (Finset.erase_subset pr.p S.params) S.hDisjPA
    hPairs := hpr_info.2.2.2.2
    hEqs :=
      { hlen := by simp [S.hEqs.hlen]
        hsub := by
          intro e' he' x hx
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          rw [hunion]
          rcases Finset.mem_insert.mp (substAffEqLit_vars_subset pr.p pr.r c e hne hx) with rfl | h2
          · exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hr_in⟩
          · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h2, S.hEqs.hsub e he (Finset.mem_of_mem_erase h2)⟩
        hwt := by
          intro e' he'
          rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
          exact (substAffEqLit_card_le pr.p pr.r c e).trans (S.hEqs.hwt e he)
        hFair := by
          intro val hpar heqs0 w hw
          let val' := Function.update val pr.p (val pr.r)
          have hr0 : val pr.r = 0 := hpar pr.r (Finset.mem_erase.mpr ⟨hne, hr_in⟩)
          have hpar' : ∀ x ∈ S.params, val' x = 0 := by
            intro x hx
            by_cases hxp : x = pr.p
            · subst hxp; simp [val', hr0]
            · simp [val', Function.update_of_ne hxp, hpar x (Finset.mem_erase.mpr ⟨hxp, hx⟩)]
          have heqs' : ∀ e ∈ S.eqs, evalAffEq e val' = 0 := by
            intro e he
            have h1 := substAffEqLit_eval pr.p pr.r 0 e val hne
            unfold substAffEqLit at h1
            have h0 := heqs0 (substAffEqLit pr.p pr.r c e) (List.mem_map.mpr ⟨e, he, rfl⟩)
            by_cases hpe : pr.p ∈ e.vars
            · simp only [hpe, ite_true, add_zero] at h1
              have hsame : evalAffEq (substAffEqLit pr.p pr.r c e) val =
                  evalAffEq ⟨symmDiff (e.vars.erase pr.p) {pr.r}, e.rhs⟩ val := by
                simp [substAffEqLit, hpe, evalAffEq]
              rw [hsame, h1] at h0; exact h0
            · simp only [hpe, ite_false, add_zero] at h1
              have hsame : evalAffEq (substAffEqLit pr.p pr.r c e) val = evalAffEq e val := by
                simp [substAffEqLit, hpe]
              rw [hsame, h1] at h0; exact h0
          have h0 := S.hEqs.hFair val' hpar' heqs' w hw
          have hwp : w ≠ pr.p := fun h => hp_na (h ▸ hw)
          have hupd : val' w = val w := Function.update_of_ne hwp (val pr.r) val
          exact hupd.symm.trans h0 }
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
              rw [hunion]; exact hac.2.2.1 y (S.hOut y how) x neg hres
    hPhiInj := by
      intro u' hsum w hw
      let u_ext := Function.update u' pr.p (u' pr.r)
      have hr_er : pr.r ∈ S.params.erase pr.p := Finset.mem_erase.mpr ⟨hne, hr_in⟩
      have hsum_ext : (∑ x ∈ S.params, u_ext x • S.phiCol x) = 0 := by
        rw [← Finset.add_sum_erase S.params (fun x => u_ext x • S.phiCol x) hp_in]
        have hup : u_ext pr.p = u' pr.r := Function.update_self pr.p (u' pr.r) u'
        rw [hup]
        rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x) hr_er] at hsum
        rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u_ext x • S.phiCol x) hr_er]
        have hcongr : (∑ x ∈ (S.params.erase pr.p).erase pr.r, u_ext x • S.phiCol x) =
            ∑ x ∈ (S.params.erase pr.p).erase pr.r,
              u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x :=
          Finset.sum_congr rfl fun x hx => by
            have hxr : x ≠ pr.r := Finset.ne_of_mem_erase hx
            have hxp : x ≠ pr.p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
            simp [u_ext, Function.update_of_ne hxp, Function.update_of_ne hxr]
        rw [hcongr]
        simp only [u_ext, Function.update_of_ne hne, Function.update_self, smul_add] at hsum ⊢
        calc u' pr.r • S.phiCol pr.p + (u' pr.r • S.phiCol pr.r +
              ∑ x ∈ (S.params.erase pr.p).erase pr.r,
                u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x)
            = (u' pr.r • S.phiCol pr.r + u' pr.r • S.phiCol pr.p) +
              ∑ x ∈ (S.params.erase pr.p).erase pr.r,
                u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x := by abel
          _ = 0 := hsum
      have h0 := S.hPhiInj u_ext hsum_ext w (Finset.mem_of_mem_erase hw)
      simpa [u_ext, Function.update_of_ne (Finset.ne_of_mem_erase hw)] using h0 }

theorem applyPFXor_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (S : FairState n) (hcomp : S.Computes f) (idx : Fin S.pairs.length) :
    (S.applyPFXor idx).Computes f := by
  let S' := S.applyPFXor idx
  let pr := S.pairs[idx]
  let c : ZMod 2 := pr.a + pr.b + 1
  have hpr_mem : pr ∈ S.pairs := List.getElem_mem idx.isLt
  have hp_in : pr.p ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_of_mem hpr_mem)
  have hr_in : pr.r ∈ S.params := pairedSet_subset_params S.hPairs (mem_pairedSet_r_of_mem hpr_mem)
  have hne : pr.r ≠ pr.p := by
    have hgen : ∀ (ps : List PairEntry), PairsValid S.params ps → ∀ q ∈ ps, q.r ≠ q.p := by
      intro ps; induction ps with
      | nil => intro _ _ h; cases h
      | cons a b ih =>
          rintro ⟨_, _, hne1, _, _, hb⟩ q hq
          rcases List.mem_cons.mp hq with rfl | ht
          · exact hne1.symm
          · exact ih hb q ht
    exact hgen S.pairs S.hPairs pr hpr_mem
  have hr_er : pr.r ∈ S.params.erase pr.p := Finset.mem_erase.mpr ⟨hne, hr_in⟩
  intro u' hu'
  let u_orig := Function.update u' pr.p (u' pr.r + c)
  have hu_orig_pair : inPairZeroSet S.pairs u_orig := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    let jf : Fin S.pairs.length := ⟨j, hj⟩
    by_cases hji : jf = idx
    · subst hji
      change (u_orig pr.p + pr.a) * (u_orig pr.r + pr.b) = 0
      simp only [u_orig, Function.update_self, Function.update_of_ne hne, c]
      have h1 : u' pr.r + (pr.a + pr.b + 1) + pr.a = (u' pr.r + pr.b) + 1 := by
        calc u' pr.r + (pr.a + pr.b + 1) + pr.a = (u' pr.r + pr.b) + 1 + (pr.a + pr.a) := by abel
          _ = (u' pr.r + pr.b) + 1 := by rw [z2_add_self, add_zero]
      rw [h1, mul_comm, z2_mul_add_one]
    · have hmem_er : S.pairs[jf] ∈ S.pairs.eraseIdx idx.val :=
        (mem_eraseIdx_iff_exists_ne idx).mpr ⟨jf, hji, rfl⟩
      have hne_p : (S.pairs[jf]).p ≠ pr.p :=
        Finset.ne_of_mem_erase (pairedSet_subset_params S'.hPairs (mem_pairedSet_of_mem hmem_er))
      have hne_r : (S.pairs[jf]).r ≠ pr.p :=
        Finset.ne_of_mem_erase (pairedSet_subset_params S'.hPairs (mem_pairedSet_r_of_mem hmem_er))
      change (u_orig (S.pairs[jf]).p + (S.pairs[jf]).a) *
        (u_orig (S.pairs[jf]).r + (S.pairs[jf]).b) = 0
      simp only [u_orig, Function.update_of_ne hne_p, Function.update_of_ne hne_r]
      exact hu' (S.pairs[jf]) hmem_er
  have hphi : S'.phiMap u' = S.phiMap u_orig := by
    unfold phiMap; dsimp only [S', applyPFXor]
    rw [← Finset.add_sum_erase S.params (fun x => u_orig x • S.phiCol x) hp_in]
    have hup : u_orig pr.p = u' pr.r + c := Function.update_self pr.p (u' pr.r + c) u'
    rw [hup]
    rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x) hr_er]
    rw [← Finset.add_sum_erase (S.params.erase pr.p) (fun x => u_orig x • S.phiCol x) hr_er]
    have hcongr : (∑ x ∈ (S.params.erase pr.p).erase pr.r, u_orig x • S.phiCol x) =
        ∑ x ∈ (S.params.erase pr.p).erase pr.r,
          u' x • Function.update S.phiCol pr.r (S.phiCol pr.r + S.phiCol pr.p) x :=
      Finset.sum_congr rfl fun x hx => by
        have hxr : x ≠ pr.r := Finset.ne_of_mem_erase hx
        have hxp : x ≠ pr.p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
        simp [u_orig, Function.update_of_ne hxp, Function.update_of_ne hxr]
    rw [hcongr]
    simp only [u_orig, Function.update_of_ne hne, Function.update_self, c, pr, add_smul, smul_add]
    abel
  rw [hphi, ← hcomp u_orig hu_orig_pair]
  let valNew := solAuxVal S'.hDisjPA S'.hEqs u'
  let valExt := Function.update valNew pr.p (valNew pr.r + c)
  have hsol_ext : ∀ x ∈ S.params ∪ S.auxs, valExt x = solAuxVal S.hDisjPA S.hEqs u_orig x := by
    refine solAuxVal_unique S.hDisjPA S.hEqs u_orig valExt ?_ ?_
    · intro x hx
      by_cases hxp : x = pr.p
      · subst hxp
        simp [valExt, u_orig, valNew, solAuxVal_param S'.hDisjPA S'.hEqs u' hr_er]
      · simp [valExt, u_orig, Function.update_of_ne hxp, valNew,
          solAuxVal_param S'.hDisjPA S'.hEqs u' (Finset.mem_erase.mpr ⟨hxp, hx⟩)]
    · intro e he
      exact (substAffEqLit_sat pr.p pr.r c e valNew hne).mp
        (solAuxVal_eq S'.hDisjPA S'.hEqs u' _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hagree : ∀ x ∈ (S.params ∪ S.auxs).erase pr.p,
      z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x) = z2ToBool (valNew x) := by
    intro x hx
    rw [← hsol_ext x (Finset.mem_of_mem_erase hx)]
    simp [valExt, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  have hp_bool : z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig pr.p) =
      (SymVal.lit pr.r (z2ToBool c)).eval (fun x => z2ToBool (valNew x)) := by
    rw [← hsol_ext pr.p (Finset.mem_union_left _ hp_in)]
    simp [valExt, SymVal.eval, z2ToBool_add, Bool.xor_comm]
  have hac := applySubstWireAcyc S.hAcyc (Finset.mem_union_left _ hp_in)
    (v := pr.p) (sv := .lit pr.r (z2ToBool c))
    (fun u _ h => by injection h with hu _; subst hu; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hr_in⟩)
  have hsnd := hac.2.2.2 (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x))
    (fun x => z2ToBool (valNew x)) hagree hp_bool
  show xor S'.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (valNew x)) S'.acyc) S'.outWire) =
    xor S.outNeg (evalAWire (evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs u_orig x)) S.acyc) S.outWire)
  change xor (mapOutByEnv (simplifyAcyc (Function.update idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).2
    (evalAWire (evalAcyc (fun x => z2ToBool (valNew x))
      (simplifyAcyc (Function.update idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).1)
      (mapOutByEnv (simplifyAcyc (Function.update idEnv pr.p (.lit pr.r (z2ToBool c))) S.acyc).2 S.outWire S.outNeg).1) = _
  rw [mapOutByEnv_eval]
  congr 1
  cases how : S.outWire with
  | const b => rfl
  | wire x => exact (hsnd x (S.hOut x how)).symm


end FairState

end B2FourNFloor
