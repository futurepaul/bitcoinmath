module

public import B2FourNFloor.CircuitCore
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Undirected Fair Semi-Circuits, Invertible Affine Systems, and Subspace Extraction (`B2FourNFloor.FairState`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-! ## Section 2: Undirected Fair Semi-Circuits (`FairState n`), Affine Solver, & Subspace Extraction -/

/-! ### 2.1 Polarized Disjoint Pairing Promises `P` & Weight-`≤ 3` Invertible Affine Systems -/

/-- A polarized pairing entry `((p, a), (r, b))` enforcing `(u p + a) * (u r + b) = 0`. -/
structure PairEntry : Type where
  p : ℕ
  a : ZMod 2
  r : ℕ
  b : ZMod 2
deriving DecidableEq

/-- All parameter IDs appearing in a list of pair entries. -/
def pairedSet : List PairEntry → Finset ℕ
  | [] => ∅
  | pr :: rest => insert pr.p (insert pr.r (pairedSet rest))

/-- Disjointness and membership validity of a pairing list inside `params`. -/
def PairsValid (params : Finset ℕ) : List PairEntry → Prop
  | [] => True
  | pr :: rest =>
      pr.p ∈ params ∧ pr.r ∈ params ∧ pr.p ≠ pr.r ∧
      pr.p ∉ pairedSet rest ∧ pr.r ∉ pairedSet rest ∧
      PairsValid params rest

/-- Zero set `Z(P) = { u | ∀ (p,a,r,b) ∈ P, (u p + a) * (u r + b) = 0 }`. -/
def inPairZeroSet (ps : List PairEntry) (u : ℕ → ZMod 2) : Prop :=
  ∀ pr ∈ ps, (u pr.p + pr.a) * (u pr.r + pr.b) = 0

/-- First coordinates `pr.p` of all pairs in `ps` (used for `(m - q)`-dim subspace extraction). -/
def pairFirstSet : List PairEntry → Finset ℕ
  | [] => ∅
  | pr :: rest => insert pr.p (pairFirstSet rest)

theorem pairFirstSet_subset_pairedSet (ps : List PairEntry) :
    pairFirstSet ps ⊆ pairedSet ps := by
  induction ps with
  | nil => exact Finset.Subset.refl _
  | cons pr rest ih =>
      intro w hw
      simp only [pairFirstSet, pairedSet, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (ih hmem))

theorem pairedSet_subset_params {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : pairedSet ps ⊆ params := by
  induction ps with
  | nil => exact Finset.empty_subset _
  | cons pr rest ih =>
      rcases hp with ⟨hp1, hr1, _, _, _, hrest⟩
      intro w hw
      simp only [pairedSet, Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hmem
      · exact hp1
      · exact hr1
      · exact ih hrest hmem

theorem pairFirstSet_card {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : (pairFirstSet ps).card = ps.length := by
  induction ps with
  | nil => rfl
  | cons pr rest ih =>
      rcases hp with ⟨_, _, _, hpni, _, hrest⟩
      have hni : pr.p ∉ pairFirstSet rest := fun h => hpni (pairFirstSet_subset_pairedSet rest h)
      simp [pairFirstSet, Finset.card_insert_of_notMem hni, ih hrest]

theorem pairs_length_le_params {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : ps.length ≤ params.card := by
  rw [← pairFirstSet_card hp]
  exact Finset.card_le_card ((pairFirstSet_subset_pairedSet ps).trans (pairedSet_subset_params hp))

theorem pairedSet_card {params : Finset ℕ} {ps : List PairEntry}
    (hp : PairsValid params ps) : (pairedSet ps).card = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons pr rest ih =>
      rcases hp with ⟨_, _, hne, hpni, hrni, hrest⟩
      have h1 : pr.p ∉ insert pr.r (pairedSet rest) := by
        simp [hne, hpni]
      simp [pairedSet, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hrni,
        ih hrest]
      omega

theorem pairsValid_mono {p₁ p₂ : Finset ℕ} {ps : List PairEntry}
    (hsub : p₁ ⊆ p₂) (hp : PairsValid p₁ ps) : PairsValid p₂ ps := by
  induction ps with
  | nil => trivial
  | cons pr rest ih =>
      rcases hp with ⟨hp1, hr1, hne, h1, h2, hrest⟩
      exact ⟨hsub hp1, hsub hr1, hne, h1, h2, ih hrest⟩

theorem pairsValid_erase {params : Finset ℕ} {ps : List PairEntry} {u : ℕ}
    (hp : PairsValid params ps) (hni : u ∉ pairedSet ps) :
    PairsValid (params.erase u) ps := by
  induction ps with
  | nil => trivial
  | cons pr rest ih =>
      rcases hp with ⟨hp1, hr1, hne, h1, h2, hrest⟩
      simp only [pairedSet, Finset.mem_insert, not_or] at hni
      rcases hni with ⟨hup, hur, hurest⟩
      exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hup, hp1⟩,
        Finset.mem_erase.mpr ⟨Ne.symm hur, hr1⟩, hne, h1, h2, ih hrest hurest⟩

/-- An `𝔽_2`-affine equation `∑_{w ∈ vars} w = rhs` (weight `≤ 3` is enforced by `EqsValid`). -/
structure AffEq : Type where
  vars : Finset ℕ
  rhs : ZMod 2
deriving DecidableEq

def evalAffEq (e : AffEq) (val : ℕ → ZMod 2) : ZMod 2 :=
  ∑ w ∈ e.vars, val w

/-- Fairness & weight-`≤ 3` validity of an affine equation system `eqs` over `(params, auxs)`. -/
structure EqsValid (params auxs : Finset ℕ) (eqs : List AffEq) : Prop where
  hlen : eqs.length = auxs.card
  hsub : ∀ e ∈ eqs, e.vars ⊆ params ∪ auxs
  hwt  : ∀ e ∈ eqs, e.vars.card ≤ 3
  hFair : ∀ val : ℕ → ZMod 2,
    (∀ w ∈ params, val w = 0) →
    (∀ e ∈ eqs, evalAffEq e val = 0) →
    ∀ w ∈ auxs, val w = 0

/-- Homogeneous `ZMod 2`-linear operator `A : (auxs → ZMod 2) →ₗ (Fin eqs.length → ZMod 2)`. -/
def affMatLin (auxs : Finset ℕ) (eqs : List AffEq) :
    (auxs → ZMod 2) →ₗ[ZMod 2] (Fin eqs.length → ZMod 2) where
  toFun v i := ∑ w : auxs, if w.val ∈ (eqs[i]).vars then v w else 0
  map_add' v₁ v₂ := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp

theorem affMatLin_bijective {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) :
    Function.Bijective (affMatLin auxs eqs) := by
  have hinj : Function.Injective (affMatLin auxs eqs) := by
    intro v₁ v₂ h12
    have hdiff : affMatLin auxs eqs (v₁ - v₂) = 0 := by
      rw [map_sub, h12, sub_self]
    let val : ℕ → ZMod 2 := fun w => if hw : w ∈ auxs then (v₁ - v₂) ⟨w, hw⟩ else 0
    have hpar : ∀ w ∈ params, val w = 0 := by
      intro w hw
      have hni : w ∉ auxs := Finset.disjoint_left.mp hdisj hw
      simp [val, hni]
    have heqs0 : ∀ e ∈ eqs, evalAffEq e val = 0 := by
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      have hi := congrFun hdiff i
      simp only [affMatLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hi
      unfold evalAffEq
      have h1 : (∑ w ∈ (eqs.get i).vars, val w) =
          ∑ w ∈ (eqs.get i).vars ∩ auxs, val w := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun w hw hni => ?_
        have hw_na : w ∉ auxs := fun ha => hni (Finset.mem_inter.mpr ⟨hw, ha⟩)
        simp [val, hw_na]
      rw [h1]
      have h2 : (∑ w ∈ (eqs.get i).vars ∩ auxs, val w) =
          ∑ w : auxs, if w.val ∈ (eqs.get i).vars then (v₁ - v₂) w else 0 := by
        have hfeq : auxs.filter (fun w => w ∈ (eqs.get i).vars) = (eqs.get i).vars ∩ auxs := by
          ext w; simp [and_comm]
        rw [← hfeq, Finset.sum_filter]
        rw [Finset.sum_subtype auxs (fun _ => Iff.rfl)
          (fun w => if w ∈ (eqs.get i).vars then val w else 0)]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp [val, w.property]
      rw [h2]
      have h3 : (∑ w : auxs, if w.val ∈ (eqs.get i).vars then (v₁ - v₂) w else 0) =
          ∑ w : auxs, if w.val ∈ (eqs[i]).vars then (v₁ - v₂) w else 0 := rfl
      rw [h3]; exact hi
    have hzero := heq.hFair val hpar heqs0
    funext ⟨w, hw⟩
    have hzw := hzero w hw
    simp only [val, hw, dite_true, Pi.sub_apply] at hzw
    exact sub_eq_zero.mp hzw
  have hcard : Fintype.card (auxs → ZMod 2) = Fintype.card (Fin eqs.length → ZMod 2) := by
    simp [heq.hlen]
  exact (Fintype.bijective_iff_injective_and_card (affMatLin auxs eqs)).mpr ⟨hinj, hcard⟩

/-- Exact unique auxiliary-variable solver given parameter assignment `u : ℕ → ZMod 2`. -/
noncomputable def solAuxVal {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  let E := LinearEquiv.ofBijective (affMatLin auxs eqs) (affMatLin_bijective hdisj heq)
  let rhs : Fin eqs.length → ZMod 2 := fun i =>
    (eqs[i]).rhs + ∑ w ∈ (eqs[i]).vars ∩ params, u w
  fun w => if hw : w ∈ auxs then E.symm rhs ⟨w, hw⟩ else u w

theorem solAuxVal_param {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u : ℕ → ZMod 2) {w : ℕ} (hw : w ∈ params) :
    solAuxVal hdisj heq u w = u w := by
  have hni : w ∉ auxs := Finset.disjoint_left.mp hdisj hw
  simp [solAuxVal, hni]

theorem solAuxVal_eq {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u : ℕ → ZMod 2) :
    ∀ e ∈ eqs, evalAffEq e (solAuxVal hdisj heq u) = e.rhs := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  let E := LinearEquiv.ofBijective (affMatLin auxs eqs) (affMatLin_bijective hdisj heq)
  let rhs : Fin eqs.length → ZMod 2 := fun j =>
    (eqs[j]).rhs + ∑ w ∈ (eqs[j]).vars ∩ params, u w
  have hE := congrFun (E.apply_symm_apply rhs) i
  have hsub := heq.hsub (eqs.get i) (List.get_mem eqs i)
  have hpart : (eqs.get i).vars = ((eqs.get i).vars ∩ params) ∪ ((eqs.get i).vars ∩ auxs) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hw
      rcases Finset.mem_union.mp (hsub hw) with hp | ha
      · exact Or.inl ⟨hw, hp⟩
      · exact Or.inr ⟨hw, ha⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj_i : Disjoint ((eqs.get i).vars ∩ params) ((eqs.get i).vars ∩ auxs) :=
    Finset.disjoint_left.mpr fun w h1 h2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  unfold evalAffEq
  rw [hpart, Finset.sum_union hdisj_i]
  have hp_sum : (∑ w ∈ (eqs.get i).vars ∩ params, solAuxVal hdisj heq u w) =
      ∑ w ∈ (eqs.get i).vars ∩ params, u w :=
    Finset.sum_congr rfl fun w hw => solAuxVal_param hdisj heq u (Finset.mem_inter.mp hw).2
  have ha_sum : (∑ w ∈ (eqs.get i).vars ∩ auxs, solAuxVal hdisj heq u w) = rhs i := by
    have hconv : (∑ w ∈ (eqs.get i).vars ∩ auxs, solAuxVal hdisj heq u w) =
        ∑ w : auxs, if w.val ∈ (eqs[i]).vars then E.symm rhs w else 0 := by
      have hfeq : auxs.filter (fun w => w ∈ (eqs.get i).vars) = (eqs.get i).vars ∩ auxs := by
        ext w; simp [and_comm]
      rw [← hfeq, Finset.sum_filter]
      rw [Finset.sum_subtype auxs (fun _ => Iff.rfl)
        (fun w => if w ∈ (eqs.get i).vars then solAuxVal hdisj heq u w else 0)]
      refine Finset.sum_congr rfl fun w _ => ?_
      change (if w.val ∈ (eqs[i]).vars then solAuxVal hdisj heq u w.val else 0) = _
      unfold solAuxVal
      simp [w.property, E, rhs]
    rw [hconv]
    exact hE
  rw [hp_sum, ha_sum]
  dsimp only [rhs]
  have hget : eqs.get i = eqs[i] := rfl
  rw [hget]
  have htwice : (∑ w ∈ (eqs[i]).vars ∩ params, u w) + (∑ w ∈ (eqs[i]).vars ∩ params, u w) = 0 :=
    z2_add_self _
  calc (∑ w ∈ (eqs[i]).vars ∩ params, u w) + ((eqs[i]).rhs + ∑ w ∈ (eqs[i]).vars ∩ params, u w)
      = (eqs[i]).rhs + ((∑ w ∈ (eqs[i]).vars ∩ params, u w) + ∑ w ∈ (eqs[i]).vars ∩ params, u w) := by
          abel
    _ = (eqs[i]).rhs := by rw [htwice, add_zero]

theorem solAuxVal_unique {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    (u val : ℕ → ZMod 2)
    (hpar : ∀ w ∈ params, val w = u w)
    (heqs : ∀ e ∈ eqs, evalAffEq e val = e.rhs) :
    ∀ w ∈ params ∪ auxs, val w = solAuxVal hdisj heq u w := by
  let diff : ℕ → ZMod 2 := fun w => val w + solAuxVal hdisj heq u w
  have hd_par : ∀ w ∈ params, diff w = 0 := by
    intro w hw; simp [diff, hpar w hw, solAuxVal_param hdisj heq u hw, z2_add_self]
  have hd_eqs : ∀ e ∈ eqs, evalAffEq e diff = 0 := by
    intro e he
    have h1 : evalAffEq e diff = evalAffEq e val + evalAffEq e (solAuxVal hdisj heq u) := by
      simp [evalAffEq, diff, Finset.sum_add_distrib]
    rw [h1, heqs e he, solAuxVal_eq hdisj heq u e he, z2_add_self]
  have hd_aux := heq.hFair diff hd_par hd_eqs
  intro w hw
  rcases Finset.mem_union.mp hw with hp | ha
  · rw [hpar w hp, solAuxVal_param hdisj heq u hp]
  · have h0 := hd_aux w ha
    simp only [diff] at h0
    have := congrArg (· + solAuxVal hdisj heq u w) h0
    simpa [add_assoc, z2_add_self] using this

theorem solAuxVal_congr {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {u₁ u₂ : ℕ → ZMod 2} (hu : ∀ w ∈ params, u₁ w = u₂ w) :
    ∀ w ∈ params ∪ auxs, solAuxVal hdisj heq u₁ w = solAuxVal hdisj heq u₂ w :=
  solAuxVal_unique hdisj heq u₂ (solAuxVal hdisj heq u₁)
    (fun w hw => by rw [solAuxVal_param hdisj heq u₁ hw, hu w hw])
    (solAuxVal_eq hdisj heq u₁)

/-- Constant term `solConst w` and linear coefficient `solCoeff w p` of the unique affine
solution for wire `w ∈ params ∪ auxs` in terms of `params`. -/
noncomputable def solConst {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (w : ℕ) : ZMod 2 :=
  solAuxVal hdisj heq (fun _ => 0) w

noncomputable def solCoeff {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (w p : ℕ) : ZMod 2 :=
  solAuxVal hdisj heq (fun x => if x = p then 1 else 0) w + solConst hdisj heq w

theorem solConst_param {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) {w : ℕ} (hw : w ∈ params) :
    solConst hdisj heq w = 0 :=
  solAuxVal_param hdisj heq (fun _ => 0) hw

theorem solCoeff_param {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) {w : ℕ} (hw : w ∈ params)
    (p : ℕ) :
    solCoeff hdisj heq w p = if w = p then 1 else 0 := by
  simp [solCoeff, solAuxVal_param hdisj heq _ hw, solConst_param hdisj heq hw]

theorem solAuxVal_affine {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (u : ℕ → ZMod 2) :
    ∀ w ∈ params ∪ auxs,
      solAuxVal hdisj heq u w =
        solConst hdisj heq w + ∑ p ∈ params, u p * solCoeff hdisj heq w p := by
  let val : ℕ → ZMod 2 := fun w =>
    solConst hdisj heq w + ∑ p ∈ params, u p * solCoeff hdisj heq w p
  have hpar : ∀ w ∈ params, val w = u w := by
    intro w hw
    simp only [val, solConst_param hdisj heq hw, zero_add]
    have hsum : (∑ p ∈ params, u p * solCoeff hdisj heq w p) =
        ∑ p ∈ params, if p = w then u p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [solCoeff_param hdisj heq hw p]
      by_cases hpw : p = w
      · subst hpw; simp
      · have hwp : w ≠ p := Ne.symm hpw; simp [hpw, hwp]
    rw [hsum, Finset.sum_ite_eq' params w u]
    simp [hw]
  have heqs : ∀ e ∈ eqs, evalAffEq e val = e.rhs := by
    intro e he
    simp only [evalAffEq, val, Finset.sum_add_distrib]
    have h0 : (∑ w ∈ e.vars, solConst hdisj heq w) = e.rhs :=
      solAuxVal_eq hdisj heq (fun _ => 0) e he
    have hlin : (∑ w ∈ e.vars, ∑ p ∈ params, u p * solCoeff hdisj heq w p) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← Finset.mul_sum]
      have hp0 : (∑ w ∈ e.vars, solCoeff hdisj heq w p) = 0 := by
        have hsp : (∑ w ∈ e.vars, solCoeff hdisj heq w p) =
            evalAffEq e (solAuxVal hdisj heq (fun x => if x = p then 1 else 0)) +
              (∑ w ∈ e.vars, solConst hdisj heq w) := by
          simp [evalAffEq, solCoeff, Finset.sum_add_distrib]
        rw [hsp, solAuxVal_eq hdisj heq (fun x => if x = p then 1 else 0) e he, h0, z2_add_self]
      rw [hp0, mul_zero]
    rw [h0, hlin, add_zero]
  intro w hw
  exact (solAuxVal_unique hdisj heq u val hpar heqs w hw).symm

theorem solAuxVal_hom {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs) (val : ℕ → ZMod 2)
    (heqs0 : ∀ e ∈ eqs, evalAffEq e val = 0) :
    ∀ w ∈ params ∪ auxs, val w = ∑ p ∈ params, val p * solCoeff hdisj heq w p := by
  let val' : ℕ → ZMod 2 := fun w => val w + solConst hdisj heq w
  have hpar' : ∀ w ∈ params, val' w = val w := by
    intro w hw; simp [val', solConst_param hdisj heq hw]
  have heqs' : ∀ e ∈ eqs, evalAffEq e val' = e.rhs := by
    intro e he
    have hsp : evalAffEq e val' = evalAffEq e val + evalAffEq e (solAuxVal hdisj heq (fun _ => 0)) := by
      simp [evalAffEq, val', solConst, Finset.sum_add_distrib]
    rw [hsp, heqs0 e he, zero_add, solAuxVal_eq hdisj heq (fun _ => 0) e he]
  have huniq := solAuxVal_unique hdisj heq val val' hpar' heqs'
  intro w hw
  have h1 := huniq w hw
  rw [solAuxVal_affine hdisj heq val w hw] at h1
  simp only [val'] at h1
  have := congrArg (· + solConst hdisj heq w) h1
  have h2 : val w + (solConst hdisj heq w + solConst hdisj heq w) =
      (∑ p ∈ params, val p * solCoeff hdisj heq w p) +
        (solConst hdisj heq w + solConst hdisj heq w) := by
    calc val w + (solConst hdisj heq w + solConst hdisj heq w)
        = (val w + solConst hdisj heq w) + solConst hdisj heq w := by abel
      _ = (solConst hdisj heq w + ∑ p ∈ params, val p * solCoeff hdisj heq w p) +
            solConst hdisj heq w := this
      _ = (∑ p ∈ params, val p * solCoeff hdisj heq w p) +
            (solConst hdisj heq w + solConst hdisj heq w) := by abel
  simpa [z2_add_self] using h2

/-- Every equation in a fair system contains at least one auxiliary variable! -/
theorem eqsValid_exists_aux_in_eq {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {e : AffEq} (he : e ∈ eqs) :
    ∃ v ∈ auxs, v ∈ e.vars := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  have hsurj := (affMatLin_bijective hdisj heq).2
  obtain ⟨v, hv⟩ := hsurj (Pi.single i 1)
  have hi := congrFun hv i
  simp only [affMatLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same] at hi
  by_contra hnone
  push Not at hnone
  have h0 : (∑ w : auxs, if w.val ∈ (eqs[i]).vars then v w else 0) = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    have hni : w.val ∉ (eqs[i]).vars := hnone w.val w.property
    exact ite_eq_right_iff.mpr fun h => absurd h hni
  rw [h0] at hi
  exact zero_ne_one hi

/-- Every auxiliary variable in a fair system appears in at least one equation! -/
theorem eqsValid_exists_eq_of_aux {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {v : ℕ} (hv : v ∈ auxs) :
    ∃ e ∈ eqs, v ∈ e.vars := by
  by_contra hnone
  push Not at hnone
  let val : ℕ → ZMod 2 := fun w => if w = v then 1 else 0
  have hpar : ∀ w ∈ params, val w = 0 := by
    intro w hw
    have hne : w ≠ v := fun h => Finset.disjoint_left.mp hdisj hw (h ▸ hv)
    simp [val, hne]
  have he0 : ∀ e ∈ eqs, evalAffEq e val = 0 := by
    intro e he
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne : w ≠ v := fun h => hnone e he (h ▸ hw)
    simp [val, hne]
  have h0 := heq.hFair val hpar he0 v hv
  simp [val] at h0

/-- If `u ∈ params` appears in ONLY ONE equation `e ∈ eqs`, then there exists `q ∈ auxs`
with `solCoeff q u = 1` (enabling `D4` via `AR(u ↔ q)`!). -/
theorem eqsValid_exists_ar_partner_of_unique_eq {params auxs : Finset ℕ} {eqs : List AffEq}
    (hdisj : Disjoint params auxs) (heq : EqsValid params auxs eqs)
    {u : ℕ} (hu : u ∈ params) {e₀ : AffEq} (he₀ : e₀ ∈ eqs) (hu_in : u ∈ e₀.vars)
    (_huniq_eq : ∀ e ∈ eqs, u ∈ e.vars → e = e₀) :
    ∃ q ∈ auxs, solCoeff hdisj heq q u = 1 := by
  by_contra hnone
  push Not at hnone
  have h0_aux : ∀ q ∈ auxs, solCoeff hdisj heq q u = 0 := by
    intro q hq
    rcases z2_eq_zero_or_one (solCoeff hdisj heq q u) with h0 | h1
    · exact h0
    · exact absurd h1 (hnone q hq)
  let dvec : ℕ → ZMod 2 := fun w => solCoeff hdisj heq w u
  have he_dvec : evalAffEq e₀ dvec = 0 := by
    have hsp : evalAffEq e₀ dvec =
        evalAffEq e₀ (solAuxVal hdisj heq (fun x => if x = u then 1 else 0)) +
          evalAffEq e₀ (solAuxVal hdisj heq (fun _ => 0)) := by
      simp [evalAffEq, dvec, solCoeff, solConst, Finset.sum_add_distrib]
    rw [hsp, solAuxVal_eq hdisj heq _ e₀ he₀, solAuxVal_eq hdisj heq _ e₀ he₀, z2_add_self]
  have he_one : evalAffEq e₀ dvec = 1 := by
    have hsum : (∑ w ∈ e₀.vars, dvec w) = ∑ w ∈ e₀.vars, if w = u then 1 else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases Finset.mem_union.mp (heq.hsub e₀ he₀ hw) with hp | ha
      · exact solCoeff_param hdisj heq hp u
      · have hne : w ≠ u := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ ha)
        simp [dvec, h0_aux w ha, hne]
    unfold evalAffEq
    rw [hsum, Finset.sum_ite_eq' e₀.vars u (fun _ => (1 : ZMod 2))]
    simp [hu_in]
  rw [he_one] at he_dvec
  exact one_ne_zero he_dvec

/-! ### 2.2 Undirected Fair Semi-Circuit State (`FairState n`), Initial Embedding, & Simple-Output Contradiction -/

/-- Undirected fair semi-circuit state `(params, auxs, pairs, eqs, acyc, out, Φ)` computing a
Boolean function `f : (Fin n → Bool) → Bool` on `Z(pairs)`. -/
structure FairState (n : ℕ) : Type where
  params   : Finset ℕ
  auxs     : Finset ℕ
  pairs    : List PairEntry
  eqs      : List AffEq
  acyc     : List AcycGate
  outWire  : AWire
  outNeg   : Bool
  phiConst : Fin n → ZMod 2
  phiCol   : ℕ → (Fin n → ZMod 2)
  hDisjPA  : Disjoint params auxs
  hPairs   : PairsValid params pairs
  hEqs     : EqsValid params auxs eqs
  hAcyc    : AcycValid (params ∪ auxs) acyc
  hOut     : ∀ w, outWire = .wire w → w ∈ acycFinalAvail (params ∪ auxs) acyc
  hPhiInj  : ∀ u : ℕ → ZMod 2, (∑ w ∈ params, u w • phiCol w) = 0 → ∀ w ∈ params, u w = 0

namespace FairState

/-- Affine embedding `Φ(u) = phiConst + ∑_{w ∈ params} u w • phiCol w ∈ 𝔽_2^n`. -/
def phiMap {n : ℕ} (S : FairState n) (u : ℕ → ZMod 2) : Fin n → ZMod 2 :=
  S.phiConst + ∑ w ∈ S.params, u w • S.phiCol w

/-- Evaluate the fair semi-circuit on parameter assignment `u : ℕ → ZMod 2`. -/
noncomputable def eval {n : ℕ} (S : FairState n) (u : ℕ → ZMod 2) : Bool :=
  let initBool : ℕ → Bool := fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)
  xor S.outNeg (evalAWire (evalAcyc initBool S.acyc) S.outWire)

/-- `S` computes `f` on `Z(S.pairs)` via `Φ`. -/
def Computes {n : ℕ} (S : FairState n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ u : ℕ → ZMod 2, inPairZeroSet S.pairs u → S.eval u = f (z2VecToBool (S.phiMap u))

/-- Total circuit size `s = |eqs| + |acyc|`. -/
def size {n : ℕ} (S : FairState n) : ℕ := S.eqs.length + S.acyc.length

/-- Active dimension `a = m - q = |params| - |pairs|`. -/
def activeDim {n : ℕ} (S : FairState n) : ℕ := S.params.card - S.pairs.length

/-- Whether wire `w` is referenced anywhere in `eqs`, `acyc`, or `outWire`. -/
def wireUsed {n : ℕ} (S : FairState n) (w : ℕ) : Prop :=
  (∃ e ∈ S.eqs, w ∈ e.vars) ∨ w ∈ acycReadSet S.acyc ∨ S.outWire = .wire w

open Classical in
/-- Finset of used unpaired parameters (`I = S.unpairedUsed.card`). -/
noncomputable def unpairedUsed {n : ℕ} (S : FairState n) : Finset ℕ :=
  S.params.filter (fun w => w ∉ pairedSet S.pairs ∧ S.wireUsed w)

/-- Count `I` of used unpaired parameters. -/
noncomputable def I {n : ℕ} (S : FairState n) : ℕ := S.unpairedUsed.card

/-- Demenkov–Kulikov `3n - 4d` potential: `Φ_DK = s + I`. -/
noncomputable def potDK {n : ℕ} (S : FairState n) : ℕ := S.size + S.I

/-- Tightened optimal `4n - 8d` potential: `W = s + 2q + 4I` (`Γ = 8`). -/
noncomputable def pot4n8d {n : ℕ} (S : FairState n) : ℕ :=
  S.size + 2 * S.pairs.length + 4 * S.I

theorem I_le_params_card {n : ℕ} (S : FairState n) : S.I ≤ S.params.card := by
  classical
  unfold I unpairedUsed
  exact Finset.card_filter_le _ _

theorem mem_unpairedUsed_iff {n : ℕ} (S : FairState n) {w : ℕ} :
    w ∈ S.unpairedUsed ↔ w ∈ S.params ∧ w ∉ pairedSet S.pairs ∧ S.wireUsed w := by
  classical
  unfold unpairedUsed
  simp

/-- Free parameter set `S.params \ pairFirstSet S.pairs` of exact cardinality `S.activeDim`. -/
def freeSet {n : ℕ} (S : FairState n) : Finset ℕ := S.params \ pairFirstSet S.pairs

/-- Simple output: `outWire` is constant, in `params ∪ auxs`, or an acyclic gate whose both inputs
lie in `params ∪ auxs`. -/
def IsSimpleOutput {n : ℕ} (S : FairState n) : Prop :=
  (∃ b : Bool, S.outWire = .const b) ∨
  (∃ w ∈ S.params ∪ S.auxs, S.outWire = .wire w) ∨
  (∃ g ∈ S.acyc, S.outWire = .wire g.id ∧
    (∀ w, g.left = .wire w → w ∈ S.params ∪ S.auxs) ∧
    (∀ w, g.right = .wire w → w ∈ S.params ∪ S.auxs))

/-- Fixed coordinate values (`pr.p ↦ pr.a`) for paired first coordinates, used to build wire
assignments `uOfFree S v` in `Z(S.pairs)` whose images under `S.phiMap` form an `(S.activeDim)`-dim
affine subspace of `Fin n → ZMod 2`. -/
noncomputable def pairFixedVal : List PairEntry → ℕ → ZMod 2
  | [], _ => 0
  | pr :: rest, w => if w = pr.p then pr.a else pairFixedVal rest w

theorem mem_pairedSet_of_mem {ps : List PairEntry} {pr : PairEntry} (h : pr ∈ ps) :
    pr.p ∈ pairedSet ps := by
  induction ps with
  | nil => cases h
  | cons a b ih =>
      rcases List.mem_cons.mp h with rfl | hb
      · simp [pairedSet]
      · simp [pairedSet, ih hb]

theorem pairFixedVal_eq {params : Finset ℕ} {ps : List PairEntry} (hp : PairsValid params ps) :
    ∀ pr ∈ ps, pairFixedVal ps pr.p = pr.a := by
  induction ps with
  | nil => intro pr hpr; cases hpr
  | cons hd tl ih =>
      rcases hp with ⟨_, _, _, hpni, _, htl⟩
      intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | hmem
      · simp [pairFixedVal]
      · have hne : pr.p ≠ hd.p := fun heq => hpni (heq ▸ mem_pairedSet_of_mem hmem)
        simp [pairFixedVal, hne, ih htl pr hmem]

/-- Linear map sending free parameter coordinates `v : S.freeSet → ZMod 2` to the direction subspace
of the `(S.activeDim)`-dim affine image `S.phiMap (S.uOfFree v)` in `Fin n → ZMod 2`. -/
noncomputable def freeSubspaceMap {n : ℕ} (S : FairState n) :
    (S.freeSet → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v := ∑ w : S.freeSet, v w • S.phiCol w.val
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

theorem freeSubspaceMap_injective {n : ℕ} (S : FairState n) :
    Function.Injective S.freeSubspaceMap := by
  intro v₁ v₂ h12
  have hsub : S.freeSubspaceMap (v₁ - v₂) = 0 := by rw [map_sub, h12, sub_self]
  let u : ℕ → ZMod 2 := fun w => if h : w ∈ S.freeSet then (v₁ - v₂) ⟨w, h⟩ else 0
  have hsum : (∑ w ∈ S.params, u w • S.phiCol w) = 0 := by
    have h1 : (∑ w ∈ S.params, u w • S.phiCol w) = ∑ w ∈ S.freeSet, u w • S.phiCol w := by
      symm
      refine Finset.sum_subset Finset.sdiff_subset fun w _ hni => ?_
      simp [u, hni]
    rw [h1]
    have h2 : (∑ w ∈ S.freeSet, u w • S.phiCol w) = S.freeSubspaceMap (v₁ - v₂) := by
      rw [Finset.sum_subtype S.freeSet (fun _ => Iff.rfl) (fun w => u w • S.phiCol w)]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [u, w.property]
    rw [h2, hsub]
  have hzero := S.hPhiInj u hsum
  funext ⟨w, hw⟩
  have hzw := hzero w (Finset.sdiff_subset hw)
  simp only [u, hw, dite_true, Pi.sub_apply] at hzw
  exact sub_eq_zero.mp hzw

/-- Construct the parameter wire assignment `uOfFree S v : ℕ → ZMod 2` lying in `Z(S.pairs)` from
free coordinates `v` (mapped into the original input space `Fin n → ZMod 2` by `S.phiMap`). -/
noncomputable def uOfFree {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) : ℕ → ZMod 2 :=
  fun w => if hw : w ∈ S.freeSet then v ⟨w, hw⟩ else pairFixedVal S.pairs w

theorem mem_pairFirstSet_of_mem {ps : List PairEntry} {pr : PairEntry} (h : pr ∈ ps) :
    pr.p ∈ pairFirstSet ps := by
  induction ps with
  | nil => cases h
  | cons a b ih =>
      rcases List.mem_cons.mp h with rfl | hb
      · simp [pairFirstSet]
      · simp [pairFirstSet, ih hb]

theorem uOfFree_inPairZeroSet {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) :
    inPairZeroSet S.pairs (S.uOfFree v) := by
  intro pr hpr
  have hmem : pr.p ∈ pairFirstSet S.pairs := mem_pairFirstSet_of_mem hpr
  have hni : pr.p ∉ S.freeSet := fun h => (Finset.mem_sdiff.mp h).2 hmem
  have hval : S.uOfFree v pr.p = pr.a := by
    simp [uOfFree, hni, pairFixedVal_eq S.hPairs pr hpr]
  rw [hval, z2_add_self, zero_mul]

theorem phiMap_uOfFree {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) :
    S.phiMap (S.uOfFree v) =
      (S.phiConst + ∑ w ∈ pairFirstSet S.pairs, pairFixedVal S.pairs w • S.phiCol w) +
      S.freeSubspaceMap v := by
  unfold phiMap
  have hsub : pairFirstSet S.pairs ⊆ S.params :=
    (pairFirstSet_subset_pairedSet S.pairs).trans (pairedSet_subset_params S.hPairs)
  have hpart : S.params = pairFirstSet S.pairs ∪ S.freeSet :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint (pairFirstSet S.pairs) S.freeSet := Finset.disjoint_sdiff
  rw [hpart, Finset.sum_union hdisj, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    have hni : w ∉ S.freeSet := fun h => (Finset.mem_sdiff.mp h).2 hw
    simp [uOfFree, hni]
  · rw [Finset.sum_subtype S.freeSet (fun _ => Iff.rfl)
      (fun w => S.uOfFree v w • S.phiCol w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp [uOfFree, w.property]

theorem freeSet_card {n : ℕ} (S : FairState n) :
    S.freeSet.card = S.activeDim := by
  have hsub : pairFirstSet S.pairs ⊆ S.params :=
    (pairFirstSet_subset_pairedSet S.pairs).trans (pairedSet_subset_params S.hPairs)
  rw [freeSet, Finset.card_sdiff_of_subset hsub, pairFirstSet_card S.hPairs]
  rfl

/-- Affine linear functional of wire `w ∈ S.params ∪ S.auxs` restricted to free coordinates `v`. -/
noncomputable def wireFreeLin {n : ℕ} (S : FairState n) (w : ℕ) :
    (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ p : S.freeSet, v p * solCoeff S.hDisjPA S.hEqs w p.val
  map_add' v₁ v₂ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

noncomputable def wireFreeConst {n : ℕ} (S : FairState n) (w : ℕ) : ZMod 2 :=
  solConst S.hDisjPA S.hEqs w +
    ∑ p ∈ pairFirstSet S.pairs, pairFixedVal S.pairs p * solCoeff S.hDisjPA S.hEqs w p

theorem solAuxVal_uOfFree {n : ℕ} (S : FairState n)
    (v : S.freeSet → ZMod 2) {w : ℕ} (hw : w ∈ S.params ∪ S.auxs) :
    solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) w = S.wireFreeConst w + S.wireFreeLin w v := by
  rw [solAuxVal_affine S.hDisjPA S.hEqs (S.uOfFree v) w hw]
  unfold wireFreeConst wireFreeLin
  have hsub : pairFirstSet S.pairs ⊆ S.params :=
    (pairFirstSet_subset_pairedSet S.pairs).trans (pairedSet_subset_params S.hPairs)
  have hpart : pairFirstSet S.pairs ∪ S.freeSet = S.params :=
    Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint (pairFirstSet S.pairs) S.freeSet := Finset.disjoint_sdiff
  have hsplit : (∑ p ∈ S.params, S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p) =
      (∑ p ∈ pairFirstSet S.pairs, S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p) +
      (∑ p ∈ S.freeSet, S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p) := by
    rw [← Finset.sum_union hdisj, hpart]
  rw [hsplit, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hni : p ∉ S.freeSet := fun h => (Finset.mem_sdiff.mp h).2 hp
    simp [uOfFree, hni]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_subtype S.freeSet (fun _ => Iff.rfl)
      (fun p => S.uOfFree v p * solCoeff S.hDisjPA S.hEqs w p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [uOfFree, p.property]

/-- Helper: if `f` is constant on `x₀ + S.freeSubspaceMap '' (v₀ + K)` for a submodule `K` of
`finrank ≥ d`, then `f` cannot be a `d`-dimensional affine disperser. -/
theorem contradiction_of_const_on_freeCoset {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    (v₀ : S.freeSet → ZMod 2)
    (K : Submodule (ZMod 2) (S.freeSet → ZMod 2))
    (hK : d ≤ Module.finrank (ZMod 2) K)
    (c : Bool) (hconst : ∀ k ∈ K, S.eval (S.uOfFree (v₀ + k)) = c) : False := by
  let x₀ : Fin n → ZMod 2 :=
    (S.phiConst + ∑ w ∈ pairFirstSet S.pairs, pairFixedVal S.pairs w • S.phiCol w) +
      S.freeSubspaceMap v₀
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := K.map S.freeSubspaceMap
  have hW : d ≤ Module.finrank (ZMod 2) W := by
    let eK : K ≃ₗ[ZMod 2] W :=
      LinearEquiv.ofInjective (S.freeSubspaceMap.comp K.subtype)
        (S.freeSubspaceMap_injective.comp Subtype.val_injective) |>.trans
        (LinearEquiv.ofEq _ _ (by
          ext y
          simp [W, LinearMap.mem_range, Submodule.mem_map]))
    have heq : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) W := eK.finrank_eq
    omega
  obtain ⟨x, y, hx, hy, hne⟩ := hf x₀ W hW
  have hval : ∀ z : Fin n → Bool, inAff x₀ W z → f z = c := by
    intro z hz
    unfold inAff at hz
    rcases Submodule.mem_map.mp hz with ⟨k, hkK, hk_eq⟩
    have hz_eq : boolVecToZ2 z = S.phiMap (S.uOfFree (v₀ + k)) := by
      rw [phiMap_uOfFree, map_add, ← add_assoc]
      have h1 : boolVecToZ2 z - x₀ = S.freeSubspaceMap k := hk_eq.symm
      have h2 := congrArg (· + x₀) h1
      simpa [x₀, add_comm, add_left_comm, add_assoc] using h2
    have hfz : f z = S.eval (S.uOfFree (v₀ + k)) := by
      have := hcomp (S.uOfFree (v₀ + k)) (S.uOfFree_inPairZeroSet (v₀ + k))
      rw [← hz_eq, z2VecToBool_boolVecToZ2] at this
      exact this.symm
    rw [hfz, hconst k hkK]
  exact hne ((hval x hx).trans (hval y hy).symm)

theorem finrank_ker_ge_pred {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    Fintype.card ι - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker ℓ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker ℓ
  have hdom : Module.finrank (ZMod 2) (ι → ZMod 2) = Fintype.card ι :=
    Module.finrank_fintype_fun_eq_card (ZMod 2)
  have hrng : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.range ℓ)
        ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  omega

/-- **Constant-Output Contradiction (`d ≤ S.activeDim`):**
Used when the Constant-Wire Collision Lemma collapses `outWire` to `.const b` at `a' = a - 1 ≥ d`! -/
theorem const_output_contradiction {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    {b : Bool} (hb : S.outWire = .const b) (hd : d ≤ S.activeDim) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htop : d ≤ Module.finrank (ZMod 2)
      (⊤ : Submodule (ZMod 2) (S.freeSet → ZMod 2)) := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, freeSet_card]
    exact hd
  exact contradiction_of_const_on_freeCoset hf S hcomp 0 ⊤ htop (xor S.outNeg b) fun k _ => by
    simp [eval, hb, evalAWire]

/-- **Simple-Output Contradiction (`d < S.activeDim`):**
Whenever `S.IsSimpleOutput` holds and `d < S.activeDim`, `S` is constant on a `d`-dimensional
affine subspace inside `Z(S.pairs)`, contradicting `IsAffineDisperser f d`! -/
theorem simple_output_contradiction {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsAffineDisperser f d) (S : FairState n) (hcomp : S.Computes f)
    (hsimp : S.IsSimpleOutput) (hd : d < S.activeDim) : False := by
  rcases hsimp with ⟨b, hb⟩ | ⟨w, hw, hwo⟩ | ⟨g, hg, hgo, hgl, hgr⟩
  · exact const_output_contradiction hf S hcomp hb (Nat.le_of_lt hd)
  · let ℓ := S.wireFreeLin w
    have hK : d ≤ Module.finrank (ZMod 2) (LinearMap.ker ℓ) := by
      have h1 := finrank_ker_ge_pred ℓ
      rw [Fintype.card_coe, freeSet_card] at h1
      omega
    have hnot : ∀ g' ∈ S.acyc, g'.id ≠ w := acycValid_not_mem_rest_id S.hAcyc hw
    exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ) hK
      (xor S.outNeg (z2ToBool (S.wireFreeConst w))) fun k hk => by
        simp only [eval, hwo, evalAWire, zero_add]
        rw [evalAcyc_unchanged_of_not_mem hnot, solAuxVal_uOfFree S k hw]
        have hk0 : ℓ k = 0 := LinearMap.mem_ker.mp hk
        simp [ℓ, hk0]
  · have hAcycEval : ∀ v, evalAcyc (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x))
        S.acyc g.id =
        g.op (evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x)) g.left)
             (evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x)) g.right) := by
      intro v
      have hgen : ∀ (avail : Finset ℕ) (gs : List AcycGate) (val : ℕ → Bool),
          AcycValid avail gs → g ∈ gs →
          (∀ w, g.left = .wire w → w ∈ avail) →
          (∀ w, g.right = .wire w → w ∈ avail) →
          evalAcyc val gs g.id = g.op (evalAWire val g.left) (evalAWire val g.right) := by
        intro avail gs
        induction gs generalizing avail with
        | nil => intro _ _ hmem; cases hmem
        | cons hdG tl ih =>
            intro val hv hmem hgl' hgr'
            rcases hv with ⟨hd_ni, _, _, htl⟩
            rcases List.mem_cons.mp hmem with rfl | hmem_tl
            · simp only [evalAcyc]
              rw [evalAcyc_unchanged_of_not_mem
                (acycValid_not_mem_rest_id htl (Finset.mem_insert_self g.id avail))]
              simp
            · simp only [evalAcyc]
              have hgl'' : ∀ w, g.left = .wire w → w ∈ insert hdG.id avail :=
                fun w hw => Finset.mem_insert_of_mem (hgl' w hw)
              have hgr'' : ∀ w, g.right = .wire w → w ∈ insert hdG.id avail :=
                fun w hw => Finset.mem_insert_of_mem (hgr' w hw)
              rw [ih (insert hdG.id avail) _ htl hmem_tl hgl'' hgr'']
              congr 1
              · cases h : g.left with
                | const _ => rfl
                | wire lx =>
                    have hne : lx ≠ hdG.id := fun heq => hd_ni (heq ▸ hgl' lx h)
                    simp [evalAWire, Function.update_of_ne hne]
              · cases h : g.right with
                | const _ => rfl
                | wire rx =>
                    have hne : rx ≠ hdG.id := fun heq => hd_ni (heq ▸ hgr' rx h)
                    simp [evalAWire, Function.update_of_ne hne]
      exact hgen (S.params ∪ S.auxs) S.acyc _ S.hAcyc hg hgl hgr
    let c₁ : ZMod 2 := match g.left with | .const b => boolToZ2 b | .wire w => S.wireFreeConst w
    let ℓ₁ : (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      match g.left with | .const _ => 0 | .wire w => S.wireFreeLin w
    let c₂ : ZMod 2 := match g.right with | .const b => boolToZ2 b | .wire w => S.wireFreeConst w
    let ℓ₂ : (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      match g.right with | .const _ => 0 | .wire w => S.wireFreeLin w
    have hev₁ : ∀ v, evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x))
        g.left = z2ToBool (c₁ + ℓ₁ v) := by
      intro v
      cases h : g.left with
      | const b => simp [c₁, ℓ₁, h, evalAWire]
      | wire w => simp [c₁, ℓ₁, h, evalAWire, solAuxVal_uOfFree S v (hgl w h)]
    have hev₂ : ∀ v, evalAWire (fun x => z2ToBool (solAuxVal S.hDisjPA S.hEqs (S.uOfFree v) x))
        g.right = z2ToBool (c₂ + ℓ₂ v) := by
      intro v
      cases h : g.right with
      | const b => simp [c₂, ℓ₂, h, evalAWire]
      | wire w => simp [c₂, ℓ₂, h, evalAWire, solAuxVal_uOfFree S v (hgr w h)]
    have hgeval : ∀ v, S.eval (S.uOfFree v) =
        xor S.outNeg (g.op (z2ToBool (c₁ + ℓ₁ v)) (z2ToBool (c₂ + ℓ₂ v))) := by
      intro v
      simp only [eval, hgo, evalAWire]
      rw [hAcycEval v, hev₁ v, hev₂ v]
    have hker_ge : ∀ ℓ : (S.freeSet → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        d ≤ Module.finrank (ZMod 2) (LinearMap.ker ℓ) := by
      intro ℓ
      have h1 := finrank_ker_ge_pred ℓ
      rw [Fintype.card_coe, freeSet_card] at h1
      omega
    by_cases hlin : isLinearB2Op g.op = true
    · obtain ⟨cop, hcop⟩ := linear_eq_xor_const hlin
      exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker (ℓ₁ + ℓ₂))
        (hker_ge (ℓ₁ + ℓ₂)) (xor S.outNeg (xor cop (z2ToBool (c₁ + c₂)))) fun k hk => by
          rw [hgeval (0 + k), zero_add, hcop]
          have hk0 : ℓ₁ k + ℓ₂ k = 0 := LinearMap.mem_ker.mp hk
          rw [← z2ToBool_add]
          have hsum : (c₁ + ℓ₁ k) + (c₂ + ℓ₂ k) = c₁ + c₂ := by
            calc (c₁ + ℓ₁ k) + (c₂ + ℓ₂ k) = (c₁ + c₂) + (ℓ₁ k + ℓ₂ k) := by abel
              _ = c₁ + c₂ := by rw [hk0, add_zero]
          rw [hsum]
    · by_cases hand : isAndTypeB2Op g.op = true
      · obtain ⟨cop, a₀, b₀, hcop⟩ := andType_eq_and_affine hand
        by_cases hℓ₁ : ℓ₁ = 0
        · exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ₂)
            (hker_ge ℓ₂) (xor S.outNeg (g.op (z2ToBool c₁) (z2ToBool c₂))) fun k hk => by
              rw [hgeval (0 + k), zero_add, hℓ₁, LinearMap.zero_apply, add_zero,
                LinearMap.mem_ker.mp hk, add_zero]
        · have hex : ∃ v₀, c₁ + ℓ₁ v₀ = boolToZ2 a₀ := by
            by_cases hc : c₁ = boolToZ2 a₀
            · exact ⟨0, by simp [hc]⟩
            · have hne : ∃ v₁, ℓ₁ v₁ ≠ 0 := by
                by_contra hall; push Not at hall
                exact hℓ₁ (LinearMap.ext hall)
              rcases hne with ⟨v₁, hv₁⟩
              have hv₁_1 : ℓ₁ v₁ = 1 := (z2_eq_zero_or_one (ℓ₁ v₁)).resolve_left hv₁
              refine ⟨v₁, ?_⟩
              rw [hv₁_1]
              rcases z2_eq_zero_or_one c₁ with hc0 | hc1
              · rw [hc0] at hc ⊢
                cases a₀
                · exact absurd rfl hc
                · simp [boolToZ2]
              · rw [hc1] at hc ⊢
                cases a₀
                · simp [boolToZ2, z2_add_self]
                · exact absurd rfl hc
          obtain ⟨v₀, hv₀⟩ := hex
          exact contradiction_of_const_on_freeCoset hf S hcomp v₀ (LinearMap.ker ℓ₁)
            (hker_ge ℓ₁) (xor S.outNeg cop) fun k hk => by
              rw [hgeval (v₀ + k), map_add, LinearMap.mem_ker.mp hk, add_zero, hv₀, hcop,
                z2ToBool_boolToZ2]
              cases a₀ <;> simp
      · have hne_ess : isEssentialB2Op g.op = false := by
          cases hE : isEssentialB2Op g.op
          · rfl
          · exfalso
            rcases (isEssentialB2Op_iff_linear_or_andType g.op).mp hE with hl | ha
            · exact hlin hl
            · exact hand ha
        unfold isEssentialB2Op at hne_ess
        by_cases hdepL : g.op false false = g.op false true ∧ g.op true false = g.op true true
        · exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ₁)
            (hker_ge ℓ₁) (xor S.outNeg (g.op (z2ToBool c₁) false)) fun k hk => by
              rw [hgeval (0 + k), zero_add, LinearMap.mem_ker.mp hk, add_zero]
              cases z2ToBool c₁ <;> cases z2ToBool (c₂ + ℓ₂ k) <;> simp [hdepL.1, hdepL.2]
        · have hdepR : g.op false false = g.op true false ∧ g.op false true = g.op true true := by
            cases h00 : g.op false false <;> cases h01 : g.op false true <;>
              cases h10 : g.op true false <;> cases h11 : g.op true true <;> simp_all
          exact contradiction_of_const_on_freeCoset hf S hcomp 0 (LinearMap.ker ℓ₂)
            (hker_ge ℓ₂) (xor S.outNeg (g.op false (z2ToBool c₂))) fun k hk => by
              rw [hgeval (0 + k), zero_add, LinearMap.mem_ker.mp hk, add_zero]
              cases z2ToBool (c₁ + ℓ₁ k) <;> cases z2ToBool c₂ <;> simp [hdepR.1, hdepR.2]

end FairState

/-! ### 2.3 Faithful Embedding `B2Circuit n 1 → FairState n` -/

/-- Translate a `B2Wire n g` into an `AWire`: input `i` → `i.val`, gate `u` → `n + u.val`. -/
def b2WireToAWire {n g : ℕ} : B2Wire n g → AWire
  | .input i => .wire i.val
  | .gate u => .wire (n + u.val)

/-- Translate a `B2Program n g` into a topologically ordered `List AcycGate` of length `g`. -/
def b2ProgramToAcyc {n : ℕ} : ∀ {g : ℕ}, B2Program n g → List AcycGate
  | 0, .empty => []
  | g + 1, .gate prev line =>
      b2ProgramToAcyc prev ++
        [⟨n + g, line.op, b2WireToAWire line.left, b2WireToAWire line.right⟩]

theorem b2ProgramToAcyc_length {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g), (b2ProgramToAcyc P).length = g
  | 0, .empty => rfl
  | _ + 1, .gate prev _ => by simp [b2ProgramToAcyc, b2ProgramToAcyc_length prev]

theorem acycValid_append {avail : Finset ℕ} {gs₁ gs₂ : List AcycGate}
    (h1 : AcycValid avail gs₁) (h2 : AcycValid (acycFinalAvail avail gs₁) gs₂) :
    AcycValid avail (gs₁ ++ gs₂) := by
  induction gs₁ generalizing avail with
  | nil => exact h2
  | cons g rest ih =>
      rcases h1 with ⟨hni, hl, hr, hrest⟩
      exact ⟨hni, hl, hr, ih hrest h2⟩

theorem acycFinalAvail_append (avail : Finset ℕ) (gs₁ gs₂ : List AcycGate) :
    acycFinalAvail avail (gs₁ ++ gs₂) = acycFinalAvail (acycFinalAvail avail gs₁) gs₂ := by
  induction gs₁ generalizing avail with
  | nil => rfl
  | cons g rest ih => exact ih (insert g.id avail)

theorem evalAcyc_append (val : ℕ → Bool) (gs₁ gs₂ : List AcycGate) (w : ℕ) :
    evalAcyc val (gs₁ ++ gs₂) w = evalAcyc (evalAcyc val gs₁) gs₂ w := by
  induction gs₁ generalizing val with
  | nil => rfl
  | cons g rest ih => exact ih _

theorem b2ProgramToAcyc_valid_and_avail {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g),
      AcycValid (Finset.range n) (b2ProgramToAcyc P) ∧
      acycFinalAvail (Finset.range n) (b2ProgramToAcyc P) = Finset.range (n + g)
  | 0, .empty => ⟨trivial, by simp [b2ProgramToAcyc, acycFinalAvail]⟩
  | g + 1, .gate prev line => by
      obtain ⟨hv, ha⟩ := b2ProgramToAcyc_valid_and_avail prev
      have hlast : AcycValid (Finset.range (n + g))
          [⟨n + g, line.op, b2WireToAWire line.left, b2WireToAWire line.right⟩] := by
        refine ⟨by simp, ?_, ?_, trivial⟩
        · intro w hw
          cases hl : line.left with
          | input i => simp [hl, b2WireToAWire] at hw; subst hw; simp; omega
          | gate u => simp [hl, b2WireToAWire] at hw; subst hw; simp
        · intro w hw
          cases hr : line.right with
          | input i => simp [hr, b2WireToAWire] at hw; subst hw; simp; omega
          | gate u => simp [hr, b2WireToAWire] at hw; subst hw; simp
      refine ⟨acycValid_append hv (ha.symm ▸ hlast), ?_⟩
      rw [b2ProgramToAcyc, acycFinalAvail_append, ha]
      simp only [acycFinalAvail]
      ext w
      simp only [Finset.mem_insert, Finset.mem_range]
      omega

theorem b2ProgramToAcyc_eval {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (val : ℕ → Bool),
      (∀ i : Fin n, val i.val = val i.val) →
      (∀ i : Fin n, evalAcyc val (b2ProgramToAcyc P) i.val = val i.val) ∧
      (∀ u : Fin g, evalAcyc val (b2ProgramToAcyc P) (n + u.val) =
        P.eval (fun i => val i.val) u)
  | 0, .empty, val, _ => ⟨fun _ => rfl, fun u => Fin.elim0 u⟩
  | g + 1, .gate prev line, val, htriv => by
      obtain ⟨hi_prev, hu_prev⟩ := b2ProgramToAcyc_eval prev val htriv
      have htrace : ∀ w : B2Wire n g,
          evalAWire (evalAcyc val (b2ProgramToAcyc prev)) (b2WireToAWire w) =
            prev.trace (fun i => val i.val) w := by
        intro w
        cases w with
        | input i => exact hi_prev i
        | gate u => exact hu_prev u
      constructor
      · intro i
        rw [b2ProgramToAcyc, evalAcyc_append]
        simp only [evalAcyc]
        have hne : i.val ≠ n + g := by omega
        rw [Function.update_of_ne hne, hi_prev i]
      · intro u
        rw [b2ProgramToAcyc, evalAcyc_append]
        simp only [evalAcyc]
        cases u using Fin.lastCases with
        | last =>
            simp only [Fin.val_last, Function.update_self, B2Program.eval_gate_last, htrace]
        | cast u' =>
            have hne : n + u'.val ≠ n + g := by omega
            simp only [Fin.val_castSucc, Function.update_of_ne hne, B2Program.eval_gate_castSucc]
            exact hu_prev u'

/-- Faithfully embed any standard `B2Circuit n 1` (computing `x ↦ xor b (f x)`) into `FairState n`
with `size = C.size`, `pairs = []`, `eqs = []`, `params = range n`, `activeDim = n`. -/
def b2CircuitToFairState {n : ℕ} (C : B2Circuit n 1) (b : Bool) : FairState n where
  params := Finset.range n
  auxs := ∅
  pairs := []
  eqs := []
  acyc := b2ProgramToAcyc C.program
  outWire := b2WireToAWire (C.outputs 0)
  outNeg := b
  phiConst := 0
  phiCol := fun w => if h : w < n then Pi.single (⟨w, h⟩ : Fin n) (1 : ZMod 2) else 0
  hDisjPA := Finset.disjoint_empty_right _
  hPairs := trivial
  hEqs :=
    { hlen := rfl
      hsub := fun _ h => by cases h
      hwt := fun _ h => by cases h
      hFair := fun _ _ _ _ h => (Finset.notMem_empty _ h).elim }
  hAcyc := by
    simpa [Finset.union_empty] using (b2ProgramToAcyc_valid_and_avail C.program).1
  hOut := by
    intro w hw
    rw [Finset.union_empty, (b2ProgramToAcyc_valid_and_avail C.program).2]
    cases h : C.outputs 0 with
    | input i => simp [h, b2WireToAWire] at hw; subst hw; simp; omega
    | gate u => simp [h, b2WireToAWire] at hw; subst hw; simp
  hPhiInj := by
    intro u hsum w hw
    have hlt : w < n := Finset.mem_range.mp hw
    have hc := congrFun hsum ⟨w, hlt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    have hite : (∑ k ∈ Finset.range n,
        u k * (if hk : k < n then (Pi.single (⟨k, hk⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) else 0) ⟨w, hlt⟩) =
        ∑ k ∈ Finset.range n, if k = w then u k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < n := Finset.mem_range.mp hk
      simp only [hklt, dite_true]
      by_cases hkw : k = w
      · subst hkw; simp
      · have hne : (⟨w, hlt⟩ : Fin n) ≠ ⟨k, hklt⟩ := by intro h; exact hkw (congrArg Fin.val h).symm
        simp [hkw]
    rw [hite, Finset.sum_ite_eq' (Finset.range n) w u] at hc
    simpa [hw] using hc

theorem b2CircuitToFairState_computes {n : ℕ} {f : (Fin n → Bool) → Bool}
    (C : B2Circuit n 1) (b : Bool)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    (b2CircuitToFairState C b).Computes f := by
  intro u _
  let S := b2CircuitToFairState C b
  have hphi : z2VecToBool (S.phiMap u) = fun i : Fin n => z2ToBool (u i.val) := by
    funext i
    simp only [z2VecToBool, FairState.phiMap, S, b2CircuitToFairState, zero_add,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hite : (∑ w ∈ Finset.range n,
        u w * (if h : w < n then (Pi.single (⟨w, h⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2) else 0) i) =
        ∑ w ∈ Finset.range n, if w = i.val then u w else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwlt : w < n := Finset.mem_range.mp hw
      simp only [hwlt, dite_true]
      by_cases hwi : w = i.val
      · have heq : (⟨w, hwlt⟩ : Fin n) = i := Fin.ext hwi
        rw [heq, Pi.single_eq_same, mul_one]
        simp [hwi]
      · have hne : i ≠ ⟨w, hwlt⟩ := fun h => hwi (congrArg Fin.val h).symm
        rw [Pi.single_eq_of_ne hne, mul_zero]
        simp [hwi]
    rw [hite, Finset.sum_ite_eq' (Finset.range n) i.val u]
    simp [Finset.mem_range.mpr i.isLt]
  rw [hphi]
  have hsol : (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w)) = fun w => z2ToBool (u w) := by
    funext w
    have hni : w ∉ S.auxs := Finset.notMem_empty w
    unfold solAuxVal
    simp [hni]
  have hev := b2ProgramToAcyc_eval C.program (fun w => z2ToBool (u w)) (fun _ => rfl)
  have hout : evalAWire (evalAcyc (fun w => z2ToBool (u w)) (b2ProgramToAcyc C.program))
      (b2WireToAWire (C.outputs 0)) = C.eval (fun i => z2ToBool (u i.val)) 0 := by
    cases h : C.outputs 0 with
    | input i => simpa [b2WireToAWire, evalAWire, B2Circuit.eval, h] using hev.1 i
    | gate v => simpa [b2WireToAWire, evalAWire, B2Circuit.eval, h] using hev.2 v
  show xor b (evalAWire (evalAcyc (fun w => z2ToBool (solAuxVal S.hDisjPA S.hEqs u w))
    (b2ProgramToAcyc C.program)) (b2WireToAWire (C.outputs 0))) = f (fun i => z2ToBool (u i.val))
  rw [hsol, hout, hcomp]
  cases b <;> cases f (fun i => z2ToBool (u i.val)) <;> rfl

theorem b2CircuitToFairState_size {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).size = C.size := by
  simp [FairState.size, b2CircuitToFairState, b2ProgramToAcyc_length]

theorem b2CircuitToFairState_activeDim {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).activeDim = n := by
  simp [FairState.activeDim, b2CircuitToFairState]

theorem b2CircuitToFairState_pot4n8d_le {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).pot4n8d ≤ C.size + 4 * n := by
  have hI : (b2CircuitToFairState C b).I ≤ n := by
    simpa [b2CircuitToFairState] using (b2CircuitToFairState C b).I_le_params_card
  have hq : (b2CircuitToFairState C b).pairs.length = 0 := rfl
  unfold FairState.pot4n8d
  rw [b2CircuitToFairState_size, hq]
  omega

theorem b2CircuitToFairState_potDK_le {n : ℕ} (C : B2Circuit n 1) (b : Bool) :
    (b2CircuitToFairState C b).potDK ≤ C.size + n := by
  have hI : (b2CircuitToFairState C b).I ≤ n := by
    simpa [b2CircuitToFairState] using (b2CircuitToFairState C b).I_le_params_card
  unfold FairState.potDK
  rw [b2CircuitToFairState_size]
  omega

end B2FourNFloor
