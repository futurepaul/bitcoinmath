module

public import Secp384k1Fortress.Model
public import Secp384k1Fortress.SemaevPCRaising
public import Secp384k1Fortress.SemaevIdentities
public import Secp384k1Fortress.P521Base
public import Secp384k1Fortress.Secp256k1Base

/-!
# Unbounded-Degree Sparse Polynomial Calculus Monomial-Size Floors & Concrete Semaev Lockout

Part 2 of the split pure-Mathlib4 port of Ben Carman's `SemaevPCGroebnerFloor`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace Secp384k1Fortress.SemaevPCBounds

open scoped BigOperators Classical
open Secp384k1Fortress.SemaevPCRaising
open Secp384k1Fortress.SemaevIdentities
open Secp384k1Fortress.P521Base

/-- Bridge: any `PCStep` proof whose lines all satisfy `HasMultidegLe D` is derivable in `MultidegPC D`. -/
private lemma pcStep_to_multidegPC {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (D : Fin t → ℕ) (P : MBoxPoly K B)
    {L : List (MBoxPoly K B)} (hL : PCStep hB rem P L)
    (hdeg : ∀ f ∈ L, HasMultidegLe D f) :
    ∀ f ∈ L, MultidegPC hB rem D P f := by
  induction hL with
  | nil => intro f hf; cases hf
  | init_P hprev ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact MultidegPC.init_P (hdeg _ List.mem_cons_self)
    · exact ih (fun g hg => hdeg g (List.mem_cons_of_mem _ hg)) f hmem
  | zero hprev ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact MultidegPC.zero
    · exact ih (fun g hg => hdeg g (List.mem_cons_of_mem _ hg)) f hmem
  | add hprev hf1 hf2 ih =>
    intro f hf
    have hprev_deg : ∀ g ∈ _, HasMultidegLe D g := fun g hg => hdeg g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact MultidegPC.add (ih hprev_deg _ hf1) (ih hprev_deg _ hf2)
    · exact ih hprev_deg f hmem
  | smul c hprev hf1 ih =>
    intro f hf
    have hprev_deg : ∀ g ∈ _, HasMultidegLe D g := fun g hg => hdeg g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact MultidegPC.smul c (ih hprev_deg _ hf1)
    · exact ih hprev_deg f hmem
  | varMul a j hprev hf1 ih =>
    intro f hf
    have hprev_deg : ∀ g ∈ _, HasMultidegLe D g := fun g hg => hdeg g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact MultidegPC.varMul a j (ih hprev_deg _ hf1) (hdeg _ List.mem_cons_self)
    · exact ih hprev_deg f hmem

/-- Bridge: any `PCStep` proof whose lines all satisfy `HasTotalDegLe D` is derivable in `TotalDegPC D`. -/
private lemma pcStep_to_totalDegPC {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (D : ℕ) (P : MBoxPoly K B)
    {L : List (MBoxPoly K B)} (hL : PCStep hB rem P L)
    (hdeg : ∀ f ∈ L, HasTotalDegLe D f) :
    ∀ f ∈ L, TotalDegPC hB rem D P f := by
  induction hL with
  | nil => intro f hf; cases hf
  | init_P hprev ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact TotalDegPC.init_P (hdeg _ List.mem_cons_self)
    · exact ih (fun g hg => hdeg g (List.mem_cons_of_mem _ hg)) f hmem
  | zero hprev ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact TotalDegPC.zero
    · exact ih (fun g hg => hdeg g (List.mem_cons_of_mem _ hg)) f hmem
  | add hprev hf1 hf2 ih =>
    intro f hf
    have hprev_deg : ∀ g ∈ _, HasTotalDegLe D g := fun g hg => hdeg g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact TotalDegPC.add (ih hprev_deg _ hf1) (ih hprev_deg _ hf2)
    · exact ih hprev_deg f hmem
  | smul c hprev hf1 ih =>
    intro f hf
    have hprev_deg : ∀ g ∈ _, HasTotalDegLe D g := fun g hg => hdeg g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact TotalDegPC.smul c (ih hprev_deg _ hf1)
    · exact ih hprev_deg f hmem
  | varMul a j hprev hf1 ih =>
    intro f hf
    have hprev_deg : ∀ g ∈ _, HasTotalDegLe D g := fun g hg => hdeg g (List.mem_cons_of_mem _ hg)
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact TotalDegPC.varMul a j (ih hprev_deg _ hf1) (hdeg _ List.mem_cons_self)
    · exact ih hprev_deg f hmem

/-! ### Simultaneous Binary `0`-Restrictions `z_{a,j} ← 0` for `j ∈ S a` -/

/-- Binary box bounds with coordinates in `S a` restricted to `0` (`B = 1`), others binary (`B = 2`). -/
def maskB {t k : ℕ} (S : Fin t → Finset (Fin k)) : ∀ _a : Fin t, Fin k → ℕ :=
  fun a j => if j ∈ S a then 1 else 2

lemma maskB_pos {t k : ℕ} (S : Fin t → Finset (Fin k)) :
    ∀ (a : Fin t) (j : Fin k), 1 ≤ maskB S a j := by
  intro a j; unfold maskB; split_ifs <;> omega

lemma maskB_le_two {t k : ℕ} (S : Fin t → Finset (Fin k)) :
    ∀ (a : Fin t) (j : Fin k), maskB S a j ≤ 2 := by
  intro a j; unfold maskB; split_ifs <;> omega

private lemma boxMaxDeg_maskB {t k : ℕ} (S : Fin t → Finset (Fin k)) (a : Fin t) :
    boxMaxDeg (maskB S a) = k - (S a).card := by
  unfold boxMaxDeg maskB
  have h1 : (∑ j : Fin k, ((if j ∈ S a then 1 else 2) - 1)) =
      (Finset.univ.filter fun j : Fin k => j ∉ S a).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ S a <;> simp [h]
  rw [h1]
  have hcompl : (Finset.univ.filter fun j : Fin k => j ∉ S a) = (S a)ᶜ := by
    ext j; simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin]

/-- Restricted remainder table: `0` on restricted coordinates (`z_{a,j} = 0`), unchanged on free ones. -/
def maskRem {K : Type*} [Zero K] {t k : ℕ}
    (rem : ∀ (_a : Fin t) (_j : Fin k), Fin 2 → K)
    (S : Fin t → Finset (Fin k)) :
    ∀ (a : Fin t) (j : Fin k), Fin (maskB S a j) → K :=
  fun a j d => if j ∈ S a then 0 else rem a j ⟨d.val, Nat.lt_of_lt_of_le d.isLt (maskB_le_two S a j)⟩

/-- Canonical embedding of a restricted multi-index into the full binary box `B = 2`. -/
def maskEmbed {t k : ℕ} (S : Fin t → Finset (Fin k))
    (e' : MBoxIdx (maskB S)) : MBoxIdx (fun (_ : Fin t) (_ : Fin k) => 2) :=
  fun a j => ⟨(e' a j).val, Nat.lt_of_lt_of_le (e' a j).isLt (maskB_le_two S a j)⟩

/-- Restriction map `ρ_S : MBoxPoly K (fun _ _ => 2) → MBoxPoly K (maskB S)` setting `z_{a,j} ← 0`
for all `j ∈ S a`. -/
def restrictPoly {K : Type*} {t k : ℕ} (S : Fin t → Finset (Fin k))
    (f : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)) : MBoxPoly K (maskB S) :=
  fun e' => f (maskEmbed S e')

/-- `avoidMask S e` holds iff monomial `e` is NOT killed by setting `z_{a,j} ← 0` for `j ∈ S a`. -/
def avoidMask {t k : ℕ} (S : Fin t → Finset (Fin k))
    (e : MBoxIdx (fun (_ : Fin t) (_ : Fin k) => 2)) : Prop :=
  ∀ (a : Fin t) (j : Fin k), (e a j).val = 1 → j ∉ S a

instance {t k : ℕ} (S : Fin t → Finset (Fin k))
    (e : MBoxIdx (fun (_ : Fin t) (_ : Fin k) => 2)) : Decidable (avoidMask S e) := by
  unfold avoidMask; infer_instance

private lemma avoidMask_maskEmbed {t k : ℕ} (S : Fin t → Finset (Fin k))
    (e' : MBoxIdx (maskB S)) : avoidMask S (maskEmbed S e') := by
  intro a j h1 hmem
  have hlt := (e' a j).isLt
  have hB1 : maskB S a j = 1 := by unfold maskB; simp [hmem]
  dsimp [maskEmbed] at h1
  omega

private lemma restrictPoly_zero {K : Type*} [Zero K] {t k : ℕ} (S : Fin t → Finset (Fin k)) :
    restrictPoly S (0 : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)) = 0 := rfl

private lemma restrictPoly_add {K : Type*} [Add K] {t k : ℕ} (S : Fin t → Finset (Fin k))
    (f g : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)) :
    restrictPoly S (f + g) = restrictPoly S f + restrictPoly S g := rfl

private lemma restrictPoly_smul {K : Type*} [Mul K] {t k : ℕ} (S : Fin t → Finset (Fin k))
    (c : K) (f : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)) :
    restrictPoly S (c • f) = c • restrictPoly S f := rfl

private lemma restrictPoly_mBoxOne {K : Type*} [Zero K] [One K] {t k : ℕ}
    (S : Fin t → Finset (Fin k))
    (hB2 : ∀ (_a : Fin t) (_j : Fin k), 1 ≤ (2 : ℕ)) :
    restrictPoly S (mBoxOne (K := K) (k := fun _ => k) hB2) =
      mBoxOne (K := K) (k := fun _ => k) (maskB_pos S) := by
  funext e'
  unfold restrictPoly mBoxOne mBoxDelta
  have hiff : maskEmbed S e' = mBoxZero hB2 ↔ e' = mBoxZero (maskB_pos S) := by
    constructor
    · intro h; funext a j; ext
      have hv := congrArg (fun g => (g a j).val) h
      simpa [maskEmbed, mBoxZero, boxZero] using hv
    · intro h; subst h; funext a j; ext; simp [maskEmbed, mBoxZero, boxZero]
  by_cases he : e' = mBoxZero (maskB_pos S)
  · subst he
    have hme : maskEmbed S (mBoxZero (maskB_pos S)) = mBoxZero hB2 := hiff.mpr rfl
    simp only [hme, ↓reduceIte]
  · have hme : maskEmbed S e' ≠ mBoxZero hB2 := fun h => he (hiff.mp h)
    simp only [hme, he, ↓reduceIte]

private lemma restrictPoly_varMul {K : Type*} [CommRing K] {t k : ℕ}
    (hB2 : ∀ (_a : Fin t) (_j : Fin k), 1 ≤ (2 : ℕ))
    (rem : ∀ (_a : Fin t) (_j : Fin k), Fin 2 → K)
    (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
    (S : Fin t → Finset (Fin k)) (a : Fin t) (j : Fin k)
    (f : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)) :
    restrictPoly S (varMul (k := fun _ => k) hB2 rem a j f) =
      varMul (k := fun _ => k) (maskB_pos S) (maskRem rem S) a j (restrictPoly S f) := by
  funext e'
  unfold restrictPoly varMul
  by_cases hmem : j ∈ S a
  · -- Coordinate `(a, j)` is restricted to `0`: both sides vanish identically!
    have hB1 : maskB S a j = 1 := by unfold maskB; simp [hmem]
    have hval0 : (e' a j).val = 0 := by have := (e' a j).isLt; omega
    have hpos_f : ¬(0 < (e' a j).val) := by omega
    have hpos_e : ¬(0 < (maskEmbed S e' a j).val) := by dsimp [maskEmbed]; omega
    rw [dite_eq_right hpos_e, dite_eq_right hpos_f]
    have hremL : rem a j (maskEmbed S e' a j) = 0 := by
      have heq : maskEmbed S e' a j = ⟨0, by omega⟩ := Fin.ext hval0
      rw [heq, hrem0]
    have hremR : maskRem rem S a j (e' a j) = 0 := by unfold maskRem; simp [hmem]
    rw [hremL, hremR, zero_mul, zero_mul]
  · -- Coordinate `(a, j)` is free (`maskB S a j = 2`): `maskEmbed` commutes with `mBoxDec` and `mBoxTop`!
    have hB2' : maskB S a j = 2 := by unfold maskB; simp [hmem]
    have hremEq : maskRem rem S a j (e' a j) = rem a j (maskEmbed S e' a j) := by
      unfold maskRem; simp [hmem, maskEmbed]
    rw [hremEq]
    have htop_comm : maskEmbed S (mBoxTop (maskB_pos S) e' a j) = mBoxTop hB2 (maskEmbed S e') a j := by
      funext b i
      by_cases hb : b = a
      · subst hb
        by_cases hi : i = j
        · subst hi; ext; simp [maskEmbed, mBoxTop, hB2']
        · ext; simp [maskEmbed, mBoxTop, Function.update_of_ne hi]
      · ext; simp [maskEmbed, mBoxTop, Function.update_of_ne hb]
    dsimp only
    rw [htop_comm]
    congr 1
    by_cases hpos : 0 < (e' a j).val
    · have hpos' : 0 < (maskEmbed S e' a j).val := hpos
      rw [dite_eq_left hpos', dite_eq_left hpos]
      congr 1
      funext b i
      by_cases hb : b = a
      · subst hb
        by_cases hi : i = j
        · subst hi; ext; simp [maskEmbed, mBoxDec, boxDec]
        · ext; simp [maskEmbed, mBoxDec, boxDec, Function.update_of_ne hi]
      · ext; simp [maskEmbed, mBoxDec, Function.update_of_ne hb]
    · have hpos' : ¬(0 < (maskEmbed S e' a j).val) := hpos
      rw [dite_eq_right hpos', dite_eq_right hpos]

private lemma restrictPoly_mRaiseProd {K : Type*} [CommRing K] {t k : ℕ}
    (S : Fin t → Finset (Fin k))
    (w : ∀ _a : Fin t, Fin k → K) (s : Fin t → ℕ)
    (F : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)) :
    mRaiseProd (k := fun _ => k) w s (restrictPoly S F) =
      restrictPoly S (mRaiseProd (k := fun _ => k) w s F) := by
  have hstep : ∀ (a : Fin t) (G : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)),
      mRaiseOp (k := fun _ => k) w a (restrictPoly S G) =
        restrictPoly S (mRaiseOp (k := fun _ => k) w a G) := by
    intro a G; funext e'
    unfold restrictPoly mRaiseOp wRaiseOp
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hpos : 0 < (e' a j).val
    · have hpos' : 0 < (maskEmbed S e' a j).val := hpos
      rw [dite_eq_left hpos, dite_eq_left hpos']
      congr 1; dsimp only; congr 1
      funext b i
      by_cases hb : b = a
      · subst hb
        by_cases hi : i = j
        · subst hi; ext; simp [maskEmbed, boxDec]
        · ext; simp [maskEmbed, boxDec, Function.update_of_ne hi]
      · ext; simp [maskEmbed, Function.update_of_ne hb]
    · have hpos' : ¬(0 < (maskEmbed S e' a j).val) := hpos
      rw [dite_eq_right hpos, dite_eq_right hpos']
  have hiter : ∀ (a : Fin t) (m : ℕ) (G : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)),
      (mRaiseOp (k := fun _ => k) w a)^[m] (restrictPoly S G) =
        restrictPoly S ((mRaiseOp (k := fun _ => k) w a)^[m] G) := by
    intro a m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro G; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  unfold mRaiseProd
  have hfold : ∀ (l : List (Fin t)),
      l.foldr (fun a acc => (mRaiseOp (k := fun _ => k) w a)^[s a] acc) (restrictPoly S F) =
      restrictPoly S (l.foldr (fun a acc => (mRaiseOp (k := fun _ => k) w a)^[s a] acc) F) := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp only [List.foldr_cons, ih, hiter]
  exact hfold _

private lemma pcStep_restrictPoly {K : Type*} [CommRing K] {t k : ℕ}
    (hB2 : ∀ (_a : Fin t) (_j : Fin k), 1 ≤ (2 : ℕ))
    (rem : ∀ (_a : Fin t) (_j : Fin k), Fin 2 → K)
    (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
    (S : Fin t → Finset (Fin k))
    {P : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)}
    {L : List (MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2))}
    (hL : PCStep (k := fun _ => k) hB2 rem P L) :
    PCStep (k := fun _ => k) (maskB_pos S) (maskRem rem S) (restrictPoly S P) (L.map (restrictPoly S)) := by
  induction hL with
  | nil => exact PCStep.nil
  | init_P _ ih => exact PCStep.init_P ih
  | zero _ ih => exact PCStep.zero ih
  | add _ hf1 hf2 ih =>
    simpa [restrictPoly_add] using PCStep.add ih (List.mem_map_of_mem hf1) (List.mem_map_of_mem hf2)
  | smul c _ hf1 ih =>
    simpa [restrictPoly_smul] using PCStep.smul c ih (List.mem_map_of_mem hf1)
  | varMul a j _ hf1 ih =>
    simp only [List.map_cons, restrictPoly_varMul hB2 rem hrem0 S a j]
    exact PCStep.varMul a j ih (List.mem_map_of_mem hf1)

/-! ### Exact Double-Counting Engine & Discrete Schur-Concavity -/

/-- Exact count of `T`-subset tuples `S ∈ powersetCard T` avoiding a binary monomial `e`:
equals `∏ a, Nat.choose (k - boxDeg (e a)) T`. -/
private lemma card_avoidMask_eq_prod_choose {t k T : ℕ}
    (e : MBoxIdx (fun (_ : Fin t) (_ : Fin k) => 2)) :
    let R : Finset (Fin t → Finset (Fin k)) :=
      Fintype.piFinset fun _ : Fin t => Finset.powersetCard T (Finset.univ : Finset (Fin k))
    (R.filter fun S => avoidMask S e).card = ∏ a : Fin t, Nat.choose (k - boxDeg (e a)) T := by
  intro R
  let Z : Fin t → Finset (Fin k) := fun a => Finset.univ.filter fun j : Fin k => (e a j).val = 0
  have hfilt : (R.filter fun S => avoidMask S e) =
      Fintype.piFinset fun a : Fin t => Finset.powersetCard T (Z a) := by
    apply Finset.ext; intro S
    rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, avoidMask, Z]
    constructor
    · rintro ⟨hcard, havoid⟩ a
      refine ⟨?_, hcard a⟩
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      have hlt : (e a j).val < 2 := (e a j).isLt
      by_contra hne0
      have h1 : (e a j).val = 1 := by omega
      exact havoid a j h1 hj
    · intro hall
      refine ⟨fun a => (hall a).2, fun a j h1 hj => ?_⟩
      have hmem := (hall a).1 hj
      rw [Finset.mem_filter] at hmem
      omega
  rw [hfilt, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.card_powersetCard]
  congr 1
  -- Show `(Z a).card = k - boxDeg (e a)`!
  have hdeg_card : boxDeg (e a) = (Finset.univ.filter fun j : Fin k => (e a j).val = 1).card := by
    unfold boxDeg
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : (e a j).val < 2 := (e a j).isLt
    by_cases h1 : (e a j).val = 1
    · simp [h1]
    · simp [h1]; omega
  have hdisj : Disjoint (Z a) (Finset.univ.filter fun j : Fin k => (e a j).val = 1) := by
    rw [Finset.disjoint_filter]; intro j _ h0 h1; omega
  have hunion : Z a ∪ (Finset.univ.filter fun j : Fin k => (e a j).val = 1) = Finset.univ := by
    ext j; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt : (e a j).val < 2 := (e a j).isLt; omega
  have hsum : (Z a).card + (Finset.univ.filter fun j : Fin k => (e a j).val = 1).card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Generic double-counting lower bound on `proofMonomialSize L` over all `T`-subset masks. -/
private lemma double_count_monomialSize {K : Type*} [Zero K] {t k T : ℕ}
    (L : List (MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)))
    (bad : MBoxIdx (fun (_ : Fin t) (_ : Fin k) => 2) → Prop) [DecidablePred bad]
    (M : ℕ)
    (hcover : ∀ S : Fin t → Finset (Fin k), (∀ a, (S a).card = T) →
      ∃ f ∈ L, ∃ e, f e ≠ 0 ∧ bad e ∧ avoidMask S e)
    (hbound : ∀ e, bad e → (∏ a : Fin t, Nat.choose (k - boxDeg (e a)) T) ≤ M) :
    (Nat.choose k T) ^ t ≤ proofMonomialSize L * M := by
  classical
  let R : Finset (Fin t → Finset (Fin k)) :=
    Fintype.piFinset fun _ : Fin t => Finset.powersetCard T (Finset.univ : Finset (Fin k))
  have hRcard : R.card = (Nat.choose k T) ^ t := by
    rw [Fintype.card_piFinset]
    simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hRcard]
  have hstep1 : R.card ≤ ∑ S ∈ R,
      (L.map fun f => (Finset.univ.filter fun e => f e ≠ 0 ∧ bad e ∧ avoidMask S e).card).sum := by
    calc R.card = ∑ _S ∈ R, 1 := by simp
      _ ≤ ∑ S ∈ R, (L.map fun f => (Finset.univ.filter fun e => f e ≠ 0 ∧ bad e ∧ avoidMask S e).card).sum := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hcardS : ∀ a, (S a).card = T := fun a =>
          (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hS) a)).2
        obtain ⟨f, hfL, e, hfe, hbad, havoid⟩ := hcover S hcardS
        have hpos : 1 ≤ (Finset.univ.filter fun e => f e ≠ 0 ∧ bad e ∧ avoidMask S e).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hfe, hbad, havoid⟩⟩
        have hmem_map : (Finset.univ.filter fun e => f e ≠ 0 ∧ bad e ∧ avoidMask S e).card ∈
            L.map (fun g => (Finset.univ.filter fun e => g e ≠ 0 ∧ bad e ∧ avoidMask S e).card) :=
          List.mem_map_of_mem hfL
        exact le_trans hpos (List.le_sum_of_mem hmem_map)
  have hswap : ∀ L' : List (MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)),
      (∑ S ∈ R, (L'.map fun f => (Finset.univ.filter fun e => f e ≠ 0 ∧ bad e ∧ avoidMask S e).card).sum) ≤
      (L'.map polySupportSize).sum * M := by
    intro L'
    induction L' with
    | nil => simp
    | cons f tl ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Nat.add_mul]
      refine Nat.add_le_add ?_ ih
      -- Swap `∑ S ∈ R, #{e | f e ≠ 0 ∧ bad e ∧ avoidMask S e}` = `∑ e ∈ {f≠0 ∧ bad}, #{S ∈ R | avoidMask S e}`!
      have hdc :
          (∑ S ∈ R, (Finset.univ.filter fun e => f e ≠ 0 ∧ bad e ∧ avoidMask S e).card) =
          ∑ e ∈ Finset.univ.filter (fun e => f e ≠ 0 ∧ bad e), (R.filter fun S => avoidMask S e).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hfb : f e ≠ 0 ∧ bad e
        · rcases hfb with ⟨h1, h2⟩; simp [h1, h2]
        · simp only [hfb, ↓reduceIte]
          refine Finset.sum_eq_zero fun S _ => ?_
          have : ¬(f e ≠ 0 ∧ bad e ∧ avoidMask S e) := fun ⟨h1, h2, _⟩ => hfb ⟨h1, h2⟩
          simp [this]
      rw [hdc]
      calc ∑ e ∈ Finset.univ.filter (fun e => f e ≠ 0 ∧ bad e), (R.filter fun S => avoidMask S e).card
          ≤ ∑ _e ∈ Finset.univ.filter (fun e => f e ≠ 0 ∧ bad e), M := by
            refine Finset.sum_le_sum fun e he => ?_
            have hbad_e : bad e := (Finset.mem_filter.mp he).2.2
            rw [card_avoidMask_eq_prod_choose]
            exact hbound e hbad_e
        _ = (Finset.univ.filter (fun e => f e ≠ 0 ∧ bad e)).card * M := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ polySupportSize f * M := by
            refine Nat.mul_le_mul_right M ?_
            unfold polySupportSize
            have hsub : Finset.univ.filter (fun e => f e ≠ 0 ∧ bad e) ⊆
                Finset.univ.filter (fun e => f e ≠ 0) := by
              intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.1⟩
            convert Finset.card_le_card hsub
  exact le_trans hstep1 (hswap L)

/-- Two-variable discrete log-concavity of `n ↦ Nat.choose n T`:
for `x < y`, `Nat.choose (y + 1) T * Nat.choose x T ≤ Nat.choose y T * Nat.choose (x + 1) T`. -/
private lemma choose_log_concave_step (x y T : ℕ) (hxy : x < y) :
    Nat.choose (y + 1) T * Nat.choose x T ≤ Nat.choose y T * Nat.choose (x + 1) T := by
  by_cases hxT : x < T
  · rw [Nat.choose_eq_zero_of_lt hxT, mul_zero]; exact Nat.zero_le _
  · push Not at hxT
    have hmul_id : ∀ n : ℕ, T ≤ n → (n + 1 - T) * Nat.choose (n + 1) T = (n + 1) * Nat.choose n T := by
      intro n hTn
      have h1 : (n + 1) * Nat.choose n T = (n + 1 - T) * Nat.choose (n + 1) T := by
        have := Nat.choose_succ_right_eq (n + 1) T
        -- Wait: prove via `Nat.choose_mul_factorial_mul_factorial`!
        have hf1 := Nat.choose_mul_factorial_mul_factorial hTn
        have hf2 := Nat.choose_mul_factorial_mul_factorial (show T ≤ n + 1 by omega)
        have hpos : 0 < T.factorial * (n - T).factorial :=
          Nat.mul_pos (Nat.factorial_pos T) (Nat.factorial_pos (n - T))
        apply Nat.eq_of_mul_eq_mul_right hpos
        have hsub : n + 1 - T = (n - T) + 1 := by omega
        calc (n + 1) * Nat.choose n T * (T.factorial * (n - T).factorial)
            = (n + 1) * (Nat.choose n T * T.factorial * (n - T).factorial) := by ring
          _ = (n + 1) * n.factorial := by rw [hf1]
          _ = (n + 1).factorial := by rw [Nat.factorial_succ]
          _ = Nat.choose (n + 1) T * T.factorial * (n + 1 - T).factorial := hf2.symm
          _ = Nat.choose (n + 1) T * T.factorial * ((n + 1 - T) * (n - T).factorial) := by
              rw [hsub, Nat.factorial_succ]
          _ = (n + 1 - T) * Nat.choose (n + 1) T * (T.factorial * (n - T).factorial) := by ring
      exact h1.symm
    have hpos : 0 < (y + 1 - T) * (x + 1 - T) := Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hL : (y + 1 - T) * (x + 1 - T) * (Nat.choose (y + 1) T * Nat.choose x T) =
        (y + 1) * (x + 1 - T) * (Nat.choose y T * Nat.choose x T) := by
      calc (y + 1 - T) * (x + 1 - T) * (Nat.choose (y + 1) T * Nat.choose x T)
          = (x + 1 - T) * ((y + 1 - T) * Nat.choose (y + 1) T) * Nat.choose x T := by ring
        _ = (x + 1 - T) * ((y + 1) * Nat.choose y T) * Nat.choose x T := by rw [hmul_id y (by omega)]
        _ = (y + 1) * (x + 1 - T) * (Nat.choose y T * Nat.choose x T) := by ring
    have hR : (y + 1 - T) * (x + 1 - T) * (Nat.choose y T * Nat.choose (x + 1) T) =
        (x + 1) * (y + 1 - T) * (Nat.choose y T * Nat.choose x T) := by
      calc (y + 1 - T) * (x + 1 - T) * (Nat.choose y T * Nat.choose (x + 1) T)
          = (y + 1 - T) * Nat.choose y T * ((x + 1 - T) * Nat.choose (x + 1) T) := by ring
        _ = (y + 1 - T) * Nat.choose y T * ((x + 1) * Nat.choose x T) := by rw [hmul_id x hxT]
        _ = (x + 1) * (y + 1 - T) * (Nat.choose y T * Nat.choose x T) := by ring
    rw [hL, hR]
    refine Nat.mul_le_mul_right _ ?_
    zify [show T ≤ x + 1 by omega, show T ≤ y + 1 by omega]
    nlinarith

/-- Discrete Schur-concavity of `d ↦ ∏_{a : Fin t} Nat.choose (k - d a) T`:
among all `d : Fin t → ℕ` with `S ≤ ∑ a, d a`, the product is MAXIMIZED when `d` is balanced
(taking values `S / t + 1` on `S % t` coordinates and `S / t` on `t - S % t` coordinates)! -/
private lemma prod_choose_le_balanced {t : ℕ} (ht : 0 < t) (k T S : ℕ)
    (d : Fin t → ℕ) (hS : S ≤ ∑ a : Fin t, d a) :
    (∏ a : Fin t, Nat.choose (k - d a) T) ≤
      (Nat.choose (k - (S / t + 1)) T) ^ (S % t) * (Nat.choose (k - S / t) T) ^ (t - S % t) := by
  -- Step 1: reduce to exact sum `∑ a, d' a = S` with `d' a ≤ d a` (antitonicity of `d ↦ C(k - d, T)`).
  have hex_exact : ∃ d' : Fin t → ℕ, (∀ a, d' a ≤ d a) ∧ (∑ a : Fin t, d' a) = S := by
    have haux : ∀ m : ℕ, ∀ f : Fin t → ℕ, S + m = ∑ a : Fin t, f a →
        ∃ d' : Fin t → ℕ, (∀ a, d' a ≤ f a) ∧ (∑ a : Fin t, d' a) = S := by
      intro m
      induction m with
      | zero => intro f hf; exact ⟨f, fun _ => le_rfl, by omega⟩
      | succ m ih =>
        intro f hf
        have hex_pos : ∃ a : Fin t, 0 < f a := by
          by_contra hnot; push Not at hnot
          have h0 : ∑ a : Fin t, f a = 0 := Finset.sum_eq_zero fun a _ => by have := hnot a; omega
          omega
        rcases hex_pos with ⟨a₀, ha₀⟩
        let f' := Function.update f a₀ (f a₀ - 1)
        have hsum' : S + m = ∑ a : Fin t, f' a := by
          have hsplit : ∀ g : Fin t → ℕ, ∑ a : Fin t, g a = g a₀ + ∑ a ∈ Finset.univ.erase a₀, g a :=
            fun g => (Finset.add_sum_erase Finset.univ g (Finset.mem_univ a₀)).symm
          rw [hsplit f] at hf
          rw [hsplit f']
          have hrest : ∑ a ∈ Finset.univ.erase a₀, f' a = ∑ a ∈ Finset.univ.erase a₀, f a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp [f', Function.update_of_ne (Finset.mem_erase.mp ha).1]
          rw [hrest]; simp only [f', Function.update_self]; omega
        obtain ⟨d', hd'_le, hd'_sum⟩ := ih f' hsum'
        refine ⟨d', fun a => le_trans (hd'_le a) ?_, hd'_sum⟩
        by_cases ha : a = a₀
        · subst ha; simp [f']
        · simp [f', Function.update_of_ne ha]
    exact haux ((∑ a : Fin t, d a) - S) d (by omega)
  obtain ⟨d₀, hd₀_le, hd₀_sum⟩ := hex_exact
  have hmono : (∏ a : Fin t, Nat.choose (k - d a) T) ≤ ∏ a : Fin t, Nat.choose (k - d₀ a) T := by
    refine Finset.prod_le_prod fun a _ =>
      Nat.choose_le_choose T (Nat.sub_le_sub_left (hd₀_le a) k)
  refine le_trans hmono ?_
  -- Step 2: strong induction on potential `Φ(f) = ∑ a, (f a)^2` for `∑ f = S`!
  suffices hbal : ∀ N : ℕ, ∀ f : Fin t → ℕ,
      (∑ a : Fin t, f a) = S → (∑ a : Fin t, f a * f a) ≤ N →
      (∏ a : Fin t, Nat.choose (k - f a) T) ≤
        (Nat.choose (k - (S / t + 1)) T) ^ (S % t) * (Nat.choose (k - S / t) T) ^ (t - S % t) by
    exact hbal _ d₀ hd₀_sum le_rfl
  intro N
  induction N with
  | zero =>
    intro f hsum hsq
    have hf0 : ∀ a, f a = 0 := by
      intro a
      have hle : f a * f a ≤ 0 := le_trans (Finset.single_le_sum (f := fun b => f b * f b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) hsq
      nlinarith
    have hS0 : S = 0 := by rw [← hsum]; exact Finset.sum_eq_zero fun a _ => hf0 a
    subst hS0
    simp [hf0]
  | succ N ih =>
    intro f hsum hsq
    by_cases hgap : ∃ a b : Fin t, f a + 2 ≤ f b
    · rcases hgap with ⟨a, b, hab⟩
      have hne : a ≠ b := by intro h; subst h; omega
      let f' : Fin t → ℕ := Function.update (Function.update f a (f a + 1)) b (f b - 1)
      have hf'_sum : ∑ c : Fin t, f' c = S := by
        have hsplit : ∀ g : Fin t → ℕ, ∑ c : Fin t, g c =
            g a + g b + ∑ c ∈ (Finset.univ.erase a).erase b, g c := by
          intro g
          rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase a) g hb_mem, Nat.add_assoc]
        rw [hsplit f] at hsum
        rw [hsplit f']
        have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, f' c =
            ∑ c ∈ (Finset.univ.erase a).erase b, f c := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [f', Function.update_of_ne hcb, Function.update_of_ne hca]
        rw [hrest]
        have hfa' : f' a = f a + 1 := by simp [f', Function.update_of_ne hne]
        have hfb' : f' b = f b - 1 := by simp [f']
        rw [hfa', hfb']; omega
      have hf'_sq : ∑ c : Fin t, f' c * f' c ≤ N := by
        have hsplit : ∀ g : Fin t → ℕ, ∑ c : Fin t, g c * g c =
            g a * g a + g b * g b + ∑ c ∈ (Finset.univ.erase a).erase b, g c * g c := by
          intro g
          rw [← Finset.add_sum_erase Finset.univ (fun c => g c * g c) (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun c => g c * g c) hb_mem, Nat.add_assoc]
        rw [hsplit f] at hsq
        rw [hsplit f']
        have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, f' c * f' c =
            ∑ c ∈ (Finset.univ.erase a).erase b, f c * f c := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [f', Function.update_of_ne hcb, Function.update_of_ne hca]
        rw [hrest]
        have hfa' : f' a = f a + 1 := by simp [f', Function.update_of_ne hne]
        have hfb' : f' b = f b - 1 := by simp [f']
        rw [hfa', hfb']
        have hdec : (f a + 1) * (f a + 1) + (f b - 1) * (f b - 1) + 2 ≤ f a * f a + f b * f b := by
          zify [show 1 ≤ f b by omega]; nlinarith
        omega
      have hprod_le : (∏ c : Fin t, Nat.choose (k - f c) T) ≤ ∏ c : Fin t, Nat.choose (k - f' c) T := by
        have hsplit : ∀ g : Fin t → ℕ, ∏ c : Fin t, g c =
            (g a * g b) * ∏ c ∈ (Finset.univ.erase a).erase b, g c := by
          intro g
          rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) g hb_mem, Nat.mul_assoc]
        rw [hsplit (fun c => Nat.choose (k - f c) T), hsplit (fun c => Nat.choose (k - f' c) T)]
        have hrest : ∏ c ∈ (Finset.univ.erase a).erase b, Nat.choose (k - f' c) T =
            ∏ c ∈ (Finset.univ.erase a).erase b, Nat.choose (k - f c) T := by
          refine Finset.prod_congr rfl fun c hc => ?_
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          simp [f', Function.update_of_ne hcb, Function.update_of_ne hca]
        rw [hrest]
        refine Nat.mul_le_mul_right _ ?_
        have hfa' : f' a = f a + 1 := by simp [f', Function.update_of_ne hne]
        have hfb' : f' b = f b - 1 := by simp [f']
        rw [hfa', hfb']
        by_cases hbk : f b ≤ k
        · have hxlt : k - f b < k - (f a + 1) := by omega
          have h1 : k - f a = (k - (f a + 1)) + 1 := by omega
          have h2 : k - (f b - 1) = (k - f b) + 1 := by omega
          rw [h1, h2]
          exact choose_log_concave_step (k - f b) (k - (f a + 1)) T hxlt
        · by_cases hT0 : T = 0
          · subst hT0; simp
          · have h0 : k - f b = 0 := by omega
            have hcb : Nat.choose (k - f b) T = 0 := by rw [h0]; exact Nat.choose_eq_zero_of_lt (by omega)
            rw [hcb, mul_zero]
            exact Nat.zero_le _
      exact le_trans hprod_le (ih f' hf'_sum hf'_sq)
    · -- No gap ≥ 2: every `f a ∈ {S / t, S / t + 1}`, with exactly `S % t` equal to `S / t + 1`!
      push Not at hgap
      let q := S / t
      let r := S % t
      have hdiv : t * q + r = S := Nat.div_add_mod S t
      have hr_lt : r < t := Nat.mod_lt S ht
      -- Show `∀ a, f a = q ∨ f a = q + 1`!
      have hrange : ∀ a : Fin t, f a = q ∨ f a = q + 1 := by
        intro a
        by_contra hnot
        have hlt_or_gt : f a < q ∨ q + 2 ≤ f a := by omega
        rcases hlt_or_gt with hlt | hgt
        · -- Every `b` satisfies `f b ≤ f a + 1 ≤ q`, so `∑ f ≤ t * q - 1 < S`, contradiction!
          have hle_b : ∀ b : Fin t, f b ≤ q := fun b => by have := hgap a b; omega
          have hstrict : ∑ b : Fin t, f b < ∑ _b : Fin t, q :=
            Finset.sum_lt_sum (fun b _ => hle_b b) ⟨a, Finset.mem_univ a, hlt⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
          omega
        · -- Every `b` satisfies `f b ≥ f a - 1 ≥ q + 1`, so `∑ f ≥ t * (q + 1) + 1 > S`, contradiction!
          have hge_b : ∀ b : Fin t, q + 1 ≤ f b := fun b => by have := hgap b a; omega
          have hstrict : ∑ _b : Fin t, (q + 1) < ∑ b : Fin t, f b :=
            Finset.sum_lt_sum (fun b _ => hge_b b) ⟨a, Finset.mem_univ a, by omega⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
          have htq1 : t * (q + 1) = t * q + t := by ring
          omega
      let hi := Finset.univ.filter fun a : Fin t => f a = q + 1
      let lo := Finset.univ.filter fun a : Fin t => f a ≠ q + 1
      have hhi_card : hi.card = r := by
        have hsum_split : ∑ a : Fin t, f a = ∑ a ∈ hi, f a + ∑ a ∈ lo, f a :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin t => f a = q + 1) f).symm
        have hhi_sum : ∑ a ∈ hi, f a = hi.card * (q + 1) := by
          have : ∑ a ∈ hi, f a = ∑ _a ∈ hi, (q + 1) :=
            Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2
          rw [this, Finset.sum_const, smul_eq_mul]
        have hlo_sum : ∑ a ∈ lo, f a = lo.card * q := by
          have : ∑ a ∈ lo, f a = ∑ _a ∈ lo, q := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have hne := (Finset.mem_filter.mp ha).2
            exact (hrange a).resolve_right hne
          rw [this, Finset.sum_const, smul_eq_mul]
        have hcards : hi.card + lo.card = t := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
            (p := fun a : Fin t => f a = q + 1)
          simpa [hi, lo, Finset.card_univ, Fintype.card_fin] using this
        have htot : hi.card * (q + 1) + lo.card * q = t * q + r := by omega
        have hmul : hi.card * (q + 1) + lo.card * q = (hi.card + lo.card) * q + hi.card := by ring
        rw [hcards] at hmul; omega
      have hlo_card : lo.card = t - r := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
          (p := fun a : Fin t => f a = q + 1)
        simp only [Finset.card_univ, Fintype.card_fin] at this
        change hi.card + lo.card = t at this
        omega
      have hprod_eq : (∏ a : Fin t, Nat.choose (k - f a) T) =
          (Nat.choose (k - (q + 1)) T) ^ r * (Nat.choose (k - q) T) ^ (t - r) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin t => f a = q + 1)]
        congr 1
        · calc ∏ a ∈ hi, Nat.choose (k - f a) T
              = ∏ _a ∈ hi, Nat.choose (k - (q + 1)) T :=
                Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
            _ = (Nat.choose (k - (q + 1)) T) ^ hi.card := Finset.prod_const _
            _ = (Nat.choose (k - (q + 1)) T) ^ r := by rw [hhi_card]
        · calc ∏ a ∈ lo, Nat.choose (k - f a) T
              = ∏ _a ∈ lo, Nat.choose (k - q) T := by
                refine Finset.prod_congr rfl fun a ha => ?_
                rw [(hrange a).resolve_right (Finset.mem_filter.mp ha).2]
            _ = (Nat.choose (k - q) T) ^ lo.card := Finset.prod_const _
            _ = (Nat.choose (k - q) T) ^ (t - r) := by rw [hlo_card]
      exact le_of_eq hprod_eq

/-- **HEADLINE 4A — Exponential Unbounded-Degree Sparse PC Monomial-Size Lower Bound (Multidegree):**
For ANY `t ≥ 1`, ANY binary polynomial `P` (`B = 2`, `rem a j 0 = 0`, e.g. Boolean `z^2 = z`) whose
top multidegree-`s` part is `c • ∏_a (∑_j w_{a,j} z_{a,j})^{s_a}` (`c ≠ 0`, `w_{a,j} ≠ 0`, `0 < ∑ s`),
and ANY `T ≤ k` and `D` with `∀ a, s a ≤ D ∧ 2 * (D - s a) + s a + 1 ≤ k - T < char K`:
EVERY unbounded-degree dynamic PC refutation `L` (deriving `1`) satisfies:
`Nat.choose k T ≤ proofMonomialSize L * Nat.choose (k - (D + 1)) T`
AND equivalently:
`Nat.choose k (D + 1) ≤ proofMonomialSize L * Nat.choose (k - T) (D + 1)`! -/
theorem pc_multideg_size_lb {K : Type*} [Field K] {t k : ℕ} (ht : 0 < t)
    (hB2 : ∀ (_a : Fin t) (_j : Fin k), 1 ≤ (2 : ℕ))
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ k → (m : K) ≠ 0)
    (rem : ∀ (_a : Fin t) (_j : Fin k), Fin 2 → K)
    (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
    (w : ∀ _a : Fin t, Fin k → K) (hw : ∀ a j, w a j ≠ 0)
    (s : Fin t → ℕ) (hs_pos : 0 < ∑ a : Fin t, s a)
    (c : K) (hc : c ≠ 0)
    (P : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2))
    (hP_deg : HasMultidegLe s P)
    (hP_top : ∀ e, (∀ a : Fin t, boxDeg (e a) = s a) →
      P e = c * mRaiseProd (k := fun _ => k) w s (mBoxOne (k := fun _ => k) hB2) e)
    (T D : ℕ) (hTk : T ≤ k)
    (hsD : ∀ a : Fin t, s a ≤ D)
    (hDT : ∀ a : Fin t, 2 * (D - s a) + s a + 1 ≤ k - T)
    (L : List (MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)))
    (hL : PCStep (k := fun _ => k) hB2 rem P L)
    (h1 : mBoxOne (k := fun _ => k) hB2 ∈ L) :
    Nat.choose k T ≤ proofMonomialSize L * Nat.choose (k - (D + 1)) T ∧
    Nat.choose k (D + 1) ≤ proofMonomialSize L * Nat.choose (k - T) (D + 1) := by
  have hcover : ∀ S : Fin t → Finset (Fin k), (∀ a, (S a).card = T) →
      ∃ f ∈ L, ∃ e, f e ≠ 0 ∧ (∃ a : Fin t, D < boxDeg (e a)) ∧ avoidMask S e := by
    intro S hcardS
    by_contra hnot
    push Not at hnot
    have hL_S := pcStep_restrictPoly hB2 rem hrem0 S hL
    have h1_S : mBoxOne (k := fun _ => k) (maskB_pos S) ∈ L.map (restrictPoly S) := by
      rw [← restrictPoly_mBoxOne S hB2]; exact List.mem_map_of_mem h1
    have hdeg_S : ∀ g ∈ L.map (restrictPoly S), HasMultidegLe (fun _ => D) g := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hfL, rfl⟩
      intro e' ⟨a, ha⟩
      dsimp only at ha
      dsimp [restrictPoly]
      by_contra hne
      exact hnot f hfL (maskEmbed S e') hne ⟨a, ha⟩ (avoidMask_maskEmbed S e')
    have hpc1 := pcStep_to_multidegPC (maskB_pos S) (maskRem rem S) (fun _ => D)
      (restrictPoly S P) hL_S hdeg_S _ h1_S
    have hchar_S : ∀ (a : Fin t) (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (maskB S a) → (m : K) ≠ 0 := by
      intro a m hm1 hm2; rw [boxMaxDeg_maskB, hcardS a] at hm2; exact hchar m hm1 (by omega)
    have hP_deg_S : HasMultidegLe s (restrictPoly S P) :=
      fun e' he' => hP_deg (maskEmbed S e') he'
    have hP_top_S : ∀ e', (∀ a : Fin t, boxDeg (e' a) = s a) →
        restrictPoly S P e' = c * mRaiseProd (k := fun _ => k) w s (mBoxOne (k := fun _ => k) (maskB_pos S)) e' := by
      intro e' hall
      rw [← restrictPoly_mBoxOne S hB2, restrictPoly_mRaiseProd]
      exact hP_top (maskEmbed S e') hall
    have hD_S : ∀ a : Fin t, 2 * (D - s a) + s a + 1 ≤ boxMaxDeg (maskB S a) := by
      intro a; rw [boxMaxDeg_maskB, hcardS a]; exact hDT a
    exact (multidegPC_lockout (maskB_pos S) hchar_S (maskRem rem S) w hw s (fun _ => D)
      hs_pos hsD hD_S c hc (restrictPoly S P) hP_deg_S hP_top_S).2 hpc1
  have hbound : ∀ e : MBoxIdx (fun (_ : Fin t) (_ : Fin k) => 2),
      (∃ a : Fin t, D < boxDeg (e a)) →
      (∏ a : Fin t, Nat.choose (k - boxDeg (e a)) T) ≤
        Nat.choose (k - (D + 1)) T * (Nat.choose k T) ^ (t - 1) := by
    intro e ⟨a₀, ha₀⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun a => Nat.choose (k - boxDeg (e a)) T) (Finset.mem_univ a₀)]
    refine Nat.mul_le_mul (Nat.choose_le_choose T (by omega)) ?_
    calc ∏ a ∈ Finset.univ.erase a₀, Nat.choose (k - boxDeg (e a)) T
        ≤ ∏ _a ∈ Finset.univ.erase a₀, Nat.choose k T :=
          Finset.prod_le_prod fun a _ =>
            Nat.choose_le_choose T (Nat.sub_le k _)
      _ = (Nat.choose k T) ^ (Finset.univ.erase a₀).card := Finset.prod_const _
      _ = (Nat.choose k T) ^ (t - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_fin]
  have hdc := double_count_monomialSize L (fun e => ∃ a : Fin t, D < boxDeg (e a))
    (Nat.choose (k - (D + 1)) T * (Nat.choose k T) ^ (t - 1)) hcover hbound
  have hpow : (Nat.choose k T) ^ t = Nat.choose k T * (Nat.choose k T) ^ (t - 1) := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : 0 < (Nat.choose k T) ^ (t - 1) := Nat.pow_pos (Nat.choose_pos hTk)
  have hmain : Nat.choose k T ≤ proofMonomialSize L * Nat.choose (k - (D + 1)) T := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    rw [← hpow]
    simpa [Nat.mul_assoc] using hdc
  refine ⟨hmain, ?_⟩
  -- Deduce `C(k, D+1) ≤ size * C(k - T, D+1)` from `C(k, T) * C(k - T, D+1) = C(k, D+1) * C(k - (D+1), T)`!
  have hD1_le : D + 1 ≤ k - T := by
    have h0 : Fin t := ⟨0, ht⟩
    have := hDT h0; have := hsD h0; omega
  have hident : Nat.choose k T * Nat.choose (k - T) (D + 1) =
      Nat.choose k (D + 1) * Nat.choose (k - (D + 1)) T := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial hTk
    have hf2 := Nat.choose_mul_factorial_mul_factorial hD1_le
    have hf3 := Nat.choose_mul_factorial_mul_factorial (show D + 1 ≤ k by omega)
    have hf4 := Nat.choose_mul_factorial_mul_factorial (show T ≤ k - (D + 1) by omega)
    have hpos_f : 0 < T.factorial * (D + 1).factorial * (k - T - (D + 1)).factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T) (Nat.factorial_pos (D + 1))) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos_f
    have hsub_comm : k - T - (D + 1) = k - (D + 1) - T := by omega
    calc Nat.choose k T * Nat.choose (k - T) (D + 1) * (T.factorial * (D + 1).factorial * (k - T - (D + 1)).factorial)
        = (Nat.choose k T * T.factorial) * (Nat.choose (k - T) (D + 1) * (D + 1).factorial * (k - T - (D + 1)).factorial) := by ring
      _ = (Nat.choose k T * T.factorial) * (k - T).factorial := by rw [hf2]
      _ = Nat.choose k T * T.factorial * (k - T).factorial := by ring
      _ = k.factorial := hf1
      _ = Nat.choose k (D + 1) * (D + 1).factorial * (k - (D + 1)).factorial := hf3.symm
      _ = (Nat.choose k (D + 1) * (D + 1).factorial) * (Nat.choose (k - (D + 1)) T * T.factorial * (k - (D + 1) - T).factorial) := by
          rw [hf4]
      _ = Nat.choose k (D + 1) * Nat.choose (k - (D + 1)) T * (T.factorial * (D + 1).factorial * (k - T - (D + 1)).factorial) := by
          rw [hsub_comm]; ring
  have hpos_c : 0 < Nat.choose (k - (D + 1)) T := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos_c
  rw [← hident]
  calc Nat.choose k T * Nat.choose (k - T) (D + 1)
      ≤ (proofMonomialSize L * Nat.choose (k - (D + 1)) T) * Nat.choose (k - T) (D + 1) :=
        Nat.mul_le_mul_right _ hmain
    _ = proofMonomialSize L * Nat.choose (k - T) (D + 1) * Nat.choose (k - (D + 1)) T := by ring

/-- **HEADLINE 4B — Exponential Unbounded-Degree Sparse PC Monomial-Size Lower Bound (Total-Degree Schur-Concave):**
For ANY `t ≥ 1`, ANY binary polynomial `P` (`B = 2`, `rem a j 0 = 0`) whose top multidegree-`s` part is
`c • ∏_a (∑_j w_{a,j} z_{a,j})^{s_a}` (`c ≠ 0`, `w_{a,j} ≠ 0`, `0 < ∑ s`), and ANY `T ≤ k` and `D`
satisfying `∑ s ≤ D` and `∀ a, 2 * (D - ∑ s) + s a + 1 ≤ k - T < char K`:
EVERY unbounded-degree dynamic PC refutation `L` (deriving `1`) satisfies:
`(Nat.choose k T) ^ t ≤ proofMonomialSize L * (Nat.choose (k - ((D + 1) / t + 1)) T) ^ ((D + 1) % t) * (Nat.choose (k - (D + 1) / t) T) ^ (t - (D + 1) % t)`!
On `secp256k1` `S₄` this gives `> 1.23 × 10¹⁷` (`> 2^{56.7}`) monomials; on `P-521` `S₄` this gives
`> 1.47 × 10²¹` (`> 2^{70.3}`) monomials! -/
theorem pc_totalDeg_size_lb {K : Type*} [Field K] {t k : ℕ} (ht : 0 < t)
    (hB2 : ∀ (_a : Fin t) (_j : Fin k), 1 ≤ (2 : ℕ))
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ k → (m : K) ≠ 0)
    (rem : ∀ (_a : Fin t) (_j : Fin k), Fin 2 → K)
    (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
    (w : ∀ _a : Fin t, Fin k → K) (hw : ∀ a j, w a j ≠ 0)
    (s : Fin t → ℕ) (hs_pos : 0 < ∑ a : Fin t, s a)
    (c : K) (hc : c ≠ 0)
    (P : MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2))
    (hP_deg : HasMultidegLe s P)
    (hP_top : ∀ e, (∀ a : Fin t, boxDeg (e a) = s a) →
      P e = c * mRaiseProd (k := fun _ => k) w s (mBoxOne (k := fun _ => k) hB2) e)
    (T D : ℕ)
    (hsD : ∑ a : Fin t, s a ≤ D)
    (hDT : ∀ a : Fin t, 2 * (D - ∑ b : Fin t, s b) + s a + 1 ≤ k - T)
    (L : List (MBoxPoly K (fun (_ : Fin t) (_ : Fin k) => 2)))
    (hL : PCStep (k := fun _ => k) hB2 rem P L)
    (h1 : mBoxOne (k := fun _ => k) hB2 ∈ L) :
    (Nat.choose k T) ^ t ≤
      proofMonomialSize L *
        ((Nat.choose (k - ((D + 1) / t + 1)) T) ^ ((D + 1) % t) *
         (Nat.choose (k - (D + 1) / t) T) ^ (t - (D + 1) % t)) := by
  have hcover : ∀ S : Fin t → Finset (Fin k), (∀ a, (S a).card = T) →
      ∃ f ∈ L, ∃ e, f e ≠ 0 ∧ D < mBoxTotalDeg e ∧ avoidMask S e := by
    intro S hcardS
    by_contra hnot
    push Not at hnot
    have hL_S := pcStep_restrictPoly hB2 rem hrem0 S hL
    have h1_S : mBoxOne (k := fun _ => k) (maskB_pos S) ∈ L.map (restrictPoly S) := by
      rw [← restrictPoly_mBoxOne S hB2]; exact List.mem_map_of_mem h1
    have hdeg_S : ∀ g ∈ L.map (restrictPoly S), HasTotalDegLe D g := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hfL, rfl⟩
      intro e' he'
      dsimp [restrictPoly]
      by_contra hne
      exact hnot f hfL (maskEmbed S e') hne he' (avoidMask_maskEmbed S e')
    have hpc1 := pcStep_to_totalDegPC (maskB_pos S) (maskRem rem S) D
      (restrictPoly S P) hL_S hdeg_S _ h1_S
    have hchar_S : ∀ (a : Fin t) (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (maskB S a) → (m : K) ≠ 0 := by
      intro a m hm1 hm2; rw [boxMaxDeg_maskB, hcardS a] at hm2; exact hchar m hm1 (by omega)
    have hP_deg_S : HasMultidegLe s (restrictPoly S P) :=
      fun e' he' => hP_deg (maskEmbed S e') he'
    have hP_top_S : ∀ e', (∀ a : Fin t, boxDeg (e' a) = s a) →
        restrictPoly S P e' = c * mRaiseProd (k := fun _ => k) w s (mBoxOne (k := fun _ => k) (maskB_pos S)) e' := by
      intro e' hall
      rw [← restrictPoly_mBoxOne S hB2, restrictPoly_mRaiseProd]
      exact hP_top (maskEmbed S e') hall
    have hD_S : ∀ a : Fin t, 2 * (D - ∑ b : Fin t, s b) + s a + 1 ≤ boxMaxDeg (maskB S a) := by
      intro a; rw [boxMaxDeg_maskB, hcardS a]; exact hDT a
    exact (totalDegPC_lockout (maskB_pos S) hchar_S (maskRem rem S) w hw s D
      hs_pos hsD hD_S c hc (restrictPoly S P) hP_deg_S hP_top_S).2 hpc1
  have hbound : ∀ e : MBoxIdx (fun (_ : Fin t) (_ : Fin k) => 2),
      D < mBoxTotalDeg e →
      (∏ a : Fin t, Nat.choose (k - boxDeg (e a)) T) ≤
        (Nat.choose (k - ((D + 1) / t + 1)) T) ^ ((D + 1) % t) *
        (Nat.choose (k - (D + 1) / t) T) ^ (t - (D + 1) % t) :=
    fun e he => prod_choose_le_balanced ht k T (D + 1) (fun a => boxDeg (e a)) he
  exact double_count_monomialSize L (fun e => D < mBoxTotalDeg e) _ hcover hbound


/-! ## Section 5: Direct `BoxAlg` Ring, Literal Semaev `S₃` & `S₄` Lockout, and `secp256k1` / `P-521` Floors -/


/-- `HasTopPart s top f` means `f` has multidegree `≤ s` and its multidegree-`s` slice equals `top`. -/
def HasTopPart {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {hB : ∀ a i, 1 ≤ B a i}
    {rem : ∀ a j, Fin (B a j) → K}
    (s : Fin t → ℕ) (top : MBoxPoly K B) (f : BoxAlg K hB rem) : Prop :=
  HasMultidegLe s f.val ∧ ∀ e : MBoxIdx B, (∀ a : Fin t, boxDeg (e a) = s a) → f.val e = top e

private lemma hasMultidegLe_zero {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (D : Fin t → ℕ) :
    HasMultidegLe D (0 : MBoxPoly K B) := fun _ _ => rfl

private lemma hasMultidegLe_add {K : Type*} [AddZeroClass K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {D : Fin t → ℕ} {f g : MBoxPoly K B}
    (hf : HasMultidegLe D f) (hg : HasMultidegLe D g) :
    HasMultidegLe D (f + g) := by
  intro e he; simp [hf e he, hg e he]

private lemma hasMultidegLe_neg {K : Type*} [AddGroup K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {D : Fin t → ℕ} {f : MBoxPoly K B}
    (hf : HasMultidegLe D f) : HasMultidegLe D (-f) := by
  intro e he; simp [hf e he]

private lemma hasMultidegLe_sub {K : Type*} [AddGroup K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {D : Fin t → ℕ} {f g : MBoxPoly K B}
    (hf : HasMultidegLe D f) (hg : HasMultidegLe D g) :
    HasMultidegLe D (f - g) := by
  intro e he; simp [hf e he, hg e he]

private lemma hasMultidegLe_mono {K : Type*} [Zero K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {D₁ D₂ : Fin t → ℕ} {f : MBoxPoly K B}
    (hD : ∀ a, D₁ a ≤ D₂ a) (hf : HasMultidegLe D₁ f) : HasMultidegLe D₂ f := by
  intro e ⟨a, ha⟩; exact hf e ⟨a, by have := hD a; omega⟩

private lemma hasMultidegLe_mBoxOne {K : Type*} [Zero K] [One K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i) :
    HasMultidegLe (fun _ => 0) (mBoxOne (K := K) hB) := by
  intro e ⟨a, ha⟩
  unfold mBoxOne mBoxDelta
  have hne : e ≠ mBoxZero hB := by
    intro heq; subst heq; unfold mBoxZero boxZero boxDeg at ha; simp at ha
  simp [hne]

private lemma hasMultidegLe_boxConst {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K) :
    HasMultidegLe (fun _ => 0) (boxConst hB rem c).val := by
  intro e he; simp [boxConst, hasMultidegLe_mBoxOne hB e he]

private lemma hasMultidegLe_natCast {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (n : ℕ) :
    HasMultidegLe (fun _ => 0) ((n : BoxAlg K hB rem)).val := by
  induction n with
  | zero => simp only [Nat.cast_zero]; exact hasMultidegLe_zero _
  | succ n ih =>
    rw [Nat.cast_succ]
    exact hasMultidegLe_add ih (hasMultidegLe_mBoxOne hB)

private lemma hasMultidegLe_boxAlg_mul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {hB : ∀ a i, 1 ≤ B a i}
    {rem : ∀ a j, Fin (B a j) → K} {D₁ D₂ : Fin t → ℕ} {f g : BoxAlg K hB rem}
    (hf : HasMultidegLe D₁ f.val) (hg : HasMultidegLe D₂ g.val) :
    HasMultidegLe (fun a => D₁ a + D₂ a) (f * g).val :=
  hasMultidegLe_polyMul hB rem hf hg

private lemma hasTopPart_boxAffine {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K)
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) :
    HasTopPart (Function.update (fun _ => 0) a 1) (mRaiseOp w a (mBoxOne hB))
      (boxAffine hB rem c w a) := by
  have hm_deg : HasMultidegLe (Function.update (fun _ => 0) a 1) (mRaiseOp w a (mBoxOne hB)) := by
    rw [mRaiseOp_eq_sum_varMul_zero hB]
    intro e he
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := hasMultidegLe_varMul hB (fun _ _ _ => 0) a j (hasMultidegLe_mBoxOne (K := K) hB) e he
    rw [h1, mul_zero]
  refine ⟨?_, ?_⟩
  · apply hasMultidegLe_add _ hm_deg
    apply hasMultidegLe_mono (fun b => Nat.zero_le _)
    exact hasMultidegLe_boxConst hB rem c
  · intro e hall
    simp only [boxAffine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h10 : mBoxOne (K := K) hB e = 0 :=
      hasMultidegLe_mBoxOne hB e ⟨a, by have := hall a; simp only [Function.update_self] at this; dsimp only; omega⟩
    rw [h10, mul_zero, zero_add]

private lemma hasTopPart_add_low {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {hB : ∀ a i, 1 ≤ B a i}
    {rem : ∀ a j, Fin (B a j) → K}
    {s s' : Fin t → ℕ} {top : MBoxPoly K B} {f g : BoxAlg K hB rem}
    (hf : HasTopPart s top f) (hg : HasMultidegLe s' g.val)
    (hle : ∀ a, s' a ≤ s a) (hlt : ∃ a, s' a < s a) :
    HasTopPart s top (f + g) := by
  refine ⟨hasMultidegLe_add hf.1 (hasMultidegLe_mono hle hg), ?_⟩
  intro e hall
  rcases hlt with ⟨a₀, ha₀⟩
  have hg0 : g.val e = 0 := hg e ⟨a₀, by rw [hall a₀]; exact ha₀⟩
  change f.val e + g.val e = top e
  rw [hf.2 e hall, hg0, add_zero]

private lemma hasTopPart_mul {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} {hB : ∀ a i, 1 ≤ B a i}
    {rem : ∀ a j, Fin (B a j) → K}
    {s₁ s₂ : Fin t → ℕ} {top₁ top₂ : MBoxPoly K B} {f g : BoxAlg K hB rem}
    (hf : HasTopPart s₁ top₁ f) (ht1 : IsMultihomog s₁ top₁)
    (hg : HasTopPart s₂ top₂ g) (ht2 : IsMultihomog s₂ top₂) :
    HasTopPart (fun a => s₁ a + s₂ a) (polyMul hB (fun _ _ _ => 0) top₁ top₂) (f * g) := by
  refine ⟨hasMultidegLe_polyMul hB rem hf.1 hg.1, ?_⟩
  intro e hall
  have htot : mBoxTotalDeg e = (∑ a : Fin t, s₁ a) + (∑ a : Fin t, s₂ a) := by
    unfold mBoxTotalDeg
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hall a
  have hhom_eq : ∀ (s : Fin t → ℕ) (top : MBoxPoly K B) (u : BoxAlg K hB rem),
      HasTopPart s top u → IsMultihomog s top → homogPart (∑ a : Fin t, s a) u.val = top := by
    intro s top u hu ht
    funext x; unfold homogPart
    by_cases hsum : mBoxTotalDeg x = ∑ a : Fin t, s a
    · simp only [hsum, ↓reduceIte]
      by_cases halle : ∀ a, boxDeg (x a) = s a
      · exact hu.2 x halle
      · have hex : ∃ a, s a < boxDeg (x a) := by
          by_contra hnot; push Not at hnot
          apply halle; intro a
          have hlt_imp : ¬(boxDeg (x a) < s a) := by
            intro hlt
            have := Finset.sum_lt_sum (fun b _ => hnot b) ⟨a, Finset.mem_univ a, hlt⟩
            change mBoxTotalDeg x < ∑ b : Fin t, s b at this; omega
          have := hnot a; omega
        rw [hu.1 x hex, ht x (by push Not at halle; exact halle)]
    · simp only [hsum, ↓reduceIte]
      have hne : ∃ a, boxDeg (x a) ≠ s a := by
        by_contra halle; push Not at halle
        apply hsum; unfold mBoxTotalDeg; exact Finset.sum_congr rfl fun a _ => halle a
      rw [ht x hne]
  change polyMul hB rem f.val g.val e = polyMul hB (fun _ _ _ => 0) top₁ top₂ e
  rw [polyMul_top_totalDeg_eq hB rem (hasTotalDegLe_of_hasMultidegLe hf.1)
      (hasTotalDegLe_of_hasMultidegLe hg.1) e htot,
      hhom_eq s₁ top₁ f hf ht1, hhom_eq s₂ top₂ g hg ht2]

private lemma isMultihomog_mBoxOne {K : Type*} [Zero K] [One K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i) :
    IsMultihomog (fun _ => 0) (mBoxOne (K := K) hB) := by
  intro e ⟨a, ha⟩
  dsimp only at ha
  exact hasMultidegLe_mBoxOne hB e ⟨a, by dsimp only; omega⟩

private lemma isMultihomog_mRaiseProd_one {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (s : Fin t → ℕ) :
    IsMultihomog s (mRaiseProd w s (mBoxOne hB)) := by
  have h1 := mRaiseProd_multihomogPart_comm w s (fun _ => 0) (mBoxOne (K := K) hB)
  have hmp : multihomogPart (fun _ => 0) (mBoxOne (K := K) hB) = mBoxOne hB := by
    funext e; unfold multihomogPart
    by_cases h : ∀ a, boxDeg (e a) = 0
    · simp [h]
    · have hne : ∃ a, boxDeg (e a) ≠ 0 := by push Not at h; exact h
      simp [h, isMultihomog_mBoxOne hB e hne]
  rw [hmp] at h1
  have hs : (fun a => 0 + s a) = s := funext fun a => Nat.zero_add (s a)
  rw [hs] at h1
  rw [h1]
  exact isMultihomog_multihomogPart s _

private lemma mRaiseOp_comm_blocks {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (a₁ a₂ : Fin t) (f : MBoxPoly K B) :
    mRaiseOp w a₁ (mRaiseOp w a₂ f) = mRaiseOp w a₂ (mRaiseOp w a₁ f) := by
  rw [mRaiseOp_eq_sum_varMul_zero hB, mRaiseOp_eq_sum_varMul_zero hB,
      mRaiseOp_eq_sum_varMul_zero hB, mRaiseOp_eq_sum_varMul_zero hB]
  conv_lhs =>
    arg 2; ext j₁
    rw [varMul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [varMul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [varMul_smul, varMul_smul, smul_comm, varMul_comm]

private lemma polyMul_zero_mRaiseProd_mRaiseProd {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (w : ∀ a : Fin t, Fin (k a) → K) (s₁ s₂ : Fin t → ℕ) :
    polyMul hB (fun _ _ _ => 0) (mRaiseProd w s₁ (mBoxOne hB)) (mRaiseProd w s₂ (mBoxOne hB)) =
      mRaiseProd w (fun a => s₁ a + s₂ a) (mBoxOne hB) := by
  rw [polyMul_zero_mRaiseProd]
  -- Now prove `mRaiseProd w s₂ (mRaiseProd w s₁ f) = mRaiseProd w (s₁ + s₂) f`!
  have hcomm_iter : ∀ (a₁ a₂ : Fin t) (m₁ m₂ : ℕ) (f : MBoxPoly K B),
      (mRaiseOp w a₁)^[m₁] ((mRaiseOp w a₂)^[m₂] f) = (mRaiseOp w a₂)^[m₂] ((mRaiseOp w a₁)^[m₁] f) := by
    intro a₁ a₂ m₁ m₂
    induction m₁ with
    | zero => intro _; rfl
    | succ m₁ ih₁ =>
      intro f
      have h1 : ∀ m (g : MBoxPoly K B),
          mRaiseOp w a₁ ((mRaiseOp w a₂)^[m] g) = (mRaiseOp w a₂)^[m] (mRaiseOp w a₁ g) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ihm => intro g; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            mRaiseOp_comm_blocks hB, ihm]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih₁, h1]
  unfold mRaiseProd
  have hfold : ∀ (l : List (Fin t)) (f : MBoxPoly K B),
      l.foldr (fun a acc => (mRaiseOp w a)^[s₂ a] acc) (l.foldr (fun a acc => (mRaiseOp w a)^[s₁ a] acc) f) =
      l.foldr (fun a acc => (mRaiseOp w a)^[s₁ a + s₂ a] acc) f := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro f
      simp only [List.foldr_cons]
      have hpull : ∀ (l' : List (Fin t)) (g : MBoxPoly K B),
          l'.foldr (fun b acc => (mRaiseOp w b)^[s₂ b] acc) ((mRaiseOp w a)^[s₁ a] g) =
          (mRaiseOp w a)^[s₁ a] (l'.foldr (fun b acc => (mRaiseOp w b)^[s₂ b] acc) g) := by
        intro l'; induction l' with
        | nil => intro _; rfl
        | cons b rs ihr => intro g; simp only [List.foldr_cons, ihr, hcomm_iter]
      rw [hpull, ← Function.iterate_add_apply, Nat.add_comm (s₂ a) (s₁ a), ih]
  exact hfold (List.finRange t) (mBoxOne hB)

private lemma mRaiseProd_update_zero {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (w : ∀ a : Fin t, Fin (k a) → K)
    (a₀ : Fin t) (m : ℕ) (f : MBoxPoly K B) :
    mRaiseProd w (Function.update (fun _ => 0) a₀ m) f = (mRaiseOp w a₀)^[m] f := by
  unfold mRaiseProd
  have hfold : ∀ (l : List (Fin t)), l.Nodup →
      l.foldr (fun a acc => (mRaiseOp w a)^[Function.update (fun _ => 0) a₀ m a] acc) f =
      if a₀ ∈ l then (mRaiseOp w a₀)^[m] f else f := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a tl ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2]
      by_cases ha : a = a₀
      · subst ha; simp [hnd.1]
      · simp [Function.update_of_ne ha, Ne.symm ha]
  simpa [List.mem_finRange] using hfold (List.finRange t) (List.nodup_finRange t)

private lemma hasTopPart_boxAffine_pow {K : Type*} [CommRing K] {t : ℕ} {k : Fin t → ℕ}
    {B : ∀ a : Fin t, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K) (c : K)
    (w : ∀ a : Fin t, Fin (k a) → K) (a : Fin t) (m : ℕ) :
    HasTopPart (Function.update (fun _ => 0) a m)
      (mRaiseProd w (Function.update (fun _ => 0) a m) (mBoxOne hB))
      ((boxAffine hB rem c w a) ^ m) := by
  induction m with
  | zero =>
    have hu0 : Function.update (fun _ : Fin t => 0) a 0 = fun _ => 0 := by
      funext b; by_cases h : b = a <;> simp [h]
    rw [pow_zero, mRaiseProd_update_zero, hu0]
    refine ⟨hasMultidegLe_mBoxOne hB, fun _ _ => rfl⟩
  | succ m ih =>
    rw [pow_succ]
    have h1 := hasTopPart_boxAffine hB rem c w a
    have h1' : HasTopPart (Function.update (fun _ => 0) a 1)
        (mRaiseProd w (Function.update (fun _ => 0) a 1) (mBoxOne hB))
        (boxAffine hB rem c w a) := by
      simpa [mRaiseProd_update_zero] using h1
    have hmul := hasTopPart_mul ih (isMultihomog_mRaiseProd_one hB w _)
      h1' (isMultihomog_mRaiseProd_one hB w _)
    rw [polyMul_zero_mRaiseProd_mRaiseProd hB] at hmul
    have hupd : (fun b => Function.update (fun _ : Fin t => 0) a m b +
        Function.update (fun _ : Fin t => 0) a 1 b) =
        Function.update (fun _ : Fin t => 0) a (m + 1) := by
      funext b; by_cases h : b = a <;> simp [h]
    simpa [hupd] using hmul

/-- **Exact Top Multidegree `(2, 2)` Theorem for Literal `semaevS3` in `BoxAlg`:**
Over ANY commutative ring `K`, ANY curve parameters `a, b, xR : K`, and ANY mixed-radix affine
encoding `X₁ = c₁ + ∑ w₁ z₁`, `X₂ = c₂ + ∑ w₂ z₂`, literal `semaevS3 a b X₁ X₂ xR` has
multidegree `≤ (2, 2)` and exact multidegree-`(2, 2)` top part `1 • (L₁² ⊗ L₂²)`! -/
theorem semaevS3_box_top_part {K : Type*} [CommRing K] {k : Fin 2 → ℕ}
    {B : ∀ a : Fin 2, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (a b xR c₀ c₁ : K) (w : ∀ i : Fin 2, Fin (k i) → K) :
    let X₀ := boxAffine hB rem c₀ w 0
    let X₁ := boxAffine hB rem c₁ w 1
    let P := semaevS3 (boxConst hB rem a) (boxConst hB rem b) X₀ X₁ (boxConst hB rem xR)
    HasTopPart ![2, 2] (mRaiseProd w ![2, 2] (mBoxOne hB)) P := by
  intro X₀ X₁ P
  -- Rewrite `P = X₀^2 * X₁^2 + tail` in the `CommRing` `BoxAlg K hB rem`!
  let A := boxConst hB rem a
  let Bb := boxConst hB rem b
  let XR := boxConst hB rem xR
  let tail : BoxAlg K hB rem :=
    (X₀ - X₁) ^ 2 * XR ^ 2 - 2 * ((X₀ + X₁) * (X₀ * X₁ + A) + 2 * Bb) * XR +
      (-2 * A * X₀ * X₁ + A ^ 2) - 4 * Bb * (X₀ + X₁)
  have hP_eq : P = X₀ ^ 2 * X₁ ^ 2 + tail := by
    dsimp only [P, tail, A, Bb, XR]; unfold semaevS3; ring
  rw [hP_eq]
  -- Top term `X₀^2 * X₁^2` has `HasTopPart ![2, 2] (mRaiseProd w ![2, 2] 1)`!
  have hX0_2 := hasTopPart_boxAffine_pow hB rem c₀ w 0 2
  have hX1_2 := hasTopPart_boxAffine_pow hB rem c₁ w 1 2
  have htop_prod := hasTopPart_mul hX0_2 (isMultihomog_mRaiseProd_one hB w _)
    hX1_2 (isMultihomog_mRaiseProd_one hB w _)
  rw [polyMul_zero_mRaiseProd_mRaiseProd hB] at htop_prod
  have hs_eq : (fun a : Fin 2 => Function.update (fun _ : Fin 2 => 0) 0 2 a +
      Function.update (fun _ : Fin 2 => 0) 1 2 a) = ![2, 2] := by
    funext i; fin_cases i <;> simp
  rw [hs_eq] at htop_prod
  -- Now prove `tail` has multidegree `≤ ![2, 2]` and vanishes at `(2, 2)` (in fact `HasTotalDegLe 3 tail.val`!)
  have hX0_1 : HasMultidegLe ![1, 0] X₀.val := by
    have := (hasTopPart_boxAffine hB rem c₀ w 0).1
    have hu : Function.update (fun _ : Fin 2 => 0) 0 1 = ![1, 0] := by funext i; fin_cases i <;> simp
    rwa [hu] at this
  have hX1_1 : HasMultidegLe ![0, 1] X₁.val := by
    have := (hasTopPart_boxAffine hB rem c₁ w 1).1
    have hu : Function.update (fun _ : Fin 2 => 0) 1 1 = ![0, 1] := by funext i; fin_cases i <;> simp
    rwa [hu] at this
  have hA0 : HasMultidegLe ![0, 0] A.val := by
    have hu : (fun _ : Fin 2 => 0) = ![0, 0] := by funext i; fin_cases i <;> rfl
    rw [← hu]; exact hasMultidegLe_boxConst hB rem a
  have hB0 : HasMultidegLe ![0, 0] Bb.val := by
    have hu : (fun _ : Fin 2 => 0) = ![0, 0] := by funext i; fin_cases i <;> rfl
    rw [← hu]; exact hasMultidegLe_boxConst hB rem b
  have hXR0 : HasMultidegLe ![0, 0] XR.val := by
    have hu : (fun _ : Fin 2 => 0) = ![0, 0] := by funext i; fin_cases i <;> rfl
    rw [← hu]; exact hasMultidegLe_boxConst hB rem xR
  have htail_eq : tail =
      (X₀ * X₀) * (XR * XR) + (-(2 : BoxAlg K hB rem) * (XR * XR)) * (X₀ * X₁) + (X₁ * X₁) * (XR * XR) +
      (-(2 : BoxAlg K hB rem) * XR) * ((X₀ * X₀) * X₁) + (-(2 : BoxAlg K hB rem) * XR) * (X₀ * (X₁ * X₁)) +
      (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb) * X₀ + (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb) * X₁ +
      (-(2 : BoxAlg K hB rem) * A) * (X₀ * X₁) + (A * A - 4 * Bb * XR) := by
    dsimp only [tail]; ring
  have h0_const : ∀ u : BoxAlg K hB rem, HasMultidegLe ![0, 0] u.val → HasMultidegLe ![0, 0] (-u).val :=
    fun _ hu => hasMultidegLe_neg hu
  have h2_0 : HasMultidegLe ![0, 0] ((2 : BoxAlg K hB rem)).val := by
    have hu : (fun _ : Fin 2 => 0) = ![0, 0] := by funext i; fin_cases i <;> rfl
    rw [← hu]; exact hasMultidegLe_natCast hB rem 2
  have h4_0 : HasMultidegLe ![0, 0] ((4 : BoxAlg K hB rem)).val := by
    have hu : (fun _ : Fin 2 => 0) = ![0, 0] := by funext i; fin_cases i <;> rfl
    rw [← hu]; exact hasMultidegLe_natCast hB rem 4
  have hmul00 : ∀ u v : BoxAlg K hB rem, HasMultidegLe ![0, 0] u.val → HasMultidegLe ![0, 0] v.val →
      HasMultidegLe ![0, 0] (u * v).val := by
    intro u v hu hv
    have := hasMultidegLe_boxAlg_mul hu hv
    have h0 : (fun i : Fin 2 => (![0, 0] : Fin 2 → ℕ) i + (![0, 0] : Fin 2 → ℕ) i) = ![0, 0] := by
      funext i; fin_cases i <;> rfl
    rwa [h0] at this
  have hmul0 : ∀ (D : Fin 2 → ℕ) (u v : BoxAlg K hB rem),
      HasMultidegLe ![0, 0] u.val → HasMultidegLe D v.val → HasMultidegLe D (u * v).val := by
    intro D u v hu hv
    have := hasMultidegLe_boxAlg_mul hu hv
    have h0 : (fun i : Fin 2 => (![0, 0] : Fin 2 → ℕ) i + D i) = D := by
      funext i; fin_cases i <;> simp
    rwa [h0] at this
  have hX00 : HasMultidegLe ![2, 0] (X₀ * X₀).val := by
    have := hasMultidegLe_boxAlg_mul hX0_1 hX0_1
    have h : (fun i : Fin 2 => (![1, 0] : Fin 2 → ℕ) i + (![1, 0] : Fin 2 → ℕ) i) = ![2, 0] := by
      funext i; fin_cases i <;> rfl
    rwa [h] at this
  have hX11 : HasMultidegLe ![0, 2] (X₁ * X₁).val := by
    have := hasMultidegLe_boxAlg_mul hX1_1 hX1_1
    have h : (fun i : Fin 2 => (![0, 1] : Fin 2 → ℕ) i + (![0, 1] : Fin 2 → ℕ) i) = ![0, 2] := by
      funext i; fin_cases i <;> rfl
    rwa [h] at this
  have hX01 : HasMultidegLe ![1, 1] (X₀ * X₁).val := by
    have := hasMultidegLe_boxAlg_mul hX0_1 hX1_1
    have h : (fun i : Fin 2 => (![1, 0] : Fin 2 → ℕ) i + (![0, 1] : Fin 2 → ℕ) i) = ![1, 1] := by
      funext i; fin_cases i <;> rfl
    rwa [h] at this
  have hX001 : HasMultidegLe ![2, 1] ((X₀ * X₀) * X₁).val := by
    have := hasMultidegLe_boxAlg_mul hX00 hX1_1
    have h : (fun i : Fin 2 => (![2, 0] : Fin 2 → ℕ) i + (![0, 1] : Fin 2 → ℕ) i) = ![2, 1] := by
      funext i; fin_cases i <;> rfl
    rwa [h] at this
  have hX011 : HasMultidegLe ![1, 2] (X₀ * (X₁ * X₁)).val := by
    have := hasMultidegLe_boxAlg_mul hX0_1 hX11
    have h : (fun i : Fin 2 => (![1, 0] : Fin 2 → ℕ) i + (![0, 2] : Fin 2 → ℕ) i) = ![1, 2] := by
      funext i; fin_cases i <;> rfl
    rwa [h] at this
  have hXR2 := hmul00 _ _ hXR0 hXR0
  have hm2XR := hmul00 _ _ (h0_const _ h2_0) hXR0
  have hm2XR2 := hmul00 _ _ (h0_const _ h2_0) hXR2
  have hlinC := hasMultidegLe_sub (hmul00 _ _ (hmul00 _ _ (h0_const _ h2_0) hA0) hXR0) (hmul00 _ _ h4_0 hB0)
  have hconstC := hasMultidegLe_sub (hmul00 _ _ hA0 hA0) (hmul00 _ _ (hmul00 _ _ h4_0 hB0) hXR0)
  -- Each summand of `tail` has multidegree `≤ ![2, 2]` AND vanishes at `(2, 2)`!
  have hstep : ∀ (s' : Fin 2 → ℕ) (u v : BoxAlg K hB rem),
      HasTopPart ![2, 2] (mRaiseProd w ![2, 2] (mBoxOne hB)) u →
      HasMultidegLe s' v.val → (∀ i, s' i ≤ (![2, 2] : Fin 2 → ℕ) i) → (∃ i, s' i < (![2, 2] : Fin 2 → ℕ) i) →
      HasTopPart ![2, 2] (mRaiseProd w ![2, 2] (mBoxOne hB)) (u + v) :=
    fun _ _ _ hu hv hle hlt => hasTopPart_add_low hu hv hle hlt
  have htail_deg : HasMultidegLe ![2, 2] tail.val ∧ ∀ e, (∀ i : Fin 2, boxDeg (e i) = (![2, 2] : Fin 2 → ℕ) i) → tail.val e = 0 := by
    have hvan : ∀ (s' : Fin 2 → ℕ) (v : BoxAlg K hB rem),
        HasMultidegLe s' v.val → (∀ i, s' i ≤ (![2, 2] : Fin 2 → ℕ) i) → (∃ i, s' i < (![2, 2] : Fin 2 → ℕ) i) →
        HasMultidegLe ![2, 2] v.val ∧ ∀ e, (∀ i : Fin 2, boxDeg (e i) = (![2, 2] : Fin 2 → ℕ) i) → v.val e = 0 := by
      intro s' v hv hle ⟨i₀, hi₀⟩
      exact ⟨hasMultidegLe_mono hle hv, fun e hall => hv e ⟨i₀, by rw [hall i₀]; exact hi₀⟩⟩
    have hadd_van : ∀ u v : BoxAlg K hB rem,
        (HasMultidegLe ![2, 2] u.val ∧ ∀ e, (∀ i : Fin 2, boxDeg (e i) = (![2, 2] : Fin 2 → ℕ) i) → u.val e = 0) →
        (HasMultidegLe ![2, 2] v.val ∧ ∀ e, (∀ i : Fin 2, boxDeg (e i) = (![2, 2] : Fin 2 → ℕ) i) → v.val e = 0) →
        (HasMultidegLe ![2, 2] (u + v).val ∧ ∀ e, (∀ i : Fin 2, boxDeg (e i) = (![2, 2] : Fin 2 → ℕ) i) → (u + v).val e = 0) := by
      rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
      exact ⟨hasMultidegLe_add hu1 hv1, fun e hall => by change u.val e + v.val e = 0; rw [hu2 e hall, hv2 e hall, add_zero]⟩
    rw [htail_eq]
    have ht1 := hvan ![2, 0] ((X₀ * X₀) * (XR * XR)) (by rw [mul_comm]; exact hmul0 ![2, 0] _ _ hXR2 hX00) (by intro i; fin_cases i <;> decide) ⟨1, by decide⟩
    have ht2 := hvan ![1, 1] _ (hmul0 ![1, 1] _ _ hm2XR2 hX01) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    have ht3 := hvan ![0, 2] ((X₁ * X₁) * (XR * XR)) (by rw [mul_comm]; exact hmul0 ![0, 2] _ _ hXR2 hX11) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    have ht4 := hvan ![2, 1] _ (hmul0 ![2, 1] _ _ hm2XR hX001) (by intro i; fin_cases i <;> decide) ⟨1, by decide⟩
    have ht5 := hvan ![1, 2] _ (hmul0 ![1, 2] _ _ hm2XR hX011) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    have ht6 := hvan ![1, 0] _ (hmul0 ![1, 0] _ _ hlinC hX0_1) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    have ht7 := hvan ![0, 1] _ (hmul0 ![0, 1] _ _ hlinC hX1_1) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    have ht8 := hvan ![1, 1] _ (hmul0 ![1, 1] _ _ (hmul00 _ _ (h0_const _ h2_0) hA0) hX01) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    have ht9 := hvan ![0, 0] _ hconstC (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    exact hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9
  refine ⟨hasMultidegLe_add htop_prod.1 htail_deg.1, fun e hall => ?_⟩
  change (X₀ ^ 2 * X₁ ^ 2).val e + tail.val e = mRaiseProd w ![2, 2] (mBoxOne hB) e
  rw [htop_prod.2 e hall, htail_deg.2 e hall, add_zero]

/-- **Exact Top Multidegree `(4, 4, 4)` Theorem for Literal `semaevS4` in `BoxAlg`:**
Using the already-verified `semaevS4_eq_poly` and `semaevS4_lc_eq_sq` (`c₄ = S₃(x₁, x₂, xR)²`),
over ANY commutative ring `K`, ANY curve parameters `a, b, xR : K`, and ANY mixed-radix affine
encoding `X₀, X₁, X₂`, literal `semaevS4 a b X₀ X₁ X₂ xR` has multidegree `≤ (4, 4, 4)` and
exact multidegree-`(4, 4, 4)` top part `1 • (L₀⁴ ⊗ L₁⁴ ⊗ L₂⁴)`! -/
theorem semaevS4_box_top_part {K : Type*} [CommRing K] {k : Fin 3 → ℕ}
    {B : ∀ a : Fin 3, Fin (k a) → ℕ} (hB : ∀ a i, 1 ≤ B a i)
    (rem : ∀ a j, Fin (B a j) → K)
    (a b xR c₀ c₁ c₂ : K) (w : ∀ i : Fin 3, Fin (k i) → K) :
    let X₀ := boxAffine hB rem c₀ w 0
    let X₁ := boxAffine hB rem c₁ w 1
    let X₂ := boxAffine hB rem c₂ w 2
    let P := semaevS4 (boxConst hB rem a) (boxConst hB rem b) X₀ X₁ X₂ (boxConst hB rem xR)
    HasTopPart ![4, 4, 4] (mRaiseProd w ![4, 4, 4] (mBoxOne hB)) P := by
  intro X₀ X₁ X₂ P
  let A := boxConst hB rem a
  let Bb := boxConst hB rem b
  let XR := boxConst hB rem xR
  -- Decompose `semaevS4` in `X₂` using `semaevS4_eq_poly` and `semaevS4_lc_eq_sq`!
  have hpoly := semaevS4_eq_poly A Bb X₀ X₁ X₂ XR
  have hlc := semaevS4_lc_eq_sq A Bb X₀ X₁ XR
  rcases hcoeff : semaevS4Coeffs A Bb X₀ X₁ XR with ⟨c₄, c₃, c₂', c₁', c₀'⟩
  rw [hcoeff] at hpoly hlc
  dsimp only at hpoly hlc
  -- `c₄ = (semaevS3 A Bb X₀ X₁ XR)^2`, so `P = (semaevS3 A Bb X₀ X₁ XR)^2 * X₂^4 + low_X₂`!
  have hP_split : P = (semaevS3 A Bb X₀ X₁ XR) ^ 2 * X₂ ^ 4 + (c₃ * X₂ ^ 3 + c₂' * X₂ ^ 2 + c₁' * X₂ + c₀') := by
    dsimp only [P]; rw [hpoly, hlc]; ring
  rw [hP_split]
  -- Basic multidegree bounds for `X₀, X₁, X₂, A, Bb, XR` in `Fin 3`!
  have hX0_1 : HasMultidegLe ![1, 0, 0] X₀.val := by
    have := (hasTopPart_boxAffine hB rem c₀ w 0).1
    have hu : Function.update (fun _ : Fin 3 => 0) 0 1 = ![1, 0, 0] := by funext i; fin_cases i <;> simp
    rwa [hu] at this
  have hX1_1 : HasMultidegLe ![0, 1, 0] X₁.val := by
    have := (hasTopPart_boxAffine hB rem c₁ w 1).1
    have hu : Function.update (fun _ : Fin 3 => 0) 1 1 = ![0, 1, 0] := by funext i; fin_cases i <;> simp
    rwa [hu] at this
  have hX2_1 : HasMultidegLe ![0, 0, 1] X₂.val := by
    have := (hasTopPart_boxAffine hB rem c₂ w 2).1
    have hu : Function.update (fun _ : Fin 3 => 0) 2 1 = ![0, 0, 1] := by funext i; fin_cases i <;> simp
    rwa [hu] at this
  have hC0 : ∀ u : BoxAlg K hB rem, HasMultidegLe (fun _ => 0) u.val → HasMultidegLe ![0, 0, 0] u.val := by
    intro u hu; have h0 : (fun _ : Fin 3 => 0) = ![0, 0, 0] := by funext i; fin_cases i <;> rfl
    rwa [← h0]
  have hA0 := hC0 A (hasMultidegLe_boxConst hB rem a)
  have hB0 := hC0 Bb (hasMultidegLe_boxConst hB rem b)
  have hXR0 := hC0 XR (hasMultidegLe_boxConst hB rem xR)
  have hnat0 : ∀ n : ℕ, HasMultidegLe ![0, 0, 0] ((n : BoxAlg K hB rem)).val :=
    fun n => hC0 _ (hasMultidegLe_natCast hB rem n)
  have hmul_3 : ∀ (D₁ D₂ D₃ : Fin 3 → ℕ) (u v : BoxAlg K hB rem),
      HasMultidegLe D₁ u.val → HasMultidegLe D₂ v.val →
      (∀ i, D₁ i + D₂ i ≤ D₃ i) → HasMultidegLe D₃ (u * v).val :=
    fun _ _ _ _ _ hu hv hle => hasMultidegLe_mono hle (hasMultidegLe_boxAlg_mul hu hv)
  -- Helper: `HasMultidegLe ![2, 2, 0]` for `semaevS3A, semaevS3B, semaevS3C`!
  have hX01_110 : HasMultidegLe ![1, 1, 0] (X₀ * X₁).val :=
    hmul_3 ![1, 0, 0] ![0, 1, 0] ![1, 1, 0] _ _ hX0_1 hX1_1 (by intro i; fin_cases i <;> decide)
  have hX0p1 : HasMultidegLe ![1, 1, 0] (X₀ + X₁).val :=
    hasMultidegLe_add (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) hX0_1)
      (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) hX1_1)
  have hX0m1 : HasMultidegLe ![1, 1, 0] (X₀ - X₁).val :=
    hasMultidegLe_sub (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) hX0_1)
      (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) hX1_1)
  have hS3A : HasMultidegLe ![2, 2, 0] (semaevS3A X₀ X₁).val := by
    unfold semaevS3A; rw [sq]
    exact hmul_3 ![1, 1, 0] ![1, 1, 0] ![2, 2, 0] _ _ hX0m1 hX0m1 (by intro i; fin_cases i <;> decide)
  have hS3B : HasMultidegLe ![2, 2, 0] (semaevS3B A Bb X₀ X₁).val := by
    unfold semaevS3B
    have hinner : HasMultidegLe ![2, 2, 0] ((X₀ + X₁) * (X₀ * X₁ + A) + 2 * Bb).val :=
      hasMultidegLe_add
        (hmul_3 ![1, 1, 0] ![1, 1, 0] ![2, 2, 0] _ _ hX0p1
          (hasMultidegLe_add hX01_110 (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) hA0))
          (by intro i; fin_cases i <;> decide))
        (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) (hmul_3 ![0, 0, 0] ![0, 0, 0] ![0, 0, 0] _ _ (hnat0 2) hB0 (by intro i; fin_cases i <;> decide)))
    exact hmul_3 ![0, 0, 0] ![2, 2, 0] ![2, 2, 0] _ _ (hasMultidegLe_neg (hnat0 2)) hinner (by intro i; fin_cases i <;> decide)
  have hS3C : HasMultidegLe ![2, 2, 0] (semaevS3C A Bb X₀ X₁).val := by
    unfold semaevS3C; rw [sq]
    have h1 := hasMultidegLe_sub hX01_110 (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) hA0)
    exact hasMultidegLe_sub
      (hmul_3 ![1, 1, 0] ![1, 1, 0] ![2, 2, 0] _ _ h1 h1 (by intro i; fin_cases i <;> decide))
      (hmul_3 ![0, 0, 0] ![1, 1, 0] ![2, 2, 0] _ _
        (hmul_3 ![0, 0, 0] ![0, 0, 0] ![0, 0, 0] _ _ (hnat0 4) hB0 (by intro i; fin_cases i <;> decide))
        hX0p1 (by intro i; fin_cases i <;> decide))
  -- Every coefficient `(c₃, c₂', c₁', c₀')` in `semaevS4Coeffs` is quadratic in `(S3A, S3B, S3C)` with `![0,0,0]` scalars,
  -- hence has `HasMultidegLe ![4, 4, 0]`!
  have hquad_440 : ∀ (u v : BoxAlg K hB rem),
      HasMultidegLe ![2, 2, 0] u.val → HasMultidegLe ![2, 2, 0] v.val →
      HasMultidegLe ![4, 4, 0] (u * v).val :=
    fun _ _ hu hv => hmul_3 ![2, 2, 0] ![2, 2, 0] ![4, 4, 0] _ _ hu hv (by intro i; fin_cases i <;> decide)
  have hsc_440 : ∀ (s0 u : BoxAlg K hB rem),
      HasMultidegLe ![0, 0, 0] s0.val → HasMultidegLe ![4, 4, 0] u.val →
      HasMultidegLe ![4, 4, 0] (s0 * u).val :=
    fun _ _ hs hu => hmul_3 ![0, 0, 0] ![4, 4, 0] ![4, 4, 0] _ _ hs hu (by intro i; fin_cases i <;> decide)
  have hsc_000 : ∀ (u v : BoxAlg K hB rem),
      HasMultidegLe ![0, 0, 0] u.val → HasMultidegLe ![0, 0, 0] v.val →
      HasMultidegLe ![0, 0, 0] (u * v).val :=
    fun _ _ hu hv => hmul_3 ![0, 0, 0] ![0, 0, 0] ![0, 0, 0] _ _ hu hv (by intro i; fin_cases i <;> decide)
  have hgen_440 : ∀ (sA sB sC : BoxAlg K hB rem),
      HasMultidegLe ![2, 2, 0] sA.val → HasMultidegLe ![2, 2, 0] sB.val → HasMultidegLe ![2, 2, 0] sC.val →
      let g := semaevS4GenCoeffs A Bb XR sA sB sC
      HasMultidegLe ![4, 4, 0] g.2.1.val ∧
      HasMultidegLe ![4, 4, 0] g.2.2.1.val ∧
      HasMultidegLe ![4, 4, 0] g.2.2.2.1.val ∧
      HasMultidegLe ![4, 4, 0] g.2.2.2.2.val := by
    intro sA sB sC hsA hsB hsC
    unfold semaevS4GenCoeffs
    dsimp only
    have h1_0 : HasMultidegLe ![0, 0, 0] ((1 : BoxAlg K hB rem)).val := by
      have := hnat0 1; simpa using this
    have ha1_0 : HasMultidegLe ![0, 0, 0] (-(2 : BoxAlg K hB rem) * XR).val :=
      hsc_000 _ _ (hasMultidegLe_neg (hnat0 2)) hXR0
    have ha0_0 : HasMultidegLe ![0, 0, 0] (XR ^ 2).val := by rw [sq]; exact hsc_000 _ _ hXR0 hXR0
    have hb1_0 : HasMultidegLe ![0, 0, 0] (-(2 : BoxAlg K hB rem) * (XR ^ 2 + A)).val :=
      hsc_000 _ _ (hasMultidegLe_neg (hnat0 2)) (hasMultidegLe_add ha0_0 hA0)
    have hb0_0 : HasMultidegLe ![0, 0, 0] (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb).val :=
      hasMultidegLe_sub (hsc_000 _ _ (hsc_000 _ _ (hasMultidegLe_neg (hnat0 2)) hA0) hXR0)
        (hsc_000 _ _ (hnat0 4) hB0)
    have hc1_0 : HasMultidegLe ![0, 0, 0] (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb).val := hb0_0
    have hc0_0 : HasMultidegLe ![0, 0, 0] (A ^ 2 - 4 * Bb * XR).val :=
      hasMultidegLe_sub (by rw [sq]; exact hsc_000 _ _ hA0 hA0)
        (hsc_000 _ _ (hsc_000 _ _ (hnat0 4) hB0) hXR0)
    have h22 : ∀ u : BoxAlg K hB rem, HasMultidegLe ![0, 0, 0] u.val →
        ∀ v : BoxAlg K hB rem, HasMultidegLe ![2, 2, 0] v.val → HasMultidegLe ![2, 2, 0] (u * v).val :=
      fun _ hu _ hv => hmul_3 ![0, 0, 0] ![2, 2, 0] ![2, 2, 0] _ _ hu hv (by intro i; fin_cases i <;> decide)
    have h22' : ∀ v : BoxAlg K hB rem, HasMultidegLe ![2, 2, 0] v.val →
        ∀ u : BoxAlg K hB rem, HasMultidegLe ![0, 0, 0] u.val → HasMultidegLe ![2, 2, 0] (v * u).val :=
      fun _ hv _ hu => hmul_3 ![2, 2, 0] ![0, 0, 0] ![2, 2, 0] _ _ hv hu (by intro i; fin_cases i <;> decide)
    have hp2 : HasMultidegLe ![2, 2, 0] (sA * (XR ^ 2) - sC * 1).val :=
      hasMultidegLe_sub (h22' _ hsA _ ha0_0) (h22' _ hsC _ h1_0)
    have hp1 : HasMultidegLe ![2, 2, 0] (sA * (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb) - sC * (-(2 : BoxAlg K hB rem) * XR)).val :=
      hasMultidegLe_sub (h22' _ hsA _ hc1_0) (h22' _ hsC _ ha1_0)
    have hp0 : HasMultidegLe ![2, 2, 0] (sA * (A ^ 2 - 4 * Bb * XR) - sC * (XR ^ 2)).val :=
      hasMultidegLe_sub (h22' _ hsA _ hc0_0) (h22' _ hsC _ ha0_0)
    have hq2 : HasMultidegLe ![2, 2, 0] (sA * (-(2 : BoxAlg K hB rem) * XR) - sB * 1).val :=
      hasMultidegLe_sub (h22' _ hsA _ ha1_0) (h22' _ hsB _ h1_0)
    have hq1 : HasMultidegLe ![2, 2, 0] (sA * (-(2 : BoxAlg K hB rem) * (XR ^ 2 + A)) - sB * (-(2 : BoxAlg K hB rem) * XR)).val :=
      hasMultidegLe_sub (h22' _ hsA _ hb1_0) (h22' _ hsB _ ha1_0)
    have hq0 : HasMultidegLe ![2, 2, 0] (sA * (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb) - sB * (XR ^ 2)).val :=
      hasMultidegLe_sub (h22' _ hsA _ hb0_0) (h22' _ hsB _ ha0_0)
    have hr2 : HasMultidegLe ![2, 2, 0] (sB * (XR ^ 2) - sC * (-(2 : BoxAlg K hB rem) * XR)).val :=
      hasMultidegLe_sub (h22' _ hsB _ ha0_0) (h22' _ hsC _ ha1_0)
    have hr1 : HasMultidegLe ![2, 2, 0] (sB * (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb) - sC * (-(2 : BoxAlg K hB rem) * (XR ^ 2 + A))).val :=
      hasMultidegLe_sub (h22' _ hsB _ hc1_0) (h22' _ hsC _ hb1_0)
    have hr0 : HasMultidegLe ![2, 2, 0] (sB * (A ^ 2 - 4 * Bb * XR) - sC * (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb)).val :=
      hasMultidegLe_sub (h22' _ hsB _ hc0_0) (h22' _ hsC _ hb0_0)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hasMultidegLe_sub (hquad_440 _ _ (h22 _ (hnat0 2) _ hp2) hp1)
        (hasMultidegLe_add (hquad_440 _ _ hq2 hr1) (hquad_440 _ _ hq1 hr2))
    · exact hasMultidegLe_sub
        (hasMultidegLe_add (by rw [sq]; exact hquad_440 _ _ hp1 hp1) (hquad_440 _ _ (h22 _ (hnat0 2) _ hp2) hp0))
        (hasMultidegLe_add (hasMultidegLe_add (hquad_440 _ _ hq2 hr0) (hquad_440 _ _ hq1 hr1)) (hquad_440 _ _ hq0 hr2))
    · exact hasMultidegLe_sub (hquad_440 _ _ (h22 _ (hnat0 2) _ hp1) hp0)
        (hasMultidegLe_add (hquad_440 _ _ hq1 hr0) (hquad_440 _ _ hq0 hr1))
    · exact hasMultidegLe_sub (by rw [sq]; exact hquad_440 _ _ hp0 hp0) (hquad_440 _ _ hq0 hr0)
  have hc_bounds := hgen_440 (semaevS3A X₀ X₁) (semaevS3B A Bb X₀ X₁) (semaevS3C A Bb X₀ X₁) hS3A hS3B hS3C
  change (let g := semaevS4Coeffs A Bb X₀ X₁ XR;
      HasMultidegLe ![4, 4, 0] g.2.1.val ∧
      HasMultidegLe ![4, 4, 0] g.2.2.1.val ∧
      HasMultidegLe ![4, 4, 0] g.2.2.2.1.val ∧
      HasMultidegLe ![4, 4, 0] g.2.2.2.2.val) at hc_bounds
  rw [hcoeff] at hc_bounds
  rcases hc_bounds with ⟨hc3_deg, hc2_deg, hc1_deg, hc0_deg⟩
  -- Hence the tail `c₃ X₂³ + c₂' X₂² + c₁' X₂ + c₀'` has `HasMultidegLe ![4, 4, 3]`!
  have hX2_2 : HasMultidegLe ![0, 0, 2] (X₂ ^ 2).val := by
    rw [sq]; exact hmul_3 ![0, 0, 1] ![0, 0, 1] ![0, 0, 2] _ _ hX2_1 hX2_1 (by intro i; fin_cases i <;> decide)
  have hX2_3 : HasMultidegLe ![0, 0, 3] (X₂ ^ 3).val := by
    rw [pow_succ]; exact hmul_3 ![0, 0, 2] ![0, 0, 1] ![0, 0, 3] _ _ hX2_2 hX2_1 (by intro i; fin_cases i <;> decide)
  have htail_443 : HasMultidegLe ![4, 4, 3] (c₃ * X₂ ^ 3 + c₂' * X₂ ^ 2 + c₁' * X₂ + c₀').val :=
    hasMultidegLe_add
      (hasMultidegLe_add
        (hasMultidegLe_add
          (hmul_3 ![4, 4, 0] ![0, 0, 3] ![4, 4, 3] _ _ hc3_deg hX2_3 (by intro i; fin_cases i <;> decide))
          (hmul_3 ![4, 4, 0] ![0, 0, 2] ![4, 4, 3] _ _ hc2_deg hX2_2 (by intro i; fin_cases i <;> decide)))
        (hmul_3 ![4, 4, 0] ![0, 0, 1] ![4, 4, 3] _ _ hc1_deg hX2_1 (by intro i; fin_cases i <;> decide)))
      (hasMultidegLe_mono (by intro i; fin_cases i <;> decide) hc0_deg)
  -- Now prove `semaevS3 A Bb X₀ X₁ XR` has `HasTopPart ![2, 2, 0] (mRaiseProd w ![2, 2, 0] 1)`!
  have hS3_top : HasTopPart ![2, 2, 0] (mRaiseProd w ![2, 2, 0] (mBoxOne hB)) (semaevS3 A Bb X₀ X₁ XR) := by
    let tail3 : BoxAlg K hB rem :=
      (X₀ - X₁) ^ 2 * XR ^ 2 - 2 * ((X₀ + X₁) * (X₀ * X₁ + A) + 2 * Bb) * XR +
        (-2 * A * X₀ * X₁ + A ^ 2) - 4 * Bb * (X₀ + X₁)
    have hEq3 : semaevS3 A Bb X₀ X₁ XR = X₀ ^ 2 * X₁ ^ 2 + tail3 := by unfold semaevS3; ring
    rw [hEq3]
    have hX0_2 := hasTopPart_boxAffine_pow hB rem c₀ w 0 2
    have hX1_2 := hasTopPart_boxAffine_pow hB rem c₁ w 1 2
    have htop01 := hasTopPart_mul hX0_2 (isMultihomog_mRaiseProd_one hB w _)
      hX1_2 (isMultihomog_mRaiseProd_one hB w _)
    rw [polyMul_zero_mRaiseProd_mRaiseProd hB] at htop01
    have hs01 : (fun i : Fin 3 => Function.update (fun _ : Fin 3 => 0) 0 2 i +
        Function.update (fun _ : Fin 3 => 0) 1 2 i) = ![2, 2, 0] := by
      funext i; fin_cases i <;> simp
    rw [hs01] at htop01
    have htail3_eq : tail3 =
        (X₀ * X₀) * (XR * XR) + (-(2 : BoxAlg K hB rem) * (XR * XR)) * (X₀ * X₁) + (X₁ * X₁) * (XR * XR) +
        (-(2 : BoxAlg K hB rem) * XR) * ((X₀ * X₀) * X₁) + (-(2 : BoxAlg K hB rem) * XR) * (X₀ * (X₁ * X₁)) +
        (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb) * X₀ + (-(2 : BoxAlg K hB rem) * A * XR - 4 * Bb) * X₁ +
        (-(2 : BoxAlg K hB rem) * A) * (X₀ * X₁) + (A * A - 4 * Bb * XR) := by
      dsimp only [tail3]; ring
    have hX00 : HasMultidegLe ![2, 0, 0] (X₀ * X₀).val :=
      hmul_3 ![1, 0, 0] ![1, 0, 0] ![2, 0, 0] _ _ hX0_1 hX0_1 (by intro i; fin_cases i <;> decide)
    have hX11 : HasMultidegLe ![0, 2, 0] (X₁ * X₁).val :=
      hmul_3 ![0, 1, 0] ![0, 1, 0] ![0, 2, 0] _ _ hX1_1 hX1_1 (by intro i; fin_cases i <;> decide)
    have hX001 : HasMultidegLe ![2, 1, 0] ((X₀ * X₀) * X₁).val :=
      hmul_3 ![2, 0, 0] ![0, 1, 0] ![2, 1, 0] _ _ hX00 hX1_1 (by intro i; fin_cases i <;> decide)
    have hX011 : HasMultidegLe ![1, 2, 0] (X₀ * (X₁ * X₁)).val :=
      hmul_3 ![1, 0, 0] ![0, 2, 0] ![1, 2, 0] _ _ hX0_1 hX11 (by intro i; fin_cases i <;> decide)
    have hXR2 := hsc_000 _ _ hXR0 hXR0
    have hm2XR := hsc_000 _ _ (hasMultidegLe_neg (hnat0 2)) hXR0
    have hm2XR2 := hsc_000 _ _ (hasMultidegLe_neg (hnat0 2)) hXR2
    have hlinC := hasMultidegLe_sub (hsc_000 _ _ (hsc_000 _ _ (hasMultidegLe_neg (hnat0 2)) hA0) hXR0) (hsc_000 _ _ (hnat0 4) hB0)
    have hconstC := hasMultidegLe_sub (hsc_000 _ _ hA0 hA0) (hsc_000 _ _ (hsc_000 _ _ (hnat0 4) hB0) hXR0)
    have hvan : ∀ (s' : Fin 3 → ℕ) (v : BoxAlg K hB rem),
        HasMultidegLe s' v.val → (∀ i, s' i ≤ (![2, 2, 0] : Fin 3 → ℕ) i) → (∃ i, s' i < (![2, 2, 0] : Fin 3 → ℕ) i) →
        HasMultidegLe ![2, 2, 0] v.val ∧ ∀ e, (∀ i : Fin 3, boxDeg (e i) = (![2, 2, 0] : Fin 3 → ℕ) i) → v.val e = 0 := by
      intro s' v hv hle ⟨i₀, hi₀⟩
      exact ⟨hasMultidegLe_mono hle hv, fun e hall => hv e ⟨i₀, by rw [hall i₀]; exact hi₀⟩⟩
    have hadd_van : ∀ u v : BoxAlg K hB rem,
        (HasMultidegLe ![2, 2, 0] u.val ∧ ∀ e, (∀ i : Fin 3, boxDeg (e i) = (![2, 2, 0] : Fin 3 → ℕ) i) → u.val e = 0) →
        (HasMultidegLe ![2, 2, 0] v.val ∧ ∀ e, (∀ i : Fin 3, boxDeg (e i) = (![2, 2, 0] : Fin 3 → ℕ) i) → v.val e = 0) →
        (HasMultidegLe ![2, 2, 0] (u + v).val ∧ ∀ e, (∀ i : Fin 3, boxDeg (e i) = (![2, 2, 0] : Fin 3 → ℕ) i) → (u + v).val e = 0) := by
      rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
      exact ⟨hasMultidegLe_add hu1 hv1, fun e hall => by change u.val e + v.val e = 0; rw [hu2 e hall, hv2 e hall, add_zero]⟩
    have htail3_van : HasMultidegLe ![2, 2, 0] tail3.val ∧
        ∀ e, (∀ i : Fin 3, boxDeg (e i) = (![2, 2, 0] : Fin 3 → ℕ) i) → tail3.val e = 0 := by
      rw [htail3_eq]
      have ht1 := hvan ![2, 0, 0] _ (hmul_3 ![2, 0, 0] ![0, 0, 0] ![2, 0, 0] _ _ hX00 hXR2 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨1, by decide⟩
      have ht2 := hvan ![1, 1, 0] _ (hmul_3 ![0, 0, 0] ![1, 1, 0] ![1, 1, 0] _ _ hm2XR2 hX01_110 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
      have ht3 := hvan ![0, 2, 0] _ (hmul_3 ![0, 2, 0] ![0, 0, 0] ![0, 2, 0] _ _ hX11 hXR2 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
      have ht4 := hvan ![2, 1, 0] _ (hmul_3 ![0, 0, 0] ![2, 1, 0] ![2, 1, 0] _ _ hm2XR hX001 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨1, by decide⟩
      have ht5 := hvan ![1, 2, 0] _ (hmul_3 ![0, 0, 0] ![1, 2, 0] ![1, 2, 0] _ _ hm2XR hX011 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
      have ht6 := hvan ![1, 0, 0] _ (hmul_3 ![0, 0, 0] ![1, 0, 0] ![1, 0, 0] _ _ hlinC hX0_1 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
      have ht7 := hvan ![0, 1, 0] _ (hmul_3 ![0, 0, 0] ![0, 1, 0] ![0, 1, 0] _ _ hlinC hX1_1 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
      have ht8 := hvan ![1, 1, 0] _ (hmul_3 ![0, 0, 0] ![1, 1, 0] ![1, 1, 0] _ _ (hsc_000 _ _ (hasMultidegLe_neg (hnat0 2)) hA0) hX01_110 (by intro i; fin_cases i <;> decide)) (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
      have ht9 := hvan ![0, 0, 0] _ hconstC (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
      exact hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ (hadd_van _ _ ht1 ht2) ht3) ht4) ht5) ht6) ht7) ht8) ht9
    refine ⟨hasMultidegLe_add htop01.1 htail3_van.1, fun e hall => ?_⟩
    change (X₀ ^ 2 * X₁ ^ 2).val e + tail3.val e = mRaiseProd w ![2, 2, 0] (mBoxOne hB) e
    rw [htop01.2 e hall, htail3_van.2 e hall, add_zero]
  -- Square `hS3_top`, multiply by `X₂^4`, and add the `![4, 4, 3]` tail!
  have hS3_sq : HasTopPart ![4, 4, 0] (mRaiseProd w ![4, 4, 0] (mBoxOne hB)) ((semaevS3 A Bb X₀ X₁ XR) ^ 2) := by
    rw [sq]
    have h := hasTopPart_mul hS3_top (isMultihomog_mRaiseProd_one hB w _)
      hS3_top (isMultihomog_mRaiseProd_one hB w _)
    rw [polyMul_zero_mRaiseProd_mRaiseProd hB] at h
    have hs : (fun i : Fin 3 => (![2, 2, 0] : Fin 3 → ℕ) i + (![2, 2, 0] : Fin 3 → ℕ) i) = ![4, 4, 0] := by
      funext i; fin_cases i <;> rfl
    rwa [hs] at h
  have hX2_4 : HasTopPart ![0, 0, 4] (mRaiseProd w ![0, 0, 4] (mBoxOne hB)) (X₂ ^ 4) := by
    have h := hasTopPart_boxAffine_pow hB rem c₂ w 2 4
    have hu : Function.update (fun _ : Fin 3 => 0) 2 4 = ![0, 0, 4] := by funext i; fin_cases i <;> simp
    rwa [hu] at h
  have hlead : HasTopPart ![4, 4, 4] (mRaiseProd w ![4, 4, 4] (mBoxOne hB)) ((semaevS3 A Bb X₀ X₁ XR) ^ 2 * X₂ ^ 4) := by
    have h := hasTopPart_mul hS3_sq (isMultihomog_mRaiseProd_one hB w _)
      hX2_4 (isMultihomog_mRaiseProd_one hB w _)
    rw [polyMul_zero_mRaiseProd_mRaiseProd hB] at h
    have hs : (fun i : Fin 3 => (![4, 4, 0] : Fin 3 → ℕ) i + (![0, 0, 4] : Fin 3 → ℕ) i) = ![4, 4, 4] := by
      funext i; fin_cases i <;> rfl
    rwa [hs] at h
  exact hasTopPart_add_low hlead htail_443 (by intro i; fin_cases i <;> decide) ⟨2, by decide⟩

/-! ### HEADLINE 5A & 5B: Direct Unconditional Semaev `S₃` & `S₄` Dynamic PC Degree + Size Lockout -/

/-- **HEADLINE 5A — Unconditional Semaev `S₃` Dynamic PC / Gröbner-Basis Degree & Exponential Size Lockout:**
For ANY field `K`, ANY curve parameters `a, b, xR : K`, ANY binary affine factor-base encoding
`X₀ = c₀ + ∑_{j<k} w₀_j z₀_j`, `X₁ = c₁ + ∑_{j<k} w₁_j z₁_j` with nonzero weights `w ≠ 0`
modulo ANY `rem` with `rem a j 0 = 0` (e.g. Boolean `z² = z`), and `k < char K`:
1. **Total-degree PC lockout:** `1` CANNOT be derived in total degree `D` whenever `4 ≤ D` and `2*(D - 4) + 3 ≤ k`.
2. **Multidegree PC lockout:** `1` CANNOT be derived in multidegree `(D₀, D₁)` whenever `2 ≤ D_i` and `2*(D_i - 2) + 3 ≤ k`.
3. **Exponential unbounded-degree sparse PC size lower bounds:** EVERY unbounded-degree dynamic PC
   refutation `L` (deriving `1`) satisfies BOTH the multidegree AND total-degree Schur-concave bounds! -/
theorem semaevS3_pc_degree_and_size_unconditional {K : Type*} [Field K] {k : ℕ}
    (hB2 : ∀ (_a : Fin 2) (_j : Fin k), 1 ≤ (2 : ℕ))
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ k → (m : K) ≠ 0)
    (rem : ∀ (_a : Fin 2) (_j : Fin k), Fin 2 → K)
    (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
    (a b xR c₀ c₁ : K) (w : ∀ _i : Fin 2, Fin k → K) (hw : ∀ i j, w i j ≠ 0) :
    let P := (semaevS3 (boxConst hB2 rem a) (boxConst hB2 rem b)
      (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
    (∀ D : ℕ, 4 ≤ D → 2 * (D - 4) + 3 ≤ k →
      ¬ TotalDegPC (k := fun _ => k) hB2 rem D P (mBoxOne (k := fun _ => k) hB2)) ∧
    (∀ D : Fin 2 → ℕ, (∀ i, 2 ≤ D i) → (∀ i, 2 * (D i - 2) + 3 ≤ k) →
      ¬ MultidegPC (k := fun _ => k) hB2 rem D P (mBoxOne (k := fun _ => k) hB2)) ∧
    (∀ (T D : ℕ) (L : List (MBoxPoly K (fun (_ : Fin 2) (_ : Fin k) => 2))),
      T ≤ k → 2 ≤ D → 2 * (D - 2) + 3 ≤ k - T →
      PCStep (k := fun _ => k) hB2 rem P L → mBoxOne (k := fun _ => k) hB2 ∈ L →
      Nat.choose k (D + 1) ≤ proofMonomialSize L * Nat.choose (k - T) (D + 1)) ∧
    (∀ (T D : ℕ) (L : List (MBoxPoly K (fun (_ : Fin 2) (_ : Fin k) => 2))),
      4 ≤ D → 2 * (D - 4) + 3 ≤ k - T →
      PCStep (k := fun _ => k) hB2 rem P L → mBoxOne (k := fun _ => k) hB2 ∈ L →
      (Nat.choose k T) ^ 2 ≤
        proofMonomialSize L *
          ((Nat.choose (k - ((D + 1) / 2 + 1)) T) ^ ((D + 1) % 2) *
           (Nat.choose (k - (D + 1) / 2) T) ^ (2 - (D + 1) % 2))) := by
  intro P
  have htop := semaevS3_box_top_part hB2 rem a b xR c₀ c₁ w
  have hmax : ∀ i : Fin 2, boxMaxDeg (fun _ : Fin k => 2) = k := by
    intro _; unfold boxMaxDeg; simp
  have hchar' : ∀ (i : Fin 2) (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (fun _ : Fin k => 2) → (m : K) ≠ 0 := by
    intro i m hm1 hm2; rw [hmax i] at hm2; exact hchar m hm1 hm2
  have hsum_s : ∑ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i = 4 := by decide
  have htop1 : ∀ e, (∀ i : Fin 2, boxDeg (e i) = (![2, 2] : Fin 2 → ℕ) i) →
      P e = (1 : K) * mRaiseProd (k := fun _ => k) w ![2, 2] (mBoxOne (k := fun _ => k) hB2) e := by
    intro e hall; rw [one_mul]; exact htop.2 e hall
  have hs2 : ∀ i : Fin 2, (![2, 2] : Fin 2 → ℕ) i = 2 := fun i => by fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D h4 hD
    exact (totalDegPC_lockout hB2 hchar' rem w hw ![2, 2] D (by rw [hsum_s]; omega)
      (by rw [hsum_s]; exact h4)
      (fun i => by rw [hsum_s, hmax i, hs2 i]; omega)
      1 one_ne_zero P htop.1 htop1).2
  · intro D h2 hD
    exact (multidegPC_lockout hB2 hchar' rem w hw ![2, 2] D (by rw [hsum_s]; omega)
      (fun i => by rw [hs2 i]; exact h2 i)
      (fun i => by rw [hmax i, hs2 i]; have := hD i; omega)
      1 one_ne_zero P htop.1 htop1).2
  · intro T D L hTk h2 hDT hL h1
    exact (pc_multideg_size_lb (by omega : 0 < 2) hB2 hchar rem hrem0 w hw ![2, 2]
      (by rw [hsum_s]; omega) 1 one_ne_zero P htop.1 htop1 T D hTk
      (fun i => by rw [hs2 i]; exact h2)
      (fun i => by rw [hs2 i]; omega) L hL h1).2
  · intro T D L h4 hDT hL h1
    exact pc_totalDeg_size_lb (by omega : 0 < 2) hB2 hchar rem hrem0 w hw ![2, 2]
      (by rw [hsum_s]; omega) 1 one_ne_zero P htop.1 htop1 T D
      (by rw [hsum_s]; exact h4)
      (fun i => by rw [hsum_s, hs2 i]; omega) L hL h1

/-- **HEADLINE 5B — Unconditional Semaev `S₄` Dynamic PC / Gröbner-Basis Degree & Exponential Size Lockout:**
For ANY field `K`, ANY curve parameters `a, b, xR : K`, ANY binary affine factor-base encoding
`X₀, X₁, X₂` of width `k` with nonzero weights `w ≠ 0` modulo ANY `rem` with `rem a j 0 = 0`,
and `k < char K`:
1. **Total-degree PC lockout:** `1` CANNOT be derived in total degree `D` whenever `12 ≤ D` and `2*(D - 12) + 5 ≤ k`.
2. **Multidegree PC lockout:** `1` CANNOT be derived in multidegree `(D₀, D₁, D₂)` whenever `4 ≤ D_i` and `2*(D_i - 4) + 5 ≤ k`.
3. **Exponential unbounded-degree sparse PC size lower bounds:** EVERY unbounded-degree dynamic PC
   refutation `L` (deriving `1`) satisfies BOTH the multidegree AND total-degree Schur-concave bounds! -/
theorem semaevS4_pc_degree_and_size_unconditional {K : Type*} [Field K] {k : ℕ}
    (hB2 : ∀ (_a : Fin 3) (_j : Fin k), 1 ≤ (2 : ℕ))
    (hchar : ∀ m : ℕ, 1 ≤ m → m ≤ k → (m : K) ≠ 0)
    (rem : ∀ (_a : Fin 3) (_j : Fin k), Fin 2 → K)
    (hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
    (a b xR c₀ c₁ c₂ : K) (w : ∀ _i : Fin 3, Fin k → K) (hw : ∀ i j, w i j ≠ 0) :
    let P := (semaevS4 (boxConst hB2 rem a) (boxConst hB2 rem b)
      (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
      (boxConst hB2 rem xR)).val
    (∀ D : ℕ, 12 ≤ D → 2 * (D - 12) + 5 ≤ k →
      ¬ TotalDegPC (k := fun _ => k) hB2 rem D P (mBoxOne (k := fun _ => k) hB2)) ∧
    (∀ D : Fin 3 → ℕ, (∀ i, 4 ≤ D i) → (∀ i, 2 * (D i - 4) + 5 ≤ k) →
      ¬ MultidegPC (k := fun _ => k) hB2 rem D P (mBoxOne (k := fun _ => k) hB2)) ∧
    (∀ (T D : ℕ) (L : List (MBoxPoly K (fun (_ : Fin 3) (_ : Fin k) => 2))),
      T ≤ k → 4 ≤ D → 2 * (D - 4) + 5 ≤ k - T →
      PCStep (k := fun _ => k) hB2 rem P L → mBoxOne (k := fun _ => k) hB2 ∈ L →
      Nat.choose k (D + 1) ≤ proofMonomialSize L * Nat.choose (k - T) (D + 1)) ∧
    (∀ (T D : ℕ) (L : List (MBoxPoly K (fun (_ : Fin 3) (_ : Fin k) => 2))),
      12 ≤ D → 2 * (D - 12) + 5 ≤ k - T →
      PCStep (k := fun _ => k) hB2 rem P L → mBoxOne (k := fun _ => k) hB2 ∈ L →
      (Nat.choose k T) ^ 3 ≤
        proofMonomialSize L *
          ((Nat.choose (k - ((D + 1) / 3 + 1)) T) ^ ((D + 1) % 3) *
           (Nat.choose (k - (D + 1) / 3) T) ^ (3 - (D + 1) % 3))) := by
  intro P
  have htop := semaevS4_box_top_part hB2 rem a b xR c₀ c₁ c₂ w
  have hmax : ∀ i : Fin 3, boxMaxDeg (fun _ : Fin k => 2) = k := by
    intro _; unfold boxMaxDeg; simp
  have hchar' : ∀ (i : Fin 3) (m : ℕ), 1 ≤ m → m ≤ boxMaxDeg (fun _ : Fin k => 2) → (m : K) ≠ 0 := by
    intro i m hm1 hm2; rw [hmax i] at hm2; exact hchar m hm1 hm2
  have hsum_s : ∑ i : Fin 3, (![4, 4, 4] : Fin 3 → ℕ) i = 12 := by decide
  have htop1 : ∀ e, (∀ i : Fin 3, boxDeg (e i) = (![4, 4, 4] : Fin 3 → ℕ) i) →
      P e = (1 : K) * mRaiseProd (k := fun _ => k) w ![4, 4, 4] (mBoxOne (k := fun _ => k) hB2) e := by
    intro e hall; rw [one_mul]; exact htop.2 e hall
  have hs4 : ∀ i : Fin 3, (![4, 4, 4] : Fin 3 → ℕ) i = 4 := fun i => by fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D h12 hD
    exact (totalDegPC_lockout hB2 hchar' rem w hw ![4, 4, 4] D (by rw [hsum_s]; omega)
      (by rw [hsum_s]; exact h12)
      (fun i => by rw [hsum_s, hmax i, hs4 i]; omega)
      1 one_ne_zero P htop.1 htop1).2
  · intro D h4 hD
    exact (multidegPC_lockout hB2 hchar' rem w hw ![4, 4, 4] D (by rw [hsum_s]; omega)
      (fun i => by rw [hs4 i]; exact h4 i)
      (fun i => by rw [hmax i, hs4 i]; have := hD i; omega)
      1 one_ne_zero P htop.1 htop1).2
  · intro T D L hTk h4 hDT hL h1
    exact (pc_multideg_size_lb (by omega : 0 < 3) hB2 hchar rem hrem0 w hw ![4, 4, 4]
      (by rw [hsum_s]; omega) 1 one_ne_zero P htop.1 htop1 T D hTk
      (fun i => by rw [hs4 i]; exact h4)
      (fun i => by rw [hs4 i]; omega) L hL h1).2
  · intro T D L h12 hDT hL h1
    exact pc_totalDeg_size_lb (by omega : 0 < 3) hB2 hchar rem hrem0 w hw ![4, 4, 4]
      (by rw [hsum_s]; omega) 1 one_ne_zero P htop.1 htop1 T D
      (by rw [hsum_s]; exact h12)
      (fun i => by rw [hsum_s, hs4 i]; omega) L hL h1

/-! ### HEADLINE 5C: Exact Kernel-Checked `secp256k1` & `NIST P-521` Semaev `S₃`/`S₄` Floors -/

/-- Fast kernel-friendly binomial helper via `Nat.descFactorial` (linear in `r`, kernel-verified). -/
private lemma lt_choose_of_mul_lt_descFactorial {n r M : ℕ}
    (h : M * r.factorial < n.descFactorial r) : M < Nat.choose n r := by
  have hpos := Nat.factorial_pos r
  have hmul : M * r.factorial < Nat.choose n r * r.factorial := by
    rwa [Nat.mul_comm (Nat.choose n r), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_eq_of_descFactorial {n r v : ℕ}
    (h : n.descFactorial r = v * r.factorial) : Nat.choose n r = v := by
  have h1 : r.factorial * Nat.choose n r = r.factorial * v := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, h, Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) h1

private lemma zmod_natCast_ne_zero_of_lt {p m : ℕ} (hp : 1 ≤ m) (hlt : m < p) :
    (m : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h
  have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **HEADLINE 5C — Literal Bitcoin `secp256k1` & `NIST P-521` Semaev `S₃`/`S₄` Dynamic PC & Macaulay Floors:**
Instantiates `semaevS3_pc_degree_and_size_unconditional` and `semaevS4_pc_degree_and_size_unconditional`
directly over the exact prime fields `ZMod Secp256k1.p` (`y² = x³ + 7`) and `ZMod p521_p`
(`y² = x³ - 3 x + p521_b`) with kernel-verified Macaulay matrix widths and sparse PC monomial-size floors:
1. **`secp256k1` `S₃` (`k = 85`):** PC degree `≥ 46` (locked at `D = 45`), Macaulay width `C(170, 46) > 2^139`,
   unbounded-degree sparse PC size `≥ 1,979,791,181` (`> 2^30`).
2. **`secp256k1` `S₄` (`k = 64`):** PC degree `≥ 42` (locked at `D = 41`), Macaulay width `C(192, 42) > 2^141`,
   unbounded-degree sparse PC size `≥ 123,121,431,443,729,940` (`> 2^56`).
3. **`NIST P-521` `S₃` (`k = 174`):** PC degree `≥ 90` (locked at `D = 89`), Macaulay width `C(348, 90) > 2^282`,
   unbounded-degree sparse PC size `≥ 482,106,187,488,880,783` (`> 2^58`).
4. **`NIST P-521` `S₄` (`k = 130`):** PC degree `≥ 75` (locked at `D = 74`), Macaulay width `C(390, 75) > 2^271`,
   unbounded-degree sparse PC size `≥ 1,477,294,451,229,287,448,576` (`> 2^70`). -/
theorem secp256k1_and_p521_semaev_pc_and_macaulay_floors :
    -- (A) Kernel-verified Macaulay matrix widths exceeding generic security levels (`2^128` / `2^260`):
    (2 ^ 139 < Nat.choose 170 46 ∧
     2 ^ 141 < Nat.choose 192 42 ∧
     2 ^ 282 < Nat.choose 348 90 ∧
     2 ^ 271 < Nat.choose 390 75) ∧
    -- (B) Literal `secp256k1` (`y² = x³ + 7` over `𝔽_{Secp256k1.p}`) Semaev `S₃` (`k = 85`):
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 85), Fin 2 → ZMod Secp256k1.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod Secp256k1.p) (w : ∀ _ : Fin 2, Fin 85 → ZMod Secp256k1.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 85), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem 7)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 85) hB2 rem 45 P (mBoxOne (k := fun _ => 85) hB2) ∧
      ∀ L, PCStep (k := fun _ => 85) hB2 rem P L → mBoxOne (k := fun _ => 85) hB2 ∈ L →
        1979791181 ≤ proofMonomialSize L) ∧
    -- (C) Literal `secp256k1` (`y² = x³ + 7` over `𝔽_{Secp256k1.p}`) Semaev `S₄` (`k = 64`):
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 64), Fin 2 → ZMod Secp256k1.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod Secp256k1.p) (w : ∀ _ : Fin 3, Fin 64 → ZMod Secp256k1.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 64), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem 7)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 64) hB2 rem 41 P (mBoxOne (k := fun _ => 64) hB2) ∧
      ∀ L, PCStep (k := fun _ => 64) hB2 rem P L → mBoxOne (k := fun _ => 64) hB2 ∈ L →
        123121431443729940 ≤ proofMonomialSize L) ∧
    -- (D) Literal `NIST P-521` (`y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`) Semaev `S₃` (`k = 174`):
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 174), Fin 2 → ZMod p521_p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod p521_p) (w : ∀ _ : Fin 2, Fin 174 → ZMod p521_p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 174), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 174) hB2 rem 89 P (mBoxOne (k := fun _ => 174) hB2) ∧
      ∀ L, PCStep (k := fun _ => 174) hB2 rem P L → mBoxOne (k := fun _ => 174) hB2 ∈ L →
        482106187488880783 ≤ proofMonomialSize L) ∧
    -- (E) Literal `NIST P-521` (`y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`) Semaev `S₄` (`k = 130`):
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 130), Fin 2 → ZMod p521_p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod p521_p) (w : ∀ _ : Fin 3, Fin 130 → ZMod p521_p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 130), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 130) hB2 rem 74 P (mBoxOne (k := fun _ => 130) hB2) ∧
      ∀ L, PCStep (k := fun _ => 130) hB2 rem P L → mBoxOne (k := fun _ => 130) hB2 ∈ L →
        1477294451229287448576 ≤ proofMonomialSize L) := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hsecp_gt : 200 < Secp256k1.p := by decide
  have hp521_gt : 200 < p521_p := by
    unfold p521_p
    have hpow : 2 ^ 8 ≤ 2 ^ 521 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact lt_choose_of_mul_lt_descFactorial (by decide)
  · exact lt_choose_of_mul_lt_descFactorial (by decide)
  · exact lt_choose_of_mul_lt_descFactorial (by decide)
  · exact lt_choose_of_mul_lt_descFactorial (by decide)
  · -- (B) secp256k1 S₃ (k = 85): locked at D = 45; size at T = 60, D = 15 (`C(85,60)^2 / C(77,60)^2`)
    intro rem hrem0 xR c₀ c₁ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 85 → (m : ZMod Secp256k1.p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS3 := semaevS3_pc_degree_and_size_unconditional hB2 hchar rem hrem0 0 7 xR c₀ c₁ w hw
    refine ⟨hS3.1 45 (by omega) (by omega), fun L hL h1 => ?_⟩
    have hsz := hS3.2.2.2 60 15 L (by omega) (by omega) hL h1
    have hC85 : Nat.choose 85 60 = Nat.choose 85 25 := by rw [← Nat.choose_symm (by omega : 60 ≤ 85)]
    have hC77 : Nat.choose 77 60 = Nat.choose 77 17 := by rw [← Nat.choose_symm (by omega : 60 ≤ 77)]
    have hval85 : Nat.choose 85 25 = 2182641305084642453688 :=
      choose_eq_of_descFactorial (by decide)
    have hval77 : Nat.choose 77 17 = 49053802362729780 :=
      choose_eq_of_descFactorial (by decide)
    have hred : (15 + 1) / 2 = 8 ∧ (15 + 1) % 2 = 0 := by decide
    rw [hred.1, hred.2, pow_zero, one_mul, show 2 - 0 = 2 by omega, show 85 - 8 = 77 by omega,
        hC85, hC77, hval85, hval77] at hsz
    have hdiv : 1979791181 * 49053802362729780 ^ 2 ≤ 2182641305084642453688 ^ 2 := by decide
    have hpos : 0 < 49053802362729780 ^ 2 := by decide
    exact Nat.le_of_mul_le_mul_right (le_trans hdiv hsz) hpos
  · -- (C) secp256k1 S₄ (k = 64): locked at D = 41; size at T = 59, D = 12 (`C(64,59)^3 / (C(59,59)*C(60,59)^2)`)
    intro rem hrem0 xR c₀ c₁ c₂ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 64 → (m : ZMod Secp256k1.p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS4 := semaevS4_pc_degree_and_size_unconditional hB2 hchar rem hrem0 0 7 xR c₀ c₁ c₂ w hw
    refine ⟨hS4.1 41 (by omega) (by omega), fun L hL h1 => ?_⟩
    have hsz := hS4.2.2.2 59 12 L (by omega) (by omega) hL h1
    have hC64 : Nat.choose 64 59 = 7624512 := by
      rw [← Nat.choose_symm (by omega : 59 ≤ 64)]
      exact choose_eq_of_descFactorial (by decide)
    have hC60 : Nat.choose 60 59 = 60 := by
      rw [← Nat.choose_symm (by omega : 59 ≤ 60)]; decide
    have hC59 : Nat.choose 59 59 = 1 := Nat.choose_self 59
    have hred : (12 + 1) / 3 = 4 ∧ (12 + 1) % 3 = 1 := by decide
    rw [hred.1, hred.2, pow_one, show 3 - 1 = 2 by omega, show 64 - (4 + 1) = 59 by omega,
        show 64 - 4 = 60 by omega, hC64, hC60, hC59, one_mul] at hsz
    have hdiv : 123121431443729940 * 60 ^ 2 ≤ 7624512 ^ 3 := by decide
    exact Nat.le_of_mul_le_mul_right (le_trans hdiv hsz) (by decide : 0 < 60 ^ 2)
  · -- (D) NIST P-521 S₃ (k = 174): locked at D = 89; size at T = 107, D = 34 (`C(174,35) / C(67,35)`)
    intro rem hrem0 xR c₀ c₁ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 174 → (m : ZMod p521_p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS3 := semaevS3_pc_degree_and_size_unconditional hB2 hchar rem hrem0
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c₀ c₁ w hw
    refine ⟨hS3.1 89 (by omega) (by omega), fun L hL h1 => ?_⟩
    have hsz := hS3.2.2.1 107 34 L (by omega) (by omega) (by omega) hL h1
    have hmul_f : 482106187488880783 * Nat.choose 67 35 ≤ Nat.choose 174 35 := by
      have hpos := Nat.factorial_pos 35
      apply Nat.le_of_mul_le_mul_left _ hpos
      have hL_id : (35 : ℕ).factorial * (482106187488880783 * Nat.choose 67 35) =
          482106187488880783 * (67 : ℕ).descFactorial 35 := by
        rw [← Nat.mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hR_id : (35 : ℕ).factorial * Nat.choose 174 35 = (174 : ℕ).descFactorial 35 :=
        (Nat.descFactorial_eq_factorial_mul_choose 174 35).symm
      rw [hL_id, hR_id]
      decide
    rw [show 174 - 107 = 67 by omega, show 34 + 1 = 35 by omega] at hsz
    exact Nat.le_of_mul_le_mul_right (le_trans hmul_f hsz) (Nat.choose_pos (by omega))
  · -- (E) NIST P-521 S₄ (k = 130): locked at D = 74; size at T = 125, D = 12 (`C(130,125)^3 / (C(125,125)*C(126,125)^2)`)
    intro rem hrem0 xR c₀ c₁ c₂ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 130 → (m : ZMod p521_p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS4 := semaevS4_pc_degree_and_size_unconditional hB2 hchar rem hrem0
      (-3 : ZMod p521_p) (p521_b : ZMod p521_p) xR c₀ c₁ c₂ w hw
    refine ⟨hS4.1 74 (by omega) (by omega), fun L hL h1 => ?_⟩
    have hsz := hS4.2.2.2 125 12 L (by omega) (by omega) hL h1
    have hC130 : Nat.choose 130 125 = 286243776 := by
      rw [← Nat.choose_symm (by omega : 125 ≤ 130)]
      exact choose_eq_of_descFactorial (by decide)
    have hC126 : Nat.choose 126 125 = 126 := by
      rw [← Nat.choose_symm (by omega : 125 ≤ 126)]; decide
    have hC125 : Nat.choose 125 125 = 1 := Nat.choose_self 125
    have hred : (12 + 1) / 3 = 4 ∧ (12 + 1) % 3 = 1 := by decide
    rw [hred.1, hred.2, pow_one, show 3 - 1 = 2 by omega, show 130 - (4 + 1) = 125 by omega,
        show 130 - 4 = 126 by omega, hC130, hC126, hC125, one_mul] at hsz
    have hdiv : 1477294451229287448576 * 126 ^ 2 ≤ 286243776 ^ 3 := by decide
    exact Nat.le_of_mul_le_mul_right (le_trans hdiv hsz) (by decide : 0 < 126 ^ 2)

/-! ## Section 6: Free-Oracle Index-Calculus Work Floor (`m = 2, 3`) & Factor-Base Degree Barrier -/

/-- **HEADLINE 6A — Free-Oracle Index-Calculus Work Floor (`m = 2` and `m = 3`):**
Even with a **zero-cost magical oracle** that solves every Semaev `S₃` (`m = 2`) or `S₄` (`m = 3`)
relation in `O(1)` time, collecting `F` relations and running sparse `O(F²)` linear algebra over a
group of order `n` (where each random target hits at most `F^m / m!` unordered `m`-sums):
1. For `m = 2` (`S₃`): total work `W₂ ≥ 2 n / F + F²` satisfies **`W₂³ ≥ 27 n²`** (`W₂ ≥ 3 n^{2/3}`),
   strictly WORSE than Pollard rho `O(n^{1/2})`!
2. For `m = 3` (`S₄`): total work `W₃ ≥ 6 n / F² + F²` satisfies **`W₃² ≥ 24 n`** (`W₃ ≥ √24 · √n`),
   NEVER beating Pollard rho even with an infinitely fast Gröbner oracle! -/
theorem indexCalculus_freeOracle_m2_m3_floor (n F W₂ W₃ : ℕ) (hF : 0 < F)
    (hW₂ : 2 * n ≤ F * (W₂ - F ^ 2)) (hW₂_ge : F ^ 2 ≤ W₂)
    (hW₃ : 6 * n ≤ F ^ 2 * (W₃ - F ^ 2)) (hW₃_ge : F ^ 2 ≤ W₃) :
    27 * n ^ 2 ≤ W₂ ^ 3 ∧ 24 * n ≤ W₃ ^ 2 := by
  constructor
  · -- AM-GM: `(x + x + y)^3 ≥ 27 * x^2 * y` with `x = n`, `y = F^3` after scaling by `F`:
    -- Here `W₂ = (W₂ - F²) + F²`, and `F * (W₂ - F²) ≥ 2 n`, so
    -- `(F * W₂)^3 = (F * (W₂ - F²) + F^3)^3 ≥ (2 n + F^3)^3 = (n + n + F^3)^3 ≥ 27 * n^2 * F^3`!
    have hF3 : 0 < F ^ 3 := Nat.pow_pos hF
    apply Nat.le_of_mul_le_mul_right _ hF3
    have hlin : 2 * n + F ^ 3 ≤ F * W₂ := by
      have h1 : F * (W₂ - F ^ 2) + F ^ 3 = F * W₂ := by
        zify [hW₂_ge]; ring
      omega
    have hamgm : 27 * n ^ 2 * F ^ 3 ≤ (2 * n + F ^ 3) ^ 3 := by
      -- `(2n + y)^3 - 27 n^2 y = (y - n)^2 (y + 8n) ≥ 0`!
      zify
      nlinarith [sq_nonneg ((F : ℤ) ^ 3 - (n : ℤ))]
    calc 27 * n ^ 2 * F ^ 3
        ≤ (2 * n + F ^ 3) ^ 3 := hamgm
      _ ≤ (F * W₂) ^ 3 := Nat.pow_le_pow_left hlin 3
      _ = W₂ ^ 3 * F ^ 3 := by ring
  · -- AM-GM: `(a + b)^2 ≥ 4 a b` with `a = F² * (W₃ - F²) ≥ 6 n`, `b = F⁴`:
    have hF4 : 0 < F ^ 4 := Nat.pow_pos hF
    apply Nat.le_of_mul_le_mul_right _ hF4
    have hlin : 6 * n + F ^ 4 ≤ F ^ 2 * W₃ := by
      have h1 : F ^ 2 * (W₃ - F ^ 2) + F ^ 4 = F ^ 2 * W₃ := by
        zify [hW₃_ge]; ring
      omega
    have hamgm : 24 * n * F ^ 4 ≤ (6 * n + F ^ 4) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((F : ℤ) ^ 4 - 6 * (n : ℤ))]
    calc 24 * n * F ^ 4
        ≤ (6 * n + F ^ 4) ^ 2 := hamgm
      _ ≤ (F ^ 2 * W₃) ^ 2 := Nat.pow_le_pow_left hlin 2
      _ = W₃ ^ 2 * F ^ 4 := by ring

/-- **HEADLINE 6B — Prime-Field Factor-Base Degree Barrier (Univariate & Multivariate Combinatorial Nullstellensatz):**
Over ANY field `K` (including prime fields `𝔽_p` such as `secp256k1` and `NIST P-521`):
1. **Univariate factor-base degree barrier:** ANY nonzero univariate polynomial `g ∈ K[X]` vanishing
   on a factor base `S ⊆ K` MUST have **`|S| ≤ g.natDegree`**! (For `secp256k1` at `|S| = 2^85`,
   `deg(g) ≥ 2^85`; for `P-521` at `|S| = 2^174`, `deg(g) ≥ 2^174` — ruling out any low-degree
   univariate factor-base relation over prime fields and forcing bit/radix decomposition.)
2. **Multivariate Alon Combinatorial Nullstellensatz (grid non-vanishing):** For ANY `m` finite
   sets `A : Fin m → Finset K` and ANY polynomial `P ∈ MvPolynomial (Fin m) K` whose degree in
   variable `i` is `< (A i).card` for every `i`, if `P` vanishes on the entire Cartesian grid
   `∏_i A_i`, then **`P = 0`** identically! -/
theorem primeField_factorBase_min_degree {K : Type*} [Field K] :
    (∀ (S : Finset K) (g : Polynomial K), g ≠ 0 → (∀ x ∈ S, g.eval x = 0) → S.card ≤ g.natDegree) ∧
    (∀ (m : ℕ) (A : Fin m → Finset K) (P : MvPolynomial (Fin m) K),
      (∀ i : Fin m, P.degreeOf i < (A i).card) →
      (∀ x : Fin m → K, (∀ i : Fin m, x i ∈ A i) → MvPolynomial.eval x P = 0) →
      P = 0) := by
  have huniv : ∀ (S : Finset K) (g : Polynomial K), g ≠ 0 → (∀ x ∈ S, g.eval x = 0) → S.card ≤ g.natDegree := by
    intro S g hg hvan
    have hsub : S.val ⊆ g.roots := by
      intro x hx
      rw [Polynomial.mem_roots hg]
      exact hvan x (Finset.mem_def.mpr hx)
    have hle : S.val ≤ g.roots := (Multiset.le_iff_subset S.nodup).mpr hsub
    calc S.card = Multiset.card S.val := rfl
      _ ≤ Multiset.card g.roots := Multiset.card_le_card hle
      _ ≤ g.natDegree := Polynomial.card_roots' g
  refine ⟨huniv, ?_⟩
  intro m
  induction m with
  | zero =>
    intro A P _ hvan
    have hconst : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
      ext d
      have hd0 : d = 0 := by ext i; exact i.elim0
      subst hd0
      simp only [MvPolynomial.coeff_C, ↓reduceIte]
      rw [MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hne; exact (hne (by ext i; exact i.elim0)).elim
      · intro hnot
        have h0 : P.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp hnot
        simp [h0]
    rw [hconst, hvan Fin.elim0 (fun i => i.elim0), map_zero]
  | succ m ih =>
    intro A P hdeg hvan
    -- Slice `P : MvPolynomial (Fin (m + 1)) K` by its exponent `r` in variable `0`!
    let mkExp : ℕ → (Fin m →₀ ℕ) → (Fin (m + 1) →₀ ℕ) := fun r d' =>
      Finsupp.equivFunOnFinite.symm (Fin.cons r (fun i => d' i))
    let tailExp : (Fin (m + 1) →₀ ℕ) → (Fin m →₀ ℕ) := fun d =>
      Finsupp.equivFunOnFinite.symm (fun i => d i.succ)
    have hmk_tail : ∀ d : Fin (m + 1) →₀ ℕ, mkExp (d 0) (tailExp d) = d := by
      intro d; ext j
      refine Fin.cases ?_ ?_ j
      · simp [mkExp]
      · intro i; simp [mkExp, tailExp]
    have htail_mk : ∀ (r : ℕ) (d' : Fin m →₀ ℕ), tailExp (mkExp r d') = d' := by
      intro r d'; ext i; simp [mkExp, tailExp]
    have hmk_zero : ∀ (r : ℕ) (d' : Fin m →₀ ℕ), mkExp r d' 0 = r := by
      intro r d'; simp [mkExp]
    have hmk_succ : ∀ (r : ℕ) (d' : Fin m →₀ ℕ) (i : Fin m), mkExp r d' i.succ = d' i := by
      intro r d' i; simp [mkExp]
    let slice : ℕ → MvPolynomial (Fin m) K := fun r =>
      ∑ d ∈ P.support.filter (fun d => d 0 = r), MvPolynomial.monomial (tailExp d) (P.coeff d)
    have hcoeff_slice : ∀ (r : ℕ) (d' : Fin m →₀ ℕ),
        (slice r).coeff d' = P.coeff (mkExp r d') := by
      intro r d'
      dsimp only [slice]
      rw [MvPolynomial.coeff_sum]
      by_cases hmem : mkExp r d' ∈ P.support
      · rw [Finset.sum_eq_single (mkExp r d')]
        · simp only [MvPolynomial.coeff_monomial, htail_mk, ↓reduceIte]
        · intro d hd hne
          rw [MvPolynomial.coeff_monomial]
          have hne_t : tailExp d ≠ d' := by
            intro hteq; apply hne
            have hd0 : d 0 = r := (Finset.mem_filter.mp hd).2
            rw [← hmk_tail d, hd0, hteq]
          simp [hne_t]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨hmem, hmk_zero r d'⟩)).elim
      · have hzero : P.coeff (mkExp r d') = 0 :=
          MvPolynomial.notMem_support_iff.mp hmem
        rw [hzero]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [MvPolynomial.coeff_monomial]
        have hne_t : tailExp d ≠ d' := by
          intro hteq
          have hd0 : d 0 = r := (Finset.mem_filter.mp hd).2
          have hd_mem : d ∈ P.support := (Finset.mem_filter.mp hd).1
          rw [← hmk_tail d, hd0, hteq] at hd_mem
          exact hmem hd_mem
        simp [hne_t]
    have hslice_deg : ∀ (r : ℕ) (i : Fin m), (slice r).degreeOf i < (A i.succ).card := by
      intro r i
      refine lt_of_le_of_lt ?_ (hdeg i.succ)
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro d' hd'
      have hne : P.coeff (mkExp r d') ≠ 0 := by
        rw [← hcoeff_slice r d']; exact MvPolynomial.mem_support_iff.mp hd'
      have hmemP : mkExp r d' ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      have hle := Finset.le_sup (f := fun d : Fin (m + 1) →₀ ℕ => d i.succ) hmemP
      rw [MvPolynomial.degreeOf_eq_sup]
      simpa [hmk_succ] using hle
    have hslice_van : ∀ (r : ℕ) (y : Fin m → K), (∀ i : Fin m, y i ∈ A i.succ) →
        MvPolynomial.eval y (slice r) = 0 := by
      intro r y hy
      by_cases hr_le : r ≤ P.degreeOf 0
      · let D0 := P.degreeOf 0
        let qy : Polynomial K := ∑ j ∈ Finset.range (D0 + 1),
          Polynomial.C (MvPolynomial.eval y (slice j)) * Polynomial.X ^ j
        have hqy_coeff : ∀ j : ℕ, qy.coeff j = if j ≤ D0 then MvPolynomial.eval y (slice j) else 0 := by
          intro j
          dsimp only [qy]
          have hsum_c : ∀ (s : Finset ℕ) (F : ℕ → Polynomial K),
              (∑ b ∈ s, F b).coeff j = ∑ b ∈ s, (F b).coeff j := by
            intro s F; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha _ => simp [Finset.sum_insert ha]
          rw [hsum_c]
          by_cases hj : j ≤ D0
          · rw [Finset.sum_eq_single j]
            · simp [hj]
            · intro b _ hne; simp [Ne.symm hne]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
          · simp only [hj, ↓reduceIte]
            refine Finset.sum_eq_zero fun b hb => ?_
            have hb_lt : b < D0 + 1 := Finset.mem_range.mp hb
            have hne : j ≠ b := by omega
            simp [hne]
        have hqy_deg : qy.natDegree ≤ D0 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          rw [hqy_coeff]; simp [show ¬(j ≤ D0) by omega]
        have hqy_eval : ∀ x : K, qy.eval x = MvPolynomial.eval (Fin.cons x y) P := by
          intro x
          dsimp only [qy]
          have hsum_e : ∀ (s : Finset ℕ) (F : ℕ → Polynomial K),
              (∑ b ∈ s, F b).eval x = ∑ b ∈ s, (F b).eval x := by
            intro s F; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha, ih]
          rw [hsum_e]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          -- Expand each `eval y (slice j)` and regroup over `P.support`!
          have hslice_eval : ∀ j : ℕ, MvPolynomial.eval y (slice j) * x ^ j =
              ∑ d ∈ P.support.filter (fun d => d 0 = j),
                P.coeff d * ∏ i : Fin (m + 1), (Fin.cons x y i) ^ (d i) := by
            intro j
            dsimp only [slice]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd0 : d 0 = j := (Finset.mem_filter.mp hd).2
            rw [MvPolynomial.eval_monomial, Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, hd0]
            have hprod : (tailExp d).prod (fun i k => y i ^ k) = ∏ i : Fin m, y i ^ d i.succ := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp [tailExp]
            rw [hprod]; ring
          simp_rw [hslice_eval]
          rw [MvPolynomial.eval_eq']
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : Fin (m + 1) →₀ ℕ => d 0)
            (t := Finset.range (D0 + 1))]
          intro d hd
          rw [Finset.mem_range]
          have hle : d 0 ≤ D0 := by
            dsimp only [D0]; rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun e : Fin (m + 1) →₀ ℕ => e 0) hd
          omega
        have hqy_zero : qy = 0 := by
          by_contra hne
          have hcard := huniv (A 0) qy hne fun x hx => by
            rw [hqy_eval x]
            exact hvan (Fin.cons x y) (fun i => Fin.cases hx hy i)
          have := hdeg 0
          dsimp only [D0] at hqy_deg
          omega
        have hcr := hqy_coeff r
        rw [hqy_zero, Polynomial.coeff_zero] at hcr
        have hr_le' : r ≤ D0 := hr_le
        simpa [hr_le'] using hcr.symm
      · -- `r > P.degreeOf 0`: `slice r = 0` directly!
        have hs0 : slice r = 0 := by
          ext d'; rw [hcoeff_slice]; simp only [AddMonoidAlgebra.coeff_zero]
          by_contra hne
          have hmemP : mkExp r d' ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
          have hle : (mkExp r d') 0 ≤ P.degreeOf 0 := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun e : Fin (m + 1) →₀ ℕ => e 0) hmemP
          rw [hmk_zero] at hle; omega
        rw [hs0, map_zero]
    ext d
    have hsr0 : slice (d 0) = 0 := ih (fun i => A i.succ) (slice (d 0)) (hslice_deg (d 0)) (hslice_van (d 0))
    have h1 := hcoeff_slice (d 0) (tailExp d)
    rw [hmk_tail d, hsr0] at h1
    simpa using h1.symm



end Secp384k1Fortress.SemaevPCBounds
