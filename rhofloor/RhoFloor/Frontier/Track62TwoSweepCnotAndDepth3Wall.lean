module

public import RhoFloor.Frontier.Track59Depth2LinearViaWeil
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Two sequential non-cascading sweeps, arbitrary pivots, disjoint
layers, and the geometric profile of the depth-three deletion inequalities. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Track59 AlmanSuperlogRigidityFloor Matrix Finset
local notation "𝔽" => ZMod 2
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Bin (ι : Type) := Matrix ι ι 𝔽

/-- Each pair has control first and target second. -/
structure NonCascadingCnotLayer (ι : Type) where
  gates : List (ι × ι)
  proper : ∀ g ∈ gates, g.1 ≠ g.2
  order : gates.Pairwise (fun g h => g.2 ≠ h.1)

def NonCascadingCnotLayer.length (L : NonCascadingCnotLayer ι) := L.gates.length

def cnotStep (M : Bin ι) (g : ι × ι) : Bin ι :=
  .of fun i j => if i = g.2 then M i j + M g.1 j else M i j

def evalCnotLayer (L : NonCascadingCnotLayer ι) := L.gates.foldl cnotStep (1 : Bin ι)

private theorem step_nnz (M : Bin ι) (g : ι × ι)
    (hc : ∀ j, M g.1 j = (1 : Bin ι) g.1 j) :
    matNnz (cnotStep M g) ≤ matNnz M + 1 := by
  unfold matNnz
  refine le_trans (card_le_card ?_) (card_insert_le (g.2,g.1) _)
  rintro ⟨i,j⟩ h
  simp only [mem_filter,mem_univ,true_and,mem_insert,Prod.mk.injEq] at *
  by_cases e : i = g.2 ∧ j = g.1
  · exact .inl e
  right
  by_cases hi : i = g.2
  · have hj : g.1 ≠ j := fun hj => e ⟨hi,hj.symm⟩
    simpa [cnotStep,hi,hc,Matrix.one_apply,hj] using h
  simpa [cnotStep,hi] using h

private theorem sweep_nnz (L : List (ι × ι)) (M : Bin ι)
    (ho : L.Pairwise (fun g h => g.2 ≠ h.1))
    (hc : ∀ g ∈ L, ∀ j, M g.1 j = (1 : Bin ι) g.1 j) :
    matNnz (L.foldl cnotStep M) ≤ matNnz M + L.length := by
  induction L generalizing M with
  | nil => simp
  | cons g l ih =>
    obtain ⟨h,hp⟩ := List.pairwise_cons.mp ho
    have hs := step_nnz M g (hc g (by simp))
    have hm := ih (cnotStep M g) hp (by
      intro f hf j
      simpa [cnotStep,Ne.symm (h f hf)] using hc f (by simp [hf]) j)
    rw [List.foldl_cons,List.length_cons]
    omega

theorem nonCascadingCnotLayer_nnz_le (L : NonCascadingCnotLayer ι) :
    matNnz (evalCnotLayer L) ≤ Fintype.card ι + L.length := by
  have e : matNnz (1 : Bin ι) = Fintype.card ι := by
    simp only [matNnz,card_filter,Fintype.sum_prod_type]
    simp [Matrix.one_apply]
  exact (sweep_nnz _ _ L.order (by simp)).trans (by rw [e]; rfl)

theorem matrixRigidity_perm_invariant {K : Type*} [Field K] (M : Matrix ι ι K)
    (P Q : Equiv.Perm ι) (r : ℕ) :
    matrixRigidity (P.permMatrix K * M * Q.permMatrix K) r = matrixRigidity M r := by
  rw [Equiv.Perm.permMatrix,Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  exact matrixRigidity_submatrix_equiv M P Q.symm r

private theorem nnz_reindex {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (M : Matrix α β 𝔽) (e : γ ≃ α) (f : δ ≃ β) :
    matNnz (M.submatrix e f) = matNnz M := by
  rw [← matHammingDist_zero_right,← matHammingDist_zero_right M]
  exact matHammingDist_submatrix_equiv M 0 e f

variable {p B : ℕ} [Fact p.Prime]
def PaleyTarget (M : Bin (ZMod p)) :=
  M = legendreHankelF2 p ∨ M = circulantLegendreToeplitzF2 p

/-- The factors are arbitrary, so triangularity and the pivot strategy
impose no extra proof obligations. Two full diagonals are discounted. -/
theorem optimalPivot_PLU_legendreHankel_fillIn_gt_logSq (hB : 128 ≤ B)
    (lo : 2^B ≤ p) (hi : p < 2^(B+1)) {M : Bin (ZMod p)} (hm : PaleyTarget M)
    (P Q : Equiv.Perm (ZMod p)) (L U : Bin (ZMod p)) (he : L*U = M.submatrix P Q) :
    (p:ℝ)*B^2/1150 < (matNnz L:ℝ) + matNnz U - 2*p := by
  let e := (Fintype.equivFinOfCardEq (ZMod.card p)).symm
  let C : Depth2LinearCircuit p :=
    ⟨p,L.submatrix (Equiv.refl _) e,U.submatrix e (Equiv.refl _),0⟩
  have hc : C.eval = M.submatrix P Q := by
    rw [← he]
    ext i j
    simp only [Depth2LinearCircuit.eval,C,add_zero,Matrix.mul_apply,submatrix_apply,Equiv.refl_apply]
    exact Equiv.sum_comp e (fun k => L i k * U k j)
  have t := depth2_wireSize_gt_logSq hB lo hi C (by
    intro r
    rw [hc,matrixRigidity_submatrix_equiv]
    rcases hm with rfl|rfl
    · rfl
    · exact circulantLegendreToeplitzF2_rigidity_eq _ _)
  have hz : matNnz (0 : Bin (ZMod p)) = 0 := by simp [matNnz]
  simp only [Depth2LinearCircuit.wireSize,C,nnz_reindex,hz,add_zero,Nat.cast_add] at t
  have hb : (128:ℝ) ≤ B := by exact_mod_cast hB
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h2 : 128^2 ≤ (B:ℝ)^2 := by gcongr
  linarith [mul_le_mul_of_nonneg_left h2 hp.le]

theorem twoSweepCnot_legendreHankel_gt_logSq (hB : 128 ≤ B)
    (lo : 2^B ≤ p) (hi : p < 2^(B+1)) {M : Bin (ZMod p)} (hm : PaleyTarget M)
    (P Q : Equiv.Perm (ZMod p)) (L U : NonCascadingCnotLayer (ZMod p))
    (he : evalCnotLayer L * evalCnotLayer U = M.submatrix P Q) :
    (p:ℝ)*B^2/1150 < (L.length:ℝ) + U.length := by
  have h := optimalPivot_PLU_legendreHankel_fillIn_gt_logSq hB lo hi hm P Q _ _ he
  have lim (A : NonCascadingCnotLayer (ZMod p)) :
      (matNnz (evalCnotLayer A):ℝ) ≤ (p:ℝ) + A.length := by
    exact_mod_cast (show matNnz (evalCnotLayer A) ≤ p + A.length by
      simpa [ZMod.card] using nonCascadingCnotLayer_nnz_le A)
  linarith [lim L,lim U]

/-- On targets the permutation gives the distinct controls. Its values
away from the targets are ignored. -/
structure MatchingLayer (ι : Type) where
  target : ι → Bool
  control : Equiv.Perm ι
  disjoint : ∀ i, target i → target (control i) = false

def matchingEval : List (MatchingLayer ι) → Bin ι
  | [] => 1
  | g::l => .of fun i j => matchingEval l i j +
      if g.target i then matchingEval l (g.control i) j else 0

def rowSupport (M : Bin ι) (i : ι) := univ.filter fun j => M i j ≠ 0

theorem matching_weight (l : List (MatchingLayer ι)) (i : ι) :
    (rowSupport (matchingEval l) i).card ≤ 2^l.length := by
  induction l generalizing i with
  | nil =>
    apply card_le_one.mpr
    intro j hj k hk
    simp [rowSupport,matchingEval,Matrix.one_apply] at hj hk
    exact hj.symm.trans hk
  | cons g l ih =>
    have h : rowSupport (matchingEval (g::l)) i ⊆ rowSupport (matchingEval l) i ∪
        rowSupport (matchingEval l) (g.control i) := by
      intro j
      simp only [rowSupport,mem_filter,mem_union,mem_univ,true_and,matchingEval,Matrix.of_apply]
      split <;> grind
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    rw [List.length_cons,pow_succ,mul_two]
    exact Nat.add_le_add (ih i) (ih _)

private theorem residue_card (hp : p % 8 = 3) :
    (univ.filter fun u : ZMod p => quadraticChar (ZMod p) u = -1).card = (p-1)/2 := by
  let c := quadraticChar (ZMod p)
  let w := fun x => if c x = -1 then (1:ℤ) else 0
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h (x : ZMod p) : 2 * w x + c x = 1 - (if x = 0 then 1 else 0) := by
    by_cases hx : x = 0
    · simp [w,c,hx]
    have := quadraticChar_eq_neg_one_iff_not_one hx
    unfold w c; split_ifs <;> grind
  have t := Finset.sum_congr (s₁ := univ) rfl (fun i _ => h i)
  have e : ∑ x, c x = 0 := quadraticChar_sum_zero hc
  rw [Finset.sum_add_distrib,← Finset.mul_sum,e,Finset.sum_sub_distrib] at t
  have hw : ∑ x, w x = ((univ.filter fun x => c x = -1).card : ℤ) := sum_boole _ _
  rw [hw] at t
  simp only [ZMod.card,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_eq',mem_univ,↓reduceIte] at t
  unfold c at t
  omega

theorem parallelMatching_depth (hp : p % 8 = 3) {M : Bin (ZMod p)} (hm : PaleyTarget M)
    (P Q : Equiv.Perm (ZMod p)) (l : List (MatchingLayer (ZMod p)))
    (he : matchingEval l = M.submatrix P Q) : Nat.clog 2 ((p-1)/2) ≤ l.length := by
  have h := matching_weight l 0
  rw [he] at h
  apply Nat.clog_le_of_le_pow
  refine le_trans (le_of_eq ?_) h
  rw [← residue_card hp, rowSupport, card_filter,card_filter]
  rcases hm with rfl|rfl
  · exact Fintype.sum_equiv (Q.trans (Equiv.addLeft (P 0))).symm _ _ (by
      intro x
      simp [legendreHankelF2,polyLegendreMatrix])
  · exact Fintype.sum_equiv (Q.trans (Equiv.subLeft (P 0))).symm _ _ (by
      intro x
      simp [circulantLegendreToeplitzF2])

section Profile
/-- A single bucket, repeated in the two vertex layers and the diagonal
of the middle edge array. -/
def bucket (p : ℝ) (a : ℕ) := 4*p*(3/4)^a

theorem depth3_geometricProfile_wireMass_eq (p : ℝ) :
    HasSum (fun a => 3 * bucket p a) (48*p) := by
  have h := (hasSum_geometric_of_lt_one (r := (3/4:ℝ)) (by norm_num)
    (by norm_num)).mul_left (4*p)
  rw [show (48:ℝ)*p = 3 * (4*p*(1-3/4)⁻¹) by ring]
  exact h.mul_left 3

def rankTail (p : ℝ) (j : ℕ) := ∑' a : ℕ, bucket p (j+a) / 2^(j+a)
def rankCut (p : ℝ) (j k : ℕ) := (rankTail p j + rankTail p k)/2
def pathCut (p : ℝ) (j k : ℕ) :=
  (∑ a ∈ Finset.range (min j k), 4^a * bucket p a)/4

private theorem rankTail_eq (p : ℝ) (j : ℕ) : rankTail p j = 32/5*p*(3/8)^j := by
  have h := (hasSum_geometric_of_lt_one (r := (3/8:ℝ)) (by norm_num)
    (by norm_num)).mul_left (4*p*(3/8)^j)
  have he (a : ℕ) : bucket p (j+a) / 2^(j+a) = 4*p*(3/8)^j * (3/8)^a := by
    rw [bucket,mul_div_assoc,← div_pow,show (3/4:ℝ)/2 = 3/8 by norm_num,pow_add]; ring
  unfold rankTail
  simp_rw [he]
  rw [h.tsum_eq]; ring

theorem depth3_geometricProfile_cuts {p : ℝ} (hp : 0 < p) (j k : ℕ) :
    16/5*p*(3/8)^min j k ≤ rankCut p j k ∧
    pathCut p j k = p*(3^min j k-1)/2 := by
  constructor
  · rw [rankCut,rankTail_eq,rankTail_eq]
    rcases min_choice j k with h|h <;> rw [h] <;>
      linarith [show (0:ℝ) < p*(3/8)^j by positivity,show (0:ℝ) < p*(3/8)^k by positivity]
  · have he (a : ℕ) : 4^a * bucket p a = 4*p*3^a := by
      rw [bucket,← mul_assoc,mul_comm (4^a),mul_assoc,← mul_pow]; norm_num
    unfold pathCut
    simp_rw [he]
    rw [← Finset.mul_sum,geom_sum_eq (by norm_num : (3:ℝ) ≠ 1)]
    ring

private theorem quadratic_minorant (m : ℕ) :
    1 + (m:ℝ)/8 + m*(m-1:ℝ)/128 ≤ (9/8:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have hm : 0 ≤ (m:ℝ)*(m-1:ℝ) := by
      cases m with
      | zero => norm_num
      | succ m => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith

private theorem profile_growth {m : ℕ} (hm : 1 ≤ m) {p r s : ℝ} (hp : 0 < p)
    (hr : 16/5*p*(3/8)^m ≤ r) (hs : p*(3^m-1)/2 ≤ s) :
    p ≤ r*2^(2*m) ∧ p^2*(9/8)^m ≤ r*s := by
  have hm3 : 3 ≤ (3:ℝ)^m := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hm
  have h1 : 3*p*(3/8)^m ≤ r := by
    linarith [show 0 < p*(3/8)^m by positivity]
  have h2 : p*3^m/3 ≤ s := by nlinarith
  constructor
  · calc
      p ≤ 3*p*(3/2)^m := by
        have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2) (n := m)
        nlinarith
      _ = 3*p*(3/8)^m*2^(2*m) := by
        rw [pow_mul,mul_assoc (3*p),← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  · calc
      _ = (3*p*(3/8)^m)*(p*3^m/3) := by
        rw [show (9/8:ℝ) = (3/8)*3 by norm_num,mul_pow]; ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) ((show 0 ≤ 3*p*(3/8)^m by positivity).trans h1)

/-- All positive integer threshold pairs, without a truncation at B.
The conclusion is stated with denominators cleared and also holds for
larger rank and path budgets. -/
theorem depth3_geometricProfile_beats_t57_and_sss {j k B : ℕ} {p r s : ℝ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (lo : 2^B ≤ p)
    (hr : rankCut p j k ≤ r) (hs : pathCut p j k ≤ s) :
    0 < r ∧ (r^2 ≤ p → p^2*(B:ℝ)^2/4200 < r*s) ∧
      p^2 * Real.logb 2 (p/r) / 10 < r*s := by
  let m := min j k
  have hp : 0 < p := lt_of_lt_of_le (by positivity) lo
  obtain ⟨h1,h2⟩ := depth3_geometricProfile_cuts hp j k
  rw [h2] at hs
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (h1.trans hr)
  obtain ⟨h3,h4⟩ := profile_growth (le_min hj hk) hp (h1.trans hr) hs
  have h5 := quadratic_minorant m
  refine ⟨hr0,?_,?_⟩
  · intro h
    have hm : p ≤ 2^(4*m) := by
      apply le_of_mul_le_mul_left _ hp
      calc
        p*p ≤ (r*2^(2*m))^2 := by rw [← sq]; gcongr
        _ = r^2*2^(4*m) := by rw [mul_pow,← pow_mul,show 2*m*2 = 4*m by omega]
        _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
    have hb : B ≤ 4*m := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (lo.trans hm)
    have hsq : (B:ℝ)^2 ≤ (4*m:ℝ)^2 := by gcongr; exact_mod_cast hb
    rw [mul_div_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (show (B:ℝ)^2/4200 < (9/8:ℝ)^m by nlinarith [Nat.cast_nonneg (α := ℝ) m])
      (sq_pos_of_pos hp)) h4
  · have hl : Real.logb 2 (p/r) ≤ ((2*m:ℕ):ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast,
        div_le_iff₀ hr0,mul_comm]
      exact h3
    push_cast at hl
    rw [mul_div_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (show Real.logb 2 (p/r)/10 < (9/8:ℝ)^m by nlinarith [sq_nonneg ((m:ℝ)-5)])
      (sq_pos_of_pos hp)) h4

/-- The balanced threshold implication for depth d+1 with d middle
layers. The hypothesis is the deletion inequality for each common cutoff. -/
theorem depth_deletion_threshold {d : ℕ} (hd : 1 ≤ d) {S r R : ℝ} (hr : 0 < r)
    (hrs : r ≤ S) (cut : ∀ Δ : ℝ, 1 ≤ Δ → d*S ≤ r*Δ → R ≤ S*(1+Δ)^d) :
    r^d*R ≤ (d+1:ℝ)^d * S^(d+1) := by
  have hS := hr.trans_le hrs
  let Δ := (d:ℝ)*S/r
  have h : r*Δ = d*S := by unfold Δ; field_simp
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hΔ : 1 ≤ Δ := (mul_le_mul_iff_right₀ hr).mp (by nlinarith)
  calc
    _ ≤ r^d*(S*(1+Δ)^d) := mul_le_mul_of_nonneg_left (cut Δ hΔ h.ge) (by positivity)
    _ = (r*(1+Δ))^d*S := by rw [mul_pow]; ring
    _ ≤ ((d+1:ℝ)*S)^d*S := by gcongr ?_^d*S; nlinarith
    _ = _ := by rw [mul_pow,pow_succ]; ring

theorem depth3_threshold {S r R p C : ℝ} (hr : 0 < r) (hrs : r ≤ S)
    (cut : ∀ Δ : ℝ, 1 ≤ Δ → 2*S ≤ r*Δ → R ≤ S*(1+Δ)^2)
    (h : 9*C^3*p^3 < r^2*R) : C*p < S := by
  have ht := depth_deletion_threshold (d := 2) (by decide) hr hrs (R := R) (by simpa using cut)
  norm_num at ht
  by_contra! he
  have h3 : S^3 ≤ (C*p)^3 := by have := hr.trans_le hrs; gcongr
  rw [mul_pow] at h3
  linarith

/-- A matrix-level deletion certificate, with the rank and the residual
entry count recorded before optimizing the cutoff. -/
def DeletionBound (M : Bin ι) (d : ℕ) (S : ℝ) :=
  ∀ Δ : ℝ, 1 ≤ Δ → ∃ A : Bin ι, A.rank * Δ ≤ d*S ∧
    (matHammingDist M A : ℝ) ≤ S*(1+Δ)^d

omit [DecidableEq ι] in
theorem rigidity_deletion_threshold {d r : ℕ} {S : ℝ} {M : Bin ι} (hd : 1 ≤ d)
    (hr : 0 < r) (hrs : (r : ℝ) ≤ S) (h : DeletionBound M d S) :
    (r : ℝ)^d * matrixRigidity M r ≤ (d+1:ℝ)^d * S^(d+1) := by
  apply depth_deletion_threshold hd (by exact_mod_cast hr) hrs
  intro Δ hΔ hcut
  obtain ⟨A,hA,he⟩ := h Δ hΔ
  have ha : (A.rank : ℝ) ≤ r :=
    (mul_le_mul_iff_left₀ (by linarith : 0 < Δ)).mp (hA.trans hcut)
  refine le_trans ?_ he
  exact_mod_cast matrixRigidity_le_of_rank_le (A := M) (show A.rank ≤ r by exact_mod_cast ha)

open Filter in
theorem depth3_superlinear_of_rigidity (M : (p : ℕ) → Bin (Fin p)) (S : ℕ → ℝ) (r : ℕ → ℕ)
    (h : ∀ᶠ p : ℕ in atTop, 0 < r p ∧ (r p : ℝ) ≤ S p ∧ DeletionBound (M p) 2 (S p))
    (growth : ∀ C : ℝ, ∀ᶠ p : ℕ in atTop,
      C*(p:ℝ)^3 < (r p:ℝ)^2 * matrixRigidity (M p) (r p)) :
    ∀ C : ℝ, ∀ᶠ p : ℕ in atTop, C*p < S p := by
  intro C
  filter_upwards [h,growth (9*C^3)] with p hp hg
  obtain ⟨hr,hrs,hcut⟩ := hp
  have hh := rigidity_deletion_threshold (by decide : 1 ≤ 2) hr hrs hcut
  norm_num at hh
  by_contra! he
  have h3 : S p ^ 3 ≤ (C*p)^3 := by
    have hpos : 0 < S p := lt_of_lt_of_le (by exact_mod_cast hr) hrs
    gcongr
  rw [mul_pow] at h3
  linarith

end Profile
end RhoFloor.Track62
