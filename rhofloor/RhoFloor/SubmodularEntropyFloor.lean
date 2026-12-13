module

public import Mathlib.Algebra.BigOperators.Field
public import RhoFloor.CircuitDefs
public import RhoFloor.ProtocolBIP340
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Finite Shannon entropy and secp256k1

All entropies are in bits. Gibbs' inequality gives a conditional entropy bound for
any candidate conditional mass function. Choosing the posterior gives equality,
choosing a coarser posterior proves data processing, and choosing the estimator's
error model gives Fano's inequality.

For tuple projections, the coordinate chain rule turns a cover into a sum of
conditional entropy bounds. Uniform distributions then give cardinality bounds.
-/

@[expose] public section

namespace RhoFloor.SubmodularEntropyFloor

open Finset
open scoped BigOperators
noncomputable section

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

structure FinDist (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ w, 0 ≤ p w
  sum_eq_one : ∑ w, p w = 1

variable (μ : FinDist Ω)

def entTerm (x : ℝ) : ℝ := if x ≤ 0 then 0 else -x * Real.logb 2 x

def shannonEntropy (ν : FinDist α) := ∑ x, entTerm (ν.p x)

def FinDist.map (X : Ω → α) : FinDist α := by
  classical
  exact {
    p := fun x => ∑ w ∈ univ.filter (fun w => X w = x), μ.p w
    nonneg := fun _ => sum_nonneg fun w _ => μ.nonneg w
    sum_eq_one := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simpa using μ.sum_eq_one }

abbrev H (X : Ω → α) := shannonEntropy (μ.map X)

def condEntropy (X : Ω → α) (Y : Ω → β) := H μ (fun w => (X w, Y w)) - H μ Y

def mutualInfo (X : Ω → α) (Y : Ω → β) := H μ X - condEntropy μ X Y

def binEnt (p : ℝ) := entTerm p + entTerm (1-p)

private theorem term_eq {p : ℝ} (hp : 0 ≤ p) : entTerm p = -p * Real.logb 2 p := by
  rcases hp.eq_or_lt with h | h
  · simp [← h, entTerm]
  · simp [entTerm, h.not_ge]

theorem shannonEntropy_nonneg : 0 ≤ shannonEntropy μ := by
  apply sum_nonneg
  intro w _
  have h := single_le_sum (fun j _ => μ.nonneg j) (mem_univ w)
  rw [μ.sum_eq_one] at h
  rw [term_eq (μ.nonneg w), neg_mul, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (μ.nonneg w) (Real.logb_nonpos (by norm_num) (μ.nonneg w) h)

private theorem transfer (X : Ω → α) (f : α → ℝ) :
    ∑ x, (μ.map X).p x * f x = ∑ w, μ.p w * f (X w) := by
  classical
  simp only [FinDist.map, sum_mul, sum_filter]
  rw [sum_comm]
  simp

private theorem H_eq (X : Ω → α) :
    H μ X = -(∑ w, μ.p w * Real.logb 2 ((μ.map X).p (X w))) := by
  rw [← transfer μ X (fun x => Real.logb 2 ((μ.map X).p x))]
  simp [shannonEntropy, term_eq, FinDist.nonneg, sum_neg_distrib]

private theorem H_congr {X : Ω → α} {Y : Ω → β}
    (h : ∀ u v, X u = X v ↔ Y u = Y v) : H μ X = H μ Y := by
  rw [H_eq, H_eq]
  congr 1
  apply sum_congr rfl
  intro w _
  have e : (μ.map X).p (X w) = (μ.map Y).p (Y w) := by
    classical
    change ∑ v ∈ univ.filter (fun v => X v = X w), μ.p v = _
    have e : univ.filter (fun v => X v = X w) = univ.filter (fun v => Y v = Y w) := by
      ext v; simp [h]
    rw [e]; rfl
  rw [e]

private theorem H_pair_factors (X : Ω → α) (Y : Ω → β)
    (h : ∀ u v, X u = X v → Y u = Y v) : H μ (fun w => (X w, Y w)) = H μ X := by
  apply H_congr
  exact fun u v => Prod.ext_iff.trans ⟨And.left, fun e => ⟨e, h u v e⟩⟩

theorem entropy_chain_rule (X : Ω → α) (Y : Ω → β) :
    H μ (fun w => (X w,Y w)) = H μ Y + condEntropy μ X Y := by unfold condEntropy; ring

private theorem gibbs_point {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h | h
  · simpa [← h] using hq
  have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hs h) h)) hp
  rw [Real.log_div (hs h).ne' h.ne'] at t
  rw [Real.log_div h.ne' (hs h).ne']
  have e : p * (q / p - 1) = q - p := by field_simp
  rw [e] at t
  linarith

private theorem gibbs {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hs : ∀ x, 0 < p x → 0 < q x) (hm : ∑ x, q x ≤ ∑ x, p x) :
    0 ≤ ∑ x, p x * Real.logb 2 (p x / q x) := by
  have t := sum_le_sum (s := univ) (fun x _ => gibbs_point (hp x) (hq x) (hs x))
  rw [sum_sub_distrib] at t
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))

theorem klDiv_nonneg (ν : FinDist Ω) (hs : ∀ w, 0 < μ.p w → 0 < ν.p w) :
    0 ≤ ∑ w, μ.p w * Real.logb 2 (μ.p w / ν.p w) :=
  gibbs μ.nonneg ν.nonneg hs (by rw [μ.sum_eq_one, ν.sum_eq_one])

private theorem cross_bound (q : Ω → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hs : ∀ x, 0 < μ.p x → 0 < q x) (hm : ∑ x, q x ≤ 1) :
    shannonEntropy μ ≤ -(∑ x, μ.p x * Real.logb 2 (q x)) := by
  have t := gibbs μ.nonneg hq hs (by rwa [μ.sum_eq_one])
  have e (x) : μ.p x * Real.logb 2 (μ.p x / q x) =
      μ.p x * Real.logb 2 (μ.p x) - μ.p x * Real.logb 2 (q x) := by
    rcases (μ.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [Real.logb_div h.ne' (hs x h).ne', mul_sub]
  simp_rw [e] at t
  rw [sum_sub_distrib] at t
  simp only [shannonEntropy, term_eq (μ.nonneg _), neg_mul, sum_neg_distrib]
  linarith

def support : Finset Ω := by classical exact univ.filter fun w => 0 < μ.p w

private theorem support_bound (s : Finset Ω) (hs : ∀ x, 0 < μ.p x → x ∈ s) :
    shannonEntropy μ ≤ Real.logb 2 s.card := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, 0 < μ.p w := by
    by_contra! h
    have e (w) := le_antisymm (h w) (μ.nonneg w)
    simpa [e] using μ.sum_eq_one
  have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨w, hs w hw⟩
  let q := fun x => if x ∈ s then (s.card : ℝ)⁻¹ else 0
  have hq (x) : 0 ≤ q x := by dsimp [q]; split <;> positivity
  have t := cross_bound μ q hq (fun x h => by simp [q, hs x h, hc]) (by
    simp [q, hc.ne', sum_ite_mem])
  have e (x) : μ.p x * Real.logb 2 (q x) = μ.p x * (-Real.logb 2 s.card) := by
    rcases (μ.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · simp [q, hs x h, Real.logb_inv]
  simpa only [e, ← sum_mul, μ.sum_eq_one, one_mul, neg_neg] using t

theorem shannonEntropy_le_log2_support : shannonEntropy μ ≤ Real.logb 2 (support μ).card := by
  classical exact support_bound μ _ fun x hx => by simpa [support] using hx

def uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  p _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by simp [Fintype.card_ne_zero]

theorem shannonEntropy_uniform_eq_log2 [Nonempty α] :
    shannonEntropy (uniform α) = Real.logb 2 (Fintype.card α) := by
  simp [shannonEntropy, term_eq, uniform, inv_nonneg, Real.logb_inv, Fintype.card_ne_zero]

private theorem map_uniform_inj [Nonempty Ω] {X : Ω → α} (hi : Function.Injective X) :
    H (uniform Ω) X = Real.logb 2 (Fintype.card Ω) := by
  classical
  rw [H_eq]
  have e (w : Ω) : ((uniform Ω).map X).p (X w) = (uniform Ω).p w := by
    simp [FinDist.map, sum_filter, hi.eq_iff]
  simp_rw [e]
  simp [uniform, Real.logb_inv, Fintype.card_ne_zero]

private theorem mass_at (X : Ω → α) (w : Ω) : μ.p w ≤ (μ.map X).p (X w) := by
  classical
  exact single_le_sum (fun i _ => μ.nonneg i) (mem_filter.mpr ⟨mem_univ w, rfl⟩)

private theorem row_sum (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x, (μ.map (fun w => (X w,Y w))).p (x,y) = (μ.map Y).p y := by
  classical
  simp only [FinDist.map, sum_filter, Prod.mk.injEq]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : Y w = y <;> simp [h]

/-- Conditional masses on a fiber. A null fiber contributes zero to all weighted sums. -/
def posterior (X : Ω → α) (Y : Ω → β) (y : β) (x : α) :=
  (μ.map (fun w => (X w,Y w))).p (x,y) / (μ.map Y).p y

private theorem post_sum (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ x, posterior μ X Y y x ≤ 1 := by
  simp only [posterior, ← Finset.sum_div, row_sum]
  by_cases h : (μ.map Y).p y = 0 <;> simp [h]

private theorem row_le (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    (μ.map (fun w => (X w,Y w))).p (x,y) ≤ (μ.map Y).p y := by
  rw [← row_sum μ X Y y]
  exact single_le_sum (fun j _ => (μ.map _).nonneg (j,y)) (mem_univ x)

private def score (X : Ω → α) (Y : Ω → β) (q : β → α → ℝ) :=
  -(∑ w, μ.p w * Real.logb 2 (q (Y w) (X w)))

private theorem cond_eq_score (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y = score μ X Y (posterior μ X Y) := by
  simp only [condEntropy, H_eq, score, posterior]
  rw [neg_sub_neg, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro w _
  rcases (μ.nonneg w).eq_or_lt with h | h
  · simp [← h]
  · rw [Real.logb_div (h.trans_le (mass_at μ (fun i => (X i,Y i)) w)).ne'
        (h.trans_le (mass_at μ Y w)).ne']
    ring

/-- Cross-entropy against any row of nonnegative candidate masses summing to at most one. -/
private theorem cond_le_score (X : Ω → α) (Y : Ω → β) (q : β → α → ℝ)
    (hn : ∀ y x, 0 ≤ q y x) (hm : ∀ y, ∑ x, q y x ≤ 1)
    (hs : ∀ w, 0 < μ.p w → 0 < q (Y w) (X w)) :
    condEntropy μ X Y ≤ score μ X Y q := by
  classical
  let J := fun w => (X w,Y w)
  let r := fun z : α × β => q z.2 z.1 * (μ.map Y).p z.2
  have ht := cross_bound (μ.map J) r (fun z => mul_nonneg (hn _ _) ((μ.map Y).nonneg _)) (by
    rintro ⟨x,y⟩ h
    obtain ⟨w, hw, hp⟩ : ∃ w ∈ univ.filter (fun w => J w = (x,y)), 0 < μ.p w := by
      by_contra! hh
      apply h.not_ge
      apply sum_nonpos
      intro i hi
      exact hh i (by simpa using hi)
    have he := (mem_filter.mp hw).2
    change (X w, Y w) = (x,y) at he
    cases he
    exact mul_pos (hs w hp) (hp.trans_le (mass_at μ Y w))) (by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [r, ← sum_mul]
    exact (sum_le_sum fun y _ => mul_le_of_le_one_left ((μ.map Y).nonneg y) (hm y)).trans_eq
      (μ.map Y).sum_eq_one)
  rw [transfer μ J] at ht
  have e (w) : μ.p w * Real.logb 2 (r (J w)) =
      μ.p w * Real.logb 2 (q (Y w) (X w)) + μ.p w * Real.logb 2 ((μ.map Y).p (Y w)) := by
    rcases (μ.nonneg w).eq_or_lt with h | h
    · simp [← h]
    · rw [show r (J w) = _ from rfl, Real.logb_mul (hs w h).ne' (h.trans_le (mass_at μ Y w)).ne',
        mul_add]
  simp_rw [e] at ht
  rw [sum_add_distrib] at ht
  change H μ J - H μ Y ≤ _
  rw [H_eq μ Y]
  unfold score
  linarith

private theorem conditioning_factor (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    condEntropy μ X Y ≤ condEntropy μ X (g ∘ Y) := by
  rw [cond_eq_score μ X (g ∘ Y)]
  apply cond_le_score μ X Y (fun y => posterior μ X (g ∘ Y) (g y))
  · exact fun _ _ => div_nonneg ((μ.map _).nonneg _) ((μ.map _).nonneg _)
  · exact fun _ => post_sum μ X (g ∘ Y) _
  · intro w h
    exact div_pos (h.trans_le (mass_at μ (fun i => (X i,(g ∘ Y) i)) w))
      (h.trans_le (mass_at μ (g ∘ Y) w))

theorem condEntropy_mono (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy μ X (fun w => (Y w,Z w)) ≤ condEntropy μ X Y :=
  conditioning_factor μ X (fun w => (Y w,Z w)) Prod.fst

theorem entropy_strong_subadditivity (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H μ (fun w => (X w,Y w,Z w)) + H μ Y ≤
      H μ (fun w => (X w,Y w)) + H μ (fun w => (Y w,Z w)) := by
  have h := condEntropy_mono μ X Y Z
  unfold condEntropy at h
  linarith

theorem condEntropy_le (X : Ω → α) (Y : Ω → β) : condEntropy μ X Y ≤ H μ X := by
  rw [H_eq]
  exact cond_le_score μ X Y (fun _ => (μ.map X).p) (fun _ => (μ.map X).nonneg)
    (fun _ => (μ.map X).sum_eq_one.le) (fun w h => h.trans_le (mass_at μ X w))

theorem mutualInfo_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ mutualInfo μ X Y :=
  sub_nonneg.mpr (condEntropy_le μ X Y)

theorem condEntropy_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ condEntropy μ X Y := by
  rw [cond_eq_score, score, neg_nonneg]
  apply sum_nonpos
  intro w _
  exact mul_nonpos_of_nonneg_of_nonpos (μ.nonneg w) (Real.logb_nonpos (by norm_num)
    (div_nonneg ((μ.map _).nonneg _) ((μ.map _).nonneg _))
    (div_le_one_of_le₀ (row_le μ X Y _ _) ((μ.map Y).nonneg _)))

theorem entropy_processing (X : Ω → α) (g : α → β) : H μ (g ∘ X) ≤ H μ X := by
  have t := condEntropy_nonneg μ X (g ∘ X)
  rwa [condEntropy, H_pair_factors μ X (g ∘ X) (fun _ _ h => congrArg g h), sub_nonneg] at t

theorem data_processing_inequality (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    mutualInfo μ X (g ∘ Y) ≤ mutualInfo μ X Y :=
  sub_le_sub_left (conditioning_factor μ X Y g) _

/-- Conditional law on a positive-mass fiber. On a null fiber we use the marginal law. -/
def condLaw (X : Ω → α) (Y : Ω → β) (y : β) : FinDist α := by
  classical
  by_cases h : (μ.map Y).p y = 0
  · exact μ.map X
  · exact ⟨posterior μ X Y y, fun x => div_nonneg ((μ.map _).nonneg _) ((μ.map _).nonneg _),
      by simp only [posterior, ← Finset.sum_div, row_sum, div_self h]⟩

theorem condEntropy_eq_sum (X : Ω → α) (Y : Ω → β) :
    condEntropy μ X Y = ∑ y, (μ.map Y).p y * shannonEntropy (condLaw μ X Y y) := by
  classical
  let J := fun w => (X w,Y w)
  rw [cond_eq_score, score, ← transfer μ J (fun z => Real.logb 2 (posterior μ X Y z.2 z.1)),
    Fintype.sum_prod_type, sum_comm, ← sum_neg_distrib]
  apply sum_congr rfl
  intro y _
  rw [← sum_neg_distrib, shannonEntropy, mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : (μ.map Y).p y = 0
  · have e := row_le μ X Y x y
    rw [h] at e
    have e' := le_antisymm e ((μ.map J).nonneg (x,y))
    simp [J, e', h]
  · simp only [condLaw, dite_eq_right h, posterior]
    rw [term_eq (div_nonneg ((μ.map J).nonneg (x,y)) ((μ.map Y).nonneg y))]
    field_simp
    rfl

def proj {n : ℕ} (S : Finset (Fin n)) (x : Fin n → α) : S → α := fun i => x i.val

omit [Fintype α] in
private theorem proj_eq {n : ℕ} {S : Finset (Fin n)} {x y : Fin n → α} :
    proj S x = proj S y ↔ ∀ i ∈ S, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.property⟩

private theorem proj_insert {n : ℕ} (X : Ω → Fin n → α) (S : Finset (Fin n)) (i : Fin n) :
    H μ (proj (insert i S) ∘ X) = H μ (fun w => (X w i, (proj S ∘ X) w)) := by
  apply H_congr
  intro u v
  simp [Function.comp_apply, proj_eq, Prod.mk.injEq]

private theorem cond_proj {n : ℕ} (V : Ω → β) (X : Ω → Fin n → α) {S T : Finset (Fin n)}
    (hs : S ⊆ T) : condEntropy μ V (proj T ∘ X) ≤ condEntropy μ V (proj S ∘ X) := by
  let g : (T → α) → (S → α) := fun x i => x ⟨i.val, hs i.property⟩
  exact conditioning_factor μ V (proj T ∘ X) g

private theorem proj_chain {n : ℕ} (X : Ω → Fin n → α) (S : Finset (Fin n)) :
    H μ (proj S ∘ X) =
      ∑ i ∈ S, condEntropy μ (fun w => X w i) (proj (S.filter (· < i)) ∘ X) := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    have e (w : Ω) : (μ.map (proj (∅ : Finset (Fin n)) ∘ X)).p ((proj ∅ ∘ X) w) = 1 := by
      simp [FinDist.map, Function.comp_apply, proj_eq, μ.sum_eq_one]
    rw [H_eq]
    simp_rw [e]
    simp
  | insert i S hi ih =>
    have hn : i ∉ S := fun h => (hi i h).false
    have hf : (insert i S).filter (· < i) = S := by
      ext j
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨a,b⟩ => a.resolve_left b.ne, fun h => ⟨Or.inr h, hi j h⟩⟩
    rw [sum_insert hn, hf, proj_insert, entropy_chain_rule, ih, add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    have e : (insert i S).filter (· < j) = S.filter (· < j) := by
      rw [filter_insert]; simp [(hi j hj).asymm]
    rw [e]

theorem entropy_submodular {n : ℕ} (X : Ω → Fin n → α) (A B : Finset (Fin n)) :
    H μ (proj (A ∪ B) ∘ X) + H μ (proj (A ∩ B) ∘ X) ≤
      H μ (proj A ∘ X) + H μ (proj B ∘ X) := by
  have h := cond_proj μ (proj A ∘ X) X (inter_subset_right (s₁ := A) (s₂ := B))
  have hu : H μ (fun w => ((proj A ∘ X) w,(proj B ∘ X) w)) = H μ (proj (A ∪ B) ∘ X) := by
    apply H_congr
    intro u v
    simp only [Function.comp_apply, Prod.mk.injEq, proj_eq, mem_union]
    grind
  have hi := H_pair_factors μ (proj A ∘ X) (proj (A ∩ B) ∘ X) (by
    intro u v e
    apply proj_eq.mpr
    exact fun j hj => proj_eq.mp e j (mem_inter.mp hj).1)
  rw [condEntropy, condEntropy, hu, hi] at h
  linarith

theorem shearer_entropy_lemma {n m k : ℕ} (X : Ω → Fin n → α) (F : Fin m → Finset (Fin n))
    (hc : ∀ i, k ≤ (univ.filter fun j => i ∈ F j).card) :
    (k : ℝ) * H μ X ≤ ∑ j, H μ (proj (F j) ∘ X) := by
  classical
  let c := fun i => condEntropy μ (fun w => X w i) (proj (univ.filter (· < i)) ∘ X)
  have ht : H μ X = ∑ i, c i := by
    rw [← proj_chain μ X univ]
    apply H_congr
    intro u v
    simp [Function.comp_apply, proj, funext_iff]
  rw [ht, mul_sum]
  calc
    _ ≤ ∑ i, ∑ j ∈ univ.filter (fun j => i ∈ F j), c i := by
      apply sum_le_sum
      intro i _
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) (condEntropy_nonneg μ _ _)
    _ = ∑ j, ∑ i ∈ F j, c i := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp [sum_ite_mem]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rw [proj_chain]
      exact sum_le_sum fun i _ => cond_proj μ _ X (filter_subset_filter _ (subset_univ _))

theorem shearer_projection_card_bound {n m k : ℕ} [DecidableEq α]
    (A : Finset (Fin n → α)) (ha : A.Nonempty) (F : Fin m → Finset (Fin n))
    (hc : ∀ i, k ≤ (univ.filter fun j => i ∈ F j).card) :
    (A.card : ℝ)^k ≤ ∏ j, ((A.image (proj (F j))).card : ℝ) := by
  classical
  have : Nonempty A := ha.to_subtype
  let V : A → Fin n → α := Subtype.val
  let N := fun j => ((A.image (proj (F j))).card : ℝ)
  have hp j : 0 < N j := by dsimp [N]; exact_mod_cast card_pos.mpr (ha.image (proj (F j)))
  have h := shearer_entropy_lemma (uniform A) V F hc
  rw [map_uniform_inj (X := V) Subtype.val_injective, Fintype.card_coe] at h
  have hu (j) : H (uniform A) (proj (F j) ∘ V) ≤ Real.logb 2 (N j) := by
    apply support_bound
    intro x hx
    by_contra he
    apply hx.not_ge
    apply sum_nonpos
    intro a ha'
    have heq : (proj (F j) ∘ V) a = x := by simpa only [mem_filter, mem_univ, true_and] using ha'
    exact False.elim (he (heq ▸ mem_image_of_mem _ a.property))
  have lhs : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  apply (Real.logb_le_logb (b := 2) (by norm_num) (pow_pos lhs k) (prod_pos fun j _ => hp j)).mp
  rw [Real.logb_pow, Real.logb_prod _ _ (fun j _ => (hp j).ne')]
  exact h.trans (sum_le_sum fun j _ => hu j)

theorem loomis_whitney {n : ℕ} [DecidableEq α] (A : Finset (Fin n → α)) (ha : A.Nonempty) :
    (A.card : ℝ)^(n-1) ≤ ∏ j : Fin n, ((A.image (proj (univ.erase j))).card : ℝ) := by
  apply shearer_projection_card_bound A ha
  intro i
  have e : univ.filter (fun j : Fin n => i ∈ univ.erase j) = univ.erase i := by
    ext j; simp [ne_comm]
  rw [e]
  simp

def errorProb (X : Ω → α) (Y : Ω → β) (est : β → α) : ℝ := by
  classical exact ∑ w ∈ univ.filter (fun w => est (Y w) ≠ X w), μ.p w

theorem fano_inequality (X : Ω → α) (Y : Ω → β) (est : β → α) (hα : 2 ≤ Fintype.card α) :
    condEntropy μ X Y ≤ binEnt (errorProb μ X Y est) +
      errorProb μ X Y est * Real.logb 2 ((Fintype.card α - 1 : ℕ) : ℝ) := by
  classical
  let err := fun y x => decide (est y ≠ x)
  let E := fun w => err (Y w) (X w)
  let d := μ.map E
  let N : ℝ := (Fintype.card α - 1 : ℕ)
  have hn : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < Fintype.card α - 1 by omega)
  let weight := fun b : Bool => if b then d.p true / N else d.p false
  have row (y) : ∑ x, weight (err y x) ≤ 1 := by
    rw [← add_sum_erase univ _ (mem_univ (est y))]
    have t (x) (hx : x ∈ univ.erase (est y)) : weight (err y x) = d.p true / N := by
      simp [weight, err, (ne_of_mem_erase hx).symm]
    rw [sum_congr rfl t]
    have hsum := d.sum_eq_one
    rw [Fintype.sum_bool] at hsum
    simp only [err, ne_self_iff_false, decide_false, weight, Bool.false_eq_true, ↓reduceIte,
      sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
    change d.p false + N * (d.p true / N) ≤ 1
    rw [mul_comm N, div_mul_cancel₀ _ hn.ne']
    linarith
  have h := cond_le_score μ X Y (fun y x => weight (err y x)) (by
    intro y x; dsimp [weight]; split
    · exact div_nonneg (d.nonneg _) hn.le
    · exact d.nonneg _) row (by
    intro w hw
    have h := hw.trans_le (mass_at μ E w)
    change 0 < weight (E w)
    change 0 < d.p (E w) at h
    cases he : E w <;> rw [he] at h
    · exact h
    · exact div_pos h hn)
  change condEntropy μ X Y ≤ -(∑ w, μ.p w * Real.logb 2 (weight (E w))) at h
  rw [← transfer μ E (fun b => Real.logb 2 (weight b)), Fintype.sum_bool] at h
  have ht : d.p true = errorProb μ X Y est := by simp [d, FinDist.map, E, err, errorProb]
  have hf : d.p false = 1 - d.p true := by
    have t := d.sum_eq_one
    rw [Fintype.sum_bool] at t
    linarith
  rw [← ht]
  unfold binEnt
  rw [← hf, term_eq (d.nonneg _), term_eq (d.nonneg _)]
  change condEntropy μ X Y ≤ -(d.p true * Real.logb 2 (d.p true / N) +
    d.p false * Real.logb 2 (d.p false)) at h
  change _ ≤ _ + d.p true * Real.logb 2 N
  rcases (d.nonneg true).eq_or_lt with he | he
  · simp only [← he, zero_mul, neg_zero, zero_add, add_zero] at h ⊢
    linarith
  · rw [Real.logb_div he.ne' hn.ne'] at h
    linarith

open Secp256k1

/-- Uniform scalar model, including the zero scalar and its identity public point. -/
def secpUniform := uniform (ZMod n)

theorem secp256k1_pubkey_entropy_eq_log2_n :
    H secpUniform (fun k => k • gen) = Real.logb 2 n := by
  simpa [secpUniform] using map_uniform_inj smul_gen_bijective.injective

theorem secp256k1_pubkey_entropy_gt_255 : 255 < H secpUniform (fun k => k • gen) := by
  rw [secp256k1_pubkey_entropy_eq_log2_n]
  have h : (2:ℝ)^255 < n := by exact_mod_cast (show 2^255 < n by decide)
  simpa [Real.logb_pow] using Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h

abbrev secpPublicKey (k : ZMod n) := k • gen

abbrev xCoord := ProtocolBIP340.pointX

private theorem xCoord_eq (P Q : Subgroup) :
    xCoord P = xCoord Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro h
    cases hP : P.val with
    | zero =>
      cases hQ : Q.val with
      | zero => exact Or.inl (Subtype.ext (hP.trans hQ.symm))
      | some x y ns => simp [xCoord, ProtocolBIP340.pointX, hP,hQ] at h
    | some x y ns =>
      cases hQ : Q.val with
      | zero => simp [xCoord, ProtocolBIP340.pointX, hP,hQ] at h
      | some x' y' ns' =>
        have e : x = x' := by simpa [xCoord, ProtocolBIP340.pointX,hP,hQ] using h
        subst x'
        exact AlgebraicGroupModel.secp256k1_eq_or_eq_neg_of_x_eq hP hQ
  · rintro (rfl | rfl)
    · rfl
    · exact ProtocolBIP340.pointX_neg _

abbrev keyX := xCoord ∘ secpPublicKey

/-- Every attained x-coordinate has the fiber consisting of the key and its negative. -/
theorem keyX_fiber (k : ZMod n) : univ.filter (fun t => keyX t = keyX k) = {k,-k} := by
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, keyX, Function.comp_apply,
    xCoord_eq, secpPublicKey, ← neg_smul, smul_gen_bijective.injective.eq_iff]

theorem keyX_fiber_none : univ.filter (fun t => keyX t = none) = {0} := by
  have e : keyX 0 = none := by simp [keyX, secpPublicKey, xCoord, ProtocolBIP340.pointX_zero]
  simpa only [e, neg_zero, pair_eq_singleton] using keyX_fiber 0

private theorem key_ne_neg {k : ZMod n} (hk : k ≠ 0) : k ≠ -k := by
  intro h
  have h2 : (2 : ZMod n) ≠ 0 := by decide
  apply hk
  apply (mul_eq_zero.mp (show (2 : ZMod n)*k = 0 by linear_combination h)).resolve_left h2

theorem keyX_fiber_card {k : ZMod n} (hk : k ≠ 0) :
    (univ.filter (fun t => keyX t = keyX k)).card = 2 := by
  rw [keyX_fiber]
  simp [key_ne_neg hk]

private theorem uniform_mass [DecidableEq α] [Nonempty Ω] (X : Ω → α) (w : Ω) :
    ((uniform Ω).map X).p (X w) =
      ((univ.filter (fun v => X v = X w)).card : ℝ) * (Fintype.card Ω : ℝ)⁻¹ := by
  classical
  simp [FinDist.map, uniform]
  congr 1
  ext v
  simp

theorem secp256k1_cond_entropy_given_xCoord :
    condEntropy secpUniform id keyX = ((n-1 : ℕ) : ℝ) / n := by
  classical
  let J := fun t : ZMod n => (id t, keyX t)
  have hp (t) : (secpUniform.map J).p (J t) = (n : ℝ)⁻¹ := by
    have hi : Function.Injective J := fun _ _ e => congrArg Prod.fst e
    rw [secpUniform, uniform_mass, ZMod.card]
    have ef : univ.filter (fun v => J v = J t) = {t} := by
      ext v; simp only [mem_filter, mem_univ, true_and, hi.eq_iff, mem_singleton]
    rw [ef]; simp
  have hmass (t) : (secpUniform.map keyX).p (keyX t) =
      (if t = 0 then 1 else 2) * (n : ℝ)⁻¹ := by
    rw [secpUniform, uniform_mass, ZMod.card]
    by_cases h : t = 0
    · subst t; rw [keyX_fiber]; simp
    · rw [keyX_fiber_card h]; simp [h]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n_prime.pos
  have post (t) : posterior secpUniform id keyX (keyX t) t = if t = 0 then 1 else (2:ℝ)⁻¹ := by
    change (secpUniform.map J).p (J t) / _ = _
    rw [hp, hmass]
    split <;> field_simp
  rw [cond_eq_score, score, ← sum_neg_distrib]
  have e (t) : -(secpUniform.p t * Real.logb 2 (posterior secpUniform id keyX (keyX t) (id t))) =
      if t = 0 then 0 else (n : ℝ)⁻¹ := by
    simp only [id_eq, post]
    split <;> simp [secpUniform, uniform, Real.logb_inv]
  simp_rw [e]
  rw [← add_sum_erase univ _ (mem_univ (0 : ZMod n))]
  simp only [↓reduceIte, zero_add]
  rw [sum_congr rfl (fun t (ht : t ∈ univ.erase (0 : ZMod n)) => ite_eq_right (ne_of_mem_erase ht))]
  simp [div_eq_mul_inv]

abbrev encodedKey := CircuitDefs.encodeSecpPoint ∘ secpPublicKey

def encodedImage := univ.image encodedKey

theorem secp256k1_shearer_coord_projection_floor {m k : ℕ} (F : Fin m → Finset (Fin 513))
    (hc : ∀ i, k ≤ (univ.filter fun j => i ∈ F j).card) :
    (n : ℝ)^k ≤ ∏ j, ((encodedImage.image (proj (F j))).card : ℝ) ∧
    (k : ℝ) * Real.logb 2 n ≤ ∑ j, H secpUniform (proj (F j) ∘ encodedKey) := by
  have hi : Function.Injective encodedKey :=
    CircuitDefs.encodeSecpPoint_injective.comp smul_gen_bijective.injective
  constructor
  · have h := shearer_projection_card_bound encodedImage (univ_nonempty.image _) F hc
    simpa only [encodedImage, card_image_of_injective _ hi, card_univ, ZMod.card] using h
  · have h := shearer_entropy_lemma secpUniform encodedKey F hc
    simpa only [secpUniform, map_uniform_inj hi, ZMod.card] using h

theorem secp256k1_fano_key_recovery_floor (Y : Subgroup → β) (est : β → ZMod n) :
    condEntropy secpUniform id (Y ∘ secpPublicKey) ≤
      binEnt (errorProb secpUniform id (Y ∘ secpPublicKey) est) +
      errorProb secpUniform id (Y ∘ secpPublicKey) est * Real.logb 2 ((n-1 : ℕ) : ℝ) := by
  simpa only [ZMod.card] using fano_inequality secpUniform id (Y ∘ secpPublicKey) est
    (by rw [ZMod.card]; decide)

theorem secp256k1_fano_bottleneck_error_lower (Y : Subgroup → β) (est : β → ZMod n)
    (S : ℕ) (hS : Fintype.card β ≤ 2^S) :
    Real.logb 2 n - S ≤ binEnt (errorProb secpUniform id (Y ∘ secpPublicKey) est) +
      errorProb secpUniform id (Y ∘ secpPublicKey) est * Real.logb 2 ((n-1 : ℕ) : ℝ) := by
  apply le_trans _ (secp256k1_fano_key_recovery_floor Y est)
  let V := Y ∘ secpPublicKey
  have hi : Function.Injective (fun k : ZMod n => (id k,V k)) := fun _ _ e => congrArg Prod.fst e
  have hJ := map_uniform_inj hi
  rw [ZMod.card] at hJ
  have h := support_bound (secpUniform.map V) univ (fun x _ => mem_univ x)
  rw [card_univ] at h
  have : Nonempty β := ⟨V 0⟩
  have hs : Real.logb 2 (Fintype.card β) ≤ S := by
    have t := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Nat.cast_pos.mpr (Fintype.card_pos (α := β))) (show (Fintype.card β : ℝ) ≤ (2:ℝ)^S by
        exact_mod_cast hS)
    simpa [Real.logb_pow] using t
  change Real.logb 2 n - S ≤ H secpUniform (fun k => (id k,V k)) - H secpUniform V
  rw [show H secpUniform (fun k => (id k,V k)) = _ from hJ]
  linarith

end
end RhoFloor.SubmodularEntropyFloor
