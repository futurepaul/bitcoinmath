import Mathlib

/-!
Stored stabbing planes.  The LP lives on the original box.  Only the covering
judgment and the decision tree are restricted to the current Boolean cell.
Differences on pairs of points implement the quotient by constant functions.
-/

noncomputable section

namespace RhoFloor.Round62L.Lane60N

open Finset Module

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- May be instantiated with rationals or reals. -/
structure Form (K : Type) [Field K] (k : ℕ) where
  linear : (Fin k → K) →ₗ[K] K
  bias : K

def Form.eval {k : ℕ} (f : Form K k) (x : Fin k → K) : K := f.linear x + f.bias

structure Origin (I : Type) where
  node : I
  yes : Bool
  deriving DecidableEq

def Origin.slack (t : I → X → K) (o : Origin I) (x : X) : K :=
  if o.yes then t o.node x else -1 - t o.node x

/-- The coordinate type is the retained set of occurrences, even if some
of the corresponding affine functions coincide. -/
structure Weights (K O : Type) [Field K] [LinearOrder K] where
  coeff : O → K
  nn : ∀ o, 0 ≤ coeff o

variable {O : Type}

def Weights.value [Fintype O] (w : Weights K O) (a : O → X → K) (x : X) : K :=
  ∑ o, w.coeff o * a o x

structure Child (K O : Type) [Field K] [LinearOrder K] where
  old : Weights K O
  pivot : K
  nn : 0 ≤ pivot

/-- Missing old coordinates are extended by zero before the merge. -/
structure InheritedPolicy (K O : Type) [Field K] [LinearOrder K] where
  left : Child K O
  right : Child K O
  posL : 0 < left.pivot
  posR : 0 < right.pivot

def InheritedPolicy.parent (p : InheritedPolicy K O) : Weights K O where
  coeff o := p.left.old.coeff o / p.left.pivot + p.right.old.coeff o / p.right.pivot
  nn o := add_nonneg (div_nonneg (p.left.old.nn o) p.posL.le)
    (div_nonneg (p.right.old.nn o) p.posR.le)

theorem inherited_identity [Fintype O] (p : InheritedPolicy K O)
    (a : O → X → K) (x : X) (t : K) :
    p.parent.value a x = 1 + (p.left.old.value a x / p.left.pivot + t) +
      (p.right.old.value a x / p.right.pivot - 1 - t) := by
  simp only [Weights.value, InheritedPolicy.parent, add_mul, sum_add_distrib,
    div_mul_eq_mul_div, ← sum_div]
  ring

structure ProactivePolicy (K X : Type) [Field K] where
  preliminary : X → K

def ProactivePolicy.cell (p : ProactivePolicy K X) (b : Bool) : Set X :=
  {x | (0 ≤ p.preliminary x) ↔ b = true}

/-- Re-expression changes coordinates only within this very store. -/
structure InternalReexpressPolicy (K O X : Type) [Field K] [LinearOrder K] [Fintype O]
    (a : O → X → K) (D : Set X) where
  before : Weights K O
  after : Weights K O
  agrees : ∀ x ∈ D, after.value a x = before.value a x

def Gap (l r : K) : Prop := l < 0 ∧ r < 0 ∧ -1 ≤ l + r

def Covers (D : Set X) (l r : X → K) : Prop :=
  {x ∈ D | 0 ≤ 1 + l x + r x} ⊆ {x ∈ D | 0 ≤ l x} ∪ {x ∈ D | 0 ≤ r x}

theorem covers_iff (D : Set X) (l r : X → K) :
    Covers D l r ↔ ¬ ∃ x ∈ D, Gap (l x) (r x) := by
  constructor
  · rintro h ⟨x, hx, hl, hr, he⟩
    rcases h (a := x) ⟨hx, by linarith⟩ with h' | h'
    · exact hl.not_ge h'.2
    · exact hr.not_ge h'.2
  · intro h x hx
    by_cases hl : 0 ≤ l x
    · exact Or.inl ⟨hx.1, hl⟩
    by_cases hr : 0 ≤ r x
    · exact Or.inr ⟨hx.1, hr⟩
    exact (h ⟨x, hx.1, lt_of_not_ge hl, lt_of_not_ge hr, by linarith [hx.2]⟩).elim

theorem drop_true {a t c : K} (hc : 0 ≤ c) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    0 ≤ a + c * t := add_nonneg ha (mul_nonneg hc ht)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem zero_bypass (a t : K) : a + 0 * t = a := by ring

theorem normalize_positive {a c : K} (hc : 0 < c) : 0 ≤ a / c ↔ 0 ≤ a :=
  by rw [le_div_iff₀ hc, zero_mul]

def Integral (t : K) : Prop := ∃ z : ℤ, t = z

theorem integral_dichotomy {t : K} (ht : Integral t) : 0 ≤ t ∨ 0 ≤ -1 - t := by
  rcases ht with ⟨z, rfl⟩
  rcases le_or_gt 0 z with h | h
  · exact .inl (by exact_mod_cast h)
  · have hz : z ≤ -1 := by omega
    exact .inr (sub_nonneg.mpr (by exact_mod_cast hz))

theorem sign_safe {l r t : K} (ht : Integral t) (hs : 0 ≤ l * r) :
    ¬ Gap (l + t) (r - 1 - t) := by
  rintro ⟨ha, hb, he⟩
  rcases integral_dichotomy ht with h | h
  · exact (mul_neg_of_neg_of_pos (show l < 0 by linarith) (show 0 < r by linarith)).not_ge hs
  · exact (mul_neg_of_pos_of_neg (show 0 < l by linarith) (show r < 0 by linarith)).not_ge hs

section Fractions
variable [FloorRing K]

private theorem fract_gap {x : K} (hl : -1 < x) (hr : x < 0) :
    Int.fract x = x + 1 := by
  have h : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  rw [Int.fract, h]
  push_cast
  ring

theorem gap_carry {l r t : K} (ht : Integral t) (hg : Gap (l + t) (r - 1 - t)) :
    1 ≤ Int.fract l + Int.fract r := by
  rcases ht with ⟨z, rfl⟩
  rcases hg with ⟨ha, hb, he⟩
  have a := fract_gap (by linarith : -1 < l + (z : K)) ha
  have b := fract_gap (by linarith : -1 < r - 1 - (z : K)) hb
  rw [Int.fract_add_intCast] at a
  rw [Int.fract_sub_intCast, Int.fract_sub_one] at b
  linarith

/-- Eq. (7) is pointwise. Integrality of the pivot alone is insufficient. -/
theorem integral_split (D : Set X) (l r t : X → K)
    (ht : ∀ x ∈ D, Integral (t x))
    (hs : ∀ x ∈ D, Int.fract (l x) + Int.fract (r x) < 1 ∨ 0 ≤ l x * r x) :
    Covers D (fun x => l x + t x) (fun x => r x - 1 - t x) := by
  rw [covers_iff]
  rintro ⟨x, hx, hg⟩
  rcases hs x hx with h | h
  · exact h.not_ge (gap_carry (ht x hx) hg)
  · exact sign_safe (ht x hx) h hg

theorem integral_old_safe {l r t : K} (ht : Integral t) (hl : Integral l ∨ Integral r) :
    ¬ Gap (l + t) (r - 1 - t) := by
  intro hg
  have h := gap_carry ht hg
  rcases hl with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · simp only [Int.fract_intCast, zero_add] at h
    exact (Int.fract_lt_one r).not_ge h
  · have h' : Int.fract l < 1 := Int.fract_lt_one l
    simp only [Int.fract_intCast, add_zero] at h
    exact h'.not_ge h

theorem integral_pivot_counterexample :
    Integral (0 : ℚ) ∧ Gap ((-1/2 : ℚ)+0) (1/2-1-0) ∧
    1 + ((-1/2 : ℚ)+0) + (1/2-1-0) = 0 :=
  ⟨⟨0, by norm_num⟩, by norm_num [Gap]⟩

end Fractions

/-! ## Restriction to a cutting hyperplane -/

def diff (f : X → K) : X → X → K := fun x y => f x - f y

def directions (f : I → X → K) : Submodule K (X → X → K) :=
  Submodule.span K (Set.range fun i => diff (f i))

def testRank (f : I → X → K) : ℕ := finrank K (directions f)

/-- True means the zero face goes to the positive side. -/
def passes (tie : Bool) (a : K) : Prop := if tie then 0 ≤ a else 0 < a

instance (tie : Bool) (a : K) : Decidable (passes tie a) := by unfold passes; infer_instance

abbrev cutPairs (t : X → K) (tie : Bool) :=
  {p : X × X // passes tie (t p.1) ∧ ¬ passes tie (t p.2)}

section Cut
variable {t : X → K} {tie : Bool}

private theorem cut_weights (p : cutPairs t tie) :
    0 ≤ -t p.val.2 ∧ 0 ≤ t p.val.1 ∧ 0 < -t p.val.2 + t p.val.1 := by
  have h := p.property
  cases tie <;> simp [passes] at h <;> constructor <;> try constructor
  all_goals linarith

/-- The point of the segment on the new hyperplane. Either endpoint is
allowed to have weight zero. No generic position assumption is needed. -/
def sectionValue (p : cutPairs t tie) (g : X → K) : K :=
  (-t p.val.2 * g p.val.1 + t p.val.1 * g p.val.2) / (-t p.val.2 + t p.val.1)

private theorem section_sign (p : cutPairs t tie) (g : X → K) (b : Bool)
    (h : passes b (g p.val.1) ↔ passes b (g p.val.2)) :
    passes b (sectionValue p g) ↔ passes b (g p.val.1) := by
  obtain ⟨ha, hb, hc⟩ := cut_weights p
  have hpos : 0 < -t p.val.2 ∨ 0 < t p.val.1 := by
    by_contra! h'
    linarith
  unfold sectionValue
  cases b <;> simp only [passes, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · rw [lt_div_iff₀ hc, zero_mul]
    by_cases hx : 0 < g p.val.1
    · have hy := h.mp hx
      simp only [hx, iff_true]
      rcases hpos with h' | h'
      · exact add_pos_of_pos_of_nonneg (mul_pos h' hx) (mul_nonneg hb hy.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos h' hy)
    · have hy := le_of_not_gt (mt h.mpr hx)
      exact iff_of_false (not_lt.mpr (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha
        (le_of_not_gt hx)) (mul_nonpos_of_nonneg_of_nonpos hb hy))) hx
  · rw [le_div_iff₀ hc, zero_mul]
    by_cases hx : 0 ≤ g p.val.1
    · exact iff_of_true (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb (h.mp hx))) hx
    · have hy := lt_of_not_ge (mt h.mpr hx)
      refine iff_of_false (not_le.mpr ?_) hx
      rcases hpos with h' | h'
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h' (lt_of_not_ge hx))
          (mul_nonpos_of_nonneg_of_nonpos hb hy.le)
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hx))
          (mul_neg_of_pos_of_neg h' hy)

def restrictDifferences (t : X → K) (tie : Bool) (z : X) :
    (X → X → K) →ₗ[K] (cutPairs t tie → cutPairs t tie → K) where
  toFun v p q := sectionValue p (fun x => v x z) - sectionValue q (fun x => v x z)
  map_add' v w := by ext; simp only [Pi.add_apply, sectionValue]; ring
  map_smul' a v := by ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, sectionValue]; ring

private theorem section_sub (p : cutPairs t tie) (g : X → K) (a : K) :
    sectionValue p (fun x => g x - a) = sectionValue p g - a := by
  have h := (cut_weights p).2.2.ne'
  unfold sectionValue
  field_simp
  ring

private theorem restrict_diff (z : X) (g : X → K) :
    restrictDifferences t tie z (diff g) = diff (fun p => sectionValue p g : cutPairs t tie → K) := by
  ext p q
  change sectionValue p (fun x => g x - g z) - sectionValue q (fun x => g x - g z) = _
  rw [section_sub, section_sub]
  simp [diff]

def sectionTests (f : I → X → K) (i : I) (b : Bool) (j : I) (p : cutPairs (f i) b) : K :=
  sectionValue p (f j)

omit [IsStrictOrderedRing K] in
private theorem section_pivot (p : cutPairs t tie) : sectionValue p t = 0 := by
  unfold sectionValue
  rw [neg_mul, mul_comm (t p.val.1), neg_add_cancel, zero_div]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rank_drop {V W : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) (v : V) (hv : v ∈ L.ker)
    (hn : v ≠ 0) : finrank K L.range < finrank K V := by
  have hk : 0 < finrank K L.ker := finrank_pos_iff.mpr
    ⟨⟨⟨v, hv⟩, 0, fun he => hn (congrArg Subtype.val he)⟩⟩
  have := L.finrank_range_add_finrank_ker
  omega

set_option maxHeartbeats 600000 in
/-- A cut kills the new direction even if the other normals already span it. -/
theorem section_rank_lt [Fintype X] (f : I → X → K) (i : I) (b : Bool)
    (p : cutPairs (f i) b) : testRank (sectionTests f i b) < testRank f := by
  let V := directions f
  let L := restrictDifferences (f i) b p.val.1 ∘ₗ V.subtype
  have hsub : directions (sectionTests f i b) ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨diff (f j), Submodule.subset_span ⟨j, rfl⟩⟩, restrict_diff p.val.1 (f j)⟩
  let v : V := ⟨diff (f i), Submodule.subset_span ⟨i, rfl⟩⟩
  have hv : v ∈ L.ker := by
    rw [LinearMap.mem_ker]
    change restrictDifferences (f i) b p.val.1 (diff (f i)) = 0
    rw [restrict_diff]
    ext u w
    simp only [diff, section_pivot, Pi.zero_apply, sub_self]
  have hn : v ≠ 0 := by
    intro h
    have he : f i p.val.1 - f i p.val.2 = 0 :=
      congrArg (fun w : V => w.val p.val.1 p.val.2) h
    linarith [(cut_weights p).2.2]
  exact lt_of_le_of_lt (Submodule.finrank_mono hsub) (rank_drop L v hv hn)

end Cut

def regions (M d : ℕ) : ℕ := ∑ j ∈ range (d + 1), M.choose j

theorem regions_min (M d : ℕ) :
    regions M d = ∑ j ∈ range (min d M + 1), M.choose j := by
  symm
  apply sum_subset (range_mono (by omega : min d M + 1 ≤ d + 1))
  intro j hj hn
  simp only [mem_range] at hj hn
  exact Nat.choose_eq_zero_of_lt (by omega)

private theorem regions_pascal (M d : ℕ) :
    regions (M + 1) (d + 1) = regions M (d + 1) + regions M d := by
  unfold regions
  rw [sum_range_succ', sum_range_succ' (fun j => M.choose j) (d + 1)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib, Nat.succ_eq_add_one]
  omega

private theorem regions_mono (M d : ℕ) : regions M d ≤ regions (M + 1) d := by
  cases d with
  | zero => simp [regions]
  | succ d => rw [regions_pascal]; omega

section Patterns
variable [DecidableEq I]

def pattern (U : Finset I) (f : I → X → K) (b : I → Bool) (x : X) : Finset I :=
  U.filter fun i => passes (b i) (f i x)

def patterns [Fintype X] (U : Finset I) (f : I → X → K) (b : I → Bool) :=
  univ.image (pattern U f b)

private theorem pattern_step [Fintype X] (U : Finset I) (i : I) (f : I → X → K) (b : I → Bool) :
    (patterns (insert i U) f b).card ≤ (patterns U f b).card +
      (patterns U (sectionTests f i (b i)) b).card := by
  classical
  let A := (univ.filter fun x => passes (b i) (f i x)).image (pattern U f b)
  let B := (univ.filter fun x => ¬ passes (b i) (f i x)).image (pattern U f b)
  have h₁ : patterns (insert i U) f b ⊆ A.image (insert i) ∪ B := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := mem_image.mp hs
    by_cases h : passes (b i) (f i x)
    · apply mem_union_left
      refine mem_image.mpr ⟨pattern U f b x, mem_image.mpr ⟨x, by simp [h], rfl⟩, ?_⟩
      simp [pattern, filter_insert, h]
    · apply mem_union_right
      exact mem_image.mpr ⟨x, by simp [h], by simp [pattern, filter_insert, h]⟩
  have h₂ : A ∪ B = patterns U f b := by
    unfold A B patterns
    rw [← image_union, filter_union_filter_not_eq]
  have h₃ : A ∩ B ⊆ patterns U (sectionTests f i (b i)) b := by
    intro s hs
    obtain ⟨h₁', h₂'⟩ := mem_inter.mp hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h₁'
    obtain ⟨y, hy, he⟩ := mem_image.mp h₂'
    let p : cutPairs (f i) (b i) := ⟨(x, y), (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
    refine mem_image.mpr ⟨p, mem_univ _, ?_⟩
    ext j
    by_cases hj : j ∈ U
    · have hxy : passes (b j) (f j x) ↔ passes (b j) (f j y) := by
        simpa [pattern, hj] using (show j ∈ pattern U f b x ↔ j ∈ pattern U f b y by rw [he])
      simp only [pattern, mem_filter, hj, true_and]
      exact section_sign p (f j) (b j) hxy
    · simp [pattern, hj]
  calc
    _ ≤ (A.image (insert i) ∪ B).card := card_le_card h₁
    _ ≤ (A.image (insert i)).card + B.card := card_union_le _ _
    _ ≤ A.card + B.card := Nat.add_le_add_right card_image_le _
    _ = (A ∪ B).card + (A ∩ B).card := (card_union_add_card_inter _ _).symm
    _ ≤ _ := by rw [h₂]; exact Nat.add_le_add_left (card_le_card h₃) _

private theorem pattern_bound [Fintype X] (U : Finset I) (f : I → X → K) (b : I → Bool)
    (d : ℕ) (hd : testRank f ≤ d) : (patterns U f b).card ≤ regions U.card d := by
  classical
  induction U using Finset.induction_on generalizing X d with
  | empty =>
    rw [card_empty, regions_min]
    simp only [_root_.min_zero, zero_add, sum_range_one, Nat.choose_zero_right]
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    obtain ⟨_, _, rfl⟩ := mem_image.mp hc
    simp [pattern]
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi]
    apply (pattern_step U i f b).trans
    have h := ih f d hd
    by_cases hn : Nonempty (cutPairs (f i) (b i))
    · obtain ⟨p⟩ := hn
      have hs := (section_rank_lt f i (b i) p).trans_le hd
      cases d with
      | zero => omega
      | succ d =>
        rw [regions_pascal]
        exact Nat.add_le_add h (ih _ d (Nat.le_of_lt_succ hs))
    · let _ : IsEmpty (cutPairs (f i) (b i)) := not_nonempty_iff.mp hn
      have hz : (patterns U (sectionTests f i (b i)) b).card = 0 := by
        simp [patterns]
      rw [hz, Nat.add_zero]
      exact h.trans (regions_mono _ _)

/-- Finite arrangement bound. The domain can be any finite type, including
the subtype of a finite subset of a rational or real vector space. -/
theorem arrangement_bound [Fintype X] [Fintype I] (f : I → X → K) (b : I → Bool)
    (d : ℕ) (hd : testRank f ≤ d) :
    (patterns univ f b).card ≤
      ∑ j ∈ range (min d (Fintype.card I) + 1), (Fintype.card I).choose j := by
  simpa only [card_univ, regions_min] using pattern_bound univ f b d hd

theorem affine_arrangement {k M d : ℕ} (D : Finset (Fin k → K)) (a : Fin M → Form K k)
    (b : Fin M → Bool) (hd : testRank (fun i (x : D) => (a i).eval x) ≤ d) :
    (patterns univ (fun i (x : D) => (a i).eval x) b).card ≤
      ∑ j ∈ range (min d M + 1), M.choose j := by
  simpa only [Fintype.card_fin] using arrangement_bound _ b d hd

inductive QueryTree (I : Type)
  | leaf
  | ask (i : I) (yes no : QueryTree I)

/-- Use paths, so even two syntactically identical subtrees have distinct leaves. -/
def QueryTree.path (s : Finset I) : QueryTree I → List Bool
  | .leaf => []
  | .ask i a c => if i ∈ s then true :: a.path s else false :: c.path s

def reached [Fintype I] [Fintype X] (T : QueryTree I) (f : I → X → K) (b : I → Bool) :=
  univ.image (fun x => T.path (pattern univ f b x))

theorem query_tree_bound [Fintype I] [Fintype X] (T : QueryTree I) (f : I → X → K)
    (b : I → Bool) (d : ℕ) (hd : testRank f ≤ d) :
    (reached T f b).card ≤
      ∑ j ∈ range (min d (Fintype.card I) + 1), (Fintype.card I).choose j := by
  have he : reached T f b = (patterns univ f b).image (fun s => T.path s) := by
    rw [patterns, image_image]
    rfl
  rw [he]
  exact card_image_le.trans (arrangement_bound f b d hd)

end Patterns

/-! ## A rule on all recomputations -/

structure Recode (K X : Type) [Field K] [LinearOrder K] where
  domain : Set X
  pivot : X → K
  oldL : X → K
  oldR : X → K
  newL : X → K
  newR : X → K
  integral : ∀ x ∈ domain, Integral (pivot x)
  left : ∀ x ∈ domain, ∃ a : K, 0 < a ∧ newL x + pivot x ≤ a * oldL x
  right : ∀ x ∈ domain, ∃ a : K, 0 < a ∧ newR x - 1 - pivot x ≤ a * oldR x

def Recode.failed (p : Recode K X) : Prop :=
  ∃ x ∈ p.domain, Gap (p.newL x + p.pivot x) (p.newR x - 1 - p.pivot x)

/-- An affine kernel move is allowed, as is a downward correction after
positive rescaling. On all moves outside W require the local no-carry or
same-sign certificate. W is measured on the full domain, before restriction. -/
theorem reexpression_rule [Fintype X] [FloorRing K] (p : I → Recode K X)
    (W : Submodule K (X → X → K)) (d : ℕ) (hd : finrank K W ≤ d)
    (hs : ∀ i, diff (p i).pivot ∉ W → ∀ x ∈ (p i).domain,
      Int.fract ((p i).newL x) + Int.fract ((p i).newR x) < 1 ∨
        0 ≤ (p i).newL x * (p i).newR x) :
    (∀ i, ¬ (p i).failed → ∀ x ∈ (p i).domain, 0 ≤ (p i).newL x + (p i).newR x →
      0 ≤ (p i).oldL x ∨ 0 ≤ (p i).oldR x) ∧
    testRank (fun i : {i // (p i).failed} => (p i.val).pivot) ≤ d := by
  constructor
  · intro i h x hx he
    have hc := (covers_iff (p i).domain (fun y => (p i).newL y + (p i).pivot y)
      (fun y => (p i).newR y - 1 - (p i).pivot y)).mpr h
    rcases hc (a := x) ⟨hx, by linarith⟩ with h' | h'
    · obtain ⟨a, ha, hw⟩ := (p i).left x hx
      exact Or.inl (nonneg_of_mul_nonneg_right (h'.2.trans hw) ha)
    · obtain ⟨a, ha, hw⟩ := (p i).right x hx
      exact Or.inr (nonneg_of_mul_nonneg_right (h'.2.trans hw) ha)
  · apply le_trans (Submodule.finrank_mono ?_) hd
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, x, hx, hg⟩, rfl⟩
    by_contra h
    rcases hs i h x hx with h' | h'
    · exact h'.not_ge (gap_carry ((p i).integral x hx) hg)
    · exact sign_safe ((p i).integral x hx) h' hg

def bit (b : Bool) : ℚ := if b then 1 else 0

theorem bit_cases (b : Bool) : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]

def cubeTest {n : ℕ} (i : Fin n) (x : Bool × (Fin n → Bool)) : ℚ := bit (x.2 i) - 1

def halfSign {n : ℕ} (x : Bool × (Fin n → Bool)) : ℚ := bit x.1 - 1 / 2

/-- The two diagonal values of s suffice. Every test is actually obstructed,
and all old parts have the same nonzero residue, even across tests. -/
theorem common_residue_unbounded (n : ℕ) :
    (∀ x : Bool × (Fin n → Bool), Int.fract (halfSign x) = 1 / 2 ∧
      Int.fract (-halfSign x) = 1 / 2) ∧
    (∀ i : Fin n, ∃ x, Gap (halfSign x + cubeTest i x) (-halfSign x - 1 - cubeTest i x)) ∧
    testRank (@cubeTest n) = n := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, _⟩
    cases b <;> norm_num [halfSign, bit, Int.fract]
  · intro i
    exact ⟨(true, fun _ => false), by norm_num [Gap, halfSign, cubeTest, bit]⟩
  · have h : LinearIndependent ℚ (fun i : Fin n => diff (cubeTest i)) := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      let x : Bool × (Fin n → Bool) := (false, fun j => decide (j = i))
      let y : Bool × (Fin n → Bool) := (false, fun _ => false)
      have hxy := congrArg (fun v : _ → _ → ℚ => v x y) hc
      change (∑ j, c j • diff (cubeTest j)) x y = (0 : ℚ) at hxy
      rw [Finset.sum_apply, Finset.sum_apply] at hxy
      simp only [Pi.smul_apply, smul_eq_mul] at hxy
      rw [Fintype.sum_eq_single i] at hxy
      · simpa [diff, cubeTest, bit, x, y] using hxy
      · intro j hj
        simp [diff, cubeTest, bit, x, y, hj]
    exact (finrank_span_eq_card h).trans (Fintype.card_fin n)

/-! ## The stored tree. Addresses and gadgets are numbered from zero. -/

namespace Family

inductive Kind | y | s | r | t | u | v
  deriving DecidableEq

abbrev Node := ℕ × Kind
abbrev Store := List (Origin Node)

inductive SP
  | terminal (store : Store)
  | fork (store : Store) (pivot : Node) (yes no : SP)

def SP.store : SP → Store
  | .terminal a | .fork a _ _ _ => a

def SP.size : SP → ℕ
  | .terminal _ => 1
  | .fork _ _ p q => 1 + p.size + q.size

def SP.width : SP → ℕ
  | .terminal a => a.length
  | .fork a _ p q => max a.length (max p.width q.width)

def Retains (a b : Store) (o : Origin Node) : Prop := o ∈ b ∧ b ⊆ o :: a

def SP.legal : SP → Prop
  | .terminal _ => True
  | .fork a i p q => Retains a p.store ⟨i, true⟩ ∧ Retains a q.store ⟨i, false⟩ ∧
      p.legal ∧ q.legal

def lastSplit (g : Store) (i : Node) (old : Store) (a b : Origin Node) : SP :=
  .fork (old ++ g) i (.terminal (⟨i, true⟩ :: a :: g)) (.terminal (⟨i, false⟩ :: b :: g))

def gadget (i : ℕ) (g : Store) : SP :=
  let s : Origin Node := ⟨(i, .s), true⟩
  let r : Origin Node := ⟨(i, .r), true⟩
  let u : Origin Node := ⟨(i, .s), false⟩
  let v : Origin Node := ⟨(i, .r), false⟩
  .fork g (i, .s)
    (.fork (s :: g) (i, .r)
      (lastSplit g (i, .t) [r, s] s r) (lastSplit g (i, .v) [v] v v))
    (lastSplit g (i, .u) [u] u u)

def chain (i : ℕ) (left : Store) : ℕ → SP
  | 0 => gadget i left
  | m + 1 => .fork left (i, .y) (chain (i+1) [⟨(i, .y), true⟩] m)
      (gadget i (⟨(i, .y), false⟩ :: left))

private theorem gadget_profile (i : ℕ) (g : Store) :
    (gadget i g).store = g ∧ (gadget i g).size = 11 ∧
    (gadget i g).width = g.length + 2 ∧ (gadget i g).legal := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [gadget, lastSplit, SP.width, List.length_append, List.length_cons,
      List.length_nil]
    omega
  · simp [gadget, lastSplit, SP.legal, SP.store, Retains, List.cons_subset]
    grind

private theorem chain_profile (i : ℕ) (g : Store) (m : ℕ) :
    (chain i g m).store = g ∧ (chain i g m).size = 12 * m + 11 ∧
    (chain i g m).width = (if m = 0 then g.length + 2 else
      max (g.length + 3) (if m = 1 then 3 else 4)) ∧ (chain i g m).legal := by
  induction m generalizing i g with
  | zero => simpa [chain] using gadget_profile i g
  | succ m ih =>
    obtain ⟨hs, hz, hw, hl⟩ := ih (i+1) [⟨(i, .y), true⟩]
    obtain ⟨hs', hz', hw', hl'⟩ := gadget_profile i (⟨(i, .y), false⟩ :: g)
    rw [chain]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [SP.size, hz, hz']
      omega
    · rw [SP.width, hw, hw']
      have h : ∀ a, max g.length (max a (g.length + 1 + 2)) =
          max (g.length + 3) a := by
        intro a
        rw [max_eq_right (le_trans (by omega : g.length ≤ g.length + 1 + 2)
          (le_max_right _ _)), max_comm]
      simp only [List.length_cons, List.length_nil, h]
      cases m with
      | zero => simp
      | succ m =>
        cases m <;> simp
    · simp [SP.legal, hs, hs', hl, hl', Retains]

theorem stored_family {n : ℕ} (hn : 1 ≤ n) :
    (chain 0 [] (n-1)).legal ∧ (chain 0 [] (n-1)).size = 12*n-1 ∧
    (chain 0 [] (n-1)).width = min (n+1) 4 := by
  obtain ⟨_, hz, hw, hl⟩ := chain_profile 0 [] (n-1)
  refine ⟨hl, by omega, ?_⟩
  rw [hw, List.length_nil]
  split_ifs <;> omega

/-! The six row slacks and padded LP certificates. These identities use rational
box coordinates and hold independently of the current Boolean cell. -/

def Box (a : ℚ) : Prop := 0 ≤ a ∧ a ≤ 1

def Inputs (s g t u v : ℚ) : Prop :=
  0 ≤ 1 - 2*t - s + 2*g ∧ 0 ≤ 2*t - 1 + s + 2*g ∧
  0 ≤ s + 2*u + g ∧ 0 ≤ s + 2*(1-u) + g ∧
  0 ≤ -s + 2*v + g ∧ 0 ≤ -s + 2*(1-v) + g

theorem main_duals (s g t : ℚ) :
    (s + 2*(t-1) - 2*g) + (1 - 2*t - s + 2*g) = -1 ∧
    (-s + 2*(-t) - 2*g) + (2*t - 1 + s + 2*g) = -1 ∧
    (-s + 4*(-t) - 2*g) + (2*t - 1 + s + 2*g) + 2*t = -1 := by
  constructor
  · ring
  constructor <;> ring

/-- For z = s or -s, a = 0 gives the padded repair and a = 2 the
heavier first v repair. The box padding uses 1+z and the guard literals. -/
theorem repair_duals (z g w a : ℚ) :
    ((2+a)*(-1-z) - 2*g + 2*(w-1)) + (z + 2*(1-w) + g) + (1+a)*(1+z) + g = -1 ∧
    ((2+a)*(-1-z) - 2*g + 2*(-w)) + (z + 2*w + g) + (1+a)*(1+z) + g = -1 := by
  constructor <;> ring

theorem clause_lift (a b t g w w' : ℚ) :
    ((1-a)+(1-t)+g-1) + ((1-b)+(1-t)+g-1) = 1-2*t-(a+b-1)+2*g ∧
    (a+t+g-1) + (b+t+g-1) = 2*t-1+(a+b-1)+2*g ∧
    (a+b+w+w'+g-1) + (w-w') = a+b-1+2*w+g ∧
    (a+b+(1-w)+(1-w')+g-1) + (w'-w) = a+b-1+2*(1-w)+g := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem split_clause (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a + b) :
    let p := max 0 (1-a)
    Box p ∧ 1 ≤ a+p ∧ 1 ≤ b+(1-p) ∧ (a+p-1) + (b+(1-p)-1) = a+b-1 := by
  dsimp only [Box]
  rcases le_total 0 (1-a) with hp | hp
  · rw [max_eq_right hp]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  · rw [max_eq_left hp]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-! The local LP projection keeps the two guard costs separate. A projected
row can be extended by putting a single drop at i, or at either neighbor
when the corresponding guard is removed. -/

def Feasible (s g t u v : ℚ) : Prop :=
  -1 ≤ s ∧ s ≤ 1 ∧ Box t ∧ Box u ∧ Box v ∧ Inputs s g t u v

def guard (y : ℕ → ℚ) (i : ℕ) := 1 - y i + y (i+1)

def staircase (j i : ℕ) : ℚ := if i ≤ j then 1 else 0

theorem projected_extension {n : ℕ} (i j : Fin n) (s t u v : ℚ)
    (hr : Feasible s (guard (staircase j) i) t u v) :
    let y := staircase j
    y 0 = 1 ∧ y n = 0 ∧ (∀ h, Box (y h)) ∧ Box ((1+s)/2) ∧
      ∃ T U V : Fin n → ℚ, T i = t ∧ U i = u ∧ V i = v ∧
        ∀ h : Fin n, Feasible s (guard y h) (T h) (U h) (V h) := by
  refine ⟨by simp [staircase], by simp [staircase, j.isLt], ?_, ?_, ?_⟩
  · intro h
    unfold staircase
    split <;> norm_num [Box]
  · constructor <;> linarith [hr.1, hr.2.1]
  · refine ⟨fun h => if h = i then t else (1-s)/2, fun h => if h = i then u else 1/2,
      fun h => if h = i then v else 1/2, by simp, by simp, by simp, ?_⟩
    intro h
    by_cases hh : h = i
    · simpa [hh] using hr
    simp only [ite_eq_right hh]
    have hg : 0 ≤ guard (staircase j) h := by
      unfold guard staircase
      split_ifs <;> norm_num
    unfold Feasible Box Inputs
    refine ⟨hr.1, hr.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals linarith [hr.1, hr.2.1]

/-- Every pair of guard costs tested by Dual.valid is realizable at
this address. Moving the drop one position suffices for either deletion. -/
theorem guard_extension {n : ℕ} (i : Fin n) (L R : ℚ)
    (hl : L = 0 ∨ (decide (0 < i.val) = true ∧ L = 1))
    (hr : R = 0 ∨ (decide (i.val+1 < n) = true ∧ R = 1)) (hz : L*R = 0) :
    ∃ j : Fin n, 1-staircase j i = L ∧ staircase j (i.val+1) = R := by
  rcases hl with rfl | ⟨h, rfl⟩ <;> rcases hr with rfl | ⟨h', rfl⟩
  · exact ⟨i, by simp [staircase]⟩
  · refine ⟨⟨i.val+1, of_decide_eq_true h'⟩, ?_⟩
    simp [staircase]
  · have hi := of_decide_eq_true h
    refine ⟨⟨i.val-1, by omega⟩, ?_⟩
    simp [staircase, show ¬ i.val ≤ i.val-1 by omega, show ¬ i.val+1 ≤ i.val-1 by omega]
  · norm_num at hz

inductive Slot | one | zero | uOne | uZero | vOne | vZero

def Slot.carrier (s : ℚ) : Slot → ℚ
  | .one => s
  | .zero => -s
  | .uOne | .uZero => -1-s
  | .vOne | .vZero => -1+s

def Slot.answer (t u v : ℚ) : Slot → ℚ
  | .one => t-1
  | .zero => -t
  | .uOne => u-1
  | .uZero => -u
  | .vOne => v-1
  | .vZero => -v

/-- Necessary projection of any nonnegative dual giving a negative constant.
The strict inequality is tested on the original real relaxation, independently
of the outer restrictions. L and R are costs (negated guard slacks). -/
structure Dual (a : Slot) (left right : Bool) where
  old : ℚ
  ans : ℚ
  l : ℚ
  r : ℚ
  nn : 0 ≤ old ∧ 0 ≤ ans ∧ 0 ≤ l ∧ 0 ≤ r
  valid : ∀ s t u v L R : ℚ, (L = 0 ∨ (left = true ∧ L = 1)) →
    (R = 0 ∨ (right = true ∧ R = 1)) → L * R = 0 → Feasible s (L+R) t u v →
    old * a.carrier s + ans * a.answer t u v - l * L - r * R < 0

private theorem deleting_witness (a : Slot) :
    (∃ s t u v, Feasible s 0 t u v ∧ a.carrier s = -1 ∧ a.answer t u v = 0) ∧
    (∃ s t u v, Feasible s 0 t u v ∧ a.carrier s = 0 ∧ a.answer t u v = -1/2) ∧
    (∃ s t u v, Feasible s 1 t u v ∧ a.carrier s = 0 ∧ a.answer t u v = 0) := by
  cases a
  · exact ⟨⟨-1, 1, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨0, 1/2, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨0, 1, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩⟩
  · exact ⟨⟨1, 0, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨0, 1/2, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨0, 0, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩⟩
  · exact ⟨⟨0, 1/2, 1, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨-1, 1, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨-1, 1, 1, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩⟩
  · exact ⟨⟨0, 1/2, 0, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨-1, 1, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨-1, 1, 0, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩⟩
  · exact ⟨⟨0, 1/2, 1/2, 1, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨1, 0, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨1, 0, 1/2, 1, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩⟩
  · exact ⟨⟨0, 1/2, 1/2, 0, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨1, 0, 1/2, 1/2, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩,
      ⟨1, 0, 1/2, 0, by norm_num [Feasible, Box, Inputs, Slot.carrier, Slot.answer]⟩⟩

theorem dual_positive {a : Slot} {l r : Bool} (p : Dual a l r) :
    0 < p.old ∧ 0 < p.ans ∧ (l = true → 0 < p.l) ∧ (r = true → 0 < p.r) := by
  obtain ⟨⟨s, t, u, v, h, hc, ha⟩, ⟨x, y, z, w, h', hc', ha'⟩,
    ⟨s₁, t₁, u₁, v₁, h₁, hc₁, ha₁⟩⟩ := deleting_witness a
  have h₀ := p.valid s t u v 0 0 (.inl rfl) (.inl rfl) (by norm_num) (by simpa using h)
  have h₂ := p.valid x y z w 0 0 (.inl rfl) (.inl rfl) (by norm_num) (by simpa using h')
  rw [hc, ha] at h₀
  rw [hc', ha'] at h₂
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro hl
    have h₃ := p.valid s₁ t₁ u₁ v₁ 1 0 (.inr ⟨hl, rfl⟩) (.inl rfl) (by norm_num)
      (by simpa using h₁)
    rw [hc₁, ha₁] at h₃
    linarith
  · intro hr
    have h₃ := p.valid s₁ t₁ u₁ v₁ 0 1 (.inl rfl) (.inr ⟨hr, rfl⟩) (by norm_num)
      (by simpa using h₁)
    rw [hc₁, ha₁] at h₃
    linarith

/-! Boolean domains retain the independent coordinates. A dummy endpoint
of y is ignored, so the address map is onto the required n-1 bits. -/

structure Point (n : ℕ) where
  a : Bool
  b : Bool
  y : Fin n → Bool
  t : Fin n → Bool
  u : Fin n → Bool
  v : Fin n → Bool

variable {n : ℕ}

instance : Fintype (Point n) :=
  Fintype.ofInjective (fun x : Point n => (x.a, x.b, x.y, x.t, x.u, x.v))
    (by rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩; simp)

def Point.s (x : Point n) := bit x.a + bit x.b - 1

def Point.Y (x : Point n) (j : ℕ) : ℚ :=
  if j = 0 then 1 else if h : j < n then bit (x.y ⟨j, h⟩) else 0

def Point.g (x : Point n) (i : Fin n) := guard x.Y i

theorem sign_range (x : Point n) : x.s = -1 ∨ x.s = 0 ∨ x.s = 1 := by
  unfold Point.s
  rcases bit_cases x.a with h | h <;> rcases bit_cases x.b with h' | h' <;> norm_num [h, h']

theorem address_bit (x : Point n) (j : ℕ) : x.Y j = 0 ∨ x.Y j = 1 := by
  unfold Point.Y
  split_ifs
  · exact .inr rfl
  · exact bit_cases _
  · exact .inl rfl

theorem guard_nonneg (x : Point n) (i : Fin n) : 0 ≤ x.g i := by
  unfold Point.g guard
  rcases address_bit x i with h | h <;> rcases address_bit x (i.val+1) with h' | h' <;>
    norm_num [h, h']

def cell (F : Finset (Fin n)) (v : Fin n → Bool) : Set (Point n) :=
  {x | ∀ j, j ∉ F → x.t j = v j}

def witness (i : Fin n) (v : Fin n → Bool) (b : Bool) : Point n :=
  ⟨b, b, fun j => decide (j ≤ i), Function.update v i (!b), fun _ => false, fun _ => false⟩

theorem witness_cell (F : Finset (Fin n)) (i : Fin n) (hi : i ∈ F)
    (v : Fin n → Bool) (b : Bool) :
    witness i v b ∈ cell F v ∧ (witness i v b).g i = 0 ∧ (witness i v b).t i = !b := by
  refine ⟨?_, ?_, by simp [witness]⟩
  · intro j hj
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [witness, hn]
  · have h₁ : (witness i v b).Y i = 1 := by
      simp [Point.Y, i.isLt, witness, bit]
    have h₂ : (witness i v b).Y (i.val+1) = 0 := by
      unfold Point.Y
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      split
      · rename_i h
        have hn : ¬ (⟨i.val+1, h⟩ : Fin n) ≤ i := Nat.not_succ_le_self _
        simp [witness, bit, hn]
      · rfl
    simp [Point.g, guard, h₁, h₂]

theorem cell_split (F : Finset (Fin n)) (i : Fin n) (hi : i ∈ F)
    (v : Fin n → Bool) (b : Bool) :
    cell (F.erase i) (Function.update v i b) = {x ∈ cell F v | x.t i = b} := by
  ext x
  constructor
  · intro h
    refine ⟨?_, by simpa using h i (by simp)⟩
    intro j hj
    have hn : j ≠ i := by rintro rfl; contradiction
    simpa [hn] using h j (by simp [hj])
  · rintro ⟨h, hb⟩ j hj
    by_cases he : j = i
    · simp [he, hb]
    · simp [he, h j (by simpa [he] using hj)]

abbrev MainPair (i : Fin n) :=
  Dual .one (decide (0 < i.val)) (decide (i.val+1 < n)) ×
    Dual .zero (decide (0 < i.val)) (decide (i.val+1 < n))

def canonical (i : Fin n) : MainPair i := by
  refine ⟨⟨1, 2, 2, 2, by norm_num, ?_⟩, ⟨1, 2, 2, 2, by norm_num, ?_⟩⟩
  · intro s t u v L R _ _ _ h
    simp only [Slot.carrier, Slot.answer]
    linarith [h.2.2.2.2.2.1]
  · intro s t u v L R _ _ _ h
    simp only [Slot.carrier, Slot.answer]
    linarith [h.2.2.2.2.2.2.1]

/-- A four-coordinate extension of the t store in order r+, s+, left,
right. Missing endpoint guards are represented by the zero function. -/
def mainSlacks (i : Fin n) (j : Fin 4) (x : Point n) : ℚ :=
  ![-x.s, x.s, x.Y i-1, -x.Y (i.val+1)] j

def mainPolicy {i : Fin n} (p : MainPair i) : InheritedPolicy ℚ (Fin 4) where
  left := ⟨⟨![0, p.1.old, p.1.l, p.1.r], by
    intro j
    fin_cases j
    · exact le_rfl
    · exact p.1.nn.1
    · exact p.1.nn.2.2.1
    · exact p.1.nn.2.2.2⟩, p.1.ans, p.1.nn.2.1⟩
  right := ⟨⟨![p.2.old, 0, p.2.l, p.2.r], by
    intro j
    fin_cases j
    · exact p.2.nn.1
    · exact le_rfl
    · exact p.2.nn.2.2.1
    · exact p.2.nn.2.2.2⟩, p.2.ans, p.2.nn.2.1⟩
  posL := (dual_positive p.1).2.1
  posR := (dual_positive p.2).2.1

/-- At a drop the guards vanish. The active coordinates of the two
normalized child forms are the distinct s and r occurrences. -/
def atDrop {i : Fin n} (p : MainPair i) (x : Point n) : Prop :=
  x.g i = 0 ∧ Gap (p.1.old / p.1.ans * x.s + (bit (x.t i) - 1))
    (p.2.old / p.2.ans * (-x.s) - bit (x.t i))

private theorem ratios {i : Fin n} (p : MainPair i) :
    0 < p.1.old / p.1.ans ∧ p.1.old / p.1.ans < 1 ∧
    0 < p.2.old / p.2.ans ∧ p.2.old / p.2.ans < 1 := by
  obtain ⟨a, b, _⟩ := dual_positive p.1
  obtain ⟨c, d, _⟩ := dual_positive p.2
  have h := p.1.valid 1 0 (1/2) (1/2) 0 0 (.inl rfl) (.inl rfl) (by norm_num)
    (by norm_num [Feasible, Box, Inputs])
  have h' := p.2.valid (-1) 1 (1/2) (1/2) 0 0 (.inl rfl) (.inl rfl) (by norm_num)
    (by norm_num [Feasible, Box, Inputs])
  simp only [Slot.carrier, Slot.answer] at h h'
  exact ⟨div_pos a b, (div_lt_iff₀ b).mpr (by linarith),
    div_pos c d, (div_lt_iff₀ d).mpr (by linarith)⟩

theorem forced_gap (F : Finset (Fin n)) (v : Fin n → Bool) (i : Fin n) (hi : i ∈ F)
    (p : MainPair i) : ∃ x ∈ cell F v, atDrop p x := by
  obtain ⟨a, b, c, d⟩ := ratios p
  rcases le_total (p.2.old / p.2.ans) (p.1.old / p.1.ans) with h | h
  · obtain ⟨hm, hg, ht⟩ := witness_cell F i hi v true
    refine ⟨_, hm, hg, ?_⟩
    rw [ht]
    norm_num [Gap, Point.s, witness, bit]
    constructor <;> first | linarith | constructor <;> linarith
  · obtain ⟨hm, hg, ht⟩ := witness_cell F i hi v false
    refine ⟨_, hm, hg, ?_⟩
    rw [ht]
    norm_num [Gap, Point.s, witness, bit]
    constructor <;> first | linarith | constructor <;> linarith

/-! ## Scalar certificates for the outer leaves

A Step records both the exact proposed form and the check on the whole
current cell. The arguments are divided by the answer coefficients. -/

def Step (l r out : ℚ) : Prop := out = 1 + l + r ∧ ¬ Gap l r

theorem Step.cover {l r out : ℚ} (h : Step l r out) (ho : 0 ≤ out) :
    0 ≤ l ∨ 0 ≤ r := by
  by_contra! hn
  exact h.2 ⟨hn.1, hn.2, by linarith [h.1]⟩

private theorem step_old {a b t : ℚ} (ht : t = 0 ∨ t = -1)
    (ha : a ≤ 0) (hb : b ≤ 0) : Step (a+t) (b-1-t) (a+b) := by
  refine ⟨by ring, sign_safe ?_ (mul_nonneg_of_nonpos_of_nonpos ha hb)⟩
  rcases ht with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨-1, by simpa using h⟩

def Repair (z g w a : ℚ) : Prop :=
  let old := (2+a)*(-1-z)-2*g
  Step ((old + 2*(w-1))/2) ((old + 2*(-w))/2) old

theorem repair_step {z g w a : ℚ} (hz : -1 ≤ z) (hg : 0 ≤ g)
    (hw : w = 0 ∨ w = 1) (ha : 0 ≤ a) : Repair z g w a := by
  let d := ((2+a)*(-1-z)-2*g)/2
  have hd : d ≤ 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2+a by linarith)
      (show -1-z ≤ 0 by linarith)
    unfold d
    linarith
  have h := step_old (t := w-1) (by rcases hw with h | h <;> simp [h]) hd hd
  unfold Repair
  dsimp only
  convert h using 1 <;> unfold d <;> ring

/-- At fixed t, the old sign not present in the surviving leaf has zero
coefficient. Only the other sign and its matching repair are needed. -/
def Fixed (x : Point n) (i : Fin n) (b : Bool) : Prop :=
  let z := if b then x.s else -x.s
  let w := if b then bit (x.u i) else bit (x.v i)
  let g := x.g i
  x.t i = b ∧ Repair z g w 0 ∧ Step (z-2*g) ((2*(-1-z)-2*g)/2) (-3*g)

private theorem merge_sign {z g : ℚ} (c : ℚ) (hc : 0 < c)
    (hz : z = -1 ∨ z = 0 ∨ z = 1) (hg : 0 ≤ g) :
    Step (z-c*g) ((2*(-1-z)-2*g)/2) (-(c+1)*g) := by
  refine ⟨by ring, ?_⟩
  rintro ⟨h₀, h₁, h₂⟩
  have h := mul_nonneg hc.le hg
  rcases hz with rfl | rfl | rfl <;> linarith

theorem fixed_step (x : Point n) (i : Fin n) (b : Bool) (ht : x.t i = b) :
    Fixed x i b := by
  have hg := guard_nonneg x i
  let z := if b then x.s else -x.s
  have hz : z = -1 ∨ z = 0 ∨ z = 1 := by
    unfold z
    rcases sign_range x with h | h | h <;> cases b <;> norm_num [h]
  have hw : (if b then bit (x.u i) else bit (x.v i)) = 0 ∨
      (if b then bit (x.u i) else bit (x.v i)) = 1 := by
    split <;> exact bit_cases _
  refine ⟨ht, repair_step ?_ hg hw le_rfl, ?_⟩
  · change -1 ≤ z
    rcases hz with h | h | h <;> linarith
  · convert merge_sign 2 (by norm_num) hz hg using 1
    norm_num

/-- Normalizing the two children of y gives old parts 0 and the
nonpositive previous guard. The previous guard coefficient becomes one. -/
theorem address_step (prev y a b : ℚ) (hp : prev ≤ 1) (hy : y = 0 ∨ y = 1)
    (ha : 0 < a) (hb : 0 < b) :
    Step ((a*(y-1))/a) ((b*(prev-1-y))/b) (prev-1) := by
  have h := step_old (t := y-1) (a := 0) (b := prev-1)
    (by rcases hy with h | h <;> simp [h]) le_rfl (by linarith)
  convert h using 1
  · field_simp
    ring
  · field_simp
    ring
  · ring

/-- Fold the address chain backwards. Each entry is the coefficient of
the previous guard after all later gadgets have been processed. -/
def weight (c : Fin n → ℚ) (i : Fin n) : ℚ := if i.val+1 = n then c i else 1

def Addresses (x : Point n) (c : Fin n → ℚ) : Prop :=
  (∀ i, 0 < weight c i) ∧
  (∀ (i : Fin n) (h : i.val+1 < n),
    let a := weight c ⟨i.val+1, h⟩
    Step ((a*(x.Y (i.val+1)-1))/a) ((c i * (x.Y i-1-x.Y (i.val+1)))/c i)
      (weight c i * (x.Y i-1))) ∧
  (∀ i : Fin n, i.val = 0 → weight c i * (x.Y i-1) = 0)

theorem address_chain (x : Point n) (c : Fin n → ℚ) (hc : ∀ i, 0 < c i) :
    Addresses x c := by
  have hw : ∀ i, 0 < weight c i := by
    intro i
    unfold weight
    split <;> first | exact hc i | norm_num
  refine ⟨hw, ?_, ?_⟩
  · intro i h
    have hp : x.Y i ≤ 1 := by rcases address_bit x i with h' | h' <;> linarith
    have he : weight c i = 1 := by simp [weight, h.ne]
    rw [he, one_mul]
    exact address_step _ _ _ _ hp (address_bit _ _) (hw _) (hc _)
  · intro i h
    simp [h, Point.Y]

/-- Child scalars before and after restriction use the original dual.
The two guard terms are kept separately until we take a drop witness. -/
def mainGap {i : Fin n} (p : MainPair i) (x : Point n) : Prop :=
  let l := x.Y i - 1
  let r := -x.Y (i.val+1)
  Gap ((p.1.old*x.s + p.1.l*l + p.1.r*r)/p.1.ans + (bit (x.t i)-1))
    ((p.2.old*(-x.s) + p.2.l*l + p.2.r*r)/p.2.ans - bit (x.t i))

theorem main_provenance {i : Fin n} (p : MainPair i) (x : Point n) :
    let d := mainPolicy p
    let e₀ := d.left.old.value (mainSlacks i) x / d.left.pivot + (bit (x.t i)-1)
    let e₁ := d.right.old.value (mainSlacks i) x / d.right.pivot - bit (x.t i)
    (mainGap p x ↔ Gap e₀ e₁) ∧ d.parent.value (mainSlacks i) x = 1 + e₀ + e₁ := by
  dsimp only
  constructor
  · simp [mainGap, mainPolicy, Weights.value, mainSlacks, Fin.sum_univ_succ, add_assoc]
  · rw [inherited_identity _ _ _ (bit (x.t i)-1)]
    ring

theorem drop_is_gap {i : Fin n} (p : MainPair i) (x : Point n) (h : atDrop p x) :
    mainGap p x := by
  obtain ⟨hg, hbad⟩ := h
  unfold Point.g guard at hg
  have hy : x.Y i = 1 ∧ x.Y (i.val+1) = 0 := by
    rcases address_bit x i with h | h <;> rcases address_bit x (i.val+1) with h' | h' <;>
      constructor <;> linarith
  simpa only [mainGap, hy.1, hy.2, sub_self, neg_zero, mul_zero, add_zero,
    div_mul_eq_mul_div] using hbad

theorem forced_main (F : Finset (Fin n)) (v : Fin n → Bool) (i : Fin n) (hi : i ∈ F)
    (p : MainPair i) : ∃ x ∈ cell F v, mainGap p x := by
  obtain ⟨x, hx, h⟩ := forced_gap F v i hi p
  exact ⟨x, hx, drop_is_gap p x h⟩

/-- Every other live merge in an inherited run has two nonpositive old
parts. This includes a repair with a failure term of either sign, a fixed
main leaf at its matching sign, and the address chain. -/
theorem other_pivot_safe {t z a b c d : ℚ} (ht : Integral t) (hz : -1 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : d ≤ 0) :
    ¬ Gap (a*(-1-z)+c+t) (b*(-1-z)+d-1-t) := by
  have hn : -1-z ≤ 0 := by linarith
  exact sign_safe ht (mul_nonneg_of_nonpos_of_nonpos
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hn) hc)
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb hn) hd))

def InheritedDone (F : Finset (Fin n)) (v : Fin n → Bool) : Prop :=
  (∀ i ∈ F, ∃ p : MainPair i, ∀ x ∈ cell F v, ¬ mainGap p x) ∧
  (∀ x ∈ cell F v, (∀ i ∉ F, Fixed x i (v i)) ∧ Addresses x (fun _ => 3))

/-- A completed inherited replay, allowing arbitrary free-pivot order and
fresh dual choices at every restart. No fixed t can be queried again. -/
inductive InheritedRun : Finset (Fin n) → (Fin n → Bool) → ℕ → Prop
  | done {F v} : InheritedDone F v → InheritedRun F v 1
  | ask {F v i a b} (hi : i ∈ F) (p : MainPair i)
      (bad : ∃ x ∈ cell F v, mainGap p x)
      (yes : InheritedRun (F.erase i) (Function.update v i true) a)
      (no : InheritedRun (F.erase i) (Function.update v i false) b) :
      InheritedRun F v (a+b)

theorem inherited_count {F : Finset (Fin n)} {v : Fin n → Bool} {N : ℕ}
    (h : InheritedRun F v N) : N = 2 ^ F.card := by
  induction h with
  | @done F v hd =>
    have he : F = ∅ := by
      by_contra hn
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hn
      obtain ⟨p, hp⟩ := hd.1 i hi
      obtain ⟨x, hx, hg⟩ := forced_main F v i hi p
      exact hp x hx hg
    simp [he]
  | @ask F v i a b hi p bad yes no ihy ihn =>
    have hc : F.card = (F.erase i).card + 1 := (card_erase_add_one hi).symm
    rw [ihy, ihn, hc, pow_succ, mul_two]

theorem inherited_exists (F : Finset (Fin n)) (v : Fin n → Bool) :
    InheritedRun F v (2 ^ F.card) := by
  induction F using Finset.induction_on generalizing v with
  | empty =>
    rw [card_empty, pow_zero]
    refine .done ⟨by simp, ?_⟩
    intro x hx
    exact ⟨fun i hi => fixed_step x i _ (hx i hi), address_chain _ _ (by norm_num)⟩
  | @insert i F hi ih =>
    rw [card_insert_of_notMem hi, pow_succ, mul_two]
    have hm : i ∈ insert i F := mem_insert_self _ _
    refine .ask hm (canonical i) (forced_main _ _ _ hm _) ?_ ?_
    · rw [erase_insert hi]
      exact ih _
    · rw [erase_insert hi]
      exact ih _

theorem inherited_exact (n N : ℕ) :
    InheritedRun (univ : Finset (Fin n)) (fun _ => false) N ↔ N = 2^n := by
  constructor
  · intro h
    simpa using inherited_count h
  · rintro rfl
    simpa using inherited_exists (univ : Finset (Fin n)) (fun _ => false)

/-! ## The preliminary s split -/

def markS (n : ℕ) : ProactivePolicy ℚ (Point n) := ⟨Point.s⟩

def Marked (x : Point n) (i : Fin n) (b : Bool) : Prop :=
  let g := x.g i
  let t := bit (x.t i)
  if b then
    0 ≤ x.s ∧
    Step ((2*(t-1)-2*g)/2) ((-x.s+2*(-t)-2*g)/2) (-x.s/2-2*g) ∧
    Repair (-x.s) g (bit (x.v i)) 0 ∧
    Step ((-x.s/2-2*g)/(1/2)) ((2*(-1+x.s)-2*g)/2) (-5*g)
  else
    0 ≤ -1-x.s ∧ Repair x.s g (bit (x.u i)) 0 ∧
    Step ((2*(bit (x.u i)-1)-2*g)/2) ((2*(-bit (x.u i))-2*g)/2) (-2*g)

theorem proactive_steps (b : Bool) (x : Point n) (h : x ∈ (markS n).cell b) (i : Fin n) :
    Marked x i b := by
  have hg := guard_nonneg x i
  have hs := sign_range x
  have he : 0 ≤ x.s ↔ b = true := h
  cases b
  · have hz : x.s = -1 := by
      simp at he
      rcases hs with h' | h' | h' <;> linarith
    refine ⟨by linarith, repair_step (by linarith) hg (bit_cases _) le_rfl, ?_⟩
    have hr := repair_step (z := (-1 : ℚ)) le_rfl hg (bit_cases (x.u i)) le_rfl
    unfold Repair at hr
    convert hr using 1 <;> ring
  · have hp := he.mpr rfl
    have hn : -x.s = -1 ∨ -x.s = 0 ∨ -x.s = 1 := by
      rcases hs with h' | h' | h' <;> norm_num [h']
    refine ⟨hp, ?_, repair_step (by rcases hs with h' | h' | h' <;> linarith)
      hg (bit_cases _) le_rfl, ?_⟩
    · have ht : bit (x.t i)-1 = 0 ∨ bit (x.t i)-1 = -1 := by
        rcases bit_cases (x.t i) with h' | h' <;> simp [h']
      have hm := step_old ht (show -x.g i ≤ 0 by linarith) (show -x.s/2-x.g i ≤ 0 by linarith)
      convert hm using 1 <;> ring
    · convert merge_sign 4 (by norm_num) hn hg using 1 <;> ring

def proactiveTree : QueryTree Unit := .ask () .leaf .leaf

theorem proactive_two (n : ℕ) :
    (reached proactiveTree (fun _ => (markS n).preliminary) (fun _ => true)).card ≤ 2 ∧
    ∀ b, ∀ x ∈ (markS n).cell b, (∀ i, Marked x i b) ∧
      Addresses x (fun _ => if b then 5 else 2) := by
  constructor
  · have h : reached proactiveTree (fun _ => (markS n).preliminary) (fun _ => true) ⊆
        {[true], [false]} := by
      intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      simp only [proactiveTree, QueryTree.path]
      split <;> simp
    exact (card_le_card h).trans (by simp)
  · intro b x h
    exact ⟨proactive_steps b x h, address_chain _ _ (by cases b <;> norm_num)⟩

/-! ## A genuine change of coordinates after deleting the fixed first t

The Bool coordinate true names s+, false names r+. The guard coefficients
stay equal to two. Equality here holds on the whole affine line. -/

def opposite (b : Bool) (s : ℚ) : ℚ := if b then s else -s

def pairWeights (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Weights ℚ Bool :=
  ⟨fun j => if j then a else b, by intro j; split <;> assumption⟩

theorem pair_eval (a b s : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (pairWeights a b ha hb).value opposite s = a*s+b*(-s) := by
  simp [Weights.value, pairWeights, opposite]

def dropPolicy {i : Fin n} (p : MainPair i) : InheritedPolicy ℚ Bool where
  left := ⟨pairWeights p.1.old 0 p.1.nn.1 le_rfl, p.1.ans, p.1.nn.2.1⟩
  right := ⟨pairWeights 0 p.2.old le_rfl p.2.nn.1, p.2.ans, p.2.nn.2.1⟩
  posL := (dual_positive p.1).2.1
  posR := (dual_positive p.2).2.1

theorem inherited_coordinates {i : Fin n} (p : MainPair i) (s : ℚ) :
    (dropPolicy p).parent.value opposite s =
      p.1.old / p.1.ans * s + p.2.old / p.2.ans * (-s) := by
  simp [Weights.value, InheritedPolicy.parent, dropPolicy, pairWeights, opposite]

def shift (b : Bool) : InternalReexpressPolicy ℚ Bool ℚ opposite Set.univ where
  before := if b then pairWeights 1 0 (by norm_num) le_rfl else pairWeights 0 1 le_rfl (by norm_num)
  after := if b then pairWeights 3 2 (by norm_num) (by norm_num) else
    pairWeights 5 6 (by norm_num) (by norm_num)
  agrees := by
    intro s _
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, pair_eval] <;> ring

theorem shift_changes_support (b : Bool) :
    (shift b).before.coeff (!b) = 0 ∧ 0 < (shift b).after.coeff (!b) ∧
    ∀ s, (shift b).after.value opposite s = (shift b).before.value opposite s := by
  refine ⟨?_, ?_, fun s => (shift b).agrees s trivial⟩ <;>
    cases b <;> norm_num [shift, pairWeights]

def first {n : ℕ} (hn : 1 ≤ n) : Fin n := ⟨0, hn⟩

def RBad (x : Point n) (i : Fin n) (b : Bool) : Prop :=
  let g := x.g i
  Repair (-x.s) g (bit (x.v i)) 2 ∧
  Gap (((shift b).after.value opposite x.s - 2*g) / (shift b).after.coeff false)
    ((4*(-1+x.s)-2*g)/4)

/-- This obstruction is off the store, at the first guard cost one.
It exists on both answers of the first t when a second gadget exists. -/
theorem second_obstruction (hn : 2 ≤ n) (b : Bool) :
    ∃ x : Point n, x.t (first (by omega)) = b ∧ RBad x (first (by omega)) b := by
  let x : Point n := ⟨true, true, fun _ => true, fun _ => b, fun _ => false, fun _ => false⟩
  let i : Fin n := first (by omega)
  have hs : x.s = 1 := by norm_num [x, Point.s, bit]
  have hg : x.g i = 1 := by
    have h : 1 < n := by omega
    norm_num [x, i, first, Point.g, guard, Point.Y, bit, h]
  refine ⟨x, rfl, repair_step (by linarith) (guard_nonneg x i) (bit_cases _) (by norm_num), ?_⟩
  change Gap (((shift b).after.value opposite x.s - 2*x.g i) / (shift b).after.coeff false)
    ((4*(-1+x.s)-2*x.g i)/4)
  rw [hs, hg]
  cases b <;> norm_num [shift, pair_eval, pairWeights, Weights.value, Fintype.sum_bool, opposite, Gap]

def internalScale (firstIndex : Fin n) (b r : Bool) (i : Fin n) : ℚ :=
  if r then (if i = firstIndex then (if b then 3 else 2) else 4) else 2

/-- The r-negative side prunes to v. On the other side drop r+ *after*
the t merge. Later zero leaves use four copies of the t answer. -/
def InternalChecks (x : Point n) (j : Fin n) (b r : Bool) (i : Fin n) : Prop :=
  let g := x.g i
  let t := bit (x.t i)
  if r then
    0 ≤ -x.s ∧
    if i = j then
      if b then Fixed x i true else x.t i = false ∧ -x.s-2*g = -2*g + 1*(-x.s)
    else
      Step ((x.s+2*(t-1)-2*g)/2) ((-x.s+4*(-t)-2*g)/4) (x.s/4-3*g/2) ∧
      x.s/4-3*g/2 = (x.s/2-3*g/2) + (1/4)*(-x.s) ∧
      Repair x.s g (bit (x.u i)) 0 ∧
      Step ((x.s/2-3*g/2)/(1/2)) ((2*(-1-x.s)-2*g)/2) (-4*g)
  else
    0 ≤ x.s ∧ 0 ≤ -1+x.s ∧ Repair (-x.s) g (bit (x.v i)) 0 ∧
      2*(-1+x.s)-2*g = -2*g + 2*(-1+x.s)

theorem internal_steps (x : Point n) (j : Fin n) (b r : Bool) (ht : x.t j = b)
    (hr : x.s ≤ 0 ↔ r = true) (i : Fin n) : InternalChecks x j b r i := by
  have hg := guard_nonneg x i
  have hs := sign_range x
  cases r
  · simp at hr
    have he : x.s = 1 := by rcases hs with h | h | h <;> linarith
    exact ⟨by linarith, by linarith, repair_step (by linarith) hg (bit_cases _) le_rfl, by ring⟩
  · have hn := hr.mpr rfl
    refine ⟨by linarith, ?_⟩
    split
    · subst i
      cases b
      · exact ⟨ht, by ring⟩
      · exact fixed_step x j true ht
    · refine ⟨⟨by ring, ?_⟩, by ring, repair_step
        (by rcases hs with h | h | h <;> linarith) hg (bit_cases _) le_rfl, ?_⟩
      · rintro ⟨h₀, h₁, h₂⟩
        rcases bit_cases (x.t i) with h | h <;> linarith
      · convert merge_sign 3 (by norm_num) hs hg using 1 <;> ring

def internalTree (n : ℕ) : QueryTree Bool :=
  let sub := if 2 ≤ n then QueryTree.ask false .leaf .leaf else .leaf
  .ask true sub sub

def internalTests (j : Fin n) (b : Bool) (x : Point n) : ℚ :=
  if b then bit (x.t j)-1 else -x.s

private theorem internal_paths (j : Fin n) :
    (reached (internalTree n) (internalTests j) (fun _ => true)).card ≤ 4 := by
  have h : reached (internalTree n) (internalTests j) (fun _ => true) ⊆
      (univ : Finset (Finset Bool)).image (fun s => (internalTree n).path s) := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

def InternalDone (j : Fin n) : Prop :=
  if 2 ≤ n then
    ∀ b r : Bool, ∀ x : Point n, x.t j = b → (x.s ≤ 0 ↔ r = true) →
      (∀ i, InternalChecks x j b r i) ∧ Addresses x (internalScale j b r)
  else
    ∀ b, ∀ x : Point n, x.t j = b → (∀ i, Fixed x i b) ∧ Addresses x (fun _ => 3)

/-- Both levels are justified by actual failed merges. For n = 1 the
second guard witness does not exist, and the fixed-t replay suffices. -/
theorem internal_four (hn : 1 ≤ n) :
    let j := first hn
    (reached (internalTree n) (internalTests j) (fun _ => true)).card ≤ 4 ∧
    (∃ x : Point n, mainGap (canonical j) x) ∧
    (2 ≤ n → ∀ b, ∃ x : Point n, x.t j = b ∧ RBad x j b) ∧
    InternalDone j := by
  let j := first hn
  obtain ⟨x, _, h⟩ := forced_main univ (fun _ => false) j (mem_univ _) (canonical j)
  refine ⟨internal_paths j, ⟨x, h⟩, fun h₂ b => second_obstruction h₂ b, ?_⟩
  unfold InternalDone
  split
  · intro b r y ht hr
    refine ⟨internal_steps y j b r ht hr, address_chain _ _ ?_⟩
    intro i
    unfold internalScale
    split_ifs <;> norm_num
  · intro b y ht
    refine ⟨?_, address_chain _ _ (by norm_num)⟩
    intro i
    have he : i = j := Fin.ext (by change i.val = 0; omega)
    rw [he]
    exact fixed_step y j b ht

def uniformPoint (n : ℕ) (a b t : Bool) : Point n :=
  ⟨a, b, fun _ => false, fun _ => t, fun _ => false, fun _ => false⟩

theorem proactive_reached (n : ℕ) :
    (reached proactiveTree (fun _ => (markS n).preliminary) (fun _ => true)).card = 2 := by
  apply Nat.le_antisymm (proactive_two n).1
  rw [← Fintype.card_bool, ← card_univ]
  apply card_le_card_of_injOn (fun b => [b])
  · intro b _
    refine mem_image.mpr ⟨uniformPoint n b b false, mem_univ _, ?_⟩
    cases b <;> norm_num [proactiveTree, QueryTree.path, pattern, passes, markS, Point.s,
      uniformPoint, bit]
  · intro a _ b _ h
    simpa using h

theorem internal_reached (hn : 2 ≤ n) (j : Fin n) :
    (reached (internalTree n) (internalTests j) (fun _ => true)).card = 4 := by
  apply Nat.le_antisymm (internal_paths j)
  have h : (univ : Finset (Bool × Bool)).card = 4 := by simp
  rw [← h]
  apply card_le_card_of_injOn (fun b => [b.1, b.2])
  · rintro ⟨b, r⟩ _
    refine mem_image.mpr ⟨uniformPoint n (!r) (!r) b, mem_univ _, ?_⟩
    cases b <;> cases r <;> norm_num [internalTree, hn, QueryTree.path, pattern, passes,
      internalTests, Point.s, uniformPoint, bit]
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ he
    simpa using he

private theorem rank_deltas [DecidableEq I] [Fintype I] (f : I → X → ℚ)
    (h : ∀ i, ∃ x y, ∀ j, diff (f j) x y = if j = i then 1 else 0) :
    testRank f = Fintype.card I := by
  have hi : LinearIndependent ℚ (fun i => diff (f i)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    obtain ⟨x, y, hxy⟩ := h i
    have he := congrArg (fun v : X → X → ℚ => v x y) hc
    change (∑ j, c j • diff (f j)) x y = (0 : ℚ) at he
    rw [Finset.sum_apply, Finset.sum_apply] at he
    simpa [hxy] using he
  exact finrank_span_eq_card hi

def inheritedTests (i : Fin n) (x : Point n) := bit (x.t i)-1

/-- Ranks of the actual test dictionaries on the original Boolean domain.
The second internal test is used only for n at least two. -/
theorem policy_ranks (j : Fin n) :
    testRank (@inheritedTests n) = n ∧
    testRank (fun _ : Unit => (markS n).preliminary) = 1 ∧
    testRank (internalTests j) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (rank_deltas (@inheritedTests n) ?_).trans (Fintype.card_fin n)
    intro i
    refine ⟨{ uniformPoint n false false false with t := fun a => decide (a = i) },
      uniformPoint n false false false, ?_⟩
    intro a
    by_cases h : a = i <;> simp [diff, inheritedTests, uniformPoint, bit, h]
  · refine (rank_deltas _ ?_).trans (by simp)
    intro i
    exact ⟨uniformPoint n true false false, uniformPoint n false false false,
      by intro a; norm_num [diff, markS, Point.s, uniformPoint, bit]⟩
  · refine (rank_deltas _ ?_).trans Fintype.card_bool
    intro i
    cases i
    · refine ⟨uniformPoint n false false false, uniformPoint n true false false, ?_⟩
      intro a
      cases a <;> norm_num [diff, internalTests, Point.s, uniformPoint, bit]
    · refine ⟨uniformPoint n false false true, uniformPoint n false false false, ?_⟩
      intro a
      cases a <;> norm_num [diff, internalTests, Point.s, uniformPoint, bit]

/-- The two short trees are attained witnesses. Their optimality among
other changes of policy remains separate. -/
theorem policy_separation (hn : 3 ≤ n) :
    (chain 0 [] (n-1)).size = 12*n-1 ∧ (chain 0 [] (n-1)).width = 4 ∧
    (∀ N, InheritedRun (univ : Finset (Fin n)) (fun _ => false) N ↔ N = 2^n) ∧
    (reached proactiveTree (fun _ => (markS n).preliminary) (fun _ => true)).card = 2 ∧
    (reached (internalTree n) (internalTests (first (n := n) (by omega)))
      (fun _ => true)).card = 4 ∧ InternalDone (first (n := n) (by omega)) := by
  obtain ⟨_, hz, hw⟩ := stored_family (n := n) (by omega)
  exact ⟨hz, by omega, inherited_exact n, proactive_reached n, internal_reached (by omega) _,
    (internal_four (n := n) (by omega)).2.2.2⟩

end Family

/-! ## Pointer–color crossing

All probabilities below are uniform counting inequalities. We distinguish
the fixed-map estimate from the combinatorial data a sweep must supply. -/

theorem regions_power (M d : ℕ) : regions M d ≤ (M+1)^d := by
  induction M generalizing d with
  | zero => simp [regions_min]
  | succ M ih =>
    cases d with
    | zero => simp [regions]
    | succ d =>
      rw [regions_pascal]
      calc
        _ ≤ (M+1)^(d+1) + (M+1)^d := Nat.add_le_add (ih _) (ih _)
        _ = (M+1)^d * (M+1+1) := by ring
        _ ≤ (M+1+1)^d * (M+1+1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = _ := (pow_succ _ _).symm

namespace Crossing

abbrev Row (k m : ℕ) := Fin k → Fin m
abbrev Cell (k m : ℕ) := Fin k × Fin m
abbrev Column (k m q : ℕ) := Cell k m → Fin q

def budget (e A : ℕ) := ⌈((8*(e+1)*A : ℕ) : ℚ)⌉₊
def radius (q H A B : ℕ) := 2^30 * q * H * (A+B)
def exponent (A B : ℕ) := 8192 * (A+B)

variable {k m q H A B e r M N S : ℕ}

def selected (x : Row k m) : Finset (Cell k m) :=
  univ.filter fun z => x z.1 = z.2

def rainbow (y : Column k m q) (J : Finset (Cell k m)) : Prop := Set.InjOn y J

def Spread (P : Finset (Row k m)) (Q : Finset (Cell k m)) (r : ℕ) : Prop :=
  ∀ J : Finset (Cell k m), J.Nonempty →
    (P.filter fun x => J ⊆ selected x \ Q).card * r^J.card ≤ P.card

/-- Replace the values at pinned positions with arbitrary fresh values.
The resulting injection proves spread of the initial unpinned pool. -/
theorem full_spread (k : ℕ) (hr : r ≤ m) :
    Spread (univ : Finset (Row k m)) ∅ r := by
  intro J _
  simp only [sdiff_empty]
  let P := univ.filter fun x : Row k m => J ⊆ selected x
  let f : P × (J → Fin m) → Row k m := fun z i =>
    if h : (i, z.1.val i) ∈ J then z.2 ⟨(i, z.1.val i), h⟩ else z.1.val i
  have eqAt : ∀ (x : P) (j : J), x.val j.val.1 = j.val.2 := by
    intro x j
    exact (mem_filter.mp ((mem_filter.mp x.property).2 j.property)).2
  have inj : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    have he : x = y := by
      apply Subtype.ext
      funext i
      by_cases hx : (i, x.val i) ∈ J
      · exact (eqAt y ⟨_, hx⟩).symm
      by_cases hy : (i, y.val i) ∈ J
      · exact eqAt x ⟨_, hy⟩
      simpa [f, hx, hy] using congrFun h i
    subst y
    congr 1
    funext j
    have hj : (j.val.1, x.val j.val.1) ∈ J := by rw [eqAt x j]; exact j.property
    have h₁ : (⟨(j.val.1, x.val j.val.1), hj⟩ : J) = j :=
      Subtype.ext (Prod.ext rfl (eqAt x j))
    simpa [f, hj, h₁] using congrFun h j.val.1
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
  exact (Nat.mul_le_mul_left P.card (Nat.pow_le_pow_left hr J.card)).trans h

structure LabelMap (k m : ℕ) where
  rows : Finset (Row k m)
  pins : Finset (Cell k m)
  issued : Finset (Row k m)
  label : Row k m → Finset (Cell k m)

def LabelMap.Valid (L : LabelMap k m) (q H r : ℕ) : Prop :=
  L.rows.Nonempty ∧ L.pins.card ≤ q ∧ (∀ x ∈ L.rows, L.pins ⊆ selected x) ∧
  Spread L.rows L.pins r ∧ L.issued ⊆ L.rows ∧ L.rows.card ≤ 64*H*L.issued.card ∧
  ∀ x ∈ L.issued, L.label x ⊆ selected x ∧ (L.label x).card ≤ q

open scoped Classical in
def badColumns (q : ℕ) (L : LabelMap k m) : Finset (Column k m q) :=
  univ.filter fun y => rainbow y L.pins ∧ ∀ x ∈ L.issued, ¬ rainbow y (L.label x)

/-- Exactly the fixed-map probability input (6), with denominators cleared. -/
def SpreadEstimate (k m q H r p : ℕ) : Prop :=
  ∀ L : LabelMap k m, L.Valid q H r →
    (badColumns q L).card * 2^p ≤ Fintype.card (Column k m q)

def allScores (row : Fin M → Row k m → ℚ) (col : Fin M → Column k m q → ℚ)
    (a : Fin M × Row k m) (y : Column k m q) := row a.1 a.2 + col a.1 y

theorem column_rank (row : Fin M → Row k m → ℚ) (col : Fin M → Column k m q → ℚ) :
    testRank (allScores row col) ≤ testRank col := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, x⟩, rfl⟩
  apply Submodule.subset_span
  exact ⟨i, by ext; simp [diff, allScores]⟩

theorem column_partition (row : Fin M → Row k m → ℚ) (col : Fin M → Column k m q → ℚ)
    (tie : Fin M × Row k m → Bool) (he : testRank col ≤ e)
    (hA : 1 ≤ A) (hU : m^k ≤ 2^A) (hM : M ≤ m^k) :
    (patterns univ (allScores row col) tie).card ≤ 2^(budget e A) := by
  have h := pattern_bound univ (allScores row col) tie e ((column_rank _ _).trans he)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at h
  have hc : M*m^k + 1 ≤ 2^(A+A+1) := by
    rw [pow_succ, pow_add]
    have h₁ := Nat.mul_le_mul (hM.trans hU) hU
    have h₂ : 1 ≤ 2^A * 2^A := by change 0 < _; positivity
    omega
  apply (h.trans (regions_power _ _)).trans
  apply (Nat.pow_le_pow_left hc e).trans
  rw [← pow_mul, budget, Nat.ceil_natCast]
  apply Nat.pow_le_pow_right (by norm_num)
  calc
    _ ≤ (8*A)*e := Nat.mul_le_mul_right e (by omega)
    _ ≤ 8*(e+1)*A := by nlinarith

/-! The sweep data are fixed before choosing a column of C. The remainder
bound is cNSr^k with c = 1 + 1/(8H). A rainbow slice forces one of the
listed exceptions. No probability estimate is part of this interface. -/

structure Sweep (C : Finset (Column k m q)) (H A r N S : ℕ) where
  issued : Finset (Row k m)
  label : Row k m → Finset (Cell k m)
  labels : ∀ x ∈ issued, label x ⊆ selected x ∧ (label x).card ≤ q
  remainder : 8*H*(m^k-issued.card) ≤ (8*H+1)*(N*S*r^k)
  exceptions : Finset (LabelMap k m)
  count : exceptions.card ≤ m^k * 2^(40*A)
  valid : ∀ L ∈ exceptions, L.Valid q H r
  force : ∀ y ∈ C, ∀ x ∈ issued, rainbow y (label x) →
    ∃ L ∈ exceptions, y ∈ badColumns q L

private theorem union_count {Y J : Type} [DecidableEq Y] (D : Finset Y)
    (U : Finset J) (T : J → Finset Y) (p a : ℕ)
    (h : ∀ y ∈ D, ∃ j ∈ U, y ∈ T j) (ht : ∀ j ∈ U, (T j).card * 2^p ≤ a) :
    D.card * 2^p ≤ U.card*a := by
  have hsub : D ⊆ U.biUnion T := fun y hy => mem_biUnion.mpr (h y hy)
  apply (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [sum_mul]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum ht

private theorem dense_issued {u d z : ℕ} (hH : 1 ≤ H)
    (hrem : 8*H*(u-d) ≤ (8*H+1)*z) (hsmall : 2*z < u) : u ≤ 64*H*d := by
  have h₁ := Nat.mul_lt_mul_of_pos_left hsmall (show 0 < 8*H+1 by omega)
  have h₂ := Nat.mul_le_mul_left (8*H) (show u ≤ u-d+d by omega)
  have h₃ := Nat.mul_le_mul_right u hH
  nlinarith

theorem sweep_count {C : Finset (Column k m q)} (w : Sweep C H A r N S)
    (hH : 1 ≤ H) (hm : 0 < m) (hr : r ≤ m) (hsmall : 2*(N*S*r^k) < m^k)
    (spread : SpreadEstimate k m q H r (exponent A B)) :
    C.card * 2^(exponent A B) ≤ (1+m^k*2^(40*A)) * Fintype.card (Column k m q) := by
  classical
  let L : LabelMap k m := ⟨univ, ∅, w.issued, w.label⟩
  have hv : L.Valid q H r := by
    refine ⟨?_, by simp [L], by simp [L], full_spread _ hr, subset_univ _, ?_, w.labels⟩
    · exact ⟨fun _ => ⟨0, hm⟩, mem_univ _⟩
    · simpa [L] using dense_issued hH w.remainder hsmall
  let U := insert L w.exceptions
  have hn : U.card ≤ 1+m^k*2^(40*A) := by
    have := card_insert_le L w.exceptions
    unfold U
    have := w.count
    omega
  apply le_trans _ (Nat.mul_le_mul_right _ hn)
  apply union_count C U (badColumns q)
  · intro y hy
    by_cases h : ∀ x ∈ w.issued, ¬ rainbow y (w.label x)
    · refine ⟨L, mem_insert_self _ _, mem_filter.mpr ⟨mem_univ _, ?_, h⟩⟩
      simp [L, rainbow]
    push Not at h
    obtain ⟨x, hx, hx'⟩ := h
    obtain ⟨L', hL', hy'⟩ := w.force y hy x hx hx'
    exact ⟨L', mem_insert_of_mem hL', hy'⟩
  · intro L' hL'
    rcases mem_insert.mp hL' with rfl | hL'
    · exact spread _ hv
    · exact spread _ (w.valid L' hL')

private theorem exponent_slack (hA : 1 ≤ A) (hU : m^k ≤ 2^A) (B : ℕ) :
    2^B * (1+m^k*2^(40*A)) < 2^(exponent A B) := by
  have hm : m^k*2^(40*A) ≤ 2^(A+40*A) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hU
  have ho : 1 ≤ 2^(A+40*A) := Nat.one_le_pow _ _ (by decide)
  have hn : 1+m^k*2^(40*A) ≤ 2^(A+40*A+1) := by
    rw [pow_succ]
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^B) hn)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold exponent; omega)

def signatureCell (row : Fin M → Row k m → ℚ) (col : Fin M → Column k m q → ℚ)
    (tie : Fin M × Row k m → Bool) (s : Finset (Fin M × Row k m)) :=
  univ.filter fun y => pattern univ (allScores row col) tie y = s

/-- Algebraic crossing with the two combinatorial inputs explicit.
A sweep is required only for realized signatures, and only when S < m^k.
Summing over all signatures replaces the choice of a heaviest cell. -/
theorem pointer_color_lift (row : Fin M → Row k m → ℚ) (col : Fin M → Column k m q → ℚ)
    (tie : Fin M × Row k m → Bool) (he : testRank col ≤ e)
    (hq : 1 ≤ q) (hH : 1 ≤ H) (hA : 1 ≤ A) (hU : m^k ≤ 2^A)
    (hN : 1 ≤ N) (hM : M ≤ S) (hB : B = budget e A) (hr : r = radius q H A B)
    (hm : r < m)
    (spread : SpreadEstimate k m q H r (exponent A B))
    (sweep : S < m^k → ∀ s ∈ patterns univ (allScores row col) tie,
      Nonempty (Sweep (signatureCell row col tie s) H A r N S)) :
    ((m : ℚ) / r)^k ≤ 2 * N * S := by
  have hr₀ : 0 < r := by rw [hr, radius]; positivity
  have hm₀ := hr₀.trans hm
  suffices h : m^k ≤ 2 * N * S * r^k by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast h
  by_contra! h
  have hs : 2*(N*S*r^k) < m^k := by linarith
  have hS : S < m^k := by
    have h₁ : S ≤ N*S := by simpa using Nat.mul_le_mul_right S hN
    have h₂ : N*S ≤ N*S*r^k := by
      simpa using Nat.mul_le_mul_left (N*S) (Nat.one_le_pow k r hr₀)
    omega
  let U := patterns univ (allScores row col) tie
  have hu : U.card ≤ 2^B := by
    rw [hB]
    exact column_partition row col tie he hA hU (hM.trans hS.le)
  let Y := Fintype.card (Column k m q)
  have hn : 0 < Y := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hq⟩⟩
  have hall : Y * 2^(exponent A B) ≤ U.card * ((1+m^k*2^(40*A)) * Y) := by
    change Fintype.card (Column k m q) * _ ≤ _
    rw [← card_univ]
    apply union_count univ U (signatureCell row col tie)
    · intro y hy
      exact ⟨_, mem_image.mpr ⟨y, hy, rfl⟩, mem_filter.mpr ⟨hy, rfl⟩⟩
    · intro s hs'
      exact sweep_count (sweep hS s hs').some hH hm₀ hm.le hs spread
  have hlt := Nat.mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (exponent_slack hA hU B)) hn
  rw [Nat.mul_assoc, Nat.mul_comm (2^exponent A B)] at hlt
  exact hlt.not_ge hall

end Crossing

end RhoFloor.Round62L.Lane60N

