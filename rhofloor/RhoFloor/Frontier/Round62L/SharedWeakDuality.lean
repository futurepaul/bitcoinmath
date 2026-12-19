import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact weak duality for stored rational rows

The checker only folds the supplied list. The proofs decode its row labels and
transport the same rational certificate to arbitrary real primal vectors.
A true bit in a sign mask means that the coordinate is unrestricted.
-/

namespace RhoFloor.Round62L.SharedWeakDuality

open Finset

variable {m n : ℕ}

abbrev SparseDual (m : ℕ) := List (Fin m × ℚ)

/-- The index type checks the range. Strict order also excludes repeated labels. -/
def Valid (ys : SparseDual m) : Prop :=
  ys.Pairwise (fun p q => p.1.val < q.1.val) ∧ ∀ p ∈ ys, 0 < p.2

instance (ys : SparseDual m) : Decidable (Valid ys) := by
  unfold Valid
  infer_instance

theorem Valid.nodup {ys : SparseDual m} (h : Valid ys) : (ys.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact h.1.imp fun hpq he => (ne_of_lt hpq) (congrArg Fin.val he)

def expandSparse (ys : SparseDual m) (i : Fin m) : ℚ :=
  ys.foldr (fun p z => (if p.1 = i then p.2 else 0) + z) 0

def sparseDot (ys : SparseDual m) (f : Fin m → ℚ) : ℚ :=
  ys.foldr (fun p z => p.2 * f p.1 + z) 0

def sparseColDot (ys : SparseDual m) (A : Fin m → Fin n → ℚ) (j : Fin n) : ℚ :=
  sparseDot ys fun i => A i j

theorem expandSparse_cons (p : Fin m × ℚ) (ys : SparseDual m) (i : Fin m) :
    expandSparse (p :: ys) i = (if p.1 = i then p.2 else 0) + expandSparse ys i := rfl

theorem expandSparse_absent {ys : SparseDual m} {i : Fin m}
    (hi : i ∉ ys.map Prod.fst) : expandSparse ys i = 0 := by
  induction ys with
  | nil => rfl
  | cons p ys ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [expandSparse_cons, ite_eq_right (Ne.symm hi.1), ih hi.2, add_zero]

theorem expandSparse_stored {ys : SparseDual m} (h : Valid ys)
    {p : Fin m × ℚ} (hp : p ∈ ys) : expandSparse ys p.1 = p.2 := by
  have hd := h.nodup
  clear h
  induction ys with
  | nil => simp at hp
  | cons q ys ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rw [expandSparse_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ite_eq_left rfl, expandSparse_absent hd.1, add_zero]
    · have hne : q.1 ≠ p.1 := fun he => hd.1 (he.symm ▸ List.mem_map_of_mem hp)
      rw [ite_eq_right hne, zero_add, ih hp hd.2]

theorem expandSparse_nonneg {ys : SparseDual m} (h : Valid ys) (i : Fin m) :
    0 ≤ expandSparse ys i := by
  by_cases hi : i ∈ ys.map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    rw [expandSparse_stored h hp]
    exact (h.2 p hp).le
  · exact le_of_eq (expandSparse_absent hi).symm

theorem expandSparse_ne_zero_iff {ys : SparseDual m} (h : Valid ys) (i : Fin m) :
    expandSparse ys i ≠ 0 ↔ i ∈ ys.map Prod.fst := by
  constructor
  · exact fun hi => by_contra fun hn => hi (expandSparse_absent hn)
  · intro hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    rw [expandSparse_stored h hp]
    exact ne_of_gt (h.2 p hp)

/-- Even for a raw list with repeated labels the fold equals additive decoding. -/
theorem sparseDot_eq_sum (ys : SparseDual m) (f : Fin m → ℚ) :
    sparseDot ys f = ∑ i, expandSparse ys i * f i := by
  induction ys with
  | nil => simp [sparseDot, expandSparse]
  | cons p ys ih =>
    change p.2 * f p.1 + sparseDot ys f = _
    simp only [expandSparse_cons, add_mul, sum_add_distrib, ite_mul, zero_mul,
      Fintype.sum_ite_eq, ih]

theorem sparseColDot_eq_sum (ys : SparseDual m) (A : Fin m → Fin n → ℚ) (j : Fin n) :
    sparseColDot ys A j = ∑ i, expandSparse ys i * A i j :=
  sparseDot_eq_sum ys (fun i => A i j)

/-- Diagnostics preserve the original indices of the stored rows affecting a column. -/
def supportingRows (ys : SparseDual m) (A : Fin m → Fin n → ℚ) (j : Fin n) : List (Fin m) :=
  (ys.map Prod.fst).filter fun i => A i j ≠ 0

def bindingColumns (ys : SparseDual m) (A : Fin m → Fin n → ℚ) (c : Fin n → ℚ) :
    List (Fin n) :=
  (List.finRange n).filter fun j => sparseColDot ys A j = c j

theorem mem_supportingRows (ys : SparseDual m) (A : Fin m → Fin n → ℚ) (j : Fin n)
    (i : Fin m) : i ∈ supportingRows ys A j ↔ i ∈ ys.map Prod.fst ∧ A i j ≠ 0 := by
  simp only [supportingRows, List.mem_filter, decide_eq_true_eq]

theorem mem_bindingColumns (ys : SparseDual m) (A : Fin m → Fin n → ℚ) (c : Fin n → ℚ)
    (j : Fin n) : j ∈ bindingColumns ys A c ↔ (∑ i, expandSparse ys i * A i j) = c j := by
  simp [bindingColumns, sparseColDot_eq_sum]

section Algebra

variable {K : Type*} [CommRing K]

theorem sum_exchange (A : Fin m → Fin n → K) (x : Fin n → K) (y : Fin m → K) :
    (∑ j, (∑ i, y i * A i j) * x j) = ∑ i, y i * ∑ j, A i j * x j := by
  simp only [sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- No feasibility, sign or tightness assumptions are needed for the identity. -/
theorem gap_identity (A : Fin m → Fin n → K) (b : Fin m → K) (c : Fin n → K)
    (B : K) (x : Fin n → K) (y : Fin m → K) :
    B - ∑ j, c j * x j =
      (B - ∑ i, y i * b i) +
      (∑ i, y i * (b i - ∑ j, A i j * x j)) +
      (∑ j, ((∑ i, y i * A i j) - c j) * x j) := by
  simp only [mul_sub, sub_mul, sum_sub_distrib, sum_exchange]
  ring

/-- The change in one coefficient contributes exactly its weighted change. -/
theorem dot_bump (y b : Fin m → K) (i : Fin m) (δ : K) :
    (∑ k, y k * (b k + if i = k then δ else 0)) = (∑ k, y k * b k) + y i * δ := by
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, Fintype.sum_ite_eq]

theorem split_dot (f u v : Fin n → K) :
    (∑ j, f j * (u - v) j) = (∑ j, f j * u j) - ∑ j, f j * v j := by
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]

end Algebra

section Ordered

variable {K : Type*} [LinearOrder K]

/-- A free column has to pass both orientations of the inequality. -/
def ColumnOK (free : Bool) (price target : K) : Prop :=
  if free then price = target else target ≤ price

instance (free : Bool) (price target : K) : Decidable (ColumnOK free price target) := by
  unfold ColumnOK
  split <;> infer_instance

theorem free_column_iff (price target : K) :
    ColumnOK true price target ↔ target ≤ price ∧ price ≤ target := by
  simp only [ColumnOK, ↓reduceIte, le_antisymm_iff, and_comm]

variable [CommRing K] [IsStrictOrderedRing K]

/-- Dual dominance for the split variables, with a negated column only when free. -/
theorem split_column_iff (s : Bool) (price target : K) :
    ColumnOK s price target ↔ target ≤ price ∧ (s = true → -target ≤ -price) := by
  cases s
  · simp [ColumnOK]
  · simp [free_column_iff]

/-- The negative part is needed only on free coordinates. -/
theorem split_iff (free : Fin n → Bool) (x : Fin n → K) :
    (∀ j, free j = false → 0 ≤ x j) ↔
      ∃ u v : Fin n → K, (∀ j, 0 ≤ u j) ∧ (∀ j, 0 ≤ v j) ∧
        (∀ j, free j = false → v j = 0) ∧ x = u - v := by
  constructor
  · intro hx
    refine ⟨fun j => max (x j) 0, fun j => max (-x j) 0, fun _ => le_max_right _ _,
      fun _ => le_max_right _ _, fun j hj => max_eq_right (neg_nonpos.mpr (hx j hj)), ?_⟩
    funext j
    exact (max_zero_sub_max_neg_zero_eq_self (x j)).symm
  · rintro ⟨u, v, hu, _, hv, rfl⟩ j hj
    simpa only [Pi.sub_apply, hv j hj, sub_zero] using hu j

theorem column_gap_nonneg {free : Bool} {price target x : K} (hc : ColumnOK free price target)
    (hx : free = false → 0 ≤ x) : 0 ≤ (price - target) * x := by
  unfold ColumnOK at hc
  split at hc
  · rw [hc, sub_self, zero_mul]
  · exact mul_nonneg (sub_nonneg.mpr hc) (hx (by simp_all))

theorem price_change_iff (price target δ : K) :
    ColumnOK false price (target + δ) ↔ δ ≤ price - target := by
  exact le_sub_iff_add_le'.symm

theorem free_price_change_iff {price target : K} (h : ColumnOK true price target) (δ : K) :
    ColumnOK true price (target + δ) ↔ δ = 0 := by
  change price = target at h
  simp [ColumnOK, h]

theorem rhs_change_iff (y b : Fin m → K) (i : Fin m) (δ : K) :
    (∑ k, y k * (b k + if i = k then δ else 0)) = (∑ k, y k * b k) ↔
      y i = 0 ∨ δ = 0 := by
  rw [dot_bump, add_eq_left, mul_eq_zero]


variable {A : Fin m → Fin n → K} {b : Fin m → K} {c x : Fin n → K}
  {B : K} {y : Fin m → K} {free : Fin n → Bool}

theorem weakDuality (hy : ∀ i, 0 ≤ y i)
    (hc : ∀ j, ColumnOK (free j) (∑ i, y i * A i j) (c j))
    (hx : ∀ j, free j = false → 0 ≤ x j) (hA : ∀ i, ∑ j, A i j * x j ≤ b i) :
    (∑ j, c j * x j) ≤ ∑ i, y i * b i := by
  apply sub_nonneg.mp
  rw [gap_identity A b c _ x y, sub_self, zero_add]
  exact add_nonneg
    (sum_nonneg fun i _ => mul_nonneg (hy i) (sub_nonneg.mpr (hA i)))
    (sum_nonneg fun j _ => column_gap_nonneg (hc j) (hx j))

/-- Attainment requires an exact budget, equality on every priced row,
and zero mass on every nonbinding column, including in a mixed sign problem. -/
theorem complementarySlackness (hy : ∀ i, 0 ≤ y i)
    (hc : ∀ j, ColumnOK (free j) (∑ i, y i * A i j) (c j))
    (hb : (∑ i, y i * b i) ≤ B)
    (hx : ∀ j, free j = false → 0 ≤ x j) (hA : ∀ i, ∑ j, A i j * x j ≤ b i) :
    B = (∑ j, c j * x j) ↔
      B = (∑ i, y i * b i) ∧
      (∀ i, y i ≠ 0 → b i = ∑ j, A i j * x j) ∧
      (∀ j, (∑ i, y i * A i j) ≠ c j → x j = 0) := by
  have hr : ∀ i ∈ univ, 0 ≤ y i * (b i - ∑ j, A i j * x j) :=
    fun i _ => mul_nonneg (hy i) (sub_nonneg.mpr (hA i))
  have ht : ∀ j ∈ univ, 0 ≤ ((∑ i, y i * A i j) - c j) * x j :=
    fun j _ => column_gap_nonneg (hc j) (hx j)
  rw [← sub_eq_zero, gap_identity A b c B x y,
    add_eq_zero_iff_of_nonneg (add_nonneg (sub_nonneg.mpr hb) (sum_nonneg hr)) (sum_nonneg ht),
    add_eq_zero_iff_of_nonneg (sub_nonneg.mpr hb) (sum_nonneg hr),
    sum_eq_zero_iff_of_nonneg hr, sum_eq_zero_iff_of_nonneg ht, and_assoc]
  simp only [mem_univ, forall_const, mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]

/-- A feasible move from an attaining point preserves the objective exactly when
it preserves the priced rows and is supported on zero-surplus columns. -/
theorem perturbation_iff (hy : ∀ i, 0 ≤ y i)
    (hc : ∀ j, ColumnOK (free j) (∑ i, y i * A i j) (c j))
    (hb : (∑ i, y i * b i) ≤ B)
    (hx : ∀ j, free j = false → 0 ≤ x j) (hA : ∀ i, ∑ j, A i j * x j ≤ b i)
    (hopt : B = ∑ j, c j * x j) (d : Fin n → K)
    (hd : ∀ j, free j = false → 0 ≤ x j + d j)
    (hAd : ∀ i, ∑ j, A i j * (x j + d j) ≤ b i) :
    B = (∑ j, c j * (x j + d j)) ↔
      (∀ i, y i ≠ 0 → (∑ j, A i j * d j) = 0) ∧
      (∀ j, (∑ i, y i * A i j) ≠ c j → d j = 0) := by
  obtain ⟨hB, hr, ht⟩ := (complementarySlackness hy hc hb hx hA).mp hopt
  rw [complementarySlackness (x := fun j => x j + d j) hy hc hb hd hAd, and_iff_right hB]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · exact imp_congr_right fun hi => by
      simp only [mul_add, sum_add_distrib, ← hr i hi, left_eq_add]
  · exact imp_congr_right fun hj => by rw [ht j hj, zero_add]

end Ordered

section RationalData

variable {A : Fin m → Fin n → ℚ} {b : Fin m → ℚ} {c : Fin n → ℚ} {B : ℚ}
  {ys : SparseDual m} {free : Fin n → Bool}

/-- Exact scalar extension of a dense rational dot product. -/
theorem cast_dot (y f : Fin m → ℚ) :
    ((∑ i, y i * f i : ℚ) : ℝ) = ∑ i, (y i : ℝ) * (f i : ℝ) := by
  change (Rat.castHom ℝ) (∑ i, y i * f i) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => Rat.cast_mul _ _

theorem cast_column {s : Bool} {p t : ℚ} (h : ColumnOK s p t) :
    ColumnOK s (p : ℝ) (t : ℝ) := by
  cases s
  · exact Rat.cast_le.mpr h
  · exact congrArg (fun q : ℚ => (q : ℝ)) (show p = t from h)

theorem gap_rat (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (B : ℚ) (x : Fin n → ℚ) (ys : SparseDual m) :
    B - ∑ j, c j * x j =
      (B - sparseDot ys b) +
      (∑ i, expandSparse ys i * (b i - ∑ j, A i j * x j)) +
      (∑ j, (sparseColDot ys A j - c j) * x j) := by
  simp only [sparseColDot_eq_sum, sparseDot_eq_sum]
  exact gap_identity A b c B x (expandSparse ys)

theorem gap_real (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (B : ℚ) (x : Fin n → ℝ) (ys : SparseDual m) :
    (B : ℝ) - ∑ j, (c j : ℝ) * x j =
      ((B : ℝ) - (sparseDot ys b : ℝ)) +
      (∑ i, (expandSparse ys i : ℝ) * ((b i : ℝ) - ∑ j, (A i j : ℝ) * x j)) +
      (∑ j, ((sparseColDot ys A j : ℝ) - (c j : ℝ)) * x j) := by
  simp only [sparseColDot_eq_sum, sparseDot_eq_sum, cast_dot]
  exact gap_identity (fun i j => (A i j : ℝ)) (fun i => (b i : ℝ)) (fun j => (c j : ℝ))
    (B : ℝ) x (fun i => (expandSparse ys i : ℝ))

theorem weakDuality_rat_free (hy : Valid ys)
    (hc : ∀ j, ColumnOK (free j) (∑ i, expandSparse ys i * A i j) (c j))
    (x : Fin n → ℚ) (hx : ∀ j, free j = false → 0 ≤ x j)
    (hA : ∀ i, ∑ j, A i j * x j ≤ b i) :
    (∑ j, c j * x j) ≤ ∑ i, expandSparse ys i * b i :=
  weakDuality (expandSparse_nonneg hy) hc hx hA

theorem weakDuality_real_free (hy : Valid ys)
    (hc : ∀ j, ColumnOK (free j) (∑ i, expandSparse ys i * A i j) (c j))
    (x : Fin n → ℝ) (hx : ∀ j, free j = false → 0 ≤ x j)
    (hA : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    (∑ j, (c j : ℝ) * x j) ≤ ((∑ i, expandSparse ys i * b i : ℚ) : ℝ) := by
  rw [cast_dot]
  apply weakDuality (A := fun i j => (A i j : ℝ)) (free := free)
    (fun i => Rat.cast_nonneg.mpr (expandSparse_nonneg hy i)) _ hx hA
  intro j
  simpa only [cast_dot] using cast_column (hc j)


theorem weakDuality_rat (hy : Valid ys)
    (hc : ∀ j, c j ≤ ∑ i, expandSparse ys i * A i j)
    (hb : (∑ i, expandSparse ys i * b i) ≤ B)
    (x : Fin n → ℚ) (hx : ∀ j, 0 ≤ x j) (hA : ∀ i, ∑ j, A i j * x j ≤ b i) :
    (∑ j, c j * x j) ≤ B :=
  (weakDuality_rat_free (free := fun _ => false) (c := c) hy hc x (fun j _ => hx j) hA).trans hb

theorem weakDuality_rat_strict (hy : Valid ys)
    (hc : ∀ j, c j ≤ ∑ i, expandSparse ys i * A i j)
    (hb : (∑ i, expandSparse ys i * b i) < B)
    (x : Fin n → ℚ) (hx : ∀ j, 0 ≤ x j) (hA : ∀ i, ∑ j, A i j * x j ≤ b i) :
    (∑ j, c j * x j) < B :=
  lt_of_le_of_lt (weakDuality_rat_free (free := fun _ => false) (c := c)
    hy hc x (fun j _ => hx j) hA) hb

theorem weakDuality_real (hy : Valid ys)
    (hc : ∀ j, c j ≤ ∑ i, expandSparse ys i * A i j)
    (hb : (∑ i, expandSparse ys i * b i) ≤ B)
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hA : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    (∑ j, (c j : ℝ) * x j) ≤ (B : ℝ) :=
  (weakDuality_real_free (free := fun _ => false) (c := c) hy hc x
    (fun j _ => hx j) hA).trans (Rat.cast_le.mpr hb)

theorem weakDuality_real_strict (hy : Valid ys)
    (hc : ∀ j, c j ≤ ∑ i, expandSparse ys i * A i j)
    (hb : (∑ i, expandSparse ys i * b i) < B)
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hA : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    (∑ j, (c j : ℝ) * x j) < (B : ℝ) :=
  lt_of_le_of_lt (weakDuality_real_free (free := fun _ => false) (c := c)
    hy hc x (fun j _ => hx j) hA) (Rat.cast_lt.mpr hb)

theorem farkas_rat (hy : Valid ys)
    (hc : ∀ j, 0 ≤ ∑ i, expandSparse ys i * A i j) (hb : (∑ i, expandSparse ys i * b i) < 0)
    (x : Fin n → ℚ) (hx : ∀ j, 0 ≤ x j) (hA : ∀ i, ∑ j, A i j * x j ≤ b i) : False := by
  simpa using weakDuality_rat_strict (c := fun _ => 0) hy hc hb x hx hA

theorem farkas_real (hy : Valid ys)
    (hc : ∀ j, 0 ≤ ∑ i, expandSparse ys i * A i j) (hb : (∑ i, expandSparse ys i * b i) < 0)
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hA : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) : False := by
  simpa using weakDuality_real_strict (c := fun _ => 0) hy hc hb x hx hA

/-- The same comparison flag is used in the computed test and its mathematical claim. -/
def Meets {K : Type*} [LinearOrder K] (strict : Bool) (v B : K) : Prop :=
  if strict then v < B else v ≤ B

instance (strict : Bool) (v B : ℚ) : Decidable (Meets strict v B) := by
  unfold Meets
  split <;> infer_instance

def checkSparseCert (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (c : Fin n → ℚ)
    (B : ℚ) (ys : SparseDual m) (strict : Bool) (free : Fin n → Bool := fun _ => false) : Bool :=
  decide (Valid ys ∧ (∀ j, ColumnOK (free j) (sparseColDot ys A j) (c j)) ∧
    Meets strict (sparseDot ys b) B)

variable {strict : Bool}

/-- The Boolean test is equivalent to the full dense conditions including validation. -/
theorem checkSparseCert_iff :
    checkSparseCert A b c B ys strict free = true ↔
      Valid ys ∧ (∀ j, ColumnOK (free j) (∑ i, expandSparse ys i * A i j) (c j)) ∧
        Meets strict (∑ i, expandSparse ys i * b i) B := by
  simp only [checkSparseCert, decide_eq_true_eq, sparseColDot_eq_sum, sparseDot_eq_sum]

theorem checkSparseCert_sound_rat (h : checkSparseCert A b c B ys strict free = true)
    (x : Fin n → ℚ) (hx : ∀ j, free j = false → 0 ≤ x j)
    (hA : ∀ i, ∑ j, A i j * x j ≤ b i) :
    Meets strict (∑ j, c j * x j) B := by
  obtain ⟨hy, hc, hb⟩ := checkSparseCert_iff.mp h
  have hle := weakDuality_rat_free hy hc x hx hA
  cases strict
  · exact hle.trans hb
  · exact lt_of_le_of_lt hle hb

theorem checkSparseCert_sound_real (h : checkSparseCert A b c B ys strict free = true)
    (x : Fin n → ℝ) (hx : ∀ j, free j = false → 0 ≤ x j)
    (hA : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    Meets strict (∑ j, (c j : ℝ) * x j) (B : ℝ) := by
  obtain ⟨hy, hc, hb⟩ := checkSparseCert_iff.mp h
  have hle := weakDuality_real_free hy hc x hx hA
  cases strict
  · exact hle.trans (Rat.cast_le.mpr hb)
  · exact lt_of_le_of_lt hle (Rat.cast_lt.mpr hb)

/-- Equality can be tested against the stored row labels and the binding column list. -/
theorem checkSparseCert_attains_iff (h : checkSparseCert A b c B ys false free = true)
    (x : Fin n → ℝ) (hx : ∀ j, free j = false → 0 ≤ x j)
    (hA : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    (B : ℝ) = (∑ j, (c j : ℝ) * x j) ↔
      B = sparseDot ys b ∧
      (∀ i ∈ ys.map Prod.fst, (b i : ℝ) = ∑ j, (A i j : ℝ) * x j) ∧
      (∀ j, j ∉ bindingColumns ys A c → x j = 0) := by
  obtain ⟨hy, hc, hb⟩ := checkSparseCert_iff.mp h
  have hr : ∀ i, 0 ≤ (expandSparse ys i : ℝ) := fun i =>
    Rat.cast_nonneg.mpr (expandSparse_nonneg hy i)
  have ht : ∀ j, ColumnOK (free j) (∑ i, (expandSparse ys i : ℝ) * (A i j : ℝ)) (c j : ℝ) :=
    fun j => by simpa only [cast_dot] using cast_column (hc j)
  have hB : (∑ i, (expandSparse ys i : ℝ) * (b i : ℝ)) ≤ (B : ℝ) := by
    rw [← cast_dot]
    exact Rat.cast_le.mpr hb
  rw [complementarySlackness (A := fun i j => (A i j : ℝ)) hr ht hB hx hA]
  simp only [← cast_dot, Rat.cast_inj, ne_eq, Rat.cast_eq_zero, sparseDot_eq_sum,
    mem_bindingColumns, expandSparse_ne_zero_iff hy]

/-- The opposite rows force x = 1. Their positive weights cancel at cost zero. -/
theorem nonstrict_counterexample :
    ∃ (A : Fin 2 → Fin 1 → ℚ) (b : Fin 2 → ℚ) (ys : SparseDual 2) (x : Fin 1 → ℚ),
      checkSparseCert A b (fun _ => 0) 0 ys false = true ∧
      checkSparseCert A b (fun _ => 0) 0 ys true = false ∧
      sparseDot ys b = 0 ∧ (∀ j, 0 < x j) ∧ (∀ i, ∑ j, A i j * x j ≤ b i) := by
  refine ⟨![![-1], ![1]], ![-1, 1], [(0, 1), (1, 1)], ![1], ?_⟩
  decide +kernel

end RationalData

/-! ## 60N (2), the normalized t = 1 leaf -/

namespace LaneN

/-- Columns a, b, t, ℓ, r. The last row is the original input slack row. -/
def A : Fin 5 → Fin 5 → ℚ :=
  ![![-1, -1, 0, 0, 0], ![0, 0, -1, 0, 0], ![0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 1], ![1, 1, 2, 2, -2]]

def b : Fin 5 → ℚ := ![-1, -1, -1, 0, 4]

def weights (first : ℚ) : SparseDual 5 :=
  [(0, first), (1, 1), (2, 1), (3, 1), (4, 1/2)]

def ys := weights (1/2)

theorem cancellation :
    sparseDot ys b = -1/2 ∧ (∀ j, sparseColDot ys A j = 0) ∧
      supportingRows ys A 0 = [0, 4] := by decide +kernel

theorem weighted_slack_rat (x : Fin 5 → ℚ) :
    (∑ i, expandSparse ys i * (b i - ∑ j, A i j * x j)) = -1/2 := by
  simpa [cancellation.1, cancellation.2.1] using
    (gap_rat A b (fun _ => 0) (sparseDot ys b) x ys).symm

theorem weighted_slack_real (x : Fin 5 → ℝ) :
    (∑ i, (expandSparse ys i : ℝ) * ((b i : ℝ) - ∑ j, (A i j : ℝ) * x j)) = -1/2 := by
  simpa [cancellation.1, cancellation.2.1] using
    (gap_real A b (fun _ => 0) (sparseDot ys b) x ys).symm

theorem checked : checkSparseCert A b (fun _ => 0) 0 ys true = true := by decide +kernel

theorem checked_free :
    checkSparseCert A b (fun _ => 0) 0 ys true (fun _ => true) = true := by decide +kernel

/-- The altered list is well formed and even cheaper, but fails on column a. -/
theorem corrupted_diagnostics :
    Valid (weights (2/3)) ∧ sparseDot (weights (2/3)) b = -2/3 ∧
      sparseColDot (weights (2/3)) A 0 = -1/6 := by decide +kernel

theorem corrupted :
    checkSparseCert A b (fun _ => 0) 0 (weights (2/3)) true = false := by decide +kernel

theorem infeasible_rat (x : Fin 5 → ℚ) (hA : ∀ i, ∑ j, A i j * x j ≤ b i) : False := by
  simpa [Meets] using checkSparseCert_sound_rat checked_free x (by simp) hA

theorem infeasible_real (x : Fin 5 → ℝ)
    (hA : ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) : False := by
  simpa [Meets] using checkSparseCert_sound_real checked_free x (by simp) hA

end LaneN

/-! ## 60F (13)–(15), prices in order u, r, worst mixed, worst split -/

namespace LaneF

def A : Fin 1 → Fin 4 → ℚ := fun _ _ => -1
def b : Fin 1 → ℚ := fun _ => -1
def c : Fin 4 → ℚ :=
  ![-6561731 / 2000000000, -381007 / 10000000000, -752161731 / 2000000000,
    -93 / 250000000000]
def margin : ℚ := 93 / 250000000000
def ys : SparseDual 1 := [(0, margin)]

theorem diagnostics :
    0 - sparseDot ys b = 93 / 250000000000 ∧
      (∀ j, sparseColDot ys A j - c j =
        ![410108141 / 125000000000, 4762541 / 125000000000,
          47010108141 / 125000000000, 0] j) ∧
      bindingColumns ys A c = [3] ∧ supportingRows ys A 3 = [0] := by decide +kernel

theorem checked : checkSparseCert A b c (-margin) ys false = true := by decide +kernel

theorem checked_strict : checkSparseCert A b c 0 ys true = true := by decide +kernel

theorem mass_row (x : Fin 4 → ℝ) (h : 1 ≤ ∑ j, x j) :
    ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ) := by
  simpa [A, b, sum_neg_distrib] using h

theorem price_bound (x : Fin 4 → ℝ) (hx : ∀ j, 0 ≤ x j) (h : 1 ≤ ∑ j, x j) :
    (∑ j, (c j : ℝ) * x j) ≤ -(93 / 250000000000 : ℝ) := by
  simpa [Meets, margin] using checkSparseCert_sound_real checked x (fun j _ => hx j) (mass_row x h)

theorem strict_negativity (x : Fin 4 → ℝ) (hx : ∀ j, 0 ≤ x j) (h : 1 ≤ ∑ j, x j) :
    (∑ j, (c j : ℝ) * x j) < 0 := by
  simpa [Meets] using checkSparseCert_sound_real checked_strict x (fun j _ => hx j) (mass_row x h)

/-- No other price can carry mass at equality. -/
theorem optimal_iff (x : Fin 4 → ℝ) (hx : ∀ j, 0 ≤ x j) (h : 1 ≤ ∑ j, x j) :
    -(93 / 250000000000 : ℝ) = (∑ j, (c j : ℝ) * x j) ↔
      1 = (∑ j, x j) ∧ ∀ j, j ≠ 3 → x j = 0 := by
  have he := checkSparseCert_attains_iff checked x (fun j _ => hx j) (mass_row x h)
  rw [diagnostics.2.2.1, show -margin = sparseDot ys b by decide +kernel, and_iff_right rfl] at he
  simpa [ys, b, A, sparseDot, margin, sum_neg_distrib] using he

theorem attained :
    ∃ x : Fin 4 → ℝ, (∀ j, 0 ≤ x j) ∧ 1 ≤ (∑ j, x j) ∧
      -(93 / 250000000000 : ℝ) = (∑ j, (c j : ℝ) * x j) := by
  refine ⟨![0, 0, 0, 1], ?_⟩
  norm_num [c, Fin.forall_fin_succ, Fin.sum_univ_succ]

/-- Decreasing just one price makes the old optimum strictly unattainable for
every feasible mixture exactly when it is the split price. -/
theorem tightening_iff (k : Fin 4) (δ : ℝ) (hδ : 0 < δ) :
    (∀ x : Fin 4 → ℝ, (∀ j, 0 ≤ x j) → 1 ≤ (∑ j, x j) →
      (∑ j, ((c j : ℝ) - if k = j then δ else 0) * x j) < -(93 / 250000000000 : ℝ)) ↔
      k = 3 := by
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, Fintype.sum_ite_eq]
  constructor
  · intro h
    by_contra hk
    obtain ⟨x, hx, hm, he⟩ := attained
    have ht := h x hx hm
    rw [((optimal_iff x hx hm).mp he).2 k hk, mul_zero, sub_zero, ← he] at ht
    exact lt_irrefl _ ht
  · rintro rfl x hx hm
    rcases (price_bound x hx hm).eq_or_lt with he | hlt
    · have hs := ((optimal_iff x hx hm).mp he.symm).2
      rw [sum_eq_single 3 (fun j _ hj => hs j hj) (fun hn => (hn (mem_univ _)).elim)] at hm
      exact he ▸ sub_lt_self _ (mul_pos hδ (lt_of_lt_of_le zero_lt_one hm))
    · exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg hδ.le (hx 3))) hlt

/-- A negative unit at any nonbinding price and two units at split reverse the sign. -/
theorem signed_counterexample (k : Fin 4) (hk : k ≠ 3) :
    ∃ x : Fin 4 → ℝ, (∀ j, j ≠ k → 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧
      0 < (∑ j, (c j : ℝ) * x j) := by
  refine ⟨fun j => (if (3 : Fin 4) = j then 2 else 0) - (if k = j then 1 else 0), ?_, ?_⟩
  · intro j hj
    simp only [Ne.symm hj, ↓reduceIte, sub_zero]
    split <;> norm_num
  · simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, Fintype.sum_ite_eq, mul_one]
    have ht : c k < c 3 * 2 := (show ∀ j, j ≠ 3 → c j < c 3 * 2 by decide +kernel) k hk
    exact ⟨by norm_num, sub_pos.mpr (by exact_mod_cast ht)⟩

/-- Exactly the split coordinate can be left unrestricted. -/
theorem free_iff (free : Fin 4 → Bool) :
    (∀ x : Fin 4 → ℝ, (∀ j, free j = false → 0 ≤ x j) → 1 ≤ (∑ j, x j) →
      (∑ j, (c j : ℝ) * x j) < 0) ↔ (∀ j, j ≠ 3 → free j = false) := by
  constructor
  · intro h k hk
    by_contra hfree
    obtain ⟨x, hx, hm, hp⟩ := signed_counterexample k hk
    have hn : ∀ j, free j = false → 0 ≤ x j := fun j hj =>
      hx j (fun he => hfree (he ▸ hj))
    exact (not_lt_of_ge hp.le) (h x hn hm.ge)
  · intro hf x hx hm
    have hc : checkSparseCert A b c 0 ys true (fun j => decide (j = 3)) = true := by
      decide +kernel
    have hn : ∀ j : Fin 4, decide (j = 3) = false → 0 ≤ x j :=
      fun j hj => hx j (hf j (of_decide_eq_false hj))
    simpa [Meets] using checkSparseCert_sound_real hc x hn (mass_row x hm)

end LaneF

/-! ## 55S (8), third account at G₀ = 1 and Z = 0

Substituting k = s - 1 and z = 0 leaves columns s and a. All five original
rows are kept, including the two distinct radius constraints and -a ≤ 0.
-/

namespace LaneS

def A : Fin 5 → Fin 2 → ℚ :=
  ![![3, -1], ![1, 6], ![-1, 5], ![-1, 2], ![0, -1]]

def b : Fin 5 → ℚ := ![4, 2, -1, -1, 0]
def c : Fin 2 → ℚ := ![1, 0]
def ys : SparseDual 5 := [(0, 5/14), (2, 1/14)]

theorem diagnostics :
    sparseDot ys b = 19/14 ∧ bindingColumns ys A c = [0, 1] ∧
      supportingRows ys A 0 = [0, 2] ∧ supportingRows ys A 1 = [0, 2] := by decide +kernel

theorem checked :
    checkSparseCert A b c (19/14) ys false (fun _ => true) = true := by decide +kernel

theorem budget_bound (s a : ℝ)
    (h₀ : s + 2 * (s - 1) - a ≤ 2) (h₁ : s - 1 + 6 * a ≤ 1)
    (h₂ : 0 - (s - 1) + 5 * a ≤ 0) (h₃ : 0 - (s - 1) + 2 * a ≤ 0)
    (h₄ : -a ≤ 0) : s ≤ 19/14 := by
  have hA : ∀ i, ∑ j, (A i j : ℝ) * ![s, a] j ≤ (b i : ℝ) := by
    norm_num [A, b, Fin.forall_fin_succ, Fin.sum_univ_succ]
    exact ⟨by linarith only [h₀], by linarith only [h₁], by linarith only [h₂],
      by linarith only [h₃], by linarith only [h₄]⟩
  have h := checkSparseCert_sound_real checked ![s, a] (by simp) hA
  norm_num [Meets, c, Fin.sum_univ_succ] at h
  exact h

/-- In row order the two priced constraints are tight and every other one is loose. -/
theorem attained :
    ∃ x : Fin 2 → ℝ, (∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) ∧
      (∑ j, (c j : ℝ) * x j) = 19/14 ∧
      (∀ i, (b i : ℝ) - (∑ j, (A i j : ℝ) * x j) = ![0, 3/14, 0, 3/14, 1/14] i) := by
  refine ⟨![19/14, 1/14], ?_⟩
  norm_num [A, b, c, Fin.forall_fin_succ, Fin.sum_univ_succ]

end LaneS

end RhoFloor.Round62L.SharedWeakDuality
