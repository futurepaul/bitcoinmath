module

public import RhoFloor.Frontier.Track50SpectralSSS
public import RhoFloor.Degree2RigidityAvoidFloor

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.ExplicitRigidityFloor

open Cslib.Circuits RhoFloor.CircuitDefs RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor RhoFloor.Compression RhoFloor.MetaComplexityOWFFloor
open scoped BigOperators Matrix
open Finset

/-! ## Scalar restriction and recovery from individual columns -/

noncomputable section

variable {k N m n r s : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]

def regLift (β : Module.Basis (Fin k) (ZMod 2) E) (A : Matrix (Fin m) (Fin n) E) :
    Matrix (Fin (k * m)) (Fin (k * n)) (ZMod 2) :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    Algebra.leftMulMatrix β (A p.2 q.2) p.1 q.1

private theorem lift_entry (β : Module.Basis (Fin k) (ZMod 2) E) (A : Matrix (Fin m) (Fin n) E)
    (a c : Fin k) (i : Fin m) (j : Fin n) :
    regLift β A (finProdFinEquiv (a,i)) (finProdFinEquiv (c,j)) =
      Algebra.leftMulMatrix β (A i j) a c := by
  simp only [regLift, Matrix.of_apply, Equiv.symm_apply_apply]

theorem regLift_mul (β : Module.Basis (Fin k) (ZMod 2) E)
    (U : Matrix (Fin m) (Fin r) E) (V : Matrix (Fin r) (Fin n) E) :
    regLift β (U * V) = regLift β U * regLift β V := by
  ext i j
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨c, j⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [lift_entry, Matrix.mul_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply,
    ← (finProdFinEquiv (m := k) (n := r)).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [lift_entry, map_mul, Matrix.mul_apply]

private theorem lift_add (β : Module.Basis (Fin k) (ZMod 2) E) (A B : Matrix (Fin m) (Fin n) E) :
    regLift β (A + B) = regLift β A + regLift β B := by
  ext i j
  simp only [regLift, Matrix.of_apply, Matrix.add_apply, map_add]

private def slice (S : Matrix (Fin (k * N)) (Fin (k * N)) (ZMod 2)) (a c : Fin k) :
    Matrix (Fin N) (Fin N) (ZMod 2) :=
  Matrix.of fun i j => S (finProdFinEquiv (a,i)) (finProdFinEquiv (c,j))

private theorem sparsity_slices (S : Matrix (Fin (k * N)) (Fin (k * N)) (ZMod 2)) :
    matrixSparsity S = ∑ c, ∑ a, rectSparsity (slice S a c) := by
  change rectSparsity S = _
  simp_rw [rectSparsity_rows, vecWeight_sum]
  rw [← (finProdFinEquiv (m := k) (n := N)).sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← (finProdFinEquiv (m := k) (n := N)).sum_comp, Fintype.sum_prod_type]
  rfl

private def recover (β : Module.Basis (Fin k) (ZMod 2) E) (c : Fin k)
    (S : Matrix (Fin (k * N)) (Fin (k * N)) (ZMod 2)) : Matrix (Fin N) (Fin N) E :=
  Matrix.of fun i j => (∑ a, slice S a c i j • β a) / β c

private theorem recover_lift (β : Module.Basis (Fin k) (ZMod 2) E) (c : Fin k)
    (A : Matrix (Fin N) (Fin N) E) : recover β c (regLift β A) = A := by
  ext i j
  simp only [recover, Matrix.of_apply, slice, lift_entry, Algebra.leftMulMatrix_eq_repr_mul,
    β.sum_repr, mul_div_cancel_right₀ _ (β.ne_zero c)]

private theorem recover_add (β : Module.Basis (Fin k) (ZMod 2) E) (c : Fin k)
    (L S : Matrix (Fin (k * N)) (Fin (k * N)) (ZMod 2)) :
    recover β c (L + S) = recover β c L + recover β c S := by
  ext i j
  simp only [recover, slice, Matrix.of_apply, Matrix.add_apply, add_smul, sum_add_distrib, add_div]

private theorem recover_rank (β : Module.Basis (Fin k) (ZMod 2) E) (c : Fin k)
    {L : Matrix (Fin (k * N)) (Fin (k * N)) (ZMod 2)} (hL : HasRankLe r L) :
    HasRectRankLe r (recover β c L) := by
  obtain ⟨U, V, rfl⟩ := hL
  refine ⟨Matrix.of fun i t => (∑ a, U (finProdFinEquiv (a,i)) t • β a) / β c,
    Matrix.of fun t j => algebraMap (ZMod 2) E (V t (finProdFinEquiv (c,j))), ?_⟩
  ext i j
  simp only [recover, slice, Matrix.of_apply, Matrix.mul_apply, Algebra.smul_def, map_sum, map_mul, sum_mul]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro t _
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  ring

private theorem recover_sparse [DecidableEq E] (β : Module.Basis (Fin k) (ZMod 2) E) (c : Fin k)
    (S : Matrix (Fin (k * N)) (Fin (k * N)) (ZMod 2)) :
    rectSparsity (recover β c S) ≤ ∑ a, rectSparsity (slice S a c) := by
  let T (a : Fin k) := univ.filter fun p : Fin N × Fin N => slice S a c p.1 p.2 ≠ 0
  refine le_trans (b := #(univ.biUnion T)) (card_le_card ?_) card_biUnion_le
  intro p hp
  by_contra hn
  apply (mem_filter.mp hp).2
  have hz (a) : slice S a c p.1 p.2 = 0 := by
    by_contra h
    exact hn (mem_biUnion.mpr ⟨a, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  simp only [recover, Matrix.of_apply, hz, zero_smul, sum_const_zero, zero_div]

/-- A strict extension-field budget s lifts to the strict binary budget k(s+1)−1. -/
theorem fieldExtension_rigidity_lower [DecidableEq E] (hk : 1 ≤ k)
    (β : Module.Basis (Fin k) (ZMod 2) E) {A : Matrix (Fin N) (Fin N) E}
    (hRigE : ∀ L S, HasRectRankLe r L → rectSparsity S ≤ s → A ≠ L + S) :
    IsRigidMatrix (k * N) r (k * s + k - 1) (regLift β A) := by
  rw [isRigidMatrix_iff_no_decomp]
  intro L S hL hS he
  have h : k * (s + 1) ≤ matrixSparsity S := by
    rw [sparsity_slices, show k * (s + 1) = ∑ _ : Fin k, (s + 1) by simp]
    apply sum_le_sum
    intro c _
    apply le_trans _ (recover_sparse β c S)
    apply Nat.succ_le_of_lt
    by_contra! h
    apply hRigE _ _ (recover_rank β c hL) h
    rw [← recover_add, ← he, recover_lift]
  rw [mul_add, mul_one] at h
  omega

theorem fieldExtension_rigidity_upper [DecidableEq E]
    (β : Module.Basis (Fin k) (ZMod 2) E) {A L S : Matrix (Fin N) (Fin N) E}
    (hEq : A = L + S) (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s) :
    ∃ U V, HasRankLe (k * r) U ∧ matrixSparsity V ≤ k ^ 2 * s ∧ regLift β A = U + V := by
  refine ⟨regLift β L, regLift β S, ?_, ?_, by rw [hEq, lift_add]⟩
  · obtain ⟨X, Y, rfl⟩ := hL
    exact ⟨_, _, regLift_mul β X Y⟩
  · rw [sparsity_slices, show k ^ 2 * s = ∑ _ : Fin k, ∑ _ : Fin k, s by simp [sq, mul_assoc]]
    refine sum_le_sum fun c _ => sum_le_sum fun a _ => le_trans (card_le_card ?_) hS
    intro p hp
    refine mem_filter.mpr ⟨mem_univ _, fun hz => (mem_filter.mp hp).2 ?_⟩
    simp only [slice, Matrix.of_apply, lift_entry, hz, map_zero, Matrix.zero_apply]

theorem f4_sandwich [DecidableEq (GaloisField 2 2)]
    (A : Matrix (Fin N) (Fin N) (GaloisField 2 2)) (r s : ℕ) :
    let B := regLift (binaryBasis 2 (by decide)) A
    ((∀ L S, HasRectRankLe r L → rectSparsity S ≤ s → A ≠ L + S) →
      IsRigidMatrix (2 * N) r (2 * s + 1) B) ∧
    ((∃ L S, HasRectRankLe r L ∧ rectSparsity S ≤ s ∧ A = L + S) →
      ¬IsRigidMatrix (2 * N) (2 * r) (4 * s) B) := by
  constructor
  · exact fieldExtension_rigidity_lower (by decide) _
  · rintro ⟨L, S, hL, hS, he⟩ h
    obtain ⟨U, V, hU, hV, eq⟩ := fieldExtension_rigidity_upper (binaryBasis 2 (by decide)) he hL hS
    exact (isRigidMatrix_iff_no_decomp _).mp h U V hU hV eq


/-! ## Second compounds -/

abbrev OrderedPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem orderedPair_card (n : ℕ) : Fintype.card (OrderedPair n) = n.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

variable {R : Type*} [CommRing R]

def compound2 (A : Matrix (Fin m) (Fin n) R) :
    Matrix (OrderedPair m) (OrderedPair n) R :=
  Matrix.of fun i j => A i.val.1 j.val.1 * A i.val.2 j.val.2 - A i.val.1 j.val.2 * A i.val.2 j.val.1

private theorem pair_sum (f : Fin n → Fin n → R) (hz : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ p : OrderedPair n, (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
  let g (i j : Fin n) := if i < j then f i j else 0
  let h (i j : Fin n) := if i < j then f j i else 0
  have he (i j : Fin n) : f i j = g i j + h j i := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [g, h, hij, hij.not_gt]
    · subst j; simp [g, h, hz]
    · simp [g, h, hij, hij.not_gt]
  conv_lhs => enter [2, i, 2, j]; rw [he]
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun i j => h j i)]
  have aux (u : Fin n → Fin n → R) :
      (∑ i, ∑ j, if i < j then u i j else 0) = ∑ p : OrderedPair n, u p.val.1 p.val.2 := by
    rw [← Fintype.sum_prod_type', ← sum_filter]
    exact sum_subtype _ (by simp) _
  exact congrArg₂ (· + ·) (aux f) (aux fun i j => f j i)

private theorem bilinear_minor (x y u v : Fin n → R) :
    (∑ a, x a * u a) * (∑ b, y b * v b) - (∑ a, x a * v a) * (∑ b, y b * u b) =
      ∑ p : OrderedPair n, (x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1) *
        (u p.val.1 * v p.val.2 - v p.val.1 * u p.val.2) := by
  let f (a b : Fin n) := x a * u a * (y b * v b) - x a * v a * (y b * u b)
  calc
    _ = ∑ a, ∑ b, f a b := by
      simp only [f, sum_mul, mul_sum, sum_sub_distrib]
      congr 1 <;> rw [sum_comm]
    _ = _ := by
      rw [pair_sum f (by intro a; unfold f; ring)]
      apply sum_congr rfl
      intro a _
      unfold f
      ring

theorem compound2_mul {p : ℕ} (X : Matrix (Fin m) (Fin p) R) (Y : Matrix (Fin p) (Fin n) R) :
    compound2 (X * Y) = compound2 X * compound2 Y := by
  ext i j
  simp only [compound2, Matrix.of_apply, Matrix.mul_apply]
  exact bilinear_minor (X i.val.1) (X i.val.2)
    (fun a => Y a j.val.1)
    (fun a => Y a j.val.2)

theorem compound2_one (n : ℕ) : compound2 (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  have hn : ¬(i.val.1 = j.val.2 ∧ i.val.2 = j.val.1) := by
    rintro ⟨h, h'⟩
    have hi := i.property
    have hj := j.property
    omega
  have he : i = j ↔ i.val.1 = j.val.1 ∧ i.val.2 = j.val.2 := by
    rw [Subtype.ext_iff, Prod.ext_iff]
  simp only [compound2, Matrix.of_apply, Matrix.one_apply, he]
  split_ifs <;> simp_all

private theorem sandwich {b d : ℕ} (L : Matrix (Fin b) (Fin b) (ZMod 2)) (hr : d ≤ L.rank) :
    ∃ (P : Matrix (Fin d) (Fin b) (ZMod 2)) (Q : Matrix (Fin b) (Fin d) (ZMod 2)),
      P * L * Q = 1 := by
  obtain ⟨V, U, e, _, _, he⟩ := Matrix.exists_rank_normal_form L
  let f (i : Fin d) := e.symm (Sum.inl (Fin.castLE hr i))
  refine ⟨V.submatrix f id, U.submatrix id f, ?_⟩
  have h : (V * L * U).submatrix f f = V.submatrix f id * L * U.submatrix id f := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  rw [← h, he]
  ext i j
  simp [Matrix.submatrix_apply, f, Matrix.one_apply]

private theorem compound_block_bound {d : ℕ}
    (X : Fin k → Matrix (Fin d) (Fin r) (ZMod 2))
    (Y : Fin k → Matrix (Fin r) (Fin d) (ZMod 2))
    (hd : ∀ a, X a * Y a = 1)
    (ho : ∀ a c, a ≠ c → HasRankLe 1 (X a * Y c)) :
    k * d.choose 2 ≤ r.choose 2 := by
  let U : Matrix (Fin k × OrderedPair d) (OrderedPair r) (ZMod 2) :=
    Matrix.of fun p i => compound2 (X p.1) p.2 i
  let V : Matrix (OrderedPair r) (Fin k × OrderedPair d) (ZMod 2) :=
    Matrix.of fun i p => compound2 (Y p.1) i p.2
  have h : U * V = 1 := by
    ext ⟨a, i⟩ ⟨c, j⟩
    change (compound2 (X a) * compound2 (Y c)) i j = _
    rw [← compound2_mul]
    by_cases hac : a = c
    · subst c; rw [hd, compound2_one]; simp [Matrix.one_apply]
    · obtain ⟨P, Q, he⟩ := ho a c hac
      have hempty : IsEmpty (OrderedPair 1) := Fintype.card_eq_zero_iff.mp (orderedPair_card 1)
      rw [he, compound2_mul]
      simp [Matrix.mul_apply, hac]
  have hh := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)
  rw [h, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, orderedPair_card, orderedPair_card] at hh
  exact hh


/-! ## Tensor powers, coordinate sums and disjointness -/

def indexWords (d k : ℕ) : Fin (d ^ k) ≃ (Fin k → Fin d) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def kroneckerPow {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod 2)) (k : ℕ) :
    Matrix (Fin (d ^ k)) (Fin (d ^ k)) (ZMod 2) :=
  Matrix.of fun i j => ∏ a, A (indexWords d k i a) (indexWords d k j a)

theorem kroneckerPow_f2_collapse {d : ℕ} (_hd : 2 ≤ d)
    (A : Matrix (Fin d) (Fin d) (ZMod 2)) (k : ℕ) :
    HasRankLe 1 (kroneckerPow A k) ∨ matrixSparsity (kroneckerPow A k) ≤ (d * d - 1) ^ k := by
  by_cases h : ∀ i j, A i j ≠ 0
  · left
    have hA (i j) : A i j = 1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (h i j)
    refine ⟨Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1, ?_⟩
    ext
    simp [Matrix.mul_apply, kroneckerPow, hA]
  right
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  let B := univ.filter fun p : Fin d × Fin d => A p.1 p.2 ≠ 0
  have hb : #B ≤ d * d - 1 := by
    have hs : B ⊂ univ := ⟨subset_univ _, fun hc =>
      (mem_filter.mp (hc (mem_univ (i,j)))).2 hij⟩
    have := card_lt_card hs
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at this
    omega
  let T := univ.filter fun p : Fin (d ^ k) × Fin (d ^ k) => kroneckerPow A k p.1 p.2 ≠ 0
  let e := indexWords d k
  have hn (p : T) (a : Fin k) : (e p.val.1 a, e p.val.2 a) ∈ B := by
    refine mem_filter.mpr ⟨mem_univ _, fun h0 => (mem_filter.mp p.property).2 ?_⟩
    exact prod_eq_zero (mem_univ a) h0
  let f (p : T) (a : Fin k) : B := ⟨_, hn p a⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext <;> apply e.injective <;> funext a
    · exact congrArg Prod.fst (congrArg Subtype.val (congrFun h a))
    · exact congrArg Prod.snd (congrArg Subtype.val (congrFun h a))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hc
  exact hc.trans (Nat.pow_le_pow_left hb k)

def additivePower {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod 2)) (k : ℕ) :
    Matrix (Fin (d ^ k)) (Fin (d ^ k)) (ZMod 2) :=
  Matrix.of fun i j => ∑ a, A (indexWords d k i a) (indexWords d k j a)

theorem additivePower_rank {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod 2)) (k : ℕ) :
    HasRankLe (k * A.rank) (additivePower A k) := by
  obtain ⟨U, V, he⟩ := (hasRankLe_iff_rank_le A.rank A).mpr le_rfl
  let e := (finProdFinEquiv (m := k) (n := A.rank))
  refine ⟨Matrix.of fun i p => U (indexWords d k i (e.symm p).1) (e.symm p).2,
    Matrix.of fun p j => V (e.symm p).2 (indexWords d k j (e.symm p).1), ?_⟩
  ext i j
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [additivePower, Matrix.of_apply, Equiv.symm_apply_apply]
  exact sum_congr rfl fun a _ => congrArg
    (fun M => M (indexWords d k i a) (indexWords d k j a)) he

def disjMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  Matrix.of fun i j => ∏ a, if wordEquiv n i a * wordEquiv n j a = 0 then 1 else 0

theorem disjMatrix_full_rank (n : ℕ) : (disjMatrix n).rank = 2 ^ n := by
  let e := wordEquiv n
  let B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
    Matrix.of fun i j => ∏ a, if e i a = 0 ∧ e j a = 0 then 0 else 1
  have local_id (x y : ZMod 2) :
      ∑ z : ZMod 2, (if x * z = 0 then 1 else 0) * (if z = 0 ∧ y = 0 then 0 else 1) =
      (if x = y then (1 : ZMod 2) else 0) := by
    have hu : (univ : Finset (ZMod 2)) = {0, 1} := by
      ext z
      simp
      revert z
      decide
    rw [hu, sum_pair (by decide)]
    revert x y
    decide
  have h : disjMatrix n * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← e.symm.sum_comp]
    simp only [disjMatrix, B, Matrix.of_apply, ← prod_mul_distrib, show wordEquiv n = e from rfl,
      Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => ZMod 2)
      (fun a z => (if e i a * z = 0 then 1 else 0) * (if z = 0 ∧ e j a = 0 then 0 else 1))]
    simp only [local_id, Fintype.prod_ite_zero, prod_const_one, Matrix.one_apply,
      ← funext_iff, e.injective.eq_iff]
  apply le_antisymm ((Matrix.rank_le_card_width _).trans (by simp))
  have hh := Matrix.rank_mul_le_left (disjMatrix n) B
  rwa [h, Matrix.rank_one, Fintype.card_fin] at hh

private def shell (n t : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  Matrix.of fun i j =>
    if t < vecWeight (wordEquiv n i) ∧ t < vecWeight (wordEquiv n j) then disjMatrix n i j else 0

private theorem gapWeight (x y : Fin n → ZMod 2) (h : ∀ i, x i * y i = 0) :
    vecWeight x + vecWeight y + vecWeight (1 - x - y) = n := by
  have he : ∀ a b : ZMod 2, a * b = 0 →
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) +
      (if 1 - a - b ≠ 0 then 1 else 0) = (1 : ℕ) := by decide
  simp only [vecWeight_sum, ← sum_add_distrib, Pi.sub_apply, Pi.one_apply]
  exact (sum_congr rfl (fun i _ => he _ _ (h i))).trans (by simp)

private theorem shell_sparse (n t : ℕ) :
    matrixSparsity (shell n t) ≤ 2 ^ n * hammingBallVolume 2 n (n - (2 * t + 2)) := by
  let e := wordEquiv n
  let B := univ.filter fun x : Fin n → ZMod 2 => vecWeight x ≤ n - (2 * t + 2)
  let f := fun p : Fin (2 ^ n) × Fin (2 ^ n) => (p.1, 1 - e p.1 - e p.2)
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ hh
    simp only [f, Prod.mk.injEq] at hh
    obtain ⟨rfl, he⟩ := hh
    exact Prod.ext rfl (e.injective (sub_right_injective he))
  rw [← binary_ball_card, show 2 ^ n * #B = #(univ ×ˢ B : Finset (Fin (2 ^ n) × _)) by simp]
  apply card_le_card_of_injOn f _ hi.injOn
  rintro ⟨i,j⟩ hp
  have hh := (mem_filter.mp hp).2
  simp only [shell, Matrix.of_apply, disjMatrix, Fintype.prod_ite_zero, prod_const_one] at hh
  split_ifs at hh with hw hd <;> try contradiction
  have he := gapWeight (e i) (e j) hd
  refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  change vecWeight (1 - e i - e j) ≤ _
  change t < vecWeight (e i) ∧ t < vecWeight (e j) at hw
  omega


open RhoFloor.Degree2RigidityAvoidFloor

private theorem mask_rank (n t : ℕ) :
    HasRankLe (hammingBallVolume 2 n t) (Matrix.diagonal fun i =>
      if vecWeight (wordEquiv n i) ≤ t then (1 : ZMod 2) else 0) := by
  rw [hasRankLe_iff_rank_le, Matrix.rank_diagonal, Fintype.card_subtype, ← binary_ball_card]
  refine card_le_card_of_injOn (wordEquiv n) ?_ (wordEquiv n).injective.injOn
  intro i hi
  simpa using hi

theorem disjMatrix_alman_williams_sharp (n t : ℕ) :
    ∃ L S, disjMatrix n = L + S ∧ HasRankLe (2 * hammingBallVolume 2 n t) L ∧
      matrixSparsity S ≤ 2 ^ n * hammingBallVolume 2 n (n - (2 * t + 2)) := by
  let D := Matrix.diagonal fun i => if vecWeight (wordEquiv n i) ≤ t then (1 : ZMod 2) else 0
  let K := disjMatrix n
  refine ⟨D * K + (K - D * K) * D, shell n t, ?_, ?_, shell_sparse n t⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.diagonal_mul,
      D, K, shell, Matrix.of_apply]
    split_ifs <;> first | omega | ring
  · rw [two_mul]
    have hd : D.rank ≤ hammingBallVolume 2 n t := (hasRankLe_iff_rank_le _ _).mp (mask_rank n t)
    exact hasRankLe_add ((hasRankLe_iff_rank_le _ _).mpr ((Matrix.rank_mul_le_left _ _).trans hd))
      ((hasRankLe_iff_rank_le _ _).mpr ((Matrix.rank_mul_le_right _ _).trans hd))

theorem disjMatrix_alman_williams_decomp (n t : ℕ) :
    ∃ L S, disjMatrix n = L + S ∧ HasRankLe (2 * hammingBallVolume 2 n t) L ∧
      matrixSparsity S ≤ 2 ^ n * hammingBallVolume 2 n (n - 2 * t) := by
  obtain ⟨L,S,he,hl,hs⟩ := disjMatrix_alman_williams_sharp n t
  refine ⟨L, S, he, hl, hs.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [← binary_ball_card, ← binary_ball_card]
  refine card_le_card fun x hx => ?_
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans (by omega)⟩

/-! ## Tile-rank-one errors and the actual quadratic printer -/

theorem identity_isTileRankOneRigidMatrix (k b r : ℕ) (_hb : 2 ≤ b)
    (hr : r.choose 2 < k * (b - 1).choose 2) :
    IsTileRankOneRigidMatrix k b r 1 := by
  rintro L E ⟨U, V, rfl⟩ hE he
  let A := fun a : Fin k => U.submatrix (fun i : Fin b => finProdFinEquiv (a,i)) id
  let B := fun c : Fin k => V.submatrix id (fun j : Fin b => finProdFinEquiv (c,j))
  have tile (a c : Fin k) :
      A a * B c + tileSub E a c = if a = c then 1 else 0 := by
    have h := congrArg (fun M => tileSub M a c) he.symm
    change A a * B c + tileSub E a c = tileSub 1 a c at h
    rw [h]
    ext i j
    by_cases hac : a = c <;> simp [tileSub, Matrix.one_apply, hac]
  have hdiag (a : Fin k) : b - 1 ≤ (A a * B a).rank := by
    have h := hasRankLe_add ((hasRankLe_iff_rank_le _ (A a * B a)).mpr le_rfl) (hE a a)
    rw [tile, ite_eq_left_iff.mpr (by simp), hasRankLe_iff_rank_le,
      Matrix.rank_one, Fintype.card_fin] at h
    omega
  choose P Q hPQ using fun a => sandwich _ (hdiag a)
  apply hr.not_ge
  apply compound_block_bound (fun a => P a * A a) (fun c => B c * Q c)
  · intro a
    simpa only [Matrix.mul_assoc] using hPQ a
  · intro a c hac
    have hz := tile a c
    simp only [hac, ↓reduceIte] at hz
    obtain ⟨G,H,hgh⟩ := hE a c
    have ha : A a * B c = -(G * H) := (eq_neg_of_add_eq_zero_left hz).trans (congrArg Neg.neg hgh)
    refine ⟨-(P a * G), H * Q c, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A a), ha]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-! ## Equality at the compound threshold from parallel classes of affine lines -/

private theorem packing_failure {d : ℕ} (P : Fin k → Fin d → Fin r)
    (hinj : ∀ a, Function.Injective (P a))
    (hone : ∀ a c, a ≠ c → ∀ i j u v, P a i = P c j → P a u = P c v → i = u) :
    ¬IsTileRankOneRigidMatrix k (d + 1) r 1 := by
  let row (a : Fin k) (i : Fin (d + 1)) (t : Fin r) : ZMod 2 :=
    Fin.cases 0 (fun j => if P a j = t then 1 else 0) i
  let U : Matrix (Fin (k * (d + 1))) (Fin r) (ZMod 2) :=
    Matrix.of fun z => row (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  let E := 1 - U * Uᵀ
  have ent (a c : Fin k) (i j : Fin (d + 1)) :
      tileSub E a c i j = (if a = c ∧ i = j then 1 else 0) - ∑ t, row a i t * row c j t := by
    simp only [tileSub, E, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, U, Equiv.symm_apply_apply, finProdFinEquiv.injective.eq_iff,
      Prod.mk.injEq]
  have htile (a c) : matrixSparsity (tileSub E a c) ≤ 1 := by
    rw [matrixSparsity, card_le_one]
    by_cases hac : a = c
    · subst c
      have hdiag (i j) (h : tileSub E a a i j ≠ 0) : (i,j) = (0,0) := by
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [ent, row, (hinj a).eq_iff, eq_comm] at h ⊢
      exact fun p hp q hq => (hdiag _ _ (mem_filter.mp hp).2).trans
        (hdiag _ _ (mem_filter.mp hq).2).symm
    · have hoff (i j) (h : tileSub E a c i j ≠ 0) :
          ∃ u v : Fin d, i = u.succ ∧ j = v.succ ∧ P a u = P c v := by
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [ent, row, hac, eq_comm] at h ⊢
        exact h
      rintro ⟨i,j⟩ hp ⟨u,v⟩ hq
      obtain ⟨x,y,rfl,rfl,hxy⟩ := hoff i j (mem_filter.mp hp).2
      obtain ⟨z,w,rfl,rfl,hzw⟩ := hoff u v (mem_filter.mp hq).2
      obtain rfl := hone a c hac x y z w hxy hzw
      rw [hinj c (hxy.symm.trans hzw)]
  intro h
  exact h (U * Uᵀ) E ⟨_,_,rfl⟩ (fun a c => hasRankLe_of_sparsity_le _ (htile a c))
    (by unfold E; abel)

private def affinePoint {F : Type*} [Field F] (a : Option F × F) (x : F) : F × F :=
  match a.1 with
  | none => (a.2, x)
  | some m => (x, m * x + a.2)

private theorem affine_unique {F : Type*} [Field F] (a c : Option F × F) (hne : a ≠ c)
    (x y z w : F) (h : affinePoint a x = affinePoint c y)
    (h' : affinePoint a z = affinePoint c w) : x = z := by
  rcases a with ⟨_ | m, b⟩ <;> rcases c with ⟨_ | l, e⟩ <;>
    simp only [affinePoint, Prod.mk.injEq] at h h'
  · exact (hne (Prod.ext rfl h.1)).elim
  · rw [h.2, h'.2, ← h.1, ← h'.1]
  · exact h.1.trans h'.1.symm
  · obtain ⟨rfl,h⟩ := h
    obtain ⟨rfl,h'⟩ := h'
    have hn : m ≠ l := by
      rintro rfl
      exact hne (Prod.ext rfl (add_left_cancel h))
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [sub_mul, sub_mul]
    linear_combination h - h'

/-- All q(q+1) affine lines over a field of order q, including the vertical lines.
The two sides of the compound inequality coincide at rank q². -/
theorem affine_identity_failure (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    ¬IsTileRankOneRigidMatrix ((q + 1) * q) (q + 1) (q * q) 1 := by
  let q := Fintype.card F
  let e : Fin ((q + 1) * q) ≃ (Option F × F) := (Fintype.equivFinOfCardEq (by simp [q])).symm
  let u := (Fintype.equivFin F).symm
  let v : F × F ≃ Fin (q * q) := Fintype.equivFinOfCardEq (by simp [q])
  apply packing_failure (fun a i => v (affinePoint (e a) (u i)))
  · intro a i j h
    apply u.injective
    have he := v.injective h
    cases hh : (e a).1 <;> simp only [affinePoint, hh, Prod.mk.injEq] at he
    · exact he.2
    · exact he.1
  · intro a c hac i j z w h h'
    exact u.injective (affine_unique _ _ (e.injective.ne hac) _ _ _ _ (v.injective h) (v.injective h'))

theorem tile_cutoff_counterexample :
    (49 : ℕ).choose 2 = 56 * (8 - 1 : ℕ).choose 2 ∧
    (49 : ℕ) ^ 2 < 56 * (8 - 1) ^ 2 ∧ ¬IsTileRankOneRigidMatrix 56 8 49 1 := by
  refine ⟨by decide, by decide, ?_⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h := affine_identity_failure (ZMod 7)
  dsimp only at h
  rw [ZMod.card] at h
  exact h

private theorem tilePack_surjective {k b r : ℕ} (x : Fin (tileRigidInputBits k b r) → ZMod 2) :
    ∃ U V P Q, packTileUVPQ (k := k) (b := b) (r := r) U V P Q = x := by
  refine ⟨Matrix.of fun i t => x (tileUIdx k b r i t),
    Matrix.of fun t j => x (tileVIdx k b r t j),
    fun a c i => x (tilePIdx k b r a c i), fun a c j => x (tileQIdx k b r a c j), ?_⟩
  funext i
  unfold packTileUVPQ
  split_ifs <;>
    simp only [Matrix.of_apply, tileUIdx, tileVIdx, tilePIdx, tileQIdx, Prod.mk.eta,
      Equiv.apply_symm_apply] <;>
    congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

theorem identity_avoids_tileRigidQuadPrinter (k b r : ℕ) (hb : 2 ≤ b)
    (hr : r.choose 2 < k * (b - 1).choose 2) :
    (tileRigidQuadPrinter k b r).Avoids
      (packF2Matrix (1 : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2))) := by
  intro x
  obtain ⟨U,V,P,Q,rfl⟩ := tilePack_surjective x
  rw [tileRigidQuadPrinter_eval]
  intro he
  apply identity_isTileRankOneRigidMatrix k b r hb hr (U * V) (assembleTiles P Q) ⟨U,V,rfl⟩
  · intro a c
    refine ⟨Matrix.of fun i _ => P a c i, Matrix.of fun _ j => Q a c j, ?_⟩
    ext i j
    simp only [tileSub, assembleTiles, Matrix.of_apply, Equiv.symm_apply_apply,
      Matrix.mul_apply, Fin.sum_univ_one]
  · simpa only [unpackF2Matrix_packF2Matrix] using congrArg unpackF2Matrix he.symm

end

end RhoFloor.ExplicitRigidityFloor
