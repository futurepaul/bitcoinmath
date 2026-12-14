module

public import RhoFloor.RangeAvoidanceDeepFloor
public import RhoFloor.MetaComplexityOWFFloor
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.ExplicitRigidityFloor

open Cslib.Circuits RhoFloor.CircuitDefs RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor RhoFloor.Compression RhoFloor.MetaComplexityOWFFloor
open scoped BigOperators Matrix
open Finset

/-! ## Binary row codes and sparse errors -/

variable {k n m r s d t : ℕ} {F : Type*}

def rectSparsity [Zero F] [DecidableEq F] (A : Matrix (Fin k) (Fin n) F) : ℕ :=
  #{p : Fin k × Fin n | A p.1 p.2 ≠ 0}

def vecWeight [Zero F] [DecidableEq F] (x : Fin n → F) : ℕ :=
  #{i | x i ≠ 0}

def HasRowCodeDist [Field F] [DecidableEq F] (d : ℕ) (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ x, x ≠ 0 → d ≤ vecWeight (x ᵥ* G)

def HasRectRankLe [Semiring F] (r : ℕ) (L : Matrix (Fin k) (Fin n) F) : Prop :=
  ∃ (U : Matrix (Fin k) (Fin r) F) (V : Matrix (Fin r) (Fin n) F), L = U * V

theorem vecWeight_sum [Zero F] [DecidableEq F] (x : Fin n → F) :
    vecWeight x = ∑ i, if x i ≠ 0 then 1 else 0 := by
  simp only [vecWeight, sum_boole, Nat.cast_id]

theorem rectSparsity_rows [Zero F] [DecidableEq F] (A : Matrix (Fin k) (Fin n) F) :
    rectSparsity A = ∑ i, vecWeight (A i) := by
  simp_rw [vecWeight_sum]
  rw [← Fintype.sum_prod_type' (f := fun i j => if A i j ≠ 0 then 1 else 0)]
  simp only [rectSparsity, sum_boole, Nat.cast_id]

theorem binary_ball_card (m t : ℕ) :
    #{x : Fin m → ZMod 2 | vecWeight x ≤ t} = hammingBallVolume 2 m t := by
  simpa only [ZMod.card, hammingBall, hammingDist, vecWeight, Pi.zero_apply] using! card_hammingBall (0 : Fin m → ZMod 2) t

theorem selectRows {I : Finset (Fin k)} (h : m ≤ #I) :
    ∃ e : Fin m ↪ Fin k, ∀ i, e i ∈ I := by
  obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq h
  let e := (equivFinOfCardEq hcard).symm
  exact ⟨⟨fun i => e i, Subtype.val_injective.comp e.injective⟩, fun i => hJ (e i).property⟩

theorem lightRows [Zero F] [DecidableEq F] {S : Matrix (Fin k) (Fin n) F}
    (hS : rectSparsity S ≤ s) (hm : m ≤ k) :
    m ≤ #{i | vecWeight (S i) ≤ s / (k - m + 1)} := by
  let w := s / (k - m + 1)
  let H := univ.filter fun i => ¬vecWeight (S i) ≤ w
  have h : #H * (w + 1) < (k - m + 1) * (w + 1) := calc
    _ = ∑ _i ∈ H, (w + 1) := by simp
    _ ≤ ∑ i ∈ H, vecWeight (S i) :=
      sum_le_sum fun i hi => Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
    _ ≤ ∑ i, vecWeight (S i) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ s := (rectSparsity_rows S).symm.le.trans hS
    _ < _ := Nat.lt_mul_div_succ _ (by omega)
  have h' := Nat.lt_of_mul_lt_mul_right h
  have hc := card_filter_add_card_filter_not (s := univ) fun i => vecWeight (S i) ≤ w
  rw [card_univ, Fintype.card_fin] at hc
  change m ≤ #{i | vecWeight (S i) ≤ w}
  unfold H at h'
  omega

private theorem weight_combination {S : Matrix (Fin m) (Fin n) (ZMod 2)}
    {w : ℕ} (h : ∀ i, vecWeight (S i) ≤ w) (x : Fin m → ZMod 2) :
    vecWeight (x ᵥ* S) ≤ vecWeight x * w := by
  let I := univ.filter fun i => x i ≠ 0
  have sub : univ.filter (fun j => (x ᵥ* S) j ≠ 0) ⊆
      I.biUnion (fun i => univ.filter fun j => S i j ≠ 0) := by
    intro j hj
    by_contra hn
    apply (mem_filter.mp hj).2
    rw [Matrix.vecMul_apply_eq_sum]
    apply sum_eq_zero
    intro i _
    by_cases hx : x i = 0
    · rw [hx, zero_mul]
    have hz : S i j = 0 := by
      by_contra hz
      exact hn (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩,
        mem_filter.mpr ⟨mem_univ _, hz⟩⟩)
    rw [hz, mul_zero]
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (s := I) fun i _ => h i).trans (by simp [I, vecWeight])))

private theorem code_collision {G L S : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hCode : HasRowCodeDist d G) (hEq : G = L + S)
    (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s) (hm : m ≤ k)
    (B : Finset (Fin m → ZMod 2)) (hc : 2 ^ r < #B)
    (hb : ∀ u ∈ B, ∀ v ∈ B, vecWeight (u - v) ≤ t) :
    (k - m + 1) * d ≤ t * s := by
  obtain ⟨e, he⟩ := selectRows (lightRows hS hm)
  obtain ⟨U, V, rfl⟩ := hL
  let R : Matrix (Fin m) (Fin k) (ZMod 2) := Matrix.of fun i j => if e i = j then 1 else 0
  have hcard : Fintype.card (Fin r → ZMod 2) < Fintype.card B := by
    simpa [ZMod.card] using hc
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : B => (x.val ᵥ* R) ᵥ* U) hcard
  let x := u.val - v.val
  have hn : x ᵥ* R ≠ 0 := by
    intro h
    apply huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    funext i
    simpa [Matrix.vecMul, dotProduct, R, e.injective.eq_iff, x] using congrFun h (e i)
  have hz : (x ᵥ* R) ᵥ* U = 0 := by
    rw [show x = _ from rfl, Matrix.sub_vecMul, Matrix.sub_vecMul, heq, sub_self]
  have hs : ∀ i, vecWeight ((R * S) i) ≤ s / (k - m + 1) := by
    intro i
    have hi : (R * S) i = S (e i) := by funext j; simp [Matrix.mul_apply, R]
    rw [hi]
    exact (mem_filter.mp (he i)).2
  have hd := hCode _ hn
  rw [hEq, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hz, Matrix.zero_vecMul, zero_add,
    Matrix.vecMul_vecMul] at hd
  have hw := (hd.trans (weight_combination hs x)).trans
    (Nat.mul_le_mul_right _ (hb _ u.property _ v.property))
  exact (Nat.mul_le_mul_left _ hw).trans (by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

theorem code_rigidity_rankNullity_f2 {G L S : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hCode : HasRowCodeDist d G) (hEq : G = L + S)
    (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s) (hr : r < k) :
    (k - r) * d ≤ (r + 1) * s := by
  rw [show k - r = k - (r + 1) + 1 by omega]
  apply code_collision hCode hEq hL hS hr univ
  · simp [ZMod.card, pow_succ]
  · intro u _ v _
    exact (card_filter_le _ _).trans (by simp)

theorem code_rigidity_hammingBall_f2 {G L S : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hCode : HasRowCodeDist d G) (hEq : G = L + S)
    (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s)
    (hm : m ≤ k) (_ht : 1 ≤ t) (hVol : 2 ^ r < hammingBallVolume 2 m t) :
    (k - m + 1) * d ≤ 2 * t * s := by
  rw [← binary_ball_card] at hVol
  apply code_collision hCode hEq hL hS hm _ hVol
  intro u hu v hv
  have sub : univ.filter (fun j => (u - v) j ≠ 0) ⊆
      univ.filter (fun j => u j ≠ 0) ∪ univ.filter (fun j => v j ≠ 0) := by
    intro i
    simp only [mem_union, mem_filter, mem_univ, true_and, Pi.sub_apply]
    contrapose!
    rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (mem_filter.mp hu).2 (mem_filter.mp hv).2))


/-! ## Disjoint copies and output soundness -/

def stackedCodeMatrix (hk : 0 < k) (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i.val < n / k * k then G ⟨i.val % k, Nat.mod_lt _ hk⟩ j else 0

theorem stackedCodeMatrix_isRigidMatrix (hk : 0 < k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hCode : HasRowCodeDist d G) (hm : m ≤ k) (ht : 1 ≤ t)
    (hVol : 2 ^ r < hammingBallVolume 2 m t)
    (hs : 2 * t * s < n / k * ((k - m + 1) * d)) :
    IsRigidMatrix n r s (stackedCodeMatrix hk G) := by
  rw [isRigidMatrix_iff_no_decomp]
  rintro L S ⟨U, V, rfl⟩ hS hEq
  let e : Fin (n / k) × Fin k → Fin n := fun p =>
    Fin.castLE (Nat.div_mul_le_self n k) (finProdFinEquiv p)
  let T := fun a : Fin (n / k) => S.submatrix (fun i => e (a, i)) id
  have inj : Function.Injective e := by
    intro x y h
    exact finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val n) h))
  have total : ∑ a, rectSparsity (T a) ≤ s := by
    simp_rw [rectSparsity_rows]
    change ∑ a, ∑ i, vecWeight (S (e (a, i))) ≤ s
    rw [← Fintype.sum_prod_type', ← sum_image (f := fun i => vecWeight (S i)) inj.injOn]
    exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
      ((rectSparsity_rows S).symm.le.trans hS)
  have block (a : Fin (n / k)) :
      G = U.submatrix (fun i => e (a, i)) id * V + T a := by
    ext i j
    have hi : (e (a, i)).val < n / k * k := (finProdFinEquiv (a, i)).isLt
    have hi' : (⟨(e (a, i)).val % k, Nat.mod_lt _ hk⟩ : Fin k) = i := by
      apply Fin.ext
      change (i.val + k * a.val) % k = i.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    have h := congrArg (fun M => M (e (a, i)) j) hEq
    simpa only [stackedCodeMatrix, Matrix.of_apply, hi, ↓reduceIte, hi', Matrix.add_apply] using! h
  apply hs.not_ge
  calc
    _ = ∑ _a : Fin (n / k), (k - m + 1) * d := by simp
    _ ≤ ∑ a, 2 * t * rectSparsity (T a) := sum_le_sum fun a _ =>
      code_rigidity_hammingBall_f2 hCode (block a) ⟨_, _, rfl⟩ le_rfl hm ht hVol
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ total

/-- Every output has a decomposition. The repository's coverage predicate is the reverse inclusion. -/
def IsExactRigidityGen (N r s m : ℕ) (G : BoolCircuit m (N * N)) : Prop :=
  ∀ seed : Fin m → Bool, ∃ L S : Matrix (Fin N) (Fin N) (ZMod 2),
    HasRankLe r L ∧ matrixSparsity S ≤ s ∧ unpackMatrix (evalBool G seed) = L + S

theorem isRigidMatrix_avoids_exactRigidityGen {G : BoolCircuit m (n * n)}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hExact : IsExactRigidityGen n r s m G) (hRig : IsRigidMatrix n r s M) :
    AvoidsRange G (packMatrix M) := by
  intro seed h
  obtain ⟨L, S, hL, hS, he⟩ := hExact seed
  rw [h, unpackMatrix_packMatrix] at he
  exact (isRigidMatrix_iff_no_decomp M).mp hRig L S hL hS he

private theorem realizeOutputs (f : (Fin m → Bool) → Fin n → Bool) :
    ∃ C : BoolCircuit m n, ∀ x, evalBool C x = f x := by
  induction n with
  | zero => exact ⟨Circuit.wiring Boolean.signature Fin.elim0, fun _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih fun x i => f x i.castSucc
    obtain ⟨D, hD, _⟩ := RhoFloor.HardnessRandomnessFloor.exists_lookupTableCircuit
      (fun x => f x (Fin.last n))
    refine ⟨C.append D, fun x => funext fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using congrFun (hD x) 0
    · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using congrFun (hC x) j

/-- Exact image, including the case of surplus seeds. No circuit size bound is needed. -/
theorem exists_exactRigidityGen
    (hc : 2 ^ (2 * n * r) * hammingBallVolume 2 (n * n) s ≤ 2 ^ m) :
    ∃ G : BoolCircuit m (n * n), IsRigidityGen n r s m G ∧ IsExactRigidityGen n r s m G := by
  classical
  have : Nonempty (RigidityCode n r s) := ⟨0, 0, ⟨0, by simp [matrixSparsity]⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := RigidityCode n r s)
    (β := Fin m → Bool) (by rw [card_rigidityCode]; simpa using hc)
  obtain ⟨G, hG⟩ := realizeOutputs fun x =>
    packMatrix (decodeRigidityCode (Function.invFun e x))
  refine ⟨G, ?_, ?_⟩
  · rintro L S ⟨U,V,rfl⟩ hS
    use e (U,V,⟨S,hS⟩)
    rw [hG, Function.leftInverse_invFun e.injective _, unpackMatrix_packMatrix]
    rfl
  · intro x
    rw [hG, unpackMatrix_packMatrix]
    let p := Function.invFun e x
    exact ⟨p.1 * p.2.1, p.2.2.val, ⟨_, _, rfl⟩, p.2.2.property, rfl⟩

/-! ## The inner binary ball -/

theorem justesen_ball_bound (ℓ : ℕ) (hℓ : 8 ≤ ℓ) :
    hammingBallVolume 2 (2 * ℓ) (ℓ / 8) < 2 ^ (ℓ - 2) := by
  have h := hammingBallVolume_binary_chernoff (2 * ℓ) (ℓ / 8) 1 16 (by omega) (by decide)
  simp only [one_pow, one_mul, show 16 - 1 = 15 from rfl] at h
  apply lt_of_pow_lt_pow_left₀ 16 (Nat.zero_le _)
  suffices (15 ^ 15) ^ (2 * ℓ) * (hammingBallVolume 2 (2 * ℓ) (ℓ / 8)) ^ 16 <
      (15 ^ 15) ^ (2 * ℓ) * (2 ^ (ℓ - 2)) ^ 16 from Nat.lt_of_mul_lt_mul_left this
  calc
    _ ≤ (15 ^ (2 * ℓ - ℓ / 8)) ^ 16 * (hammingBallVolume 2 (2 * ℓ) (ℓ / 8)) ^ 16 := by
      apply Nat.mul_le_mul_right
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (16 ^ (2 * ℓ)) ^ 16 := by rw [← mul_pow]; exact Nat.pow_le_pow_left h _
    _ < (15 ^ 15 * 2 ^ 6) ^ (2 * ℓ) := by
      rw [← pow_mul, mul_comm (2 * ℓ), pow_mul]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    _ ≤ _ := by
      rw [mul_pow]
      apply Nat.mul_le_mul_left
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)


/-! ## Justesen encoding in an arbitrary basis -/

noncomputable section

variable {ℓ : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]

def coefficients (β : Module.Basis (Fin ℓ) (ZMod 2) E)
    (x : Fin (ℓ * k) → ZMod 2) (a : Fin k) : E :=
  β.equivFun.symm fun i => x (finProdFinEquiv (i, a))

def outerValue (β : Module.Basis (Fin ℓ) (ZMod 2) E)
    (x : Fin (ℓ * k) → ZMod 2) (z : E) : E :=
  ∑ a : Fin k, coefficients β x a * z ^ a.val

def innerWord (β : Module.Basis (Fin ℓ) (ZMod 2) E) (z y : E)
    (i : Fin (2 * ℓ)) : ZMod 2 :=
  let p := finProdFinEquiv.symm i
  β.equivFun ((if p.1 = 0 then (1 : E) else z) * y) p.2

private theorem recoverPair (β : Module.Basis (Fin ℓ) (ZMod 2) E) {z w y v : E}
    (hy : y ≠ 0) (h : innerWord β z y = innerWord β w v) : z = w := by
  have eq : y = v := by
    apply β.equivFun.injective
    funext i
    simpa [innerWord] using congrFun h (finProdFinEquiv ((0 : Fin 2), i))
  subst v
  apply mul_right_cancel₀ hy
  apply β.equivFun.injective
  funext i
  simpa [innerWord] using congrFun h (finProdFinEquiv ((1 : Fin 2), i))

def justesenEncoder (β : Module.Basis (Fin ℓ) (ZMod 2) E) (α : Fin n ↪ E) (k : ℕ) :
    (Fin (ℓ * k) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * ℓ * n) → ZMod 2) where
  toFun x j :=
    let p := finProdFinEquiv.symm j
    innerWord β (α p.2) (outerValue β x (α p.2)) p.1
  map_add' x y := by
    have h (a : Fin k) : coefficients β (x + y) a =
        coefficients β x a + coefficients β y a :=
      map_add β.equivFun.symm _ _
    funext i
    simp only [outerValue, h, add_mul, sum_add_distrib, innerWord, mul_add, map_add, Pi.add_apply]
  map_smul' c x := by
    have h (a : Fin k) : coefficients β (c • x) a = c • coefficients β x a :=
      map_smul β.equivFun.symm _ _
    funext i
    simp only [outerValue, h, smul_mul_assoc, ← Finset.smul_sum, innerWord,
      mul_smul_comm, map_smul, RingHom.id_apply, Pi.smul_apply]

open scoped Classical in
private theorem fewRoots (β : Module.Basis (Fin ℓ) (ZMod 2) E) (α : Fin n ↪ E)
    {x : Fin (ℓ * k) → ZMod 2} (hx : x ≠ 0) :
    #{j | outerValue β x (α j) = 0} < k := by
  classical
  let f := (Polynomial.degreeLTEquiv E k).symm (coefficients β x)
  have hf : f.val ≠ 0 := by
    intro hf
    have hc : coefficients β x = 0 := by
      simpa [f] using (Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero f.property).mpr hf
    apply hx
    funext j
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h := congrArg β.equivFun (congrFun hc a)
    simpa only [coefficients, LinearEquiv.apply_symm_apply, Pi.zero_apply, map_zero] using congrFun h i
  have he (z : E) : f.val.eval z = outerValue β x z := by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv f.property]
    simp [f, outerValue]
  calc
    _ ≤ #f.val.roots.toFinset := by
      apply card_le_card_of_injOn α _ α.injective.injOn
      intro j hj
      rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def, he]
      exact (mem_filter.mp hj).2
    _ ≤ f.val.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.val.natDegree := Polynomial.card_roots' _
    _ < _ := (Polynomial.natDegree_lt_iff_degree_lt hf).mpr
      (Polynomial.mem_degreeLT.mp f.property)

private def joinHalves (u v : Fin ℓ → ZMod 2) (i : Fin (2 * ℓ)) : ZMod 2 :=
  let p := finProdFinEquiv.symm i
  if p.1 = (0 : Fin 2) then u p.2 else v p.2

private theorem halves_eq {a b c d : Fin ℓ → ZMod 2}
    (he : joinHalves a b = joinHalves c d) : a = c ∧ b = d := by
  constructor
  · funext i
    simpa [joinHalves] using congrFun he (finProdFinEquiv ((0 : Fin 2), i))
  · funext i
    simpa [joinHalves] using congrFun he (finProdFinEquiv ((1 : Fin 2), i))

private theorem halves_weight (a b : Fin ℓ → ZMod 2) :
    vecWeight (joinHalves a b) = vecWeight a + vecWeight b := by
  simp_rw [vecWeight_sum]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 2) (n := ℓ)), Fintype.sum_prod_type]
  simp [joinHalves, Fin.sum_univ_two]

/-- The two coordinate axes together occupy exactly twice the smaller ball minus one. -/
private theorem punctured_bound (I : Finset (Fin n)) (v : Fin n → Fin (2 * ℓ) → ZMod 2)
    (hinj : Set.InjOn v I) (hv : ∀ j ∈ I, vecWeight (v j) ≤ t)
    (hpair : ∀ j ∈ I, ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ v j = joinHalves a b) :
    #I ≤ hammingBallVolume 2 (2 * ℓ) t + 1 - 2 * hammingBallVolume 2 ℓ t := by
  let A := univ.filter fun x : Fin ℓ → ZMod 2 => vecWeight x ≤ t
  let B := univ.filter fun x : Fin (2 * ℓ) → ZMod 2 => vecWeight x ≤ t
  have ha : 0 ∈ A := by simp [A, vecWeight]
  have hw : vecWeight (0 : Fin ℓ → ZMod 2) = 0 := by simp [vecWeight]
  let f : I → B := fun j => ⟨v j, mem_filter.mpr ⟨mem_univ _, hv j j.property⟩⟩
  let g : A → B := fun x => ⟨joinHalves x 0, mem_filter.mpr ⟨mem_univ _,
    by rw [halves_weight, hw, add_zero]; exact (mem_filter.mp x.property).2⟩⟩
  let h : ↥(A.erase 0) → B := fun y => ⟨joinHalves 0 y, mem_filter.mpr ⟨mem_univ _,
    by rw [halves_weight, hw, zero_add]; exact (mem_filter.mp (mem_erase.mp y.property).2).2⟩⟩
  have hf : Function.Injective f := fun i j he =>
    Subtype.ext (hinj i.property j.property (congrArg Subtype.val he))
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (halves_eq (congrArg Subtype.val he)).1
  have hh : Function.Injective h := fun _ _ he =>
    Subtype.ext (halves_eq (congrArg Subtype.val he)).2
  have hgh : ∀ x y, g x ≠ h y := fun _ y he =>
    (mem_erase.mp y.property).1 (halves_eq (congrArg Subtype.val he)).2.symm
  have hfg : ∀ j z, f j ≠ Sum.elim g h z := by
    intro j z he
    obtain ⟨a, b, ha', hb', eq⟩ := hpair j j.property
    cases z with
    | inl x => exact hb' (halves_eq (eq.symm.trans (congrArg Subtype.val he))).2
    | inr y => exact ha' (halves_eq (eq.symm.trans (congrArg Subtype.val he))).1
  have hc := Fintype.card_le_of_injective _ (hf.sumElim (hg.sumElim hh hgh) hfg)
  simp only [Fintype.card_sum, Fintype.card_coe, card_erase_of_mem ha] at hc
  simp only [A, B, binary_ball_card] at hc
  omega

private theorem manyHeavy (β : Module.Basis (Fin ℓ) (ZMod 2) E) (α : Fin n ↪ E)
    (hα : ∀ j, α j ≠ 0) {x : Fin (ℓ * k) → ZMod 2} (hx : x ≠ 0) (hk : k ≤ n) (w : ℕ) :
    n - k + 1 - (hammingBallVolume 2 (2 * ℓ) w + 1 - 2 * hammingBallVolume 2 ℓ w) ≤
      #{j | w < vecWeight (innerWord β (α j) (outerValue β x (α j)))} := by
  classical
  let y := fun j => outerValue β x (α j)
  let v := fun j => innerWord β (α j) (y j)
  let I := univ.filter fun j => y j ≠ 0
  have hI : n - k + 1 ≤ #I := by
    have hr := fewRoots β α hx
    have hc := card_filter_add_card_filter_not (s := univ) fun j => y j = 0
    rw [card_univ, Fintype.card_fin] at hc
    change _ ≤ #(univ.filter fun j => y j ≠ 0)
    simp only [Ne] at *
    unfold y at *
    omega
  have hb : #(I.filter fun j => vecWeight (v j) ≤ w) ≤
      hammingBallVolume 2 (2 * ℓ) w + 1 - 2 * hammingBallVolume 2 ℓ w := by
    apply punctured_bound _ v _ (fun _ hj => (mem_filter.mp hj).2)
    · intro j hj
      have hy : y j ≠ 0 := (mem_filter.mp (mem_filter.mp hj).1).2
      refine ⟨β.equivFun (y j), β.equivFun (α j * y j), by simpa using hy,
        by simpa using mul_ne_zero (hα j) hy, ?_⟩
      funext i
      simp only [v, innerWord, joinHalves]
      split <;> simp
    · intro i hi j _ heq
      exact α.injective (recoverPair β (mem_filter.mp (mem_filter.mp hi).1).2 heq)
  have hc := card_filter_add_card_filter_not (s := I) fun j => vecWeight (v j) ≤ w
  simp only [not_le] at hc
  exact le_trans (b := #(I.filter fun j => w < vecWeight (v j))) (by omega)
    (card_le_card (filter_subset_filter _ (subset_univ I)))

/-- Sum the lower bounds on the number of blocks above each weight threshold. -/
def justesenDistance (ℓ n : ℕ) : ℕ :=
  ∑ w ∈ range (2 * ℓ),
    (n - n / 2 + 1 - (hammingBallVolume 2 (2 * ℓ) w + 1 - 2 * hammingBallVolume 2 ℓ w))

private theorem encoderDist (β : Module.Basis (Fin ℓ) (ZMod 2) E) (α : Fin n ↪ E)
    (hα : ∀ j, α j ≠ 0) :
    HasRowCodeDist (justesenDistance ℓ n)
      (LinearMap.toMatrix' (justesenEncoder β α (n / 2)))ᵀ := by
  intro x hx
  rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
  let v := fun j => innerWord β (α j) (outerValue β x (α j))
  calc
    _ ≤ ∑ w ∈ range (2 * ℓ), #{j | w < vecWeight (v j)} :=
      sum_le_sum fun w _ => manyHeavy β α hα hx (Nat.div_le_self n 2) w
    _ = ∑ w ∈ range (2 * ℓ), ∑ j, if w < vecWeight (v j) then 1 else 0 := by
      simp only [sum_boole, Nat.cast_id]
    _ ≤ ∑ j, vecWeight (v j) := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      simp only [sum_boole, Nat.cast_id]
      exact (card_le_card (t := range (vecWeight (v j)))
        (fun w hw => mem_range.mpr (mem_filter.mp hw).2)).trans_eq (card_range _)
    _ = _ := by
      simp_rw [vecWeight_sum]
      rw [sum_comm, ← Fintype.sum_prod_type']
      apply Fintype.sum_equiv finProdFinEquiv
      intro p
      simp only [justesenEncoder, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, v]

def binaryBasis (ℓ : ℕ) (h : ℓ ≠ 0) : Module.Basis (Fin ℓ) (ZMod 2) (GaloisField 2 ℓ) :=
  Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 h)

def fieldPoints (ℓ : ℕ) (h : ℓ ≠ 0) : Fin (2 ^ ℓ - 1) ↪ GaloisField 2 ℓ :=
  let e := (Finite.equivFinOfCardEq (α := (GaloisField 2 ℓ)ˣ)
    (by rw [Nat.card_units, GaloisField.card 2 ℓ h])).symm
  ⟨fun j => (e j).val, Units.val_injective.comp e.injective⟩

def justesenGenMatrix (ℓ : ℕ) :
    Matrix (Fin (ℓ * ((2 ^ ℓ - 1) / 2))) (Fin (2 * ℓ * (2 ^ ℓ - 1))) (ZMod 2) :=
  if h : ℓ ≠ 0 then
    (LinearMap.toMatrix' (justesenEncoder (binaryBasis ℓ h) (fieldPoints ℓ h) _))ᵀ
  else 0

theorem justesen_min_dist (ℓ : ℕ) (hℓ : 8 ≤ ℓ) :
    HasRowCodeDist (justesenDistance ℓ (2 ^ ℓ - 1)) (justesenGenMatrix ℓ) := by
  unfold justesenGenMatrix
  split
  · exact encoderDist _ _ (fun j => Units.ne_zero _)
  · omega

theorem justesen_min_dist_ge_div64 (ℓ : ℕ) (hℓ : 8 ≤ ℓ) :
    HasRowCodeDist (2 * ℓ * (2 ^ ℓ - 1) / 64 + 1) (justesenGenMatrix ℓ) := by
  intro x hx
  apply le_trans _ (justesen_min_dist ℓ hℓ x hx)
  let n := 2 ^ ℓ - 1
  have hn : n = 2 ^ ℓ - 1 := rfl
  have hq : 2 ^ ℓ = 2 ^ (ℓ - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  calc
    _ ≤ 2 ^ (ℓ - 2) * (ℓ / 8 + 1) := by
      apply Nat.succ_le_of_lt
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      have hp : 0 < 2 ^ ℓ := by positivity
      have ha := Nat.mul_le_mul (show ℓ ≤ 8 * (ℓ / 8 + 1) by omega)
        (show n + 1 ≤ 2 ^ (ℓ - 2) * 4 by omega)
      nlinarith only [ha, hℓ]
    _ = ∑ _w ∈ range (ℓ / 8 + 1), 2 ^ (ℓ - 2) := by simp [mul_comm]
    _ ≤ ∑ w ∈ range (ℓ / 8 + 1),
        (n - n / 2 + 1 - (hammingBallVolume 2 (2 * ℓ) w + 1 - 2 * hammingBallVolume 2 ℓ w)) := by
      apply sum_le_sum
      intro w hw
      have hle : hammingBallVolume 2 (2 * ℓ) w < 2 ^ (ℓ - 2) := by
        apply lt_of_le_of_lt _ (justesen_ball_bound ℓ hℓ)
        rw [← binary_ball_card, ← binary_ball_card]
        refine card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _, ?_⟩
        exact (mem_filter.mp h).2.trans (Nat.le_of_lt_succ (mem_range.mp hw))
      omega
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega : ℓ / 8 + 1 ≤ 2 * ℓ))

theorem justesen_dim_pos (hℓ : 8 ≤ ℓ) : 0 < ℓ * ((2 ^ ℓ - 1) / 2) := by
  have h := Nat.pow_le_pow_right (n := 2) (by decide) hℓ
  exact Nat.mul_pos (by omega) (by omega)

theorem explicit_justesen_isRigidMatrix (ℓ r s m t : ℕ) (hℓ : 8 ≤ ℓ)
    (hm : m ≤ ℓ * ((2 ^ ℓ - 1) / 2)) (ht : 1 ≤ t)
    (hVol : 2 ^ r < hammingBallVolume 2 m t)
    (hs : 2 * t * s < 4 * ((ℓ * ((2 ^ ℓ - 1) / 2) - m + 1) * (2 * ℓ * (2 ^ ℓ - 1) / 64 + 1))) :
    IsRigidMatrix (2 * ℓ * (2 ^ ℓ - 1)) r s
      (stackedCodeMatrix (justesen_dim_pos hℓ) (justesenGenMatrix ℓ)) := by
  apply stackedCodeMatrix_isRigidMatrix _ (justesen_min_dist_ge_div64 ℓ hℓ) hm ht hVol
  refine hs.trans_le (Nat.mul_le_mul_right _ ?_)
  rw [Nat.le_div_iff_mul_le (justesen_dim_pos hℓ)]
  nlinarith only [Nat.mul_le_mul_left ℓ (Nat.mul_div_le (2 ^ ℓ - 1) 2)]

/-- One marked coordinate in each of t disjoint groups gives q^t words. -/
private theorem ball_groups {q : ℕ} (h : t * q ≤ m) :
    q ^ t ≤ hammingBallVolume 2 m t := by
  let e := fun p : Fin t × Fin q => Fin.castLE h (finProdFinEquiv p)
  have he : Function.Injective e := fun _ _ hxy =>
    finProdFinEquiv.injective (Fin.ext (congrArg (@Fin.val m) hxy))
  let I (f : Fin t → Fin q) := univ.image fun i => e (i, f i)
  let v (f : Fin t → Fin q) (j : Fin m) : ZMod 2 := if j ∈ I f then 1 else 0
  rw [← binary_ball_card, show q ^ t = #(univ : Finset (Fin t → Fin q)) by simp]
  apply card_le_card_of_injOn v
  · intro f _
    have hv : univ.filter (fun j => v f j ≠ 0) = I f := by ext; simp [v]
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [vecWeight, hv]
    exact card_image_le.trans (by simp)
  · intro f _ g _ hfg
    funext i
    have hi := congrFun hfg (e (i, f i))
    simpa [v, I, he.eq_iff, eq_comm] using hi

/-- Finite logarithmic floor. Parameter h can be as large as log₂(N/(20r)), capped at r. -/
theorem justesen_log_floor (ℓ r s h : ℕ) (hℓ : 8 ≤ ℓ) (hp : 0 < h) (hr : h ≤ r)
    (hsize : 20 * r * 2 ^ h ≤ 2 * ℓ * (2 ^ ℓ - 1))
    (hs : 640 * r * s < (2 * ℓ * (2 ^ ℓ - 1)) ^ 2 * h) :
    IsRigidMatrix (2 * ℓ * (2 ^ ℓ - 1)) r s
      (stackedCodeMatrix (justesen_dim_pos hℓ) (justesenGenMatrix ℓ)) := by
  let K := ℓ * ((2 ^ ℓ - 1) / 2)
  let N := 2 * ℓ * (2 ^ ℓ - 1)
  let t := r / h + 1
  have hK : N ≤ 5 * K := by
    have hl := Nat.pow_le_pow_right (n := 2) (by decide) hℓ
    unfold N K
    rw [mul_assoc, mul_left_comm 5]
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left ℓ (by omega)
  have ht : t * h ≤ 2 * r := by
    unfold t
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self r h
    omega
  have ht' : t ≤ 2 * r := le_trans (Nat.le_mul_of_pos_right t hp) ht
  have hm : t * 2 ^ h ≤ K / 2 := by
    have := Nat.mul_le_mul_right (2 ^ h) ht'
    change 20 * r * 2 ^ h ≤ N at hsize
    nlinarith only [this, hsize, hK, Nat.mod_lt K (by decide : 0 < 2), Nat.mod_add_div K 2]
  have hv : 2 ^ r < hammingBallVolume 2 (K / 2) t := by
    apply lt_of_lt_of_le _ (ball_groups hm)
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_mul_div_succ r hp)
  apply explicit_justesen_isRigidMatrix ℓ r s (K / 2) t hℓ (Nat.div_le_self _ _) (Nat.succ_pos _) hv
  change 2 * t * s < 4 * ((K - K / 2 + 1) * (N / 64 + 1))
  have h1 : N ≤ 10 * (K - K / 2 + 1) := by omega
  have h2 : N ≤ 64 * (N / 64 + 1) := by omega
  change 640 * r * s < N ^ 2 * h at hs
  suffices 2 * t * s * (160 * h) < 4 * ((K - K / 2 + 1) * (N / 64 + 1)) * (160 * h) from
    Nat.lt_of_mul_lt_mul_right this
  nlinarith only [hs, Nat.mul_le_mul_right s ht, Nat.mul_le_mul_right h (Nat.mul_le_mul h1 h2)]

theorem justesen_log2_rigidity (ℓ r s : ℕ) (hℓ : 8 ≤ ℓ) (hr : 0 < r)
    (hsize : 40 * r ≤ 2 * ℓ * (2 ^ ℓ - 1))
    (hs : 640 * r * s < (2 * ℓ * (2 ^ ℓ - 1)) ^ 2 *
      min r (Nat.log 2 (2 * ℓ * (2 ^ ℓ - 1) / (20 * r)))) :
    IsRigidMatrix (2 * ℓ * (2 ^ ℓ - 1)) r s
      (stackedCodeMatrix (justesen_dim_pos hℓ) (justesenGenMatrix ℓ)) := by
  let N := 2 * ℓ * (2 ^ ℓ - 1)
  have hd : 0 < 20 * r := by positivity
  have hq : 2 ≤ N / (20 * r) := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [← mul_assoc]; exact hsize)
  have hp : 1 ≤ Nat.log 2 (N / (20 * r)) :=
    Nat.le_log_of_pow_le (by decide) (by simpa)
  apply justesen_log_floor ℓ r s _ hℓ (lt_min hr hp) (min_le_left _ _) _ hs
  rw [mul_comm, ← Nat.le_div_iff_mul_le hd]
  exact Nat.pow_le_of_le_log (by change N / (20 * r) ≠ 0; omega) (min_le_right _ _)

/-- A short exact generator from an integer bound on the ratio of consecutive powers. -/
theorem exists_exactRigidityGen_short {N r s k p q : ℕ} (hs : s ≤ N * N)
    (hk : 2 ≤ 2 ^ k) (hp : (2 ^ k) ^ p ≤ 2 * (2 ^ k - 1) ^ p)
    (hq : N * N - s ≤ p * q) :
    ∃ G : BoolCircuit (2 * N * r + (k * s + q)) (N * N),
      IsRigidityGen N r s (2 * N * r + (k * s + q)) G ∧
        IsExactRigidityGen N r s (2 * N * r + (k * s + q)) G := by
  apply exists_exactRigidityGen
  rw [pow_add]
  apply Nat.mul_le_mul_left
  let D := N * N
  let b := 2 ^ k
  have h := hammingBallVolume_binary_chernoff D s 1 b hs hk
  rw [one_pow, one_mul] at h
  have hr : b ^ (D - s) ≤ 2 ^ q * (b - 1) ^ (D - s) := by
    let e := p * q - (D - s)
    have hb : 0 < b - 1 := by unfold b; omega
    have he : D - s + e = p * q := Nat.add_sub_of_le hq
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hb e)
    calc
      _ ≤ b ^ (D - s) * b ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = (b ^ p) ^ q := by rw [← pow_add, he, pow_mul]
      _ ≤ (2 * (b - 1) ^ p) ^ q := Nat.pow_le_pow_left hp _
      _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, he, pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < b - 1 by unfold b; omega) (D - s))
  apply h.trans
  calc
    _ = b ^ (D - s) * b ^ s := by rw [← pow_add, Nat.sub_add_cancel hs]
    _ ≤ 2 ^ q * (b - 1) ^ (D - s) * b ^ s := Nat.mul_le_mul_right _ hr
    _ = _ := by rw [pow_add, pow_mul]; unfold b; ring

private theorem sample_radius :
    2 ^ 1448 < hammingBallVolume 2 262136 116 := by
  have h : (2 ^ 724) ^ 2 < (262136 : ℕ).descFactorial 116 / Nat.factorial 116 := by
    decide +kernel
  rw [← Nat.choose_eq_descFactorial_div_factorial, ← pow_mul, show (724 : ℕ) * 2 = 1448 by decide] at h
  unfold hammingBallVolume
  simp only [show 2 - 1 = 1 by decide, one_pow, mul_one]
  exact lt_of_lt_of_le h (single_le_sum (f := fun i => (262136 : ℕ).choose i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (by decide : 116 < 116 + 1)))

private theorem sample_distance : 126724 ≤ justesenDistance 16 (2 ^ 16 - 1) := by
  let d (w : ℕ) := 65535 - 65535 / 2 + 1 -
    (hammingBallVolume 2 32 w + 1 - 2 * hammingBallVolume 2 16 w)
  have h : 126724 ≤ ∑ w ∈ range 4, d w := by decide +kernel
  exact h.trans (sum_le_sum_of_subset (range_mono (by decide : 4 ≤ 32)))

private theorem sample_ratio : ((2 : ℕ) ^ 13) ^ 5632 ≤ 2 * (2 ^ 13 - 1) ^ 5632 := by
  rw [show (5632 : ℕ) = 512 * 11 by decide, pow_mul, pow_mul (2 ^ 13 - 1)]
  decide +kernel

/-- The finite example includes the seed count and a circuit with exactly the desired image. -/
theorem justesen_avoidance_sample :
    let M := stackedCodeMatrix (justesen_dim_pos (ℓ := 16) (by decide)) (justesenGenMatrix 16)
    IsRigidMatrix 2097120 1448 572742227 M ∧
      ∃ G : BoolCircuit 14299686091 (2097120 * 2097120),
        IsRigidityGen 2097120 1448 572742227 14299686091 G ∧
        IsExactRigidityGen 2097120 1448 572742227 14299686091 G ∧
        AvoidsRange G (packMatrix M) := by
  intro M
  have hM : IsRigidMatrix 2097120 1448 572742227 M := by
    have hd : HasRowCodeDist 126724 (justesenGenMatrix 16) :=
      fun x hx => sample_distance.trans (justesen_min_dist 16 (by decide) x hx)
    exact stackedCodeMatrix_isRigidMatrix _ hd (by decide) (by decide) sample_radius (by decide)
  obtain ⟨G, hc, he⟩ := exists_exactRigidityGen_short (N := 2097120) (r := 1448) (s := 572742227)
    (q := 780777620) (by decide) (by decide) sample_ratio (by decide)
  exact ⟨hM, G, hc, he, isRigidMatrix_avoids_exactRigidityGen he hM⟩

end

end RhoFloor.ExplicitRigidityFloor
