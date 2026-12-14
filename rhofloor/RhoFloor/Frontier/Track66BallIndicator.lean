module

public import RhoFloor.Frontier.Track66Moments
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Module Track57 Track60 Real
variable {N m : ℕ} {I J : Type} [Fintype I] [Fintype J]

/-- Matrices with m columns, represented by their ordered column list. -/
abbrev Batch (N m : ℕ) := Fin m → Dial N
def act (A : Square N) (x : Batch N m) : Batch N m := fun i => A *ᵥ x i
def pairBlock (A B : Square N) : Matrix (Fin N) (Fin N ⊕ Fin N) Bit :=
  of fun i => Sum.elim (A i) (B i)
def pairProb (μ : Batch N m → ℝ) (A B : Square N) :=
  ∑ x, ∑ y, if act A x = act B y then μ x * μ y else 0
def uniform (N m : ℕ) (_ : Batch N m) : ℝ := (Fintype.card (Batch N m) : ℝ)⁻¹
def ballMass (A : Square N) (S : I → Square N) (μ : Batch N m → ℝ) :=
  ∑ i, ∑ j, pairProb μ (A + S i) (A + S j)
def syndromeCount (A : Square N) (S : I → Square N) (T : Batch N m) : ℝ :=
  ∑ i, if act (S i)ᵀ T = act Aᵀ T then 1 else 0

theorem ker_avg [DecidableEq I] [DecidableEq J] (M : Matrix I J Bit) (m : ℕ) :
    (∑ x : Fin m → Word J, if ∀ j, M *ᵥ x j = 0 then (1:ℝ) else 0) /
      Fintype.card (Fin m → Word J) = ((2:ℝ)^(m*M.rank))⁻¹ := by
  classical
  let K := LinearMap.ker M.mulVecLin
  let e : {x : Fin m → Word J // ∀ j, M *ᵥ x j = 0} ≃ (Fin m → K) :=
    { toFun := fun x j => ⟨x.val j,x.property j⟩
      invFun := fun x => ⟨fun j => (x j).val,fun j => (x j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hh : M.rank + finrank Bit K = Fintype.card J := by
    simpa only [Matrix.rank, K, finrank_pi] using M.mulVecLin.finrank_range_add_finrank_ker
  rw [sum_boole, ← Fintype.card_subtype, Fintype.card_congr e,
    Fintype.card_fun, Module.card_eq_pow_finrank (K := Bit) (V := K)]
  simp only [Word, Fintype.card_fun, Fintype.card_fin, Bit, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity),
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  rw [mul_comm m, ← add_mul, add_comm, hh]

def pairEquiv (N m : ℕ) :
    (Fin m → Word (Fin N ⊕ Fin N)) ≃ Batch N m × Batch N m :=
  { toFun := fun x => (fun i j => x i (.inl j),fun i j => x i (.inr j))
    invFun := fun x i => Sum.elim (x.1 i) (x.2 i)
    left_inv := by intro x; funext i j; cases j <;> rfl
    right_inv := fun _ => rfl }

theorem add_zero_iff_bit {V : Type} [AddCommGroup V] [Module Bit V] (x y : V) :
    x + y = 0 ↔ x = y := by
  exact ⟨fun h => add_right_cancel (h.trans (twice_zero y).symm), fun h => h ▸ twice_zero y⟩

theorem uniform_pair (A B : Square N) (m : ℕ) :
    pairProb (uniform N m) A B = ((2:ℝ)^(m*(pairBlock A B).rank))⁻¹ := by
  let e := pairEquiv N m
  have he (x : Fin m → Word (Fin N ⊕ Fin N)) :
      (∀ j, pairBlock A B *ᵥ x j = 0) ↔ act A (e x).1 = act B (e x).2 := by
    rw [funext_iff]
    apply forall_congr'
    intro j
    rw [← add_zero_iff_bit (act A (e x).1 j)]
    have hv : pairBlock A B *ᵥ x j = act A (e x).1 j + act B (e x).2 j := by
      funext i
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply, act]
      rfl
    rw [hv]
  rw [← ker_avg]
  simp_rw [he]
  rw [Equiv.sum_comp e (fun p => if act A p.1 = act B p.2 then (1:ℝ) else 0),
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, pairProb]
  simp only [Finset.sum_div, uniform, ite_div, one_div, zero_div, mul_inv]

theorem dual_pair (A S U : Square N) (m : ℕ) :
    ((2:ℝ)^(m*(pairBlock (A+S) (A+U)).rank))⁻¹ =
    (∑ T : Batch N m, (if act Sᵀ T = act Aᵀ T then (1:ℝ) else 0) *
       (if act Uᵀ T = act Aᵀ T then (1:ℝ) else 0)) / Fintype.card (Batch N m) := by
  let M := pairBlock (A+S) (A+U)
  have he (x : Dial N) :
      Mᵀ *ᵥ x = 0 ↔ Sᵀ *ᵥ x = Aᵀ *ᵥ x ∧ Uᵀ *ᵥ x = Aᵀ *ᵥ x := by
    rw [← add_zero_iff_bit (Sᵀ *ᵥ x), ← add_zero_iff_bit (Uᵀ *ᵥ x), add_comm,
      add_comm (Uᵀ *ᵥ x), ← add_mulVec, ← add_mulVec, ← transpose_add, ← transpose_add]
    constructor
    · intro h
      exact ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
    rintro ⟨h,g⟩
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact congrFun g i
  rw [← rank_transpose M, ← ker_avg]
  congr 1
  apply sum_congr rfl
  intro T _
  have ht : (∀ i, Mᵀ *ᵥ T i = 0) ↔ act Sᵀ T = act Aᵀ T ∧ act Uᵀ T = act Aᵀ T := by
    simp only [he, forall_and, funext_iff, act]
  simp only [ht]
  split_ifs <;> norm_num <;> tauto

theorem multiset_ballIndicator_dual_eq (A : Square N) (S : I → Square N) (m : ℕ) :
    ballMass A S (uniform N m) =
        ∑ i, ∑ j, ((2:ℝ)^(m*(pairBlock (A+S i) (A+S j)).rank))⁻¹ ∧
    ballMass A S (uniform N m) =
        (∑ T : Batch N m, syndromeCount A S T ^ 2) / (2:ℝ)^(N*m) := by
  have hc : (Fintype.card (Batch N m) : ℝ) = 2^(N*m) := by
    simp [Batch,Dial,Word,Bit,ZMod.card,pow_mul]
  simp only [ballMass, uniform_pair]
  refine ⟨trivial,?_⟩
  simp_rw [dual_pair]
  rw [← hc]
  simp only [← Finset.sum_div]
  congr 1
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  simp only [syndromeCount,sq,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm


theorem pair_self_floor (A : Square N) (μ : Batch N m → ℝ) (h : ∑ x, μ x = 1) :
    ((2:ℝ)^(m*A.rank))⁻¹ ≤ pairProb μ A A := by
  classical
  let R := LinearMap.range A.mulVecLin
  let f (x : Batch N m) (i : Fin m) : R := ⟨A *ᵥ x i, x i, rfl⟩
  let _ := Fintype.ofFinite R
  have ht := collision_floor f μ
  have he (x y) : f x = f y ↔ act A x = act A y := by
    exact ⟨fun h => funext fun i => congrArg Subtype.val (congrFun h i),
      fun h => funext fun i => Subtype.ext (congrFun h i)⟩
  have hc : (Fintype.card (Fin m → R) : ℝ) = 2^(m*A.rank) := by
    rw [Fintype.card_fun, Fintype.card_fin, Module.card_eq_pow_finrank (K := Bit) (V := R)]
    simp [R,Bit,ZMod.card,Matrix.rank,mul_comm m,pow_mul]
  rw [inv_le_iff_one_le_mul₀ (by positivity),mul_comm]
  simp only [h, one_pow, hc, he] at ht
  exact ht

theorem pairProb_nonneg (A B : Square N) (μ : Batch N m → ℝ) (hn : ∀ x, 0 ≤ μ x) :
    0 ≤ pairProb μ A B := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split
  · exact mul_nonneg (hn _) (hn _)
  exact le_rfl

theorem ballIndicator_ensemble_floor (A : Square N) (S : I → Square N)
    (μ : Batch N m → ℝ) (hn : ∀ x, 0 ≤ μ x) (hu : ∑ x, μ x = 1) (i : I) :
    ((2:ℝ)^(m*(A+S i).rank))⁻¹ ≤ ∑ j, ((2:ℝ)^(m*(A+S j).rank))⁻¹ ∧
    ∑ j, ((2:ℝ)^(m*(A+S j).rank))⁻¹ ≤ ballMass A S μ := by
  refine ⟨single_le_sum (f := fun j => ((2:ℝ)^(m*(A+S j).rank))⁻¹) (fun j _ => by positivity) (mem_univ i), ?_⟩
  unfold ballMass
  apply sum_le_sum
  intro j _
  apply (pair_self_floor _ μ hu).trans
  exact single_le_sum (f := fun l => pairProb μ (A+S j) (A+S l))
    (fun l _ => pairProb_nonneg _ _ μ hn) (mem_univ j)

theorem ballIndicator_twoSided_tautology_sandwich (A : Square N) (S : I → Square N)
    (i : I) (hi : ∀ j, (A+S i).rank ≤ (A+S j).rank) (hm : 0 < m) :
    let r := ((A+S i).rank : ℝ)
    let Λ := ballMass A S (uniform N m)
    r - 2 * logb 2 (Fintype.card I) / m ≤ logb 2 (1/Λ) / m ∧
    logb 2 (1/Λ) / m ≤ r := by
  intro r Λ
  have hc : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hu : ∑ x, uniform N m x = 1 := by
    simp [uniform]
  have hh := ballIndicator_ensemble_floor A S (uniform N m) (by intro; unfold uniform; positivity) hu i
  have hl : ((2:ℝ)^(m*(A+S i).rank))⁻¹ ≤ Λ := hh.1.trans hh.2
  have ht : Λ ≤ (Fintype.card I : ℝ)^2 * ((2:ℝ)^(m*(A+S i).rank))⁻¹ := by
    unfold Λ
    rw [(multiset_ballIndicator_dual_eq A S m).1]
    have h (j l : I) : (A+S i).rank ≤ (pairBlock (A+S j) (A+S l)).rank :=
      (hi j).trans (rank_submatrix_le (pairBlock (A+S j) (A+S l)) id Sum.inl)
    apply le_trans (sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun l _ =>
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.mul_le_mul_left m (h j l))))
    simp [sq, mul_assoc]
  have hp : 0 < Λ := lt_of_lt_of_le (by positivity) hl
  have ha := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hl
  have hb := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp ht
  rw [logb_mul (by positivity) (by positivity)] at hb
  simp only [logb_inv, logb_pow, logb_self_eq_one (by norm_num : (1:ℝ) < 2),
    Nat.cast_mul, mul_one, Nat.cast_ofNat] at ha hb
  rw [one_div, logb_inv]
  unfold r
  constructor <;> field_simp <;> linarith only [ha,hb]
