module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Uniform finite averages over the rationals. Tensor powers reduce the overlap estimate to
two applications of Cauchy–Schwarz, first within a fibre and then across fibres. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

variable {A B : Type*} [Fintype A] [Fintype B]

def avg (A : Type*) [Fintype A] (f : A → ℚ) : ℚ := (Fintype.card A : ℚ)⁻¹ * ∑ i, f i

def normInnerG (p q : A → ℚ) := avg A fun i => p i * q i

lemma avg_mono {f g : A → ℚ} (h : ∀ i, f i ≤ g i) : avg A f ≤ avg A g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

@[simp] lemma avg_const [Nonempty A] (c : ℚ) : avg A (fun _ => c) = c := by
  simp [avg, Fintype.card_ne_zero]

lemma avg_swap (f : A → B → ℚ) :
    avg A (fun i => avg B (f i)) = avg B (fun j => avg A fun i => f i j) := by
  simp only [avg, ← mul_sum]
  rw [sum_comm, mul_left_comm]

lemma avg_pair (f : A × B → ℚ) :
    avg _ f = avg A (fun i => avg B fun j => f (i,j)) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← mul_sum]
  rw [mul_inv, mul_assoc]

lemma avg_tensor (k : ℕ) (f : A → ℚ) :
    avg (Fin k → A) (fun v => ∏ i, f (v i)) = avg A f ^ k := by
  classical
  have h := Fintype.prod_sum (κ := fun _ : Fin k => A) (fun _ i => f i)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  simp only [avg, ← h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_pow, mul_pow]

private lemma tangent (s : ℕ) (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ s + s * y ^ (s-1) * (x-y) ≤ x ^ s := by
  induction s with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h := mul_le_mul_of_nonneg_left ih hx
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ] at *
      nlinarith only [h, mul_nonneg (show 0 ≤ ((n:ℚ)+1)*y^n by positivity) (sq_nonneg (x-y))]

theorem rat_even_pow_tangent (q : ℕ) (hq : 1 ≤ q) (x μ : ℚ) :
    μ ^ (2*q) + (2*q : ℚ) * μ ^ (2*q-1) * (x-μ) ≤ x ^ (2*q) := by
  have h := tangent (2*q) |x| |μ| (abs_nonneg _) (abs_nonneg _)
  have he : Even (2*q) := even_two_mul _
  have hm : |μ|^(2*q-1)*|μ| = μ^(2*q) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), he.pow_abs]
  have hm' : μ^(2*q-1)*μ = μ^(2*q) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hu := le_abs_self (μ^(2*q-1)*x)
  rw [abs_mul, abs_pow] at hu
  rw [he.pow_abs, he.pow_abs, Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h, mul_le_mul_of_nonneg_left hu (show (0:ℚ) ≤ 2*q by positivity),
    congrArg (fun z : ℚ => 2*q*z) (hm.trans hm'.symm)]

private lemma avg_tangent [Nonempty A] (f : A → ℚ) (s : ℕ) (a : ℚ)
    (h : ∀ i, avg A f ^ s + a * (f i - avg A f) ≤ f i ^ s) :
    avg A f ^ s ≤ avg A (fun i => f i ^ s) := by
  refine le_trans ?_ (avg_mono h)
  have hn : (Fintype.card A : ℚ) ≠ 0 := by positivity
  simp only [avg, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    sum_sub_distrib, mul_inv_cancel_left₀ hn, sub_self, mul_zero, add_zero, inv_mul_cancel_left₀ hn]
  exact le_rfl

lemma avg_even_pow [Nonempty A] (f : A → ℚ) (q : ℕ) (hq : 1 ≤ q) :
    avg A f ^ (2*q) ≤ avg A fun i => f i ^ (2*q) :=
  avg_tangent f _ _ fun i => rat_even_pow_tangent q hq (f i) _

private lemma avg_abs_pow [Nonempty A] (f : A → ℚ) (s : ℕ) :
    |avg A f| ^ s ≤ avg A (fun i => |f i| ^ s) := by
  have h : |avg A f| ≤ avg A fun i => |f i| := by
    unfold avg
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card A : ℚ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
    (avg_tangent (fun i => |f i|) _ _ fun i =>
      tangent s _ _ (abs_nonneg _) ((abs_nonneg _).trans h))

private def tensor (s : ℕ) (f : B → ℚ) (v : Fin s → B) := ∏ i, f (v i)

private lemma inner_tensor (s : ℕ) (f g : B → ℚ) :
    normInnerG (tensor s f) (tensor s g) = normInnerG f g ^ s := by
  simp only [normInnerG, tensor, ← prod_mul_distrib]
  exact avg_tensor _ (fun i => f i * g i)

private lemma inner_cs (f g : B → ℚ) :
    normInnerG f g ^ 2 ≤ normInnerG f f * normInnerG g g := by
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  simp only [normInnerG, avg, mul_pow, ← sq]
  rw [mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private lemma fibre_cs (I : Finset A) (p : A → B → ℚ) (q : B → ℚ)
    (hq : normInnerG q q = 1) :
    (∑ i ∈ I, |normInnerG q (p i)|)^2 ≤ ∑ i ∈ I, ∑ j, |normInnerG (p i) (p j)| := by
  classical
  let e (i : A) : ℚ := if 0 ≤ normInnerG q (p i) then 1 else -1
  let f (x : B) := ∑ i ∈ I, e i * p i x
  have eq : (∑ i ∈ I, |normInnerG q (p i)|) = normInnerG q f := by
    calc
      _ = ∑ i ∈ I, e i * normInnerG q (p i) := by
        apply sum_congr rfl
        intro i _
        unfold e
        split <;> simp [abs_of_nonneg, *]; grind
      _ = _ := by
        simp only [normInnerG, avg, f, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  refine (inner_cs ..).trans ?_
  rw [hq, one_mul]
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, e i * e j * normInnerG (p i) (p j) := by
      simp only [normInnerG, avg, f, sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      refine le_trans (sum_le_sum (g := fun j => |normInnerG (p i) (p j)|) ?_)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
      intro j _
      refine (le_abs_self _).trans ?_
      have he (a : A) : |e a| = 1 := by unfold e; split <;> simp
      simp [abs_mul, he]

theorem small_output_overlap_rat [Nonempty A] [Nonempty B] [DecidableEq (B → ℚ)]
    (p q : A → B → ℚ) (M s : ℕ) (_hs : 1 ≤ s)
    (_hp : ∀ i, normInnerG (p i) (p i) = 1)
    (hq : ∀ i, normInnerG (q i) (q i) = 1)
    (hM : (univ.image q).card ≤ M) :
    |avg A (fun i => normInnerG (q i) (p i))| ^ (2*s) ≤
      M * (univ.sup' univ_nonempty fun i => avg A fun j => |normInnerG (p i) (p j)| ^ s) := by
  let T (i : A) := ∑ j, |normInnerG (p i) (p j)| ^ s
  let C := univ.image q
  let F (c : B → ℚ) := ∑ i ∈ univ with q i = c, |normInnerG (q i) (p i)| ^ s
  have hf (c) (hc : c ∈ C) : F c ^ 2 ≤ ∑ i ∈ univ with q i = c, T i := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hc
    have h := fibre_cs (univ.filter fun i => q i = q a) (fun i => tensor s (p i))
      (tensor s (q a)) (by rw [inner_tensor,hq,one_pow])
    simp only [inner_tensor, abs_pow] at h
    refine le_trans (le_of_eq ?_) h
    exact congrArg (· ^ 2) (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
  have hc : ∀ i ∈ (univ : Finset A), q i ∈ C := fun i hi => mem_image_of_mem _ hi
  have hu := sum_le_sum hf
  rw [sum_fiberwise_of_maps_to hc] at hu
  have hcs := sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℚ)) F
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hr : (∑ c ∈ C, F c) ^ 2 ≤ (M:ℚ) * ∑ i, T i :=
    hcs.trans (mul_le_mul (by exact_mod_cast hM) hu (by positivity) (by positivity))
  unfold F at hr
  rw [sum_fiberwise_of_maps_to hc] at hr
  rw [mul_comm 2, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (avg_abs_pow (fun i => normInnerG (q i) (p i)) s) 2).trans ?_
  let b := univ.sup' univ_nonempty fun i => (Fintype.card A : ℚ)⁻¹ * T i
  have hb : avg A (fun i => (Fintype.card A : ℚ)⁻¹ * T i) ≤ b :=
    (avg_mono (g := fun _ => b) fun i => le_sup' (fun j => (Fintype.card A : ℚ)⁻¹ * T j) (mem_univ i)).trans
      (by rw [avg_const])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (M:ℚ)))
  unfold avg
  rw [mul_pow, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_eq ?_
  ring
