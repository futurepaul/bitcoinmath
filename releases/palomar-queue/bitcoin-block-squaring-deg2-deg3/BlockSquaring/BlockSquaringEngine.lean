module

public import BlockSquaring.KernelAndLyapunov
public import BlockSquaring.ShiftSmoothness
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Section 3: Block-Squaring Degree-2, Degree-3, & Arbitrary Constant-Degree-`d` Non-Correlation

1. Properties of `HasBoolDegLe`, exact degree-1 affine characterization (`hasBoolDegLe_one_iff`),
   dyadic block split `joinBits` (`x = 2^r v + u`), and exact block-difference degree drop
   (`hasBoolDegLe_block_diff`).
2. Unified `d = 1` affine shifted-cubic product correlation bound combining Stepanov–Weil and
   prime-modulus Walsh–Riesz `L¹` bounds (`affine_shifted_cubic_prod_corr_le`).
3. One-step dyadic Cauchy–Schwarz block-squaring (`block_squaring_step`), universal degree-2
   correlation bound (`deg2_block_squaring_corr_le`), general iterated degree-`d` theorem
   (`deg_d_block_squaring_corr_le`), and explicit degree-3 specialization
   (`deg3_block_squaring_corr_le`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BlockSquaring.Proofs

open scoped BigOperators Polynomial
open Finset Polynomial BlockSquaring BlockSquaring.WeilCharSumEngine

lemma hasBoolDegLe_const {m : ℕ} (d : ℕ) (c : ZMod 2) :
    HasBoolDegLe (m := m) d (fun _ => c) := by
  induction d generalizing c with
  | zero => exact ⟨c, fun _ => rfl⟩
  | succ d ih =>
    intro h
    have h0 : (fun _ : Fin m → Bool => c + c) = (fun _ => 0) := by
      funext _; exact z2_add_self c
    rw [h0]
    exact ih 0

lemma hasBoolDegLe_succ {m d : ℕ} {f : (Fin m → Bool) → ZMod 2} (hf : HasBoolDegLe d f) :
    HasBoolDegLe (d + 1) f := by
  induction d generalizing f with
  | zero =>
    rcases hf with ⟨c, hc⟩
    intro h
    refine ⟨0, fun x => ?_⟩
    dsimp only
    rw [hc, hc, z2_add_self]
  | succ d ih =>
    intro h
    exact ih (hf h)

lemma hasBoolDegLe_mono {m d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {f : (Fin m → Bool) → ZMod 2}
    (hf : HasBoolDegLe d₁ f) : HasBoolDegLe d₂ f := by
  induction hle with
  | refl => exact hf
  | step _ ih => exact hasBoolDegLe_succ ih

lemma hasBoolDegLe_add {m d : ℕ} {f g : (Fin m → Bool) → ZMod 2}
    (hf : HasBoolDegLe d f) (hg : HasBoolDegLe d g) :
    HasBoolDegLe d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    rcases hf with ⟨c₁, hc₁⟩
    rcases hg with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, fun x => by dsimp only; rw [hc₁, hc₂]⟩
  | succ d ih =>
    intro h
    have heq : (fun x => (f (fun i => xor (x i) (h i)) + g (fun i => xor (x i) (h i))) +
        (f x + g x)) =
        (fun x => (f (fun i => xor (x i) (h i)) + f x) +
          (g (fun i => xor (x i) (h i)) + g x)) := by
      funext x; ring
    rw [heq]
    exact ih (hf h) (hg h)

lemma hasBoolDegLe_sum {m d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin m → Bool) → ZMod 2) (hF : ∀ i ∈ s, HasBoolDegLe d (F i)) :
    HasBoolDegLe d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasBoolDegLe_const (m := m) d 0
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact hasBoolDegLe_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma bitInner_xor_right {m : ℕ} (a x h : Fin m → Bool) :
    bitInner a (fun i => xor (x i) (h i)) = bitInner a x + bitInner a h := by
  unfold bitInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [boolToZ2_xor, mul_add]

lemma hasBoolDegLe_affine {m : ℕ} (a : Fin m → Bool) (b : ZMod 2) :
    HasBoolDegLe 1 (fun x => bitInner a x + b) := by
  intro h
  refine ⟨bitInner a h, fun x => ?_⟩
  dsimp only
  rw [bitInner_xor_right]
  have h1 : bitInner a x + bitInner a h + b + (bitInner a x + b) =
      (bitInner a x + bitInner a x) + (b + b) + bitInner a h := by ring
  rw [h1, z2_add_self, z2_add_self, zero_add, zero_add]

lemma hasBoolDegLe_mul_affine {m : ℕ} (a₁ a₂ : Fin m → Bool) (b₁ b₂ : ZMod 2) :
    HasBoolDegLe 2 (fun x => (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂)) := by
  intro h
  have heq : (fun x => (bitInner a₁ (fun i => xor (x i) (h i)) + b₁) *
        (bitInner a₂ (fun i => xor (x i) (h i)) + b₂) +
        (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂)) =
      fun x =>
        bitInner (fun i => (z2ToBool (bitInner a₂ h) && a₁ i) ^^ (z2ToBool (bitInner a₁ h) && a₂ i)) x +
        (bitInner a₁ h * bitInner a₂ h + bitInner a₁ h * b₂ + b₁ * bitInner a₂ h) := by
    funext x
    rw [bitInner_xor_right, bitInner_xor_right]
    have hlhs : (bitInner a₁ x + bitInner a₁ h + b₁) * (bitInner a₂ x + bitInner a₂ h + b₂) +
        (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂) =
        bitInner a₂ h * bitInner a₁ x + bitInner a₁ h * bitInner a₂ x +
        (bitInner a₁ h * bitInner a₂ h + bitInner a₁ h * b₂ + b₁ * bitInner a₂ h) := by
      have hdup : (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂) +
          (bitInner a₁ x + b₁) * (bitInner a₂ x + b₂) = 0 := z2_add_self _
      linear_combination hdup
    rw [hlhs]
    congr 1
    unfold bitInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boolToZ2_xor, boolToZ2_and, boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
    ring
  rw [heq]
  exact hasBoolDegLe_affine _ _

/-- Exact characterization of degree-`≤ 1` Boolean functions: affine functions `⟨a, x⟩ + b`. -/
theorem hasBoolDegLe_one_iff {m : ℕ} (f : (Fin m → Bool) → ZMod 2) :
    HasBoolDegLe 1 f ↔ ∃ (a : Fin m → Bool) (b : ZMod 2), ∀ x, f x = bitInner a x + b := by
  constructor
  · intro hf
    let z0 : Fin m → Bool := fun _ => false
    let b : ZMod 2 := f z0
    let e : Fin m → (Fin m → Bool) := fun i j => decide (j = i)
    let a : Fin m → Bool := fun i => z2ToBool (f (e i) + b)
    refine ⟨a, b, ?_⟩
    have hstep : ∀ (x : Fin m → Bool) (i : Fin m),
        f (fun j => xor (x j) (e i j)) + f x = boolToZ2 (a i) := fun x i => by
      obtain ⟨c, hc⟩ := hf (e i)
      have h1 := hc x
      have h2 := hc z0
      dsimp only at h1 h2
      have hz : (fun j => xor (z0 j) (e i j)) = e i := by
        funext j; simp [z0]
      rw [hz] at h2
      rw [h1, ← h2]
      simp [a, b, boolToZ2_z2ToBool]
    have hind : ∀ S : Finset (Fin m),
        f (fun j => decide (j ∈ S)) = (∑ i ∈ S, boolToZ2 (a i)) + b := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp [z0, b]
      | @insert k S hk ih =>
        have hxor : (fun j => decide (j ∈ insert k S)) =
            (fun j => xor (decide (j ∈ S)) (e k j)) := by
          funext j
          by_cases hjk : j = k
          · subst hjk; simp [e, hk]
          · simp [e, hjk]
        rw [hxor]
        have hs := hstep (fun j => decide (j ∈ S)) k
        rw [Finset.sum_insert hk]
        have hself : f (fun j => decide (j ∈ S)) + f (fun j => decide (j ∈ S)) = 0 := z2_add_self _
        linear_combination hs + ih - hself
    intro x
    let S : Finset (Fin m) := Finset.univ.filter (fun i => x i = true)
    have hx_eq : x = (fun j => decide (j ∈ S)) := by
      funext j; simp [S]
    rw [hx_eq, hind S]
    congr 1
    unfold bitInner
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i = true)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i => ¬ x i = true),
        boolToZ2 (a i) * boolToZ2 (decide (i ∈ S))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hni : i ∉ S := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [S, hi]
      simp [hni, boolToZ2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS : i ∈ S := hi
    simp [hiS, boolToZ2]
  · rintro ⟨a, b, hab⟩
    have hf : f = fun x => bitInner a x + b := funext hab
    rw [hf]
    exact hasBoolDegLe_affine a b

/-! ### 3.1 Dyadic Block Split (`x = 2^r v + u`) & Exact Block-Difference Degree Drop -/

/-- Concatenate high `k` bits `v` and low `r` bits `u` into `Fin (k + r) → Bool`, representing
`2^r * bitDecode v + bitDecode u`. -/
def joinBits {k r : ℕ} (v : Fin k → Bool) (u : Fin r → Bool) : Fin (k + r) → Bool :=
  fun i =>
    if h : i.val < r then u ⟨i.val, h⟩
    else v ⟨i.val - r, by have := i.isLt; omega⟩

/-- Bijection between `(Fin k → Bool) × (Fin r → Bool)` and `Fin (k + r) → Bool`. -/
def joinBitsEquiv (k r : ℕ) : (Fin k → Bool) × (Fin r → Bool) ≃ (Fin (k + r) → Bool) where
  toFun p := joinBits p.1 p.2
  invFun x := (fun i => x ⟨i.val + r, by omega⟩, fun j => x ⟨j.val, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp [joinBits]
      have h : ¬ (i.val + r < r) := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by dsimp; omega))
    · dsimp [joinBits]
      simp [j.isLt]
  right_inv x := by
    ext i
    dsimp [joinBits]
    by_cases h : i.val < r
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))

lemma joinBits_xor {k r : ℕ} (v hv : Fin k → Bool) (u hu : Fin r → Bool) :
    joinBits (fun i => xor (v i) (hv i)) (fun j => xor (u j) (hu j)) =
      fun i => xor (joinBits v u i) (joinBits hv hu i) := by
  funext i
  dsimp [joinBits]
  split_ifs <;> rfl

lemma bitDecode_joinBits {k r : ℕ} (v : Fin k → Bool) (u : Fin r → Bool) :
    bitDecode (joinBits v u) = 2 ^ r * bitDecode v + bitDecode u := by
  unfold bitDecode
  let e : Fin r ⊕ Fin k ≃ Fin (k + r) :=
    { toFun := fun s => match s with
        | Sum.inl j => ⟨j.val, by omega⟩
        | Sum.inr i => ⟨i.val + r, by omega⟩
      invFun := fun l =>
        if h : l.val < r then Sum.inl ⟨l.val, h⟩
        else Sum.inr ⟨l.val - r, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl j => simp [j.isLt]
        | inr i =>
          have h : ¬ (i.val + r < r) := by omega
          simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun l => by
        by_cases h : l.val < r
        · simp [h]
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun s => if joinBits v u (e s) then 2 ^ (e s).val else 0)
      (fun l => if joinBits v u l then 2 ^ l.val else 0) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ (i.val + r < r) := by omega
    have hsub : i.val + r - r = i.val := by omega
    simp only [e, Equiv.coe_fn_mk, joinBits, hnot, ↓reduceDIte, hsub]
    cases v i
    · simp
    · simp only [↓reduceIte, pow_add, mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [e, joinBits, j.isLt]

/-- **Block-Difference Degree Drop (Arbitrary Degree `d`):**
If `q` has degree `≤ d + 1` on `k + r` bits, then for EVERY fixed low-block pair `(u, u')`,
`v ↦ q(v, u) + q(v, u')` has degree `≤ d` on `k` bits! -/
theorem hasBoolDegLe_block_diff {k r d : ℕ} {q : (Fin (k + r) → Bool) → ZMod 2}
    (hq : HasBoolDegLe (d + 1) q) (u u' : Fin r → Bool) :
    HasBoolDegLe d (fun v : Fin k → Bool => q (joinBits v u) + q (joinBits v u')) := by
  have hrestrict : ∀ (d : ℕ) (g : (Fin (k + r) → Bool) → ZMod 2),
      HasBoolDegLe d g → HasBoolDegLe d (fun v : Fin k → Bool => g (joinBits v u')) := by
    intro d
    induction d with
    | zero =>
      intro g ⟨c, hc⟩
      exact ⟨c, fun v => hc (joinBits v u')⟩
    | succ d ih =>
      intro g hg hv
      have hsub := ih (fun x => g (fun i => xor (x i) (joinBits hv (fun _ => false) i)) + g x)
        (hg (joinBits hv (fun _ => false)))
      have heq : (fun v : Fin k → Bool =>
          g (joinBits (fun i => xor (v i) (hv i)) u') + g (joinBits v u')) =
          (fun v : Fin k → Bool =>
            g (fun i => xor (joinBits v u' i) (joinBits hv (fun _ => false) i)) +
              g (joinBits v u')) := by
        funext v
        have hxor := joinBits_xor v hv u' (fun _ => false)
        simp only [Bool.xor_false] at hxor
        rw [hxor]
      rw [heq]
      exact hsub
  let h : Fin (k + r) → Bool := joinBits (fun _ => false) (fun j => xor (u' j) (u j))
  have hdiff := hrestrict d _ (hq h)
  have heq : (fun v : Fin k → Bool => q (joinBits v u) + q (joinBits v u')) =
      (fun v : Fin k → Bool => q (fun i => xor (joinBits v u' i) (h i)) + q (joinBits v u')) := by
    funext v
    have hxor : (fun i => xor (joinBits v u' i) (h i)) = joinBits v u := by
      dsimp only [h]
      rw [← joinBits_xor]
      congr 1
      · funext i; simp
      · funext j; cases u' j <;> cases u j <;> decide
    rw [hxor]
  rw [heq]
  exact hdiff

/-! ### 3.2 Unified Affine Shifted-Product Weil + Riesz–Lyapunov Engine -/

/-- **Unified Affine Shifted-Cubic Product Correlation Bound (`d = 1` Base Case):**
For ANY odd prime `p ≥ 3`, ANY `k ≥ 1` with `2^k < p`, ANY nonzero scaling `a_scale : ZMod p`,
ANY nonempty shift set `T : Finset (ZMod p)` whose product `P_T = ∏_{s ∈ T} H(X + s)` is monic
of degree `3 * T.card` and not a square, ANY affine Boolean function `q` (`HasBoolDegLe 1 q`),
and ANY prime-modulus `L¹` bound `L1_bound` on `walshRieszSum`:
`(2^k)⁻¹ |∑_v (∏_{s ∈ T} χ₂(H(a_scale * v + s))) (-1)^{q(v)}| ≤ 3 |T| √p · L1_bound · (2^k)⁻¹`. -/
theorem affine_shifted_cubic_prod_corr_le
    {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (a_c b_c a_scale : ZMod p) (ha_scale : a_scale ≠ 0)
    (T : Finset (ZMod p))
    (hP_mon : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).Monic)
    (hP_deg : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).natDegree = 3 * T.card)
    (hP_nsq : ¬ IsSquare (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s))
    {L1_bound : ℝ}
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin k → Bool) → ZMod 2) (hq : HasBoolDegLe 1 q) :
    ((2 ^ k : ℕ) : ℝ)⁻¹ *
      |∑ v : Fin k → Bool,
        (∏ s ∈ T, (quadraticChar (ZMod p)
          ((a_scale * (bitDecode v : ZMod p) + s) ^ 3 +
            a_c * (a_scale * (bitDecode v : ZMod p) + s) + b_c) : ℝ)) *
        z2SignR (q v)| ≤
      ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  obtain ⟨mask, c₀, hq_aff⟩ := (hasBoolDegLe_one_iff q).mp hq
  let P : (ZMod p)[X] := ∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s
  have hprod_eval : ∀ z : ZMod p,
      (∏ s ∈ T, (quadraticChar (ZMod p) ((z + s) ^ 3 + a_c * (z + s) + b_c) : ℝ)) =
      (quadraticChar (ZMod p) (P.eval z) : ℝ) := fun z => by
    have h1 : P.eval z = ∏ s ∈ T, ((z + s) ^ 3 + a_c * (z + s) + b_c) := by
      dsimp only [P]
      rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [shiftedWeierstrassPoly]
    rw [h1, map_prod]
    push_cast; rfl
  have hsign : ∀ v : Fin k → Bool, z2SignR (q v) = z2SignR c₀ * z2SignR (bitInner mask v) :=
    fun v => by rw [hq_aff v, z2SignR_add, mul_comm]
  have habs_pull :
      |∑ v : Fin k → Bool,
        (∏ s ∈ T, (quadraticChar (ZMod p)
          ((a_scale * (bitDecode v : ZMod p) + s) ^ 3 +
            a_c * (a_scale * (bitDecode v : ZMod p) + s) + b_c) : ℝ)) *
        z2SignR (q v)| =
      ‖∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
        (z2SignR (bitInner mask v) : ℂ)‖ := by
    simp_rw [hprod_eval, hsign]
    have hfac : (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℝ) *
          (z2SignR c₀ * z2SignR (bitInner mask v))) =
        z2SignR c₀ * ∑ v : Fin k → Bool,
          (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℝ) *
            z2SignR (bitInner mask v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hfac, abs_mul, abs_z2SignR, one_mul]
    rw [show (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
          (z2SignR (bitInner mask v) : ℂ)) =
        ((∑ v : Fin k → Bool,
          (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℝ) *
            z2SignR (bitInner mask v) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
  -- Fourier completion over ZMod p:
  have hfourier :
      (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
          (z2SignR (bitInner mask v) : ℂ)) =
      ((p : ℂ)⁻¹) * ∑ ξ : ZMod p,
        (∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
          (ZMod.stdAddChar (ξ * y) : ℂ)) *
        (∑ v : Fin k → Bool, (z2SignR (bitInner mask v) : ℂ) *
          (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    have hinner_id : ∀ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) =
        ((p : ℂ)⁻¹) * ∑ ξ : ZMod p, ∑ y : ZMod p,
          (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            (ZMod.stdAddChar (ξ * y) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ) := fun v => by
      rw [Finset.sum_comm]
      have hsum_y : ∀ y : ZMod p,
          (∑ ξ : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            (ZMod.stdAddChar (ξ * y) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) =
          (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            if y - (bitDecode v : ZMod p) = 0 then (p : ℂ) else 0 := fun y => by
        have hcomb : ∀ ξ : ZMod p,
            (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ) *
              (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ) =
            (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar ((y - (bitDecode v : ZMod p)) * ξ) : ℂ) := fun ξ => by
          rw [mul_assoc]
          congr 1
          rw [← AddChar.map_add_eq_mul]
          congr 1; ring
        simp_rw [hcomb, ← Finset.mul_sum, sum_stdAddChar_mul]
      simp_rw [hsum_y]
      rw [Finset.sum_eq_single (bitDecode v : ZMod p)]
      · simp only [sub_self, ↓reduceIte]
        field_simp [hp0]
      · intro y _ hne
        have hsub : y - (bitDecode v : ZMod p) ≠ 0 := sub_ne_zero.mpr hne
        simp [hsub]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    conv_lhs =>
      arg 2; ext v
      rw [hinner_id v]
    have hpull : ∀ v : Fin k → Bool,
        ((p : ℂ)⁻¹ * ∑ ξ : ZMod p, ∑ y : ZMod p,
          (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
            (ZMod.stdAddChar (ξ * y) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) *
          (z2SignR (bitInner mask v) : ℂ) =
        (p : ℂ)⁻¹ * ∑ ξ : ZMod p,
          (∑ y : ZMod p,
            (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ)) *
          ((z2SignR (bitInner mask v) : ℂ) *
            (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) := fun v => by
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hpull]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.mul_sum]
  -- Bound the Weil factor for every `ξ : ZMod p` by `(3 * T.card) * √p`!
  have hweil : ∀ ξ : ZMod p,
      ‖∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
        (ZMod.stdAddChar (ξ * y) : ℂ)‖ ≤ ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) := fun ξ => by
    have hchg : (∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
          (ZMod.stdAddChar (ξ * y) : ℂ)) =
        ∑ z : ZMod p, (quadraticChar (ZMod p) (P.eval z) : ℂ) *
          (ZMod.stdAddChar ((ξ * a_scale⁻¹) * z) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ a_scale ha_scale) _ _ fun y => ?_
      simp only [Equiv.mulLeft₀_apply]
      congr 2
      rw [mul_assoc, inv_mul_cancel_left₀ ha_scale]
    rw [hchg]
    have hw := norm_sum_quadraticChar_eval_mul_stdAddChar_le hp3 hP_mon hP_nsq (ξ * a_scale⁻¹)
    rw [hP_deg] at hw
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    split_ifs
    · exact_mod_cast Nat.sub_le (3 * T.card) 1
    · exact le_rfl
  -- Identify the Walsh factor with `walshRieszSum mask ((-ξ).val / p)`!
  have hwalsh : ∀ ξ : ZMod p,
      (∑ v : Fin k → Bool, (z2SignR (bitInner mask v) : ℂ) *
        (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ)) =
      walshRieszSum mask (((-ξ).val : ℝ) / (p : ℝ)) := fun ξ => by
    unfold walshRieszSum
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    have hmul : (bitDecode v : ℝ) * (((-ξ).val : ℝ) / (p : ℝ)) =
        (((((-ξ).val * bitDecode v : ℕ) : ℝ) / (p : ℝ))) := by push_cast; ring
    rw [hmul, eCircle_nat_eq_stdAddChar]
    congr 1
    simp
  -- Combine via triangle inequality and `hL1`!
  have hnorm_le :
      ‖∑ v : Fin k → Bool,
        (quadraticChar (ZMod p) (P.eval (a_scale * (bitDecode v : ZMod p))) : ℂ) *
          (z2SignR (bitInner mask v) : ℂ)‖ ≤
      ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound := by
    rw [hfourier, norm_mul, norm_inv, Complex.norm_natCast]
    calc ((p : ℝ)⁻¹) *
          ‖∑ ξ : ZMod p,
            (∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ)) *
            (∑ v : Fin k → Bool, (z2SignR (bitInner mask v) : ℂ) *
              (ZMod.stdAddChar ((-ξ) * (bitDecode v : ZMod p)) : ℂ))‖
        ≤ ((p : ℝ)⁻¹) * ∑ ξ : ZMod p,
            ‖∑ y : ZMod p, (quadraticChar (ZMod p) (P.eval (a_scale * y)) : ℂ) *
              (ZMod.stdAddChar (ξ * y) : ℂ)‖ *
            ‖walshRieszSum mask (((-ξ).val : ℝ) / (p : ℝ))‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => by
            rw [norm_mul, hwalsh ξ])
      _ ≤ ((p : ℝ)⁻¹) * ∑ ξ : ZMod p,
            (((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ)) *
              ‖walshRieszSum mask (((-ξ).val : ℝ) / (p : ℝ))‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (hweil ξ) (norm_nonneg _)
      _ = (((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ)) *
            (((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖) := by
          rw [← Finset.mul_sum, mul_left_comm]
          congr 2
          let eNeg : ZMod p ≃ Fin p :=
            { toFun := fun ξ => ⟨(-ξ).val, (-ξ).val_lt⟩
              invFun := fun t => -((t.val : ℕ) : ZMod p)
              left_inv := fun ξ => by simp
              right_inv := fun t => Fin.ext (by simp [ZMod.val_natCast_of_lt t.isLt]) }
          exact Fintype.sum_equiv eNeg _ _ (fun _ => rfl)
      _ ≤ ((3 * T.card : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound :=
          mul_le_mul_of_nonneg_left (hL1 mask) (by positivity)
  rw [habs_pull]
  have h1 := mul_le_mul_of_nonneg_right hnorm_le (by positivity : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)⁻¹)
  linarith

/-! ### 3.3 One-Step Block-Squaring Cauchy–Schwarz Reduction & Universal Deg-2 / Deg-3 / Deg-`d` Theorems -/

/-- **One-Step Block-Squaring Cauchy–Schwarz Lemma:**
Splitting `x = (v, u) ∈ {0,1}^k × {0,1}^r`, squaring the average correlation separates the
`2^r` diagonal pairs (`≤ 2^{-r}`) from the off-diagonal pairs (`u ≠ u'`, bounded by `ε_off`). -/
theorem block_squaring_step {k r : ℕ}
    (F : (Fin (k + r) → Bool) → ℝ) (hF : ∀ x, |F x| ≤ 1)
    (q : (Fin (k + r) → Bool) → ZMod 2)
    {ε_off : ℝ} (hε : 0 ≤ ε_off)
    (hoff : ∀ u u' : Fin r → Bool, u ≠ u' →
      ((2 ^ k : ℕ) : ℝ)⁻¹ *
        |∑ v : Fin k → Bool,
          F (joinBits v u) * F (joinBits v u') *
            z2SignR (q (joinBits v u) + q (joinBits v u'))| ≤ ε_off) :
    (((2 ^ (k + r) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r : ℕ) : ℝ)⁻¹ + ε_off := by
  have hsplit : (∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)) =
      ∑ v : Fin k → Bool, ∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u)) := by
    rw [← Fintype.sum_equiv (joinBitsEquiv k r)
      (fun p => F (joinBits p.1 p.2) * z2SignR (q (joinBits p.1 p.2)))
      (fun x => F x * z2SignR (q x)) (fun _ => rfl), Fintype.sum_prod_type]
  have hcs : (∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)) ^ 2 ≤
      ((2 ^ k : ℕ) : ℝ) * ∑ v : Fin k → Bool,
        (∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u))) ^ 2 := by
    rw [hsplit]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun v : Fin k → Bool =>
        ∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u)))
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h
  have hexpand :
      (∑ v : Fin k → Bool,
        (∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u))) ^ 2) =
      ∑ u : Fin r → Bool, ∑ u' : Fin r → Bool, ∑ v : Fin k → Bool,
        F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u')) := by
    have h1 : ∀ v : Fin k → Bool,
        (∑ u : Fin r → Bool, F (joinBits v u) * z2SignR (q (joinBits v u))) ^ 2 =
        ∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
          F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u')) :=
      fun v => by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [z2SignR_add]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hbound_pairs :
      (∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
        ∑ v : Fin k → Bool,
          F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u'))) ≤
      ((2 ^ r : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) +
        ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ε_off) := by
    have hpt : ∀ u u' : Fin r → Bool,
        (∑ v : Fin k → Bool,
          F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u'))) ≤
        (if u = u' then ((2 ^ k : ℕ) : ℝ) else 0) + ((2 ^ k : ℕ) : ℝ) * ε_off := fun u u' => by
      by_cases hu : u = u'
      · subst hu
        simp only [↓reduceIte]
        have hdiag : (∑ v : Fin k → Bool,
            F (joinBits v u) * F (joinBits v u) * z2SignR (q (joinBits v u) + q (joinBits v u))) ≤
            ((2 ^ k : ℕ) : ℝ) := by
          calc (∑ v : Fin k → Bool,
                F (joinBits v u) * F (joinBits v u) * z2SignR (q (joinBits v u) + q (joinBits v u)))
              ≤ ∑ _v : Fin k → Bool, (1 : ℝ) := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [z2_add_self, z2SignR_zero, mul_one, ← sq]
                have hfv := hF (joinBits v u)
                rw [← sq_abs]
                nlinarith [abs_nonneg (F (joinBits v u))]
            _ = ((2 ^ k : ℕ) : ℝ) := by
                simp [Fintype.card_fin, Fintype.card_bool]
        have hnn : 0 ≤ ((2 ^ k : ℕ) : ℝ) * ε_off := by positivity
        linarith
      · simp only [hu, ↓reduceIte, zero_add]
        have ho := hoff u u' hu
        have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have habs : |∑ v : Fin k → Bool,
            F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u'))| ≤
            ((2 ^ k : ℕ) : ℝ) * ε_off := by
          have := mul_le_mul_of_nonneg_left ho hpos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
        exact (le_abs_self _).trans habs
    calc (∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
            ∑ v : Fin k → Bool,
              F (joinBits v u) * F (joinBits v u') * z2SignR (q (joinBits v u) + q (joinBits v u')))
        ≤ ∑ u : Fin r → Bool, ∑ u' : Fin r → Bool,
            ((if u = u' then ((2 ^ k : ℕ) : ℝ) else 0) + ((2 ^ k : ℕ) : ℝ) * ε_off) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => hpt u u'
      _ = ((2 ^ r : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) +
            ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ε_off) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  have h2kr : ((2 ^ (k + r) : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) := by
    rw [pow_add, Nat.cast_mul]
  have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_pow, sq_abs]
  calc (((2 ^ (k + r) : ℕ) : ℝ)⁻¹) ^ 2 * (∑ x : Fin (k + r) → Bool, F x * z2SignR (q x)) ^ 2
      ≤ (((2 ^ (k + r) : ℕ) : ℝ)⁻¹) ^ 2 *
          (((2 ^ k : ℕ) : ℝ) *
            (((2 ^ r : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) +
              ((2 ^ r : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) * (((2 ^ k : ℕ) : ℝ) * ε_off))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hcs.trans (by rw [hexpand]; exact mul_le_mul_of_nonneg_left hbound_pairs (by positivity))
    _ = ((2 ^ r : ℕ) : ℝ)⁻¹ + ε_off := by
        rw [h2kr]; field_simp [h2k_ne, h2r_ne]

lemma abs_quadraticChar_le_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |(quadraticChar (ZMod p) x : ℝ)| ≤ 1 := by
  rw [quadraticChar_apply]
  unfold quadraticCharFun
  split_ifs <;> norm_num

lemma abs_prod_le_one {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) : |∏ i ∈ S, f i| ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have h2 : |∏ i ∈ s, f i| ≤ 1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

/-- **[A3.1b] Universal Block-Squaring Degree-2 Boolean Correlation Theorem (`p ≥ 5`, ALL `a, b`):**
Holds for EVERY prime `p ≥ 5`, EVERY short Weierstrass cubic `X³ + a X + b` (ZERO global
shift-smoothness hypothesis needed!), EVERY `k, r` with `2^r ≤ p`, and EVERY
degree-`≤ 2` Boolean polynomial `q`:
`(|E_x[χ₂(H(x)) (-1)^{q(x)}]|)² ≤ 2^{-r} + 6 √p · L1_bound · 2^{-k}`! -/
theorem deg2_block_squaring_corr_le
    {p k r : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hrp : 2 ^ r ≤ p)
    (a_c b_c : ZMod p)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + r) → Bool) → ZMod 2) (hq : HasBoolDegLe 2 q) :
    (((2 ^ (k + r) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + r) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r : ℕ) : ℝ)⁻¹ + 6 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹ := by
  have hp3 : 3 ≤ p := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have h2r_ne : ((2 ^ r : ℕ) : ZMod p) ≠ 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero r h2_ne
  refine block_squaring_step
    (F := fun x : Fin (k + r) → Bool =>
      (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ))
    (fun x => abs_quadraticChar_le_one _)
    q (by positivity) ?_
  intro u u' hne
  have hu_ne_zmod : (bitDecode u : ZMod p) ≠ (bitDecode u' : ZMod p) := by
    intro heq
    have hlt1 : bitDecode u < p := lt_of_lt_of_le (bitDecode_lt u) hrp
    have hlt2 : bitDecode u' < p := lt_of_lt_of_le (bitDecode_lt u') hrp
    have hnat : bitDecode u = bitDecode u' := by
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact hne (bitDecode_injective r hnat)
  let c : ZMod p := (bitDecode u' : ZMod p) - (bitDecode u : ZMod p)
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hu_ne_zmod.symm
  let T : Finset (ZMod p) := {(bitDecode u : ZMod p), (bitDecode u' : ZMod p)}
  have hT_card : T.card = 2 := Finset.card_pair hu_ne_zmod
  have hPT_eq : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s) =
      shiftedWeierstrassPoly a_c b_c (bitDecode u : ZMod p) *
        shiftedWeierstrassPoly a_c b_c (bitDecode u' : ZMod p) := by
    dsimp only [T]
    rw [Finset.prod_pair hu_ne_zmod]
  -- Reduce `shiftedWeierstrassPoly u * shiftedWeierstrassPoly u'` to `0` and `c` via `X ↦ X + u`!
  obtain ⟨h0c_mon, h0c_deg, h0c_nsq⟩ := weierstrass_cubic_shift_not_isSquare hp5 a_c b_c hc_ne
  have hcomp : ∀ s : ZMod p,
      (shiftedWeierstrassPoly a_c b_c s).comp (Polynomial.X + Polynomial.C (bitDecode u : ZMod p)) =
        shiftedWeierstrassPoly a_c b_c (s + (bitDecode u : ZMod p)) := fun s => by
    unfold shiftedWeierstrassPoly
    simp [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.C_comp]
    ring
  have hP_comp : (shiftedWeierstrassPoly a_c b_c 0 * shiftedWeierstrassPoly a_c b_c c).comp
      (Polynomial.X + Polynomial.C (bitDecode u : ZMod p)) =
      ∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s := by
    rw [Polynomial.mul_comp, hcomp 0, hcomp c, zero_add, hPT_eq]
    have hcu : c + (bitDecode u : ZMod p) = (bitDecode u' : ZMod p) := by dsimp [c]; ring
    rw [hcu]
  have hP_mon : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).Monic := by
    rw [hPT_eq]
    exact (shiftedWeierstrassPoly_monic_deg a_c b_c _).1.mul (shiftedWeierstrassPoly_monic_deg a_c b_c _).1
  have hP_deg : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).natDegree = 3 * T.card := by
    rw [hPT_eq, hT_card,
      (shiftedWeierstrassPoly_monic_deg a_c b_c _).1.natDegree_mul
        (shiftedWeierstrassPoly_monic_deg a_c b_c _).1,
      (shiftedWeierstrassPoly_monic_deg a_c b_c _).2,
      (shiftedWeierstrassPoly_monic_deg a_c b_c _).2]
  have hP_nsq : ¬ IsSquare (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s) := by
    rintro ⟨g, hg⟩
    apply h0c_nsq
    refine ⟨g.comp (Polynomial.X - Polynomial.C (bitDecode u : ZMod p)), ?_⟩
    have hinv : (∏ s ∈ T, shiftedWeierstrassPoly a_c b_c s).comp
        (Polynomial.X - Polynomial.C (bitDecode u : ZMod p)) =
        shiftedWeierstrassPoly a_c b_c 0 * shiftedWeierstrassPoly a_c b_c c := by
      rw [← hP_comp, Polynomial.comp_assoc]
      have hX : (Polynomial.X + Polynomial.C (bitDecode u : ZMod p)).comp
          (Polynomial.X - Polynomial.C (bitDecode u : ZMod p)) = Polynomial.X := by
        simp [Polynomial.add_comp, Polynomial.X_comp]
      rw [hX, Polynomial.comp_X]
    rw [← hinv, hg, Polynomial.mul_comp]
  have hq_aff : HasBoolDegLe 1 (fun v : Fin k → Bool => q (joinBits v u) + q (joinBits v u')) :=
    hasBoolDegLe_block_diff hq u u'
  have hbase := affine_shifted_cubic_prod_corr_le hp3 a_c b_c ((2 ^ r : ℕ) : ZMod p) h2r_ne
    T hP_mon hP_deg hP_nsq hL1 _ hq_aff
  have hsum_eq :
      (∑ v : Fin k → Bool,
        (quadraticChar (ZMod p)
          ((bitDecode (joinBits v u) : ZMod p) ^ 3 + a_c * (bitDecode (joinBits v u) : ZMod p) + b_c) : ℝ) *
        (quadraticChar (ZMod p)
          ((bitDecode (joinBits v u') : ZMod p) ^ 3 + a_c * (bitDecode (joinBits v u') : ZMod p) + b_c) : ℝ) *
        z2SignR (q (joinBits v u) + q (joinBits v u'))) =
      ∑ v : Fin k → Bool,
        (∏ s ∈ T, (quadraticChar (ZMod p)
          ((((2 ^ r : ℕ) : ZMod p) * (bitDecode v : ZMod p) + s) ^ 3 +
            a_c * (((2 ^ r : ℕ) : ZMod p) * (bitDecode v : ZMod p) + s) + b_c) : ℝ)) *
        z2SignR (q (joinBits v u) + q (joinBits v u')) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    dsimp only [T]
    rw [Finset.prod_pair hu_ne_zmod, bitDecode_joinBits, bitDecode_joinBits]
    simp only [Nat.cast_add, Nat.cast_mul]
  rw [hsum_eq]
  simpa [hT_card] using hbase

lemma iterBlockBound_nonneg {base : ℝ} (hb : 0 ≤ base) (rs : List ℕ) :
    0 ≤ iterBlockBound base rs := by
  cases rs with
  | nil => exact hb
  | cons _ _ => exact Real.sqrt_nonneg _

/-- **[A3.2 — GENERAL CONSTANT DEGREE `d`] Arbitrary-Degree Iterated Block-Squaring Correlation Theorem:**
On ANY globally shift-smooth cubic `X³ + a X + b` over `ZMod p` (including literal Bitcoin `secp256k1`
AND literal `NIST P-521`!), for ANY sequence of block widths `rs : List ℕ` (degree `d = rs.length + 1`),
ANY `k` with `2^k < p`, and ANY `R` with `2^(R + rs.sum) ≤ p` and shift set `S ⊆ [0, 2^R)`:
EVERY degree-`≤ rs.length + 1` Boolean polynomial `q` satisfies
`(|E_x[(∏_{s ∈ S} χ₂(H(2^R x + s))) (-1)^{q(x)}]|) ≤ iterBlockBound (3 |S| 2^{d-1} √p L1_bound / 2^k) rs`!
Zero shift collisions occur at any depth because dyadic blocks `[0, 2^R) + 2^R u` are pairwise disjoint in `[0, p)`! -/
theorem deg_d_block_squaring_corr_le
    {p k : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound) :
    ∀ (rs : List ℕ) (R : ℕ) (S : Finset ℕ),
      S.Nonempty → (∀ s ∈ S, s < 2 ^ R) → 2 ^ (R + rs.sum) ≤ p →
      ∀ (q : (Fin (k + rs.sum) → Bool) → ZMod 2), HasBoolDegLe (rs.length + 1) q →
        ((2 ^ (k + rs.sum) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin (k + rs.sum) → Bool,
            (∏ s ∈ S, (quadraticChar (ZMod p)
              ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
                a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
            z2SignR (q x)| ≤
          iterBlockBound
            (((3 * S.card * 2 ^ rs.length : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹)
            rs := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  intro rs
  induction rs with
  | nil =>
    intro R S hSne hSlt hRp q hq
    simp only [List.sum_nil, add_zero, List.length_nil, pow_zero, mul_one, iterBlockBound] at hRp hq ⊢
    let castZ : ℕ → ZMod p := fun s => (s : ZMod p)
    have hinj : Set.InjOn castZ (S : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 : s₁ < p := lt_of_lt_of_le (hSlt s₁ hs₁) hRp
      have h2 : s₂ < p := lt_of_lt_of_le (hSlt s₂ hs₂) hRp
      have hv := congrArg ZMod.val heq
      dsimp only [castZ] at hv
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    let T : Finset (ZMod p) := S.image castZ
    have hTne : T.Nonempty := hSne.image castZ
    have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
    obtain ⟨hP_mon, hP_deg, hP_nsq⟩ := shifted_cubic_finset_prod_not_isSquare hsmooth hTne
    have h2R_ne : ((2 ^ R : ℕ) : ZMod p) ≠ 0 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_ne_zero R h2_ne
    have hbase := affine_shifted_cubic_prod_corr_le hp3 a_c b_c ((2 ^ R : ℕ) : ZMod p) h2R_ne
      T hP_mon hP_deg hP_nsq hL1 q hq
    have hrew : ∀ x : Fin k → Bool,
        (∏ s ∈ S, (quadraticChar (ZMod p)
          ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
            a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) =
        ∏ s ∈ T, (quadraticChar (ZMod p)
          ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + s) ^ 3 +
            a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + s) + b_c) : ℝ) := fun x =>
      (Finset.prod_image (f := fun z : ZMod p =>
        (quadraticChar (ZMod p)
          ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + z) ^ 3 +
            a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + z) + b_c) : ℝ))
        (fun s₁ hs₁ s₂ hs₂ heq => hinj hs₁ hs₂ heq)).symm
    simp_rw [hrew]
    rw [hTcard] at hbase
    exact hbase
  | cons r rest ih =>
    intro R S hSne hSlt hRp q hq
    have hsum_eq : k + (r :: rest).sum = (k + rest.sum) + r := by
      simp [List.sum_cons]; omega
    let castFin : (Fin ((k + rest.sum) + r) → Bool) ≃ (Fin (k + (r :: rest).sum) → Bool) :=
      Equiv.arrowCongr (finCongr hsum_eq.symm) (Equiv.refl Bool)
    have hbit_cast : ∀ x : Fin ((k + rest.sum) + r) → Bool,
        bitDecode (castFin x) = bitDecode x := fun x => by
      unfold bitDecode
      refine Fintype.sum_equiv (finCongr hsum_eq) _ _ fun i => ?_
      rfl
    let q' : (Fin ((k + rest.sum) + r) → Bool) → ZMod 2 := fun x => q (castFin x)
    have hq' : HasBoolDegLe (rest.length + 1 + 1) q' := by
      have htrans : ∀ (d : ℕ) (f : (Fin (k + (r :: rest).sum) → Bool) → ZMod 2),
          HasBoolDegLe d f → HasBoolDegLe d (fun x => f (castFin x)) := by
        intro d
        induction d with
        | zero => intro f ⟨c, hc⟩; exact ⟨c, fun x => hc (castFin x)⟩
        | succ d ihd =>
          intro f hf h
          have heq : (fun x => f (castFin (fun i => xor (x i) (h i))) + f (castFin x)) =
              (fun x => f (fun j => xor (castFin x j) (castFin h j)) + f (castFin x)) := by
            funext x; congr 2
          rw [heq]
          exact ihd _ (hf (castFin h))
      exact htrans (rest.length + 1 + 1) q (by simpa [List.length_cons] using hq)
    let F : (Fin ((k + rest.sum) + r) → Bool) → ℝ := fun x =>
      ∏ s ∈ S, (quadraticChar (ZMod p)
        ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
          a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)
    have hF_le : ∀ x, |F x| ≤ 1 := fun x =>
      abs_prod_le_one S _ fun _ _ => abs_quadraticChar_le_one _
    let baseErr : ℝ :=
      ((3 * S.card * 2 ^ (r :: rest).length : ℕ) : ℝ) * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹
    have hbase_nn : 0 ≤ baseErr := by positivity
    have hstep := block_squaring_step F hF_le q' (iterBlockBound_nonneg hbase_nn rest) ?_
    · have hsum_cast :
          (∑ x : Fin (k + (r :: rest).sum) → Bool,
            (∏ s ∈ S, (quadraticChar (ZMod p)
              ((((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
                a_c * (((2 ^ R : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
            z2SignR (q x)) =
          ∑ x : Fin ((k + rest.sum) + r) → Bool, F x * z2SignR (q' x) := by
        refine (Fintype.sum_equiv castFin _ _ fun x => ?_).symm
        dsimp only [F, q']
        rw [hbit_cast x]
      rw [hsum_cast, hsum_eq]
      dsimp only [iterBlockBound]
      have hlhs_nn : 0 ≤ ((2 ^ ((k + rest.sum) + r) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin ((k + rest.sum) + r) → Bool, F x * z2SignR (q' x)| := by positivity
      exact Real.le_sqrt_of_sq_le hstep
    · intro u u' hne
      let S₁ : Finset ℕ := S.image (fun s => s + 2 ^ R * bitDecode u)
      let S₂ : Finset ℕ := S.image (fun s => s + 2 ^ R * bitDecode u')
      let S' : Finset ℕ := S₁ ∪ S₂
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        rcases Finset.mem_image.mp ha₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp ha₂ with ⟨s₂, hs₂, heq⟩
        have hlt1 : s₁ < 2 ^ R := hSlt s₁ hs₁
        have hlt2 : s₂ < 2 ^ R := hSlt s₂ hs₂
        have hdiv1 : (s₁ + 2 ^ R * bitDecode u) / 2 ^ R = bitDecode u := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt1, zero_add]
        have hdiv2 : (s₂ + 2 ^ R * bitDecode u') / 2 ^ R = bitDecode u' := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt2, zero_add]
        have hu_eq : bitDecode u = bitDecode u' := by rw [← hdiv1, ← heq, hdiv2]
        exact hne (bitDecode_injective r hu_eq)
      have hS'ne : S'.Nonempty := (hSne.image _).mono Finset.subset_union_left
      have hS'card : S'.card = 2 * S.card := by
        dsimp only [S', S₁, S₂]
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun a b h => by omega),
          Finset.card_image_of_injective _ (fun a b h => by omega)]
        omega
      have hS'lt : ∀ s' ∈ S', s' < 2 ^ (R + r) := by
        intro s' hs'
        rw [pow_add]
        rcases Finset.mem_union.mp hs' with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨s, hs, rfl⟩
          have hs_lt := hSlt s hs
          have hu_lt := bitDecode_lt u
          nlinarith
        · rcases Finset.mem_image.mp h2 with ⟨s, hs, rfl⟩
          have hs_lt := hSlt s hs
          have hu_lt := bitDecode_lt u'
          nlinarith
      have hR'p : 2 ^ ((R + r) + rest.sum) ≤ p := by
        have : (R + r) + rest.sum = R + (r :: rest).sum := by simp [List.sum_cons]; omega
        rwa [this]
      have hq_diff : HasBoolDegLe (rest.length + 1)
          (fun v : Fin (k + rest.sum) → Bool => q' (joinBits v u) + q' (joinBits v u')) :=
        hasBoolDegLe_block_diff hq' u u'
      have hih := ih (R + r) S' hS'ne hS'lt hR'p _ hq_diff
      have hprod_eq : ∀ v : Fin (k + rest.sum) → Bool,
          F (joinBits v u) * F (joinBits v u') =
          ∏ s' ∈ S', (quadraticChar (ZMod p)
            ((((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + (s' : ZMod p)) ^ 3 +
              a_c * (((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + (s' : ZMod p)) + b_c) : ℝ) := by
        intro v
        dsimp only [F, S']
        rw [Finset.prod_union hdisj]
        congr 1
        · dsimp only [S₁]
          rw [Finset.prod_image (fun a _ b _ h => by omega)]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [bitDecode_joinBits]
          have harg : ((2 ^ R : ℕ) : ZMod p) * ((2 ^ r * bitDecode v + bitDecode u : ℕ) : ZMod p) + (s : ZMod p) =
              ((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + ((s + 2 ^ R * bitDecode u : ℕ) : ZMod p) := by
            simp only [Nat.cast_add, Nat.cast_mul, pow_add]; ring
          rw [harg]
        · dsimp only [S₂]
          rw [Finset.prod_image (fun a _ b _ h => by omega)]
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [bitDecode_joinBits]
          have harg : ((2 ^ R : ℕ) : ZMod p) * ((2 ^ r * bitDecode v + bitDecode u' : ℕ) : ZMod p) + (s : ZMod p) =
              ((2 ^ (R + r) : ℕ) : ZMod p) * (bitDecode v : ZMod p) + ((s + 2 ^ R * bitDecode u' : ℕ) : ZMod p) := by
            simp only [Nat.cast_add, Nat.cast_mul, pow_add]; ring
          rw [harg]
      simp_rw [hprod_eq]
      have hcard_eq : 3 * S'.card * 2 ^ rest.length = 3 * S.card * 2 ^ (r :: rest).length := by
        rw [hS'card, List.length_cons, pow_succ]; ring
      simpa [baseErr, hcard_eq] using hih

/-- **[A3.2b] Explicit Degree-3 Two-Level Block-Squaring Correlation Theorem:**
Specialization of `deg_d_block_squaring_corr_le` to `rs = [r₁, r₂]` (`S = {0}`, `R = 0`):
on ANY globally shift-smooth cubic (`secp256k1` OR `NIST P-521`), for EVERY degree-`≤ 3` Boolean
polynomial `q` on `k + r₂ + r₁` bits (`2^k < p`, `2^{r₁ + r₂} ≤ p`):
`(|E_x[χ₂(H(x)) (-1)^{q(x)}]|)² ≤ 2^{-r₁} + √(2^{-r₂} + 12 √p · L1_bound · 2^{-k})`! -/
theorem deg3_block_squaring_corr_le
    {p k r₁ r₂ : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hrp : 2 ^ (r₁ + r₂) ≤ p)
    {a_c b_c : ZMod p} (hsmooth : GloballyShiftSmooth a_c b_c)
    {L1_bound : ℝ} (hL1_nn : 0 ≤ L1_bound)
    (hL1 : ∀ mask : Fin k → Bool,
      ((p : ℝ)⁻¹) * ∑ ξ : Fin p, ‖walshRieszSum mask ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1_bound)
    (q : (Fin (k + (r₁ + r₂)) → Bool) → ZMod 2) (hq : HasBoolDegLe 3 q) :
    (((2 ^ (k + (r₁ + r₂)) : ℕ) : ℝ)⁻¹ *
      |∑ x : Fin (k + (r₁ + r₂)) → Bool,
        (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
        z2SignR (q x)|) ^ 2 ≤
      ((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
        Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹) := by
  have hsum : ([r₁, r₂] : List ℕ).sum = r₁ + r₂ := by simp
  have hksum : k + ([r₁, r₂] : List ℕ).sum = k + (r₁ + r₂) := by rw [hsum]
  have h0 : 0 + ([r₁, r₂] : List ℕ).sum = r₁ + r₂ := by simp
  have h := deg_d_block_squaring_corr_le hp3 hsmooth hL1_nn hL1 [r₁, r₂] 0 {0}
    (Finset.singleton_nonempty 0) (fun s hs => by simp at hs; subst hs; norm_num)
    (by rwa [h0]) (fun x => q (x ∘ finCongr hksum.symm)) ?_
  · have hrew :
        (∑ x : Fin (k + ([r₁, r₂] : List ℕ).sum) → Bool,
          (∏ s ∈ ({0} : Finset ℕ), (quadraticChar (ZMod p)
            ((((2 ^ 0 : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) ^ 3 +
              a_c * (((2 ^ 0 : ℕ) : ZMod p) * (bitDecode x : ZMod p) + (s : ZMod p)) + b_c) : ℝ)) *
          z2SignR (q (x ∘ finCongr hksum.symm))) =
        ∑ x : Fin (k + (r₁ + r₂)) → Bool,
          (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
          z2SignR (q x) := by
      let eqv : (Fin (k + ([r₁, r₂] : List ℕ).sum) → Bool) ≃ (Fin (k + (r₁ + r₂)) → Bool) :=
        Equiv.arrowCongr (finCongr hksum) (Equiv.refl Bool)
      refine Fintype.sum_equiv eqv _ _ fun x => ?_
      have hbd : bitDecode (eqv x) = bitDecode x := by
        unfold bitDecode
        refine (Fintype.sum_equiv (finCongr hksum) _ _ fun i => ?_).symm
        rfl
      have hqx : eqv x = x ∘ finCongr hksum.symm := rfl
      rw [hbd, hqx]
      simp
    rw [hrew, hsum] at h
    dsimp only [iterBlockBound] at h
    have h12 : ((3 * ({0} : Finset ℕ).card * 2 ^ ([r₁, r₂] : List ℕ).length : ℕ) : ℝ) = 12 := by
      norm_num
    rw [h12] at h
    have hnn : 0 ≤ ((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
        Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹) := by
      positivity
    calc (((2 ^ (k + (r₁ + r₂)) : ℕ) : ℝ)⁻¹ *
          |∑ x : Fin (k + (r₁ + r₂)) → Bool,
            (quadraticChar (ZMod p) ((bitDecode x : ZMod p) ^ 3 + a_c * (bitDecode x : ZMod p) + b_c) : ℝ) *
            z2SignR (q x)|) ^ 2
        ≤ (Real.sqrt (((2 ^ r₁ : ℕ) : ℝ)⁻¹ +
            Real.sqrt (((2 ^ r₂ : ℕ) : ℝ)⁻¹ + 12 * Real.sqrt (p : ℝ) * L1_bound * ((2 ^ k : ℕ) : ℝ)⁻¹))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h 2
      _ = _ := Real.sq_sqrt hnn
  · have htrans : ∀ (d : ℕ) (f : (Fin (k + (r₁ + r₂)) → Bool) → ZMod 2),
        HasBoolDegLe d f → HasBoolDegLe d (fun x : Fin (k + ([r₁, r₂] : List ℕ).sum) → Bool =>
          f (x ∘ finCongr hksum.symm)) := by
      intro d
      induction d with
      | zero => intro f ⟨c, hc⟩; exact ⟨c, fun x => hc _⟩
      | succ d ihd =>
        intro f hf h
        exact ihd _ (hf (h ∘ finCongr hksum.symm))
    exact htrans 3 q hq


end BlockSquaring.Proofs
