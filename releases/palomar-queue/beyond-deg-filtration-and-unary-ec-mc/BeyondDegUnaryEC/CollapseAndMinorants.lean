module

public import Mathlib
public import BeyondDegUnaryEC.RieszLyapunovEngine

/-!
# Linear-Subspace Collapse, `MAJ ∘ XOR` Floor, Log-Free Minorants, & Smooth Cubic Shift Non-Squareness

Pure-Mathlib4 Section 3 engine (compiled under default recursion depth and default heartbeats):
1. Linear-subspace collapse for arbitrary-depth `MCCircuit m 1` (`mc_affine_subspace_collapse`),
   universal Walsh-flatness `MC` & `MAJ ∘ XOR` floors (`mc_lower_of_walsh_flat`,
   `maj_poly1_lower_of_walsh_flat`), and promise-domain weighted minorant `MC` criterion
   (`mc_lower_of_weighted_minorant`).
2. Log-free minorants: anti-aliased paired-sine `sin²` (`sineMask_eq_stdAddChar`,
   `sineMask_mul_lsb_eq_sin`, `sin_sq_le_sin_and_eCircle`), Taproot symmetric `cos²`
   (`taproot_cos_sq_minorant`), and arbitrary bit-`j` shifted-sine (`bit_j_shifted_sin_minorant`).
3. Universal smooth short Weierstrass cubic shift-product non-squareness for all primes `p ≥ 5`
   and all `c₁ ≠ c₂` (`smooth_cubic_shift_prod_not_isSquare`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BeyondDegUnaryEC.Riesz

open BeyondDegUnaryEC BeyondDegUnaryEC.BiasSharing

open scoped BigOperators Classical

/-! ## Section 3: Affine-Subspace Collapse, `MAJ ∘ XOR`, Minorants, & Smooth-Cubic Non-Squareness (`A1.3`) -/

section Section3CollapseAndMinorants



/-- An `MCCircuit m 1` agrees with a Boolean target on a promise set `P ⊆ (Fin m → Bool)`. -/
def ComputesOnPromise {m : ℕ} (C : MCCircuit m 1) (P : Finset (Fin m → Bool))
    (target : (Fin m → Bool) → Bool) : Prop :=
  ∀ x ∈ P, C.eval x ⟨0, Nat.zero_lt_one⟩ = target x

/-- Equivalence between `Fin m → Bool` and the `𝔽₂`-vector space `Fin m → ZMod 2`. -/
def boolToVec {m : ℕ} (x : Fin m → Bool) : Fin m → ZMod 2 := fun i => boolToZ2 (x i)


lemma boolToVec_vecToBool {m : ℕ} (v : Fin m → ZMod 2) : boolToVec (vecToBool v) = v := by
  funext i; simp [boolToVec, vecToBool]

lemma vecToBool_boolToVec {m : ℕ} (x : Fin m → Bool) : vecToBool (boolToVec x) = x := by
  funext i; simp [boolToVec, vecToBool]

lemma bitInner_eq_dot {m : ℕ} (a x : Fin m → Bool) :
    bitInner a x = ∑ i : Fin m, boolToVec a i * boolToVec x i := rfl

lemma bitInner_vecToBool_add {m : ℕ} (u v : Fin m → ZMod 2) (x : Fin m → Bool) :
    bitInner (vecToBool (u + v)) x = bitInner (vecToBool u) x + bitInner (vecToBool v) x := by
  unfold bitInner vecToBool
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, boolToZ2_z2ToBool, add_mul]

lemma bitInner_zero_left {m : ℕ} (x : Fin m → Bool) :
    bitInner (fun _ => false) x = 0 := by
  simp [bitInner, boolToZ2]

/-- Every degree-`≤ 1` Boolean function is affine `⟨a, x⟩ + b`. -/
lemma hasBoolDegLe_one_iff_affine {m : ℕ} (f : (Fin m → Bool) → ZMod 2) :
    HasBoolDegLe 1 f ↔ ∃ (a : Fin m → Bool) (b : ZMod 2), ∀ x, f x = bitInner a x + b := by
  constructor
  · intro hf
    have hconst : ∀ h : Fin m → Bool, ∃ c : ZMod 2, ∀ x, f (fun i => xor (x i) (h i)) + f x = c :=
      fun h => hf h
    let e : Fin m → (Fin m → Bool) := fun j i => decide (i = j)
    let a : Fin m → Bool := fun j => z2ToBool (f (e j) + f (fun _ => false))
    let b : ZMod 2 := f (fun _ => false)
    refine ⟨a, b, fun x => ?_⟩
    have hlin : ∀ h x : Fin m → Bool,
        f (fun i => xor (x i) (h i)) = f x + (f h + b) := by
      intro h x
      rcases hconst h with ⟨c, hc⟩
      have hx := hc x
      have h0 := hc (fun _ => false)
      have h0' : f h + b = c := by simpa [b] using h0
      have hx' : f (fun i => xor (x i) (h i)) + f x = f h + b := hx.trans h0'.symm
      calc f (fun i => xor (x i) (h i))
          = (f (fun i => xor (x i) (h i)) + f x) + f x := by
              rw [add_assoc, z2_add_self, add_zero]
        _ = (f h + b) + f x := by rw [hx']
        _ = f x + (f h + b) := add_comm _ _
    have hstep : ∀ (S : Finset (Fin m)),
        f (fun i => decide (i ∈ S)) = (∑ j ∈ S, boolToZ2 (a j)) + b := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [b]
      | insert j s hjs ih =>
        have hxor : (fun i : Fin m => decide (i ∈ insert j s)) =
            fun i => xor (decide (i ∈ s)) (e j i) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp [e, hjs]
          · simp [e, hij]
        rw [hxor, hlin (e j), ih, Finset.sum_insert hjs]
        have ha : boolToZ2 (a j) = f (e j) + b := by simp [a, b]
        rw [ha]; ring
    let Sx : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => x i = true)
    have hx_eq : x = fun i => decide (i ∈ Sx) := by
      funext i; by_cases h : x i = true
      · simp [Sx, h]
      · have hf' : x i = false := Bool.eq_false_iff.mpr h
        simp [Sx, hf']
    have hbi : bitInner a x = ∑ j ∈ Sx, boolToZ2 (a j) := by
      unfold bitInner
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => x i = true)]
      have h1 : (∑ i ∈ Sx, boolToZ2 (a i) * boolToZ2 (x i)) = ∑ i ∈ Sx, boolToZ2 (a i) :=
        Finset.sum_congr rfl fun i hi => by
          have := (Finset.mem_filter.mp hi).2; simp [this, boolToZ2]
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ x i = true),
          boolToZ2 (a i) * boolToZ2 (x i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2; simp [this, boolToZ2]
      rw [show Finset.univ.filter (fun i : Fin m => x i = true) = Sx from rfl, h1, h2, add_zero]
    rw [hbi, ← hstep Sx, ← hx_eq]
  · rintro ⟨a, b, hEq⟩ h
    refine ⟨bitInner a h, fun x => ?_⟩
    dsimp only
    rw [hEq, hEq]
    have hadd : bitInner a (fun i => xor (x i) (h i)) = bitInner a x + bitInner a h := by
      unfold bitInner
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [boolToZ2_xor, mul_add]
    rw [hadd]
    calc (bitInner a x + bitInner a h + b) + (bitInner a x + b)
        = bitInner a h + (bitInner a x + bitInner a x) + (b + b) := by ring
      _ = bitInner a h := by simp [z2_add_self]

/-- Subspace-orthogonal indicator identity: for any `K ≤ (Fin m → ZMod 2)`,
`(|K|)⁻¹ ∑_{w ∈ K} (-1)^{⟨w, x⟩}` is `1` if `∀ w ∈ K, ⟨w, x⟩ = 0` and `0` otherwise. -/
lemma linearSubspace_indicator {m : ℕ} (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (x : Fin m → Bool) :
    ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x) =
      if ∀ w ∈ K, bitInner (vecToBool w) x = 0 then 1 else 0 := by
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  by_cases hx : ∀ w ∈ K, bitInner (vecToBool w) x = 0
  · rw [ite_eq_left hx]
    have h1 : ∀ w : K, z2SignR (bitInner (vecToBool w.1) x) = 1 := fun w => by
      rw [hx w.1 w.2, z2SignR_zero]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hKpos.ne'
  · rw [ite_eq_right hx]
    push Not at hx
    rcases hx with ⟨w₀, hw₀, hne⟩
    have hw₀_one : bitInner (vecToBool w₀) x = 1 := by
      rcases z2_eq_zero_or_one (bitInner (vecToBool w₀) x) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    set S : ℝ := ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
    have hneg : S = -S := by
      let e : K ≃ K :=
        { toFun := fun w => ⟨w.1 + w₀, K.add_mem w.2 hw₀⟩
          invFun := fun w => ⟨w.1 + w₀, K.add_mem w.2 hw₀⟩
          left_inv := fun w => by
            ext i; simp only [Pi.add_apply]
            rw [add_assoc, z2_add_self, add_zero]
          right_inv := fun w => by
            ext i; simp only [Pi.add_apply]
            rw [add_assoc, z2_add_self, add_zero] }
      have hshift : S = ∑ w : K, z2SignR (bitInner (vecToBool (w.1 + w₀)) x) :=
        Fintype.sum_equiv e (fun w => z2SignR (bitInner (vecToBool w.1) x))
          (fun w => z2SignR (bitInner (vecToBool (w.1 + w₀)) x))
          (fun w => by
            have hinv : (e w).1 + w₀ = w.1 := by
              funext i; change (w.1 i + w₀ i) + w₀ i = w.1 i
              rw [add_assoc, z2_add_self, add_zero]
            rw [hinv])
      have hterm : ∀ w : K, z2SignR (bitInner (vecToBool (w.1 + w₀)) x) =
          -z2SignR (bitInner (vecToBool w.1) x) := fun w => by
        rw [bitInner_vecToBool_add, hw₀_one, z2SignR_add, z2SignR_one]; ring
      conv_lhs => rw [hshift]
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib]
    have hS0 : S = 0 := by linarith
    simp [S, hS0]

/-- Straight-line `MCProgram` wire-level collapse: for any `P : MCProgram m k`, there is an
`𝔽₂`-subspace `K ≤ (Fin m → ZMod 2)` of `finrank K ≤ k` such that on `K^⊥ = {x : ∀ w ∈ K, ⟨w, x⟩ = 0}`,
EVERY wire of `P` agrees with a single affine function `⟨u_j, x⟩ + c_j`. -/
lemma mcProgram_linearSubspace_collapse {m : ℕ} :
    ∀ {k : ℕ} (P : MCProgram m k),
      ∃ (K : Submodule (ZMod 2) (Fin m → ZMod 2))
        (u : Fin (m + k) → (Fin m → Bool)) (c : Fin (m + k) → ZMod 2),
        Module.finrank (ZMod 2) K ≤ k ∧
        ∀ (x : Fin m → Bool), (∀ w ∈ K, bitInner (vecToBool w) x = 0) →
          ∀ j : Fin (m + k), boolToZ2 (P.evalWires x j) = bitInner (u j) x + c j
  | 0, .nil => by
    refine ⟨⊥, fun j i => decide (i.val = j.val), fun _ => 0, by simp, ?_⟩
    intro x _ j
    simp only [MCProgram.evalWires, add_zero]
    unfold bitInner
    rw [Finset.sum_eq_single (Fin.cast (Nat.add_zero m) j)]
    · simp [boolToZ2]
    · intro i _ hne
      have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
      simp [hval, boolToZ2]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | k + 1, .snoc prev gate => by
    obtain ⟨K, u, c, hdim, hagree⟩ := mcProgram_linearSubspace_collapse prev
    -- Expand `gate.left` and `gate.right` as affine functions on `K^⊥`!
    let evalAffVec : MCAffine (m + k) → (Fin m → ZMod 2) := fun L =>
      ∑ i : Fin (m + k), boolToZ2 (L.mask i) • boolToVec (u i)
    let evalAffConst : MCAffine (m + k) → ZMod 2 := fun L =>
      boolToZ2 L.const + ∑ i : Fin (m + k), boolToZ2 (L.mask i) * c i
    have haff_eval : ∀ (L : MCAffine (m + k)) (x : Fin m → Bool),
        (∀ w ∈ K, bitInner (vecToBool w) x = 0) →
        boolToZ2 (L.eval (prev.evalWires x)) =
          bitInner (vecToBool (evalAffVec L)) x + evalAffConst L := by
      intro L x hx
      rw [mcAffine_eval_z2]
      have hterm : ∀ i : Fin (m + k),
          boolToZ2 (L.mask i) * boolToZ2 (prev.evalWires x i) =
          boolToZ2 (L.mask i) * bitInner (u i) x + boolToZ2 (L.mask i) * c i := fun i => by
        rw [hagree x hx i, mul_add]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hdot : ∑ i : Fin (m + k), boolToZ2 (L.mask i) * bitInner (u i) x =
          bitInner (vecToBool (evalAffVec L)) x := by
        unfold bitInner vecToBool evalAffVec
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          boolToZ2_z2ToBool, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [boolToVec]; ring
      rw [hdot]; dsimp only [evalAffConst]; ring
    set vL : Fin m → ZMod 2 := evalAffVec gate.left
    set cL : ZMod 2 := evalAffConst gate.left
    set vR : Fin m → ZMod 2 := evalAffVec gate.right
    set cR : ZMod 2 := evalAffConst gate.right
    set K' : Submodule (ZMod 2) (Fin m → ZMod 2) := K ⊔ Submodule.span (ZMod 2) {vL}
    have hdim' : Module.finrank (ZMod 2) K' ≤ k + 1 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span (ZMod 2) {vL})
      have hsp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {vL}) ≤ 1 := by
        by_cases hv : vL = 0
        · rw [hv, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton hv]
      dsimp only [K']
      omega
    let u_new : Fin m → Bool := vecToBool (cL • vR)
    let c_new : ZMod 2 := cL * cR
    let u' : Fin (m + (k + 1)) → (Fin m → Bool) := Fin.snoc u u_new
    let c' : Fin (m + (k + 1)) → ZMod 2 := Fin.snoc c c_new
    refine ⟨K', u', c', hdim', ?_⟩
    intro x hx' j
    have hx : ∀ w ∈ K, bitInner (vecToBool w) x = 0 :=
      fun w hw => hx' w (Submodule.mem_sup_left hw)
    have hvL0 : bitInner (vecToBool vL) x = 0 :=
      hx' vL (Submodule.mem_sup_right (Submodule.subset_span rfl))
    refine Fin.lastCases ?_ ?_ j
    · simp only [u', c', Fin.snoc_last, MCProgram.evalWires,
        boolToZ2_and]
      rw [haff_eval gate.left x hx, haff_eval gate.right x hx, hvL0, zero_add]
      change cL * (bitInner (vecToBool vR) x + cR) = bitInner u_new x + c_new
      have hu_new : bitInner u_new x = cL * bitInner (vecToBool vR) x := by
        unfold u_new bitInner vecToBool
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, boolToZ2_z2ToBool]
        ring
      rw [hu_new, mul_add]
    · intro i
      simp only [u', c', Fin.snoc_castSucc, MCProgram.evalWires]
      exact hagree x hx i

/-- **[A1.3a]** Schnorr / Boyar–Peralta–Pochuev Affine-Subspace Collapse for EVERY arbitrary-depth
`MCCircuit m 1`: there exists a linear subspace `K ≤ (Fin m → ZMod 2)` of dimension `cV ≤ C.mcSize`
and an affine function `⟨a, x⟩ + b` such that `C` agrees with `⟨a, x⟩ + b` on `K^⊥` (size `2^{m - cV}`). -/
theorem mc_affine_subspace_collapse {m : ℕ} (C : MCCircuit m 1) :
    ∃ (K : Submodule (ZMod 2) (Fin m → ZMod 2))
      (a : Fin m → Bool) (b : ZMod 2),
      Module.finrank (ZMod 2) K ≤ C.mcSize ∧
      Fintype.card K = 2 ^ (Module.finrank (ZMod 2) K) ∧
      ∀ (x : Fin m → Bool), (∀ w ∈ K, bitInner (vecToBool w) x = 0) →
        boolToZ2 (C.eval x ⟨0, Nat.zero_lt_one⟩) = bitInner a x + b := by
  obtain ⟨K, u, c, hdim, hagree⟩ := mcProgram_linearSubspace_collapse C.prog
  let L := C.outputs ⟨0, Nat.zero_lt_one⟩
  let aVec : Fin m → ZMod 2 := ∑ i : Fin (m + C.mcSize), boolToZ2 (L.mask i) • boolToVec (u i)
  let b : ZMod 2 := boolToZ2 L.const + ∑ i : Fin (m + C.mcSize), boolToZ2 (L.mask i) * c i
  have hcard : Fintype.card K = 2 ^ (Module.finrank (ZMod 2) K) := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card] at h1
    exact h1
  refine ⟨K, vecToBool aVec, b, hdim, hcard, ?_⟩
  intro x hx
  unfold MCCircuit.eval
  change boolToZ2 (L.eval (C.prog.evalWires x)) = _
  rw [mcAffine_eval_z2]
  have hterm : ∀ i : Fin (m + C.mcSize),
      boolToZ2 (L.mask i) * boolToZ2 (C.prog.evalWires x i) =
      boolToZ2 (L.mask i) * bitInner (u i) x + boolToZ2 (L.mask i) * c i := fun i => by
    rw [hagree x hx i, mul_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdot : ∑ i : Fin (m + C.mcSize), boolToZ2 (L.mask i) * bitInner (u i) x =
      bitInner (vecToBool aVec) x := by
    unfold bitInner vecToBool aVec
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      boolToZ2_z2ToBool, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [boolToVec]; ring
  rw [hdot]; dsimp only [b]; ring

/-- Universal `MC` lower bound from uniform Walsh flatness on total `±1` targets:
if `∀ a, |∑ x, target x * (-1)^{⟨a, x⟩}| ≤ B`, then `2^m ≤ 2^{C.mcSize} * B`. -/
theorem mc_lower_of_walsh_flat {m : ℕ} {target : (Fin m → Bool) → ℝ} {B : ℝ}
    (hpm : ∀ x, target x = 1 ∨ target x = -1)
    (hflat : ∀ a : Fin m → Bool, |∑ x : Fin m → Bool, target x * z2SignR (bitInner a x)| ≤ B)
    (C : MCCircuit m 1)
    (hC : ∀ x : Fin m → Bool, z2SignR (boolToZ2 (C.eval x ⟨0, Nat.zero_lt_one⟩)) = target x) :
    (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * B := by
  obtain ⟨K, a, b, hdim, hcard, hagree⟩ := mc_affine_subspace_collapse C
  set cV : ℕ := Module.finrank (ZMod 2) K
  let indV : (Fin m → Bool) → ℝ := fun x =>
    ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
  have hind : ∀ x, indV x = if ∀ w ∈ K, bitInner (vecToBool w) x = 0 then 1 else 0 :=
    linearSubspace_indicator K
  -- Step 1: `∑ x, indV x * target x * (-1)^{⟨a, x⟩ + b} = ∑ x, indV x = 2^m / 2^cV`.
  have hsum_ind : ∑ x : Fin m → Bool, indV x = (2 ^ m : ℝ) / (2 ^ cV : ℝ) := by
    have h1 : ∑ x : Fin m → Bool, indV x =
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, ∑ x : Fin m → Bool, z2SignR (bitInner (vecToBool w.1) x) := by
      dsimp only [indV]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h1, hcard]
    have hw_eval : ∀ w : K, ∑ x : Fin m → Bool, z2SignR (bitInner (vecToBool w.1) x) =
        if w = 0 then (2 ^ m : ℝ) else 0 := by
      intro w
      by_cases hw0 : w = 0
      · rw [ite_eq_left hw0, hw0]
        have hzero : vecToBool (0 : Fin m → ZMod 2) = fun _ => false := by
          funext i; simp [vecToBool, z2ToBool]
        change ∑ x : Fin m → Bool, z2SignR (bitInner (vecToBool (0 : Fin m → ZMod 2)) x) = _
        rw [hzero]
        simp [bitInner_zero_left, z2SignR_zero, Fintype.card_pi]
      · rw [ite_eq_right hw0]
        have hne : ∃ i : Fin m, w.1 i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hw0 (Subtype.ext (funext hall))
        rcases hne with ⟨i₀, hi₀⟩
        have hi₀1 : w.1 i₀ = 1 := by
          rcases z2_eq_zero_or_one (w.1 i₀) with h0 | h1
          · exact absurd h0 hi₀
          · exact h1
        let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
          { toFun := fun x i => if i = i₀ then !x i else x i
            invFun := fun x i => if i = i₀ then !x i else x i
            left_inv := fun x => by funext i; by_cases h : i = i₀ <;> simp [h]
            right_inv := fun x => by funext i; by_cases h : i = i₀ <;> simp [h] }
        set S : ℝ := ∑ x : Fin m → Bool, z2SignR (bitInner (vecToBool w.1) x)
        have hshift : S = ∑ x : Fin m → Bool, z2SignR (bitInner (vecToBool w.1) (flip x)) :=
          Fintype.sum_equiv flip (fun x => z2SignR (bitInner (vecToBool w.1) x))
            (fun x => z2SignR (bitInner (vecToBool w.1) (flip x)))
            (fun x => congrArg (fun z => z2SignR (bitInner (vecToBool w.1) z)) (flip.left_inv x).symm)
        have hneg_term : ∀ x : Fin m → Bool,
            z2SignR (bitInner (vecToBool w.1) (flip x)) = -z2SignR (bitInner (vecToBool w.1) x) := by
          intro x
          have hbit : bitInner (vecToBool w.1) (flip x) = bitInner (vecToBool w.1) x + 1 := by
            unfold bitInner vecToBool
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hrest : ∑ i ∈ Finset.univ.erase i₀,
                boolToZ2 (z2ToBool (w.1 i)) * boolToZ2 (flip x i) =
                ∑ i ∈ Finset.univ.erase i₀, boolToZ2 (z2ToBool (w.1 i)) * boolToZ2 (x i) :=
              Finset.sum_congr rfl fun i hi => by
                have hne' : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                simp [flip, hne']
            rw [hrest]
            have hflip0 : flip x i₀ = !x i₀ := by simp [flip]
            rw [hflip0, boolToZ2_z2ToBool, hi₀1, one_mul,
              boolToZ2_not]
            ring
          rw [hbit, z2SignR_add, z2SignR_one]; ring
        have hneg : S = -S := by
          conv_lhs => rw [hshift]
          simp_rw [hneg_term]
          rw [Finset.sum_neg_distrib]
        linarith
    simp_rw [hw_eval]
    rw [Finset.sum_ite_eq' Finset.univ (0 : K), ite_eq_left (Finset.mem_univ _)]
    push_cast; ring
  have hagree_sum : ∑ x : Fin m → Bool, indV x * target x * z2SignR (bitInner a x + b) =
      ∑ x : Fin m → Bool, indV x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hind x]
    split_ifs with hx
    · have hc := hC x
      rw [hagree x hx] at hc
      have hsq : target x * target x = 1 := by rcases hpm x with h | h <;> simp [h]
      rw [one_mul, ← hc]
      rcases hpm x with h | h <;> rw [hc] at * <;> simp [h]
    · simp
  -- Step 2: Upper bound via triangle inequality over `w ∈ K`.
  have hupper : |∑ x : Fin m → Bool, indV x * target x * z2SignR (bitInner a x + b)| ≤ B := by
    have hexpand : ∑ x : Fin m → Bool, indV x * target x * z2SignR (bitInner a x + b) =
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * z2SignR b *
          ∑ w : K, ∑ x : Fin m → Bool, target x * z2SignR (bitInner (vecToBool (w.1 + boolToVec a)) x) := by
      dsimp only [indV]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [bitInner_vecToBool_add, vecToBool_boolToVec, z2SignR_add, z2SignR_add]
      ring
    rw [hexpand, abs_mul, abs_mul, abs_z2SignR, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹)]
    have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
    calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * |∑ w : K, _|
        ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, |∑ x : Fin m → Bool,
            target x * z2SignR (bitInner (vecToBool (w.1 + boolToVec a)) x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hflat _) (by positivity)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  have hmain : (2 ^ m : ℝ) / (2 ^ cV : ℝ) ≤ B := by
    rw [← hsum_ind, ← hagree_sum]
    exact (le_abs_self _).trans hupper
  have h2cV : (0 : ℝ) < 2 ^ cV := by positivity
  have h1 : (2 ^ m : ℝ) ≤ (2 ^ cV : ℝ) * B := by
    have := (div_le_iff₀ h2cV).mp hmain
    linarith
  have hBnn : 0 ≤ B := (abs_nonneg _).trans (hflat (fun _ => false))
  have hpow_le : (2 ^ cV : ℝ) ≤ (2 ^ C.mcSize : ℝ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdim
  exact h1.trans (mul_le_mul_of_nonneg_right hpow_le hBnn)

/-- Universal weighted-minorant `MC` lower bound on arbitrary index set `S_idx` with map
`proj : ι → (Fin m → Bool)`. Powers Taproot symmetric ECDLP, BIP-340 `lift_x`, and `k ↦ x_j(kG)`
simultaneously with zero duplication! -/
theorem mc_lower_of_weighted_minorant {m : ℕ} {ι : Type*} (S_idx : Finset ι)
    (proj : ι → (Fin m → Bool)) (C : MCCircuit m 1)
    (W_agree W_minor : ι → ℝ) (DC_coeff E_agree E_minor : ℝ)
    (hE_nn : 0 ≤ E_agree + E_minor)
    (hmin_pt : ∀ i ∈ S_idx, W_minor i ≤ z2SignR (boolToZ2 (C.eval (proj i) ⟨0, Nat.zero_lt_one⟩)) * W_agree i)
    (hagree_ub : ∀ u : Fin m → Bool, |∑ i ∈ S_idx, z2SignR (bitInner u (proj i)) * W_agree i| ≤ E_agree)
    (hminor_lb : ∀ (K : Submodule (ZMod 2) (Fin m → ZMod 2)),
      let indV : (Fin m → Bool) → ℝ := fun x =>
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
      DC_coeff * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - E_minor ≤
        ∑ i ∈ S_idx, indV (proj i) * W_minor i) :
    DC_coeff * (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (E_agree + E_minor) := by
  obtain ⟨K, a, b, hdim, hcard, hagree⟩ := mc_affine_subspace_collapse C
  set cV : ℕ := Module.finrank (ZMod 2) K
  let indV : (Fin m → Bool) → ℝ := fun x =>
    ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
  have hind : ∀ x, indV x = if ∀ w ∈ K, bitInner (vecToBool w) x = 0 then 1 else 0 :=
    linearSubspace_indicator K
  have hind_nn : ∀ x, 0 ≤ indV x := fun x => by rw [hind x]; split_ifs <;> norm_num
  have hlb := hminor_lb K
  have hpt_step : ∑ i ∈ S_idx, indV (proj i) * W_minor i ≤
      ∑ i ∈ S_idx, indV (proj i) * (z2SignR (bitInner a (proj i) + b) * W_agree i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := mul_le_mul_of_nonneg_left (hmin_pt i hi) (hind_nn (proj i))
    refine h1.trans_eq ?_
    rw [hind (proj i)]
    split_ifs with hx
    · rw [hagree (proj i) hx]
    · simp
  have hub_step : |∑ i ∈ S_idx, indV (proj i) * (z2SignR (bitInner a (proj i) + b) * W_agree i)| ≤ E_agree := by
    have hexpand : ∑ i ∈ S_idx, indV (proj i) * (z2SignR (bitInner a (proj i) + b) * W_agree i) =
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * z2SignR b *
          ∑ w : K, ∑ i ∈ S_idx, z2SignR (bitInner (vecToBool (w.1 + boolToVec a)) (proj i)) * W_agree i := by
      dsimp only [indV]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [bitInner_vecToBool_add, vecToBool_boolToVec, z2SignR_add, z2SignR_add]
      ring
    rw [hexpand, abs_mul, abs_mul, abs_z2SignR, mul_one,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹)]
    have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
    calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * |∑ w : K, _|
        ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, |∑ i ∈ S_idx,
            z2SignR (bitInner (vecToBool (w.1 + boolToVec a)) (proj i)) * W_agree i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K, E_agree :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hagree_ub _) (by positivity)
      _ = E_agree := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  have hcomb : DC_coeff * (2 ^ m : ℝ) / (2 ^ cV : ℝ) ≤ E_agree + E_minor := by
    have h2 := (le_abs_self _).trans hub_step
    linarith
  have h2cV : (0 : ℝ) < 2 ^ cV := by positivity
  have h1 : DC_coeff * (2 ^ m : ℝ) ≤ (2 ^ cV : ℝ) * (E_agree + E_minor) := by
    have := (div_le_iff₀ h2cV).mp hcomb
    linarith
  have hpow_le : (2 ^ cV : ℝ) ≤ (2 ^ C.mcSize : ℝ) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdim
  exact h1.trans (mul_le_mul_of_nonneg_right hpow_le hE_nn)

/-- Universal `MAJ_s ∘ Poly_1` (`MAJ ∘ XOR`) lower bound from uniform Walsh flatness:
`2^m ≤ s * B`. -/
theorem maj_poly1_lower_of_walsh_flat {m s : ℕ} {target : (Fin m → Bool) → ℝ} {B : ℝ}
    (hpm : ∀ x, target x = 1 ∨ target x = -1)
    (hflat : ∀ a : Fin m → Bool, |∑ x : Fin m → Bool, target x * z2SignR (bitInner a x)| ≤ B)
    (hmaj : ComputedByMajOfPolyDeg 1 s target) :
    (2 ^ m : ℝ) ≤ (s : ℝ) * B := by
  rcases hmaj with ⟨polys, hdeg, hsign⟩
  have hpt : ∀ x : Fin m → Bool, 1 ≤ target x * ∑ i : Fin s, z2SignR (polys i x) := by
    intro x
    have hne : target x ≠ 0 := by rcases hpm x with h | h <;> simp [h]
    have hpos := hsign x hne
    -- The value is an integer!
    let zInt : ℤ := (if target x = 1 then 1 else -1) *
      ∑ i : Fin s, (if polys i x = 0 then (1 : ℤ) else -1)
    have hz_eq : (zInt : ℝ) = target x * ∑ i : Fin s, z2SignR (polys i x) := by
      dsimp only [zInt]
      push_cast
      congr 1
      rcases hpm x with h | h
      · simp [h]
      · rw [h]; norm_num
    rw [← hz_eq] at hpos ⊢
    have hposZ : (0 : ℤ) < zInt := by exact_mod_cast hpos
    exact_mod_cast (by omega : (1 : ℤ) ≤ zInt)
  have hsum_ge : (2 ^ m : ℝ) ≤ ∑ i : Fin s, ∑ x : Fin m → Bool, target x * z2SignR (polys i x) := by
    have h1 : (2 ^ m : ℝ) = ∑ _x : Fin m → Bool, (1 : ℝ) := by
      simp [Fintype.card_pi]
    rw [h1]
    calc ∑ _x : Fin m → Bool, (1 : ℝ)
        ≤ ∑ x : Fin m → Bool, target x * ∑ i : Fin s, z2SignR (polys i x) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = ∑ x : Fin m → Bool, ∑ i : Fin s, target x * z2SignR (polys i x) :=
          Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin s, ∑ x : Fin m → Bool, target x * z2SignR (polys i x) := Finset.sum_comm
  have hterm : ∀ i : Fin s, ∑ x : Fin m → Bool, target x * z2SignR (polys i x) ≤ B := by
    intro i
    obtain ⟨a, b, hab⟩ := (hasBoolDegLe_one_iff_affine (polys i)).mp (hdeg i)
    have hrew : ∑ x : Fin m → Bool, target x * z2SignR (polys i x) =
        z2SignR b * ∑ x : Fin m → Bool, target x * z2SignR (bitInner a x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hab x, z2SignR_add]; ring
    rw [hrew]
    calc z2SignR b * ∑ x : Fin m → Bool, target x * z2SignR (bitInner a x)
        ≤ |z2SignR b * ∑ x : Fin m → Bool, target x * z2SignR (bitInner a x)| := le_abs_self _
      _ = |∑ x : Fin m → Bool, target x * z2SignR (bitInner a x)| := by
          rw [abs_mul, abs_z2SignR, one_mul]
      _ ≤ B := hflat a
  calc (2 ^ m : ℝ)
      ≤ ∑ i : Fin s, ∑ x : Fin m → Bool, target x * z2SignR (polys i x) := hsum_ge
    _ ≤ ∑ _i : Fin s, B := Finset.sum_le_sum fun i _ => hterm i
    _ = (s : ℝ) * B := by simp [Finset.sum_const]

/-! ### Elementary Minorants: Paired-Sine `sin²`, Symmetric Cosine `cos²`, & Bit-`j` Shifted-Sine -/



lemma halfFreq_ne_zero {q : ℕ} (hq3 : 3 ≤ q) : halfFreq q ≠ 0 := by
  unfold halfFreq
  intro h0
  have hdvd : q ∣ (q - 1) / 2 := (ZMod.natCast_eq_zero_iff ((q - 1) / 2) q).mp h0
  have hpos : 0 < (q - 1) / 2 := by omega
  have hle : q ≤ (q - 1) / 2 := Nat.le_of_dvd hpos hdvd
  omega

lemma neg_halfFreq_ne_zero {q : ℕ} (hq3 : 3 ≤ q) : -(halfFreq q) ≠ 0 :=
  neg_ne_zero.mpr (halfFreq_ne_zero hq3)

/-- Exact 2-mode Fourier decomposition of `sineMask q` (`L¹ = 1`, zero DC mode!). -/
theorem sineMask_eq_stdAddChar {q : ℕ} [NeZero q] (t : ZMod q) :
    ((sineMask q t : ℝ) : ℂ) =
      (Complex.I / 2) * (ZMod.stdAddChar (halfFreq q * t) : ℂ) +
      (-(Complex.I / 2)) * (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) := by
  set hq : ℕ := (q - 1) / 2
  set θ : ℝ := 2 * Real.pi * (hq : ℝ) * (t.val : ℝ) / (q : ℝ)
  have hpos : (ZMod.stdAddChar (halfFreq q * t) : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have hnat : halfFreq q * t = (((hq * t.val : ℕ) : ℤ) : ZMod q) := by
      unfold halfFreq; change (hq : ZMod q) * t = _; rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hnat, ← eCircle_div_eq_stdAddChar]
    unfold eCircle; congr 1; dsimp [θ]
    push_cast; ring
  have hneg : (ZMod.stdAddChar (-(halfFreq q) * t) : ℂ) = Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I) := by
    have hnat : -(halfFreq q) * t = ((-((hq * t.val : ℕ) : ℤ) : ℤ) : ZMod q) := by
      unfold halfFreq; change -(hq : ZMod q) * t = _
      rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]; ring
    rw [hnat, ← eCircle_div_eq_stdAddChar]
    unfold eCircle; congr 1; dsimp [θ]
    push_cast; ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold sineMask; change ((-(Real.sin θ) : ℝ) : ℂ) = _
  rw [Complex.ofReal_neg]
  linear_combination (-(Real.sin θ : ℂ)) * Complex.I_sq

/-- Exact sign alignment of `sineMask q t` with `(-1)^{t.val % 2}` for odd `q ≥ 3`. -/
theorem sineMask_mul_lsb_eq_sin {q : ℕ} [NeZero q] (hodd : Odd q) (t : ZMod q) :
    sineMask q t * (if t.val % 2 = 0 then (1 : ℝ) else -1) =
      Real.sin (Real.pi * (t.val : ℝ) / (q : ℝ)) := by
  rcases hodd with ⟨m, rfl⟩
  have hhalf : (2 * m + 1 - 1) / 2 = m := by omega
  unfold sineMask
  rw [hhalf]
  have hqne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hangle : 2 * Real.pi * (m : ℝ) * (t.val : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
      (t.val : ℝ) * Real.pi - Real.pi * (t.val : ℝ) / ((2 * m + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [hangle, show (t.val : ℝ) * Real.pi - Real.pi * (t.val : ℝ) / ((2 * m + 1 : ℕ) : ℝ) =
      -(Real.pi * (t.val : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) + (t.val : ℕ) * Real.pi by ring,
    Real.sin_add_nat_mul_pi, Real.sin_neg]
  rcases Nat.even_or_odd t.val with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm : t.val % 2 = 0 := by omega
    rw [ite_eq_left hm, mul_one, hr, show r + r = 2 * r by ring, pow_mul]
    norm_num
  · have hm : t.val % 2 ≠ 0 := by omega
    rw [ite_eq_right hm, hr, pow_succ, pow_mul]
    norm_num

/-- **[A1.3b]** Paired-sine `sin²` minorant and exact 3-mode Fourier identity:
for `1 ≤ t < q`, `sin²(π t / q) ≤ sin(π t / q)` and
`sin²(π t / q) = 1/2 - (1/4) e(t/q) - (1/4) e(-t/q)`. -/
theorem sin_sq_le_sin_and_eCircle {q t : ℕ} (ht : 1 ≤ t) (htq : t < q) :
    (Real.sin (Real.pi * (t : ℝ) / (q : ℝ))) ^ 2 ≤ Real.sin (Real.pi * (t : ℝ) / (q : ℝ)) ∧
    0 ≤ Real.sin (Real.pi * (t : ℝ) / (q : ℝ)) ∧
    (((Real.sin (Real.pi * (t : ℝ) / (q : ℝ))) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) - (1 / 4 : ℂ) * eCircle ((t : ℝ) / (q : ℝ)) -
        (1 / 4 : ℂ) * eCircle (-(t : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hlt : (t : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast htq)
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (t : ℝ) / (q : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [mul_div_assoc]; nlinarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi * (t : ℝ) / (q : ℝ)) ≤ 1 := Real.sin_le_one _
  refine ⟨by nlinarith, hsin_nn, ?_⟩
  set θ : ℝ := Real.pi * (t : ℝ) / (q : ℝ)
  have he1 : eCircle ((t : ℝ) / (q : ℝ)) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
  have he2 : eCircle (-(t : ℝ) / (q : ℝ)) = Complex.exp ((-(2 * θ) : ℝ) * Complex.I) := by
    unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
  rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
    linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ]
  have hcos2C : ((Real.cos (2 * θ) : ℝ) : ℂ) = 1 - 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
    rw [hcos2]; push_cast; ring
  rw [hcos2C]
  push_cast; ring

/-- Symmetric cosine `cos²` minorant for Taproot symmetric ECDLP (`1_{n/4 < k < 3n/4}`):
for every `n ≥ 5`, `k ∈ [1, n - 1]`,
`(-cos(2π k / n)) * (if n < 4 * k ∧ 4 * k < 3 * n then 1 else -1) = |cos(2π k / n)| ≥ cos²(2π k / n)`
and `cos²(2π k / n) = 1/2 + (1/4) e(2k/n) + (1/4) e(-2k/n)`. -/
theorem taproot_cos_sq_minorant {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 ≤
      (-Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) *
        (if n < 4 * k ∧ 4 * k < 3 * n then (1 : ℝ) else -1) ∧
    ((-Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) =
      -(1 / 2 : ℂ) * eCircle ((k : ℝ) / (n : ℝ)) - (1 / 2 : ℂ) * eCircle (-(k : ℝ) / (n : ℝ)) ∧
    (((Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) + (1 / 4 : ℂ) * eCircle ((2 * (k : ℝ)) / (n : ℝ)) +
        (1 / 4 : ℂ) * eCircle (-(2 * (k : ℝ)) / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hmatch : (-Real.cos θ) * (if n < 4 * k ∧ 4 * k < 3 * n then (1 : ℝ) else -1) = |Real.cos θ| := by
    by_cases hmid : n < 4 * k ∧ 4 * k < 3 * n
    · rw [ite_eq_left hmid, mul_one]
      have hlo : Real.pi / 2 < θ := by
        dsimp [θ]; rw [div_lt_div_iff₀ (by norm_num) hnpos]
        have : (n : ℝ) < 4 * (k : ℝ) := by exact_mod_cast hmid.1
        nlinarith [Real.pi_pos]
      have hhi : θ < 3 * Real.pi / 2 := by
        dsimp [θ]; rw [div_lt_div_iff₀ hnpos (by norm_num)]
        have : 4 * (k : ℝ) < 3 * (n : ℝ) := by exact_mod_cast hmid.2
        nlinarith [Real.pi_pos]
      have hcos_neg : Real.cos θ ≤ 0 := by
        have h1 : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
          conv_lhs => rw [show θ = (θ - Real.pi / 2) + Real.pi / 2 by ring]
          exact Real.cos_add_pi_div_two _
        rw [h1]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi / 2) (by linarith) (by linarith)
        linarith
      rw [abs_of_nonpos hcos_neg]
    · rw [ite_eq_right hmid]
      have hcos_nn : 0 ≤ Real.cos θ := by
        rcases le_or_gt (4 * k) n with h1 | h1
        · have hle : θ ≤ Real.pi / 2 := by
            dsimp [θ]; rw [div_le_div_iff₀ hnpos (by norm_num)]
            have : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
            nlinarith [Real.pi_pos]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, show 0 ≤ θ by positivity], hle⟩
        · have h2 : 3 * n ≤ 4 * k := by omega
          have hge : 3 * Real.pi / 2 ≤ θ := by
            dsimp [θ]; rw [div_le_div_iff₀ (by norm_num) hnpos]
            have : 3 * (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast h2
            nlinarith [Real.pi_pos]
          have hlt2 : θ ≤ 2 * Real.pi := by
            dsimp [θ]; rw [div_le_iff₀ hnpos]
            have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
            nlinarith [Real.pi_pos]
          rw [show θ = (θ - 2 * Real.pi) + 2 * Real.pi by ring, Real.cos_add_two_pi]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg hcos_nn]; ring
  have hsq_le : (Real.cos θ) ^ 2 ≤ |Real.cos θ| := by
    have h1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have h0 : 0 ≤ |Real.cos θ| := abs_nonneg _
    rw [← sq_abs]
    nlinarith
  refine ⟨hmatch ▸ hsq_le, ?_, ?_⟩
  · have he1 : eCircle ((k : ℝ) / (n : ℝ)) = Complex.exp ((θ : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
    have he2 : eCircle (-(k : ℝ) / (n : ℝ)) = Complex.exp ((-(θ) : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
    rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    ring
  · have he1 : eCircle ((2 * (k : ℝ)) / (n : ℝ)) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
    have he2 : eCircle (-(2 * (k : ℝ)) / (n : ℝ)) = Complex.exp ((-(2 * θ) : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
    rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    have hcos2 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
    have hcos2C : ((Real.cos (2 * θ) : ℝ) : ℂ) = 2 * ((Real.cos θ : ℝ) : ℂ) ^ 2 - 1 := by
      rw [hcos2]; push_cast; ring
    rw [hcos2C]; push_cast; ring

/-- Shifted-sine bit-`j` minorant: for EVERY bit index `j : ℕ` and EVERY natural `x : ℕ`,
`s_j(x) = sin(π (x + 1/2) / 2^j)` agrees in sign with `(-1)^{(x / 2^j) % 2}` EVERYWHERE,
satisfies `s_j(x)² ≤ |s_j(x)|`, and has exact 2-mode / 3-mode `eCircle` expansions! -/
theorem bit_j_shifted_sin_minorant (j x : ℕ) :
    let s : ℝ := Real.sin (Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))
    s ^ 2 ≤ (if (x / 2 ^ j) % 2 = 0 then (1 : ℝ) else -1) * s ∧
    ((s : ℝ) : ℂ) =
      (-Complex.I / 2) * eCircle (((x : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ)) +
      (Complex.I / 2) * eCircle (-(((x : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ))) ∧
    ((s ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) -
      (1 / 4 : ℂ) * eCircle (((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) -
      (1 / 4 : ℂ) * eCircle (-(((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) := by
  intro s
  set q : ℕ := x / 2 ^ j
  set r : ℕ := x % 2 ^ j
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hdiv : (x : ℝ) = (q : ℝ) * ((2 ^ j : ℕ) : ℝ) + (r : ℝ) := by
    have := (Nat.div_add_mod x (2 ^ j)).symm
    have hmul : (x : ℝ) = ((2 ^ j : ℕ) : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast this
    linarith
  have hr_lt : r < 2 ^ j := Nat.mod_lt x (by positivity)
  have hfrac_pos : 0 < ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ) := by positivity
  have hfrac_lt : ((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ) < 1 := by
    rw [div_lt_one h2j_pos]
    have : (r : ℝ) + 1 ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ 2 ^ j)
    linarith
  have hsin_r_pos : 0 < Real.sin (Real.pi * (((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs_eq : s = (-1 : ℝ) ^ q * Real.sin (Real.pi * (((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) := by
    dsimp only [s]
    have harg : Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ) =
        Real.pi * (((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) + (q : ℕ) * Real.pi := by
      rw [hdiv]; field_simp; ring
    rw [harg, Real.sin_add_nat_mul_pi]
  have hsgn : (if q % 2 = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ q := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [ite_eq_left (by omega : q % 2 = 0), hk, show k + k = 2 * k by ring, pow_mul]; norm_num
    · rw [ite_eq_right (by omega : q % 2 ≠ 0), hk, pow_succ, pow_mul]; norm_num
  have hprod : (if q % 2 = 0 then (1 : ℝ) else -1) * s =
      Real.sin (Real.pi * (((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) := by
    rw [hsgn, hs_eq, ← mul_assoc, ← sq, ← pow_mul, mul_comm q 2, pow_mul]; norm_num
  have hsq_eq : s ^ 2 = (Real.sin (Real.pi * (((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)))) ^ 2 := by
    rw [hs_eq, mul_pow, ← pow_mul, mul_comm q 2, pow_mul]; norm_num
  have hle1 : Real.sin (Real.pi * (((r : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) ≤ 1 := Real.sin_le_one _
  refine ⟨by rw [hprod, hsq_eq]; nlinarith, ?_, ?_⟩
  · set θ : ℝ := Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)
    have he1 : eCircle (((x : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ)) = Complex.exp ((θ : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; rw [pow_succ]; push_cast; field_simp
    have he2 : eCircle (-(((x : ℝ) + 1 / 2) / ((2 ^ (j + 1) : ℕ) : ℝ))) = Complex.exp ((-(θ) : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; rw [pow_succ]; push_cast; field_simp
    rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    change ((Real.sin θ : ℝ) : ℂ) = _
    linear_combination (Real.sin θ : ℂ) * Complex.I_sq
  · set θ : ℝ := Real.pi * ((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)
    have he1 : eCircle (((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ)) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
    have he2 : eCircle (-(((x : ℝ) + 1 / 2) / ((2 ^ j : ℕ) : ℝ))) = Complex.exp ((-(2 * θ) : ℝ) * Complex.I) := by
      unfold eCircle; congr 1; dsimp [θ]; push_cast; ring
    rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
      linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ]
    have hcos2C : ((Real.cos (2 * θ) : ℝ) : ℂ) = 1 - 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
      rw [hcos2]; push_cast; ring
    rw [hcos2C]
    change (((Real.sin θ) ^ 2 : ℝ) : ℂ) = _
    push_cast; ring

/-- Exact zero-mean cancellation of dyadic exponential `e(± x / 2^r)` over `[0, 2^M)` for `1 ≤ r ≤ M`. -/
lemma sum_range_two_pow_eCircle_dyadic_eq_zero {r M : ℕ} (hr : 1 ≤ r) (hrM : r ≤ M) (sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∑ x ∈ Finset.range (2 ^ M), eCircle ((sgn : ℝ) * (x : ℝ) / ((2 ^ r : ℕ) : ℝ)) = 0 := by
  set z : ℂ := eCircle ((sgn : ℝ) / ((2 ^ r : ℕ) : ℝ))
  have hz_ne : z ≠ 1 := by
    intro h1
    rcases (eCircle_eq_one_iff _).mp h1 with ⟨k, hk⟩
    have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hmul : (sgn : ℝ) = (k : ℝ) * ((2 ^ r : ℕ) : ℝ) := (div_eq_iff h2r_pos.ne').mp hk
    have hZ : sgn = k * (2 ^ r : ℤ) := by exact_mod_cast hmul
    have h2r_ge : (2 : ℤ) ≤ (2 ^ r : ℤ) := by
      have : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
      exact_mod_cast this
    rcases eq_or_ne k 0 with rfl | hk0
    · rcases hsgn with rfl | rfl <;> omega
    · rcases lt_or_gt_of_ne hk0 with hlt | hgt <;> rcases hsgn with rfl | rfl <;> nlinarith
  have hz_pow : z ^ (2 ^ M) = 1 := by
    dsimp only [z]
    rw [← eCircle_mul_nat]
    have hdiv : 2 ^ M = 2 ^ r * 2 ^ (M - r) := by rw [← pow_add, Nat.add_sub_of_le hrM]
    rw [hdiv]
    have h2r_ne : ((2 ^ r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [show (((2 ^ r * 2 ^ (M - r) : ℕ) : ℝ)) * ((sgn : ℝ) / ((2 ^ r : ℕ) : ℝ)) =
        (((2 ^ (M - r) : ℕ) : ℤ) * sgn : ℤ) by push_cast; field_simp]
    exact eCircle_int _
  have hsum : ∑ x ∈ Finset.range (2 ^ M), eCircle ((sgn : ℝ) * (x : ℝ) / ((2 ^ r : ℕ) : ℝ)) =
      ∑ x ∈ Finset.range (2 ^ M), z ^ x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [z]; rw [← eCircle_mul_nat]; congr 1; ring
  rw [hsum]
  have hgeom := geom_sum_mul z (2 ^ M)
  rw [hz_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-! ### Universal Smooth Elliptic Cubic Shift-Product Non-Squareness (`p ≥ 5`) -/

/-- Universal smooth elliptic cubic pair non-squareness (`p ≥ 5`):
for EVERY prime `p ≥ 5`, EVERY smooth cubic `H(X) = X³ + a X + b` (`4 a³ + 27 b² ≠ 0`),
and EVERY pair of distinct shifts `c₁ ≠ c₂ : ZMod p`, `H(X + c₁) * H(X + c₂)` is monic of degree `6`
and NOT a square in `(ZMod p)[X]`. -/
theorem smooth_cubic_shift_prod_not_isSquare
    {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a b c₁ c₂ : ZMod p} (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hc : c₁ ≠ c₂) :
    let g₁ : Polynomial (ZMod p) :=
      (Polynomial.X + Polynomial.C c₁) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₁) + Polynomial.C b
    let g₂ : Polynomial (ZMod p) :=
      (Polynomial.X + Polynomial.C c₂) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c₂) + Polynomial.C b
    (g₁ * g₂).Monic ∧ (g₁ * g₂).natDegree = 6 ∧ ¬ IsSquare (g₁ * g₂) := by
  intro g₁ g₂
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h3p : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h3p; omega
  have hcubic_props : ∀ c : ZMod p,
      let g : Polynomial (ZMod p) :=
        (Polynomial.X + Polynomial.C c) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c) + Polynomial.C b
      g.Monic ∧ g.natDegree = 3 ∧ Squarefree g := fun c => by
    intro g
    set T : Polynomial (ZMod p) := Polynomial.X + Polynomial.C c
    have hT_mon : T.Monic := Polynomial.monic_X_add_C c
    have hT_deg : T.natDegree = 1 := Polynomial.natDegree_X_add_C c
    have hT3_mon : (T ^ 3).Monic := hT_mon.pow 3
    have hT3_deg : (T ^ 3).natDegree = 3 := by rw [hT_mon.natDegree_pow, hT_deg, mul_one]
    have hrem_deg : (Polynomial.C a * T + Polynomial.C b).natDegree < 3 := by
      have h1 : (Polynomial.C a * T).natDegree ≤ 1 := by
        calc (Polynomial.C a * T).natDegree
            ≤ (Polynomial.C a).natDegree + T.natDegree := Polynomial.natDegree_mul_le
          _ = 1 := by rw [Polynomial.natDegree_C, hT_deg, zero_add]
      have h2 : (Polynomial.C b).natDegree ≤ 1 := by rw [Polynomial.natDegree_C]; omega
      have h3 := Polynomial.natDegree_add_le (Polynomial.C a * T) (Polynomial.C b)
      omega
    have hg_eq : g = T ^ 3 + (Polynomial.C a * T + Polynomial.C b) := by dsimp [g, T]; ring
    have hg_deg : g.natDegree = 3 := by
      rw [hg_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega : _ < (T ^ 3).natDegree), hT3_deg]
    have hg_mon : g.Monic := by
      rw [hg_eq, Polynomial.Monic,
        Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree (by omega : _ < (T ^ 3).natDegree)),
        hT3_mon.leadingCoeff]
    have hsep : g.Separable := by
      rw [Polynomial.Separable]
      have hderiv : Polynomial.derivative g = Polynomial.C (3 : ZMod p) * T ^ 2 + Polynomial.C a := by
        dsimp only [g, T]
        simp [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul]
      rw [hderiv]
      -- Explicit Bézout identity: `(27b - 18a T) * g + (6a T² - 9b T + 4a²) * g' = 4a³ + 27b²`!
      set U : Polynomial (ZMod p) := Polynomial.C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ *
        (Polynomial.C (27 * b) - Polynomial.C (18 * a) * T)
      set V : Polynomial (ZMod p) := Polynomial.C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ *
        (Polynomial.C (6 * a) * T ^ 2 - Polynomial.C (9 * b) * T + Polynomial.C (4 * a ^ 2))
      refine ⟨U, V, ?_⟩
      have hbez : (Polynomial.C (27 * b) - Polynomial.C (18 * a) * T) * g +
          (Polynomial.C (6 * a) * T ^ 2 - Polynomial.C (9 * b) * T + Polynomial.C (4 * a ^ 2)) *
            (Polynomial.C (3 : ZMod p) * T ^ 2 + Polynomial.C a) =
          Polynomial.C (4 * a ^ 3 + 27 * b ^ 2) := by
        rw [hg_eq]
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      calc U * g + V * (Polynomial.C (3 : ZMod p) * T ^ 2 + Polynomial.C a)
          = Polynomial.C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ *
              ((Polynomial.C (27 * b) - Polynomial.C (18 * a) * T) * g +
               (Polynomial.C (6 * a) * T ^ 2 - Polynomial.C (9 * b) * T + Polynomial.C (4 * a ^ 2)) *
                 (Polynomial.C (3 : ZMod p) * T ^ 2 + Polynomial.C a)) := by dsimp [U, V]; ring
        _ = Polynomial.C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * Polynomial.C (4 * a ^ 3 + 27 * b ^ 2) := by
            rw [hbez]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hΔ, map_one]
    exact ⟨hg_mon, hg_deg, hsep.squarefree⟩
  obtain ⟨hg₁_mon, hg₁_deg, hg₁_sqf⟩ := hcubic_props c₁
  obtain ⟨hg₂_mon, hg₂_deg, _⟩ := hcubic_props c₂
  refine ⟨hg₁_mon.mul hg₂_mon, by rw [hg₁_mon.natDegree_mul hg₂_mon, hg₁_deg, hg₂_deg], ?_⟩
  rintro ⟨h, hh⟩
  have hh_ne : h ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hh; exact (hg₁_mon.mul hg₂_mon).ne_zero hh
  have hg₁_dvd_g₂ : g₁ ∣ g₂ := by
    have hfac_dvd : ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors g₁, q ∣ g₂ := fun q hq => by
      have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hqd1 : q ∣ g₁ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
      have hnq2 : ¬ q ^ 2 ∣ g₁ := fun h2 => hqi.not_isUnit (hg₁_sqf q (by simpa [sq] using h2))
      have hfin1 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hg₁_mon.ne_zero
      have hfin2 := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hg₂_mon.ne_zero
      have hfinh := FiniteMultiplicity.of_not_isUnit hqi.not_isUnit hh_ne
      have hm1 : multiplicity q g₁ = 1 := le_antisymm (by
        by_contra hge
        exact hnq2 (dvd_trans (pow_dvd_pow q (by omega : 2 ≤ _)) (pow_multiplicity_dvd q g₁)))
        (hfin1.le_multiplicity_of_pow_dvd (by simpa using hqd1))
      have hmeq := congrArg (emultiplicity q) hh
      rw [emultiplicity_mul hqi.prime, emultiplicity_mul hqi.prime,
        hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
        hfinh.emultiplicity_eq_multiplicity, hm1] at hmeq
      have hmeq_nat : 1 + multiplicity q g₂ = multiplicity q h + multiplicity q h := by
        exact_mod_cast hmeq
      have hm2_pos : 1 ≤ multiplicity q g₂ := by omega
      exact dvd_trans (by simpa [pow_one] using pow_dvd_pow q hm2_pos) (pow_multiplicity_dvd q g₂)
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors g₁).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg₁_mon.ne_zero).mp hg₁_sqf
    have hprod_assoc := UniqueFactorizationMonoid.prod_normalizedFactors hg₁_mon.ne_zero
    have hprod_dvd : (UniqueFactorizationMonoid.normalizedFactors g₁).prod ∣ g₂ := by
      rw [show (UniqueFactorizationMonoid.normalizedFactors g₁).prod =
          ∏ q ∈ (UniqueFactorizationMonoid.normalizedFactors g₁).toFinset, q by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
          Multiset.map_id']]
      refine Finset.prod_dvd_of_coprime ?_ fun q hq => hfac_dvd q (Multiset.mem_toFinset.mp hq)
      intro q₁ hq₁ q₂ hq₂ hne
      have hq₁_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₁ (Multiset.mem_toFinset.mp hq₁)
      have hq₂_i := UniqueFactorizationMonoid.irreducible_of_normalized_factor q₂ (Multiset.mem_toFinset.mp hq₂)
      have hq₁_m := ((Polynomial.mem_normalizedFactors_iff hg₁_mon.ne_zero).mp (Multiset.mem_toFinset.mp hq₁)).2.1
      have hq₂_m := ((Polynomial.mem_normalizedFactors_iff hg₁_mon.ne_zero).mp (Multiset.mem_toFinset.mp hq₂)).2.1
      exact hq₁_i.coprime_iff_not_dvd.mpr fun hd =>
        hne (Polynomial.eq_of_monic_of_associated hq₁_m hq₂_m (hq₁_i.associated_of_dvd hq₂_i hd))
    exact hprod_assoc.dvd_iff_dvd_left.mp hprod_dvd
  obtain ⟨Q, hQ⟩ := hg₁_dvd_g₂
  have hQ_mon : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hQ
    rw [hg₂_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hg₁_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_deg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [hg₂_deg, hg₁_mon.natDegree_mul hQ_mon, hg₁_deg] at hd; omega
  have hg_eq : g₁ = g₂ := by
    rw [hQ, Polynomial.eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, mul_one]
  have hcoeff2 := congrArg (fun P : Polynomial (ZMod p) => P.coeff 2) hg_eq
  have hcalc : ∀ c : ZMod p,
      (((Polynomial.X + Polynomial.C c) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c) +
          Polynomial.C b : Polynomial (ZMod p)).coeff 2) = 3 * c := fun c => by
    have hexp : ((Polynomial.X + Polynomial.C c) ^ 3 + Polynomial.C a * (Polynomial.X + Polynomial.C c) +
        Polynomial.C b : Polynomial (ZMod p)) =
        Polynomial.X ^ 3 + Polynomial.C (3 * c) * Polynomial.X ^ 2 +
        Polynomial.C (3 * c ^ 2 + a) * Polynomial.X + Polynomial.C (c ^ 3 + a * c + b) := by
      simp only [map_mul, map_pow, map_add, map_ofNat]
      ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    simp
  rw [hcalc c₁, hcalc c₂] at hcoeff2
  exact hc (mul_left_cancel₀ h3_ne hcoeff2)

end Section3CollapseAndMinorants

end BeyondDegUnaryEC.Riesz
