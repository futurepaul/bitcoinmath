module

public import Mathlib
public import RhoFloor.Frontier.Track25

/-!
# Track 33 Core Engine: Finite-Sum Discrete Trapezoidal Kernel, 1-Term Rational Lyapunov Riesz–Weil,
Affine-Subspace Collapse, Minorants, & Smooth Cubic Shift-Product Non-Squareness

Pure-Mathlib + `Track25` lightweight core (uses finite sums throughout — no `MeasureTheory` lemmas
invoked — and zero curve-specific imports; imports `Mathlib`) for `RhoFloor.Frontier.Track33`:
1. **Section 1 (`A1.1`):** Discrete Fejér & centered trapezoidal reproducing kernel `T_{A, B}` with
   exact zero-aliasing reproduction on `Fin M` and prime-modulus `L¹` bounds `K_half`, `K_full`.
2. **Section 2 (`A1.2` + `A2.1`):** 1-term rational Lyapunov certificate `w(θ) = 1 + (2/7)|sin(πθ)|`
   (`λ = 53/40`) yielding uniform subset shifted-grid `L¹ ≤ (9/7)(53/40)^|S|`, tight full-cube
   `q = 4` constant `(164143/140000)(53/40)^m`, and elementary discrete Dirichlet `L¹ ≤ (2/π) ln L + 2`.
3. **Section 3 (`A1.3`):** Schnorr / Boyar–Peralta–Pochuev affine-subspace collapse for arbitrary-depth
   `Track25.MCCircuit`, `MAJ ∘ XOR` floor, paired-sine `sin²`, symmetric cosine `cos²`, bit-`j`
   shifted-sine minorants, and universal smooth elliptic cubic shift-product non-squareness (`p ≥ 5`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RhoFloor.Frontier.Track33

open scoped BigOperators Classical
open RhoFloor.Frontier.Track25 (boolToZ2 z2ToBool MCAffine MCGate MCProgram MCCircuit B2Circuit)

/-! ## Section 0: Core Finite-Sum Definitions -/

section Section0Defs

/-- Complex unit-circle additive character `e(θ) = exp(2πi θ)`. -/
noncomputable def eCircle (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

/-- Little-endian natural decoding of an `m`-bit Boolean vector `x : Fin m → Bool`. -/
def bitDecode {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ j : Fin m, if x j then 2 ^ j.val else 0

/-- Binary inner product `⟨a, x⟩ mod 2` for `a, x : Fin m → Bool`. -/
def bitInner {m : ℕ} (a x : Fin m → Bool) : ZMod 2 :=
  ∑ j : Fin m, boolToZ2 (a j) * boolToZ2 (x j)

/-- Real sign `(-1)^z ∈ {-1, +1}` for `z : ZMod 2`. -/
def z2SignR (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Binary Walsh–Riesz exponential sum on `[0, 2^m)`:
`F_a(θ) = ∑_{x ∈ {0,1}^m} (-1)^{⟨a, x⟩} e(x θ)`. -/
noncomputable def walshRieszSum {m : ℕ} (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∑ x : Fin m → Bool, (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ)

/-- Subset Riesz product for an arbitrary bit subset `S ⊆ Fin m` and mask `a : Fin m → Bool`:
`R_{S, a}(θ) = ∏_{j ∈ S} (1 + (-1)^{a_j} e(2^j θ))`. -/
noncomputable def subsetRieszProd {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) : ℂ :=
  ∏ j ∈ S, (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ))

/-- Discrete Fejér kernel `K_R(φ) = ∑_{|k| < R} (1 - |k|/R) e(k φ) ≥ 0`. -/
noncomputable def fejerKernel (R : ℕ) (φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
    (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ)

/-- Shifted trapezoidal (generalized de la Vallée Poussin) reproducing kernel:
`T_{A, B, c}(φ) = e(c φ) · (A K_A(φ) - B K_B(φ)) / (A - B)`. -/
noncomputable def trapKernel (A B c : ℕ) (φ : ℝ) : ℂ :=
  eCircle ((c : ℝ) * φ) *
    (((A : ℂ) * fejerKernel A φ - (B : ℂ) * fejerKernel B φ) / ((A - B : ℕ) : ℂ))

/-- Exact 1-periodic 1-term rational Lyapunov weight `w(θ) = 1 + (2/7) |sin(π θ)|`
(equals `1 + (2/7) sin(π θ)` on `[0, 1]`). -/
noncomputable def lyapunovW (θ : ℝ) : ℝ :=
  1 + (2 / 7 : ℝ) * |Real.sin (Real.pi * θ)|

/-- Elementary `eCircle` identities. -/
lemma eCircle_zero : eCircle 0 = 1 := by
  simp [eCircle]

lemma eCircle_add (x y : ℝ) : eCircle (x + y) = eCircle x * eCircle y := by
  unfold eCircle
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eCircle_sub (x y : ℝ) : eCircle (x - y) = eCircle x * eCircle (-y) := by
  rw [sub_eq_add_neg, eCircle_add]

lemma eCircle_neg (x : ℝ) : eCircle (-x) = (eCircle x)⁻¹ := by
  unfold eCircle
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma eCircle_conj (x : ℝ) : starRingEnd ℂ (eCircle x) = eCircle (-x) := by
  unfold eCircle
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eCircle_int (k : ℤ) : eCircle (k : ℝ) = 1 := by
  unfold eCircle
  rw [show 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eCircle_add_int (x : ℝ) (k : ℤ) : eCircle (x + (k : ℝ)) = eCircle x := by
  rw [eCircle_add, eCircle_int, mul_one]

lemma eCircle_mul_nat (n : ℕ) (x : ℝ) : eCircle ((n : ℝ) * x) = (eCircle x) ^ n := by
  unfold eCircle
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma eCircle_mul_int (k : ℤ) (x : ℝ) : eCircle ((k : ℝ) * x) = (eCircle x) ^ k := by
  unfold eCircle
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma norm_eCircle (x : ℝ) : ‖eCircle x‖ = 1 := by
  unfold eCircle
  rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eCircle_eq_one_iff (x : ℝ) : eCircle x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold eCircle
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEq : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc (2 * Real.pi * Complex.I : ℂ) * (x : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I) * (k : ℂ) := mul_comm _ _
    exact Complex.ofReal_injective (by simpa using hEq)
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma eCircle_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    (ZMod.stdAddChar a : ℂ) = eCircle ((a.val : ℝ) / (q : ℝ)) := by
  have h := ZMod.stdAddChar_coe (N := q) (a.val : ℤ)
  have ha : ((a.val : ℤ) : ZMod q) = a := by simp
  rw [ha] at h
  rw [h]; unfold eCircle; congr 1; push_cast; ring

lemma eCircle_div_eq_stdAddChar {q : ℕ} [NeZero q] (k : ℤ) :
    eCircle ((k : ℝ) / (q : ℝ)) = (ZMod.stdAddChar (k : ZMod q) : ℂ) := by
  have h := ZMod.stdAddChar_coe (N := q) k
  rw [h]; unfold eCircle; congr 1; push_cast; ring

lemma sum_eCircle_fin_eq (M : ℕ) (hM : 0 < M) (k : ℤ) :
    ∑ t : Fin M, eCircle ((k : ℝ) * (t.val : ℝ) / (M : ℝ)) =
      if (M : ℤ) ∣ k then (M : ℂ) else 0 := by
  by_cases hdvd : (M : ℤ) ∣ k
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨q, rfl⟩
    have hterm : ∀ t : Fin M, eCircle ((M : ℝ) * (q : ℝ) * (t.val : ℝ) / (M : ℝ)) = 1 := by
      intro t
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      rw [show (M : ℝ) * (q : ℝ) * (t.val : ℝ) / (M : ℝ) = ((q * (t.val : ℤ) : ℤ) : ℝ) by
        push_cast; field_simp]
      exact eCircle_int _
    simp only [Int.cast_mul, Int.cast_natCast, hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdvd]
    set z : ℂ := eCircle ((k : ℝ) / (M : ℝ))
    have hz_ne : z ≠ 1 := by
      intro hz1
      rcases (eCircle_eq_one_iff _).mp hz1 with ⟨q, hq⟩
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hkR : (k : ℝ) = ((M : ℤ) * q : ℤ) := by
        push_cast; exact (div_eq_iff hMne).mp hq |>.trans (mul_comm _ _)
      have hkZ : k = (M : ℤ) * q := by exact_mod_cast hkR
      exact hdvd ⟨q, hkZ⟩
    have hzM : z ^ M = 1 := by
      dsimp only [z]
      rw [← eCircle_mul_nat]
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      rw [mul_div_cancel₀ _ hMne]
      exact eCircle_int k
    have hsum_pow : ∑ t : Fin M, eCircle ((k : ℝ) * (t.val : ℝ) / (M : ℝ)) =
        ∑ t ∈ Finset.range M, z ^ t := by
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => eCircle ((k : ℝ) * (t : ℝ) / (M : ℝ))) M]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [z]
      rw [← eCircle_mul_nat]
      congr 1; ring
    rw [hsum_pow]
    have hgeom : (∑ t ∈ Finset.range M, z ^ t) * (z - 1) = z ^ M - 1 := geom_sum_mul z M
    rw [hzM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

lemma z2SignR_zero : z2SignR 0 = 1 := rfl
lemma z2SignR_one : z2SignR 1 = -1 := by
  unfold z2SignR; simp
lemma z2SignR_add (a b : ZMod 2) : z2SignR (a + b) = z2SignR a * z2SignR b := by
  rcases RhoFloor.Frontier.Track25.z2_eq_zero_or_one a with rfl | rfl <;>
    rcases RhoFloor.Frontier.Track25.z2_eq_zero_or_one b with rfl | rfl <;>
    simp [z2SignR_zero, z2SignR_one]
lemma z2SignR_sq (a : ZMod 2) : (z2SignR a) ^ 2 = 1 := by
  rcases RhoFloor.Frontier.Track25.z2_eq_zero_or_one a with rfl | rfl <;>
    simp [z2SignR_zero, z2SignR_one]
lemma abs_z2SignR (a : ZMod 2) : |z2SignR a| = 1 := by
  rcases RhoFloor.Frontier.Track25.z2_eq_zero_or_one a with rfl | rfl <;>
    simp [z2SignR_zero, z2SignR_one]

lemma bitDecode_lt_two_pow {m : ℕ} (x : Fin m → Bool) : bitDecode x < 2 ^ m := by
  unfold bitDecode
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin m, if x i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ m := by
      simpa using ih (fun i => x i.castSucc)
    have hlast : (if x (Fin.last m) then 2 ^ (Fin.last m).val else 0) ≤ 2 ^ m := by
      split_ifs <;> simp
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

lemma bitDecode_injective {m : ℕ} : Function.Injective (@bitDecode m) := by
  induction m with
  | zero =>
    intro x y _
    funext i; exact Fin.elim0 i
  | succ m ih =>
    intro x y hxy
    have hdecomp : ∀ v : Fin (m + 1) → Bool,
        bitDecode v = bitDecode (fun i : Fin m => v i.castSucc) +
          if v (Fin.last m) then 2 ^ m else 0 := fun v => by
      unfold bitDecode; rw [Fin.sum_univ_castSucc]; rfl
    rw [hdecomp x, hdecomp y] at hxy
    have hx := bitDecode_lt_two_pow (fun i : Fin m => x i.castSucc)
    have hy := bitDecode_lt_two_pow (fun i : Fin m => y i.castSucc)
    have hlast : x (Fin.last m) = y (Fin.last m) := by
      cases hxL : x (Fin.last m) <;> cases hyL : y (Fin.last m) <;> simp_all
      · omega
    have hpref_dec : bitDecode (fun i : Fin m => x i.castSucc) =
        bitDecode (fun i : Fin m => y i.castSucc) := by
      rw [hlast] at hxy; omega
    have hpref := ih hpref_dec
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hpref j) i

lemma bitDecode_bijective_fin {m : ℕ} :
    Function.Bijective (fun x : Fin m → Bool => (⟨bitDecode x, bitDecode_lt_two_pow x⟩ : Fin (2 ^ m))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y h
    exact bitDecode_injective (congrArg Fin.val h)
  · simp [Fintype.card_pi]

/-- Exact Riesz product factorization of `walshRieszSum`:
`walshRieszSum a θ = subsetRieszProd Finset.univ a θ`. -/
theorem walshRieszSum_eq_subsetRieszProd_univ {m : ℕ} (a : Fin m → Bool) (θ : ℝ) :
    walshRieszSum a θ = subsetRieszProd Finset.univ a θ := by
  unfold walshRieszSum subsetRieszProd
  induction m with
  | zero =>
    simp [bitInner, bitDecode, eCircle_zero, z2SignR_zero]
  | succ m ih =>
    let a' : Fin m → Bool := fun i => a i.castSucc
    have hprod :
        (∏ j : Fin (m + 1), (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ))) =
        (∏ j : Fin m, (1 + (z2SignR (boolToZ2 (a' j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ))) *
          (1 + (z2SignR (boolToZ2 (a (Fin.last m))) : ℂ) * eCircle (((2 ^ m : ℕ) : ℝ) * θ)) := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [hprod, ← ih a']
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun x => (fun i => x i.castSucc, x (Fin.last m))
        invFun := fun p i => Fin.lastCases p.2 p.1 i
        left_inv := fun x => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨v, b⟩ => by
          ext i <;> simp }
    rw [Fintype.sum_equiv e _ (fun p =>
        (z2SignR (bitInner a' p.1 + boolToZ2 (a (Fin.last m)) * boolToZ2 p.2) : ℂ) *
          eCircle (((bitDecode p.1 + if p.2 then 2 ^ m else 0 : ℕ) : ℝ) * θ))]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, boolToZ2, mul_zero, mul_one, add_zero, ↓reduceIte,
        Bool.false_eq_true]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [z2SignR_add, Complex.ofReal_mul]
      simp only [Nat.cast_add, add_mul, eCircle_add]
      ring
    · intro x
      have hi : bitInner a x = bitInner a' (fun i => x i.castSucc) +
          boolToZ2 (a (Fin.last m)) * boolToZ2 (x (Fin.last m)) := by
        unfold bitInner; rw [Fin.sum_univ_castSucc]
      have hd : bitDecode x = bitDecode (fun i => x i.castSucc) +
          if x (Fin.last m) then 2 ^ m else 0 := by
        unfold bitDecode; rw [Fin.sum_univ_castSucc]; rfl
      rw [hi, hd]; rfl

/-- Subset Riesz product expressed as an explicit trigonometric polynomial over `[0, 2^m)`. -/
theorem subsetRieszProd_eq_trigPoly {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) :
    subsetRieszProd S a θ =
      ∑ x : Fin m → Bool,
        (if ∀ j : Fin m, j ∉ S → x j = false then (z2SignR (bitInner a x) : ℂ) else 0) *
          eCircle ((bitDecode x : ℝ) * θ) := by
  unfold subsetRieszProd
  have hprod_expand :
      ∏ j ∈ S, (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ)) =
      ∑ T ∈ S.powerset, ∏ j ∈ T,
        ((z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * θ)) := by
    rw [Finset.prod_one_add]
  rw [hprod_expand]
  have hfilter_eq :
      (∑ x : Fin m → Bool,
        (if ∀ j : Fin m, j ∉ S → x j = false then (z2SignR (bitInner a x) : ℂ) else 0) *
          eCircle ((bitDecode x : ℝ) * θ)) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => ∀ j : Fin m, j ∉ S → x j = false),
        (z2SignR (bitInner a x) : ℂ) * eCircle ((bitDecode x : ℝ) * θ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [hfilter_eq]
  refine Finset.sum_nbij (fun T => fun j : Fin m => decide (j ∈ T)) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    have hTS := Finset.mem_powerset.mp hT
    exact decide_eq_false (fun hmem => hj (hTS hmem))
  · intro T₁ _ T₂ _ heq
    ext j
    have h := congrFun heq j
    simpa using h
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨Finset.univ.filter (fun j : Fin m => x j = true), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_powerset]
      intro j hj
      by_contra hnot
      have hfalse := hx j hnot
      have htrue := (Finset.mem_filter.mp hj).2
      simp [hfalse] at htrue
    · funext j
      by_cases h : x j = true
      · simp [h]
      · have hf : x j = false := Bool.eq_false_iff.mpr h
        simp [hf]
  · intro T _
    have hbi : bitInner a (fun j => decide (j ∈ T)) = ∑ j ∈ T, boolToZ2 (a j) := by
      unfold bitInner
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j ∈ T)]
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∈ T),
          boolToZ2 (a j) * boolToZ2 (decide (j ∈ T))) = ∑ j ∈ T, boolToZ2 (a j) := by
        rw [show Finset.univ.filter (fun j : Fin m => j ∈ T) = T by ext j; simp]
        refine Finset.sum_congr rfl fun j hj => by simp [hj, boolToZ2]
      have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∉ T),
          boolToZ2 (a j) * boolToZ2 (decide (j ∈ T))) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hn : j ∉ T := (Finset.mem_filter.mp hj).2
          simp [hn, boolToZ2]
      rw [h1, h2, add_zero]
    have hbd : bitDecode (fun j => decide (j ∈ T)) = ∑ j ∈ T, 2 ^ j.val := by
      unfold bitDecode
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j ∈ T)]
      have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∈ T),
          if decide (j ∈ T) then 2 ^ j.val else 0) = ∑ j ∈ T, 2 ^ j.val := by
        rw [show Finset.univ.filter (fun j : Fin m => j ∈ T) = T by ext j; simp]
        refine Finset.sum_congr rfl fun j hj => by simp [hj]
      have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ∉ T),
          if decide (j ∈ T) then 2 ^ j.val else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hn : j ∉ T := (Finset.mem_filter.mp hj).2
          simp [hn]
      rw [h1, h2, add_zero]
    rw [hbi, hbd, Finset.prod_mul_distrib]
    congr 1
    · have hprod_z2 : ∀ U : Finset (Fin m),
          ∏ j ∈ U, (z2SignR (boolToZ2 (a j)) : ℂ) = (z2SignR (∑ j ∈ U, boolToZ2 (a j)) : ℂ) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp [z2SignR_zero]
        | insert j s hjs ih =>
          rw [Finset.prod_insert hjs, Finset.sum_insert hjs, z2SignR_add, Complex.ofReal_mul, ih]
      exact hprod_z2 T
    · have hprod_e : ∀ U : Finset (Fin m),
          ∏ j ∈ U, eCircle (((2 ^ j.val : ℕ) : ℝ) * θ) =
            eCircle (((∑ j ∈ U, 2 ^ j.val : ℕ) : ℝ) * θ) := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp [eCircle_zero]
        | insert j s hjs ih =>
          rw [Finset.prod_insert hjs, Finset.sum_insert hjs, Nat.cast_add, add_mul, eCircle_add, ih]
      exact hprod_e T

end Section0Defs

/-! ## Section 1: Finite-Sum Discrete Trapezoidal Reproducing Kernel `T_{A, B}` (`A1.1`) -/

section Section1TrapKernel

/-- Exact norm-squared identity for `fejerKernel`:
`K_R(φ) = (1/R) ‖∑_{j < R} e(j φ)‖²`, proving `K_R(φ) ∈ ℝ≥0` everywhere with zero `MeasureTheory`. -/
theorem fejerKernel_eq_normSq_div (R : ℕ) (hR : 0 < R) (φ : ℝ) :
    fejerKernel R φ =
      (((R : ℝ)⁻¹ * ‖∑ j : Fin R, eCircle ((j.val : ℝ) * φ)‖ ^ 2 : ℝ) : ℂ) := by
  have hRne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hnsq : ((‖∑ j : Fin R, eCircle ((j.val : ℝ) * φ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Fin R × Fin R, eCircle ((((p.1.val : ℤ) - (p.2.val : ℤ) : ℤ) : ℝ) * φ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [eCircle_conj, ← eCircle_add]
    congr 1; push_cast; ring
  have hfiber :
      (∑ p : Fin R × Fin R, eCircle ((((p.1.val : ℤ) - (p.2.val : ℤ) : ℤ) : ℝ) * φ)) =
      ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
        (((R - Int.natAbs k : ℕ) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ) := by
    have hmap : ∀ p ∈ (Finset.univ : Finset (Fin R × Fin R)),
        ((p.1.val : ℤ) - (p.2.val : ℤ)) ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ) := by
      intro ⟨j, i⟩ _
      simp only [Finset.mem_Ioo]
      have hj := j.isLt; have hi := i.isLt
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hk_bounds := Finset.mem_Ioo.mp hk
    have hcard : (Finset.univ.filter (fun p : Fin R × Fin R => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card =
        R - Int.natAbs k := by
      by_cases hkn : 0 ≤ k
      · set d : ℕ := Int.toNat k
        have hd : (d : ℤ) = k := Int.toNat_of_nonneg hkn
        have hd_abs : Int.natAbs k = d := by omega
        have hd_lt : d < R := by omega
        rw [hd_abs]
        have hbij : (Finset.univ.filter (fun p : Fin R × Fin R => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card =
            (Finset.range (R - d)).card := by
          refine Finset.card_nbij (fun p => p.2.val) ?_ ?_ ?_
          · intro p hp
            have heq := (Finset.mem_filter.mp hp).2
            simp only [Finset.mem_coe, Finset.mem_range]
            have := p.1.isLt; omega
          · intro p₁ hp₁ p₂ hp₂ hval
            have heq₁ := (Finset.mem_filter.mp hp₁).2
            have heq₂ := (Finset.mem_filter.mp hp₂).2
            have hv : p₁.2.val = p₂.2.val := hval
            ext
            · omega
            · exact hv
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_range] at hi
            refine ⟨(⟨i + d, by omega⟩, ⟨i, by omega⟩), ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        rw [hbij, Finset.card_range]
      · set d : ℕ := Int.toNat (-k)
        have hd : (d : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        have hd_abs : Int.natAbs k = d := by omega
        have hd_lt : d < R := by omega
        rw [hd_abs]
        have hbij : (Finset.univ.filter (fun p : Fin R × Fin R => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card =
            (Finset.range (R - d)).card := by
          refine Finset.card_nbij (fun p => p.1.val) ?_ ?_ ?_
          · intro p hp
            have heq := (Finset.mem_filter.mp hp).2
            simp only [Finset.mem_coe, Finset.mem_range]
            have := p.2.isLt; omega
          · intro p₁ hp₁ p₂ hp₂ hval
            have heq₁ := (Finset.mem_filter.mp hp₁).2
            have heq₂ := (Finset.mem_filter.mp hp₂).2
            have hv : p₁.1.val = p₂.1.val := hval
            ext
            · exact hv
            · omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_range] at hj
            refine ⟨(⟨j, by omega⟩, ⟨j + d, by omega⟩), ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
        rw [hbij, Finset.card_range]
    rw [hcard]
    simp
  rw [Complex.ofReal_mul, Complex.ofReal_inv, hnsq, hfiber, Finset.mul_sum]
  unfold fejerKernel
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_bounds := Finset.mem_Ioo.mp hk
  have hle : Int.natAbs k ≤ R := by omega
  rw [← mul_assoc]
  congr 1
  have hRneR : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  rw [Nat.cast_sub hle]
  push_cast
  field_simp

/-- `fejerKernel R φ` is real and nonnegative, so `‖fejerKernel R φ‖ = (fejerKernel R φ).re`. -/
theorem norm_fejerKernel_eq_re (R : ℕ) (hR : 0 < R) (φ : ℝ) :
    ‖fejerKernel R φ‖ = (fejerKernel R φ).re := by
  rw [fejerKernel_eq_normSq_div R hR φ, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Exact modulus-`p` average of `‖fejerKernel R (ξ/p - φ)‖` (`R ≤ p` gives `= 1`, `R < 2p` gives
`≤ 1 + 2 max(0, 1 - p/R)`). -/
theorem fejerKernel_prime_avg_le {p R : ℕ} (hp : 0 < p) (hR : 0 < R) (hR2p : R < 2 * p) (φ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      1 + 2 * max 0 (1 - (p : ℝ) / (R : ℝ)) := by
  have hre_sum : (∑ ξ : Fin p, ‖fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)‖) =
      (∑ ξ : Fin p, fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun ξ _ => norm_fejerKernel_eq_re R hR _
  have hcomplex_sum :
      (∑ ξ : Fin p, fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)) =
      ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
        if (p : ℤ) ∣ k then
          (p : ℂ) * (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) * eCircle (-(k : ℝ) * φ)
        else 0 := by
    unfold fejerKernel
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfactor :
        (∑ ξ : Fin p, (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) *
            eCircle ((k : ℝ) * ((ξ.val : ℝ) / (p : ℝ) - φ))) =
        (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) * eCircle (-(k : ℝ) * φ) *
          ∑ ξ : Fin p, eCircle ((k : ℝ) * (ξ.val : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [mul_sub, eCircle_sub, show -((k : ℝ) * φ) = -(k : ℝ) * φ by ring,
        show (k : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) = (k : ℝ) * (ξ.val : ℝ) / (p : ℝ) by ring]
      ring
    rw [hfactor, sum_eCircle_fin_eq p hp k]
    split_ifs <;> ring
  have hdiv_norm :
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
        if (p : ℤ) ∣ k then (1 - (Int.natAbs k : ℝ) / (R : ℝ)) else 0 := by
    have hstep1 :
        (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖fejerKernel R ((ξ.val : ℝ) / (p : ℝ) - φ)‖ =
        ∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
          if (p : ℤ) ∣ k then
            (1 - (Int.natAbs k : ℝ) / (R : ℝ)) * (eCircle (-(k : ℝ) * φ)).re
          else 0 := by
      rw [hre_sum, hcomplex_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        rw [show (p : ℂ) * (((1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ) * eCircle (-(k : ℝ) * φ) =
            ((((p : ℝ) * (1 - (Int.natAbs k : ℝ) / (R : ℝ)) : ℝ) : ℂ)) * eCircle (-(k : ℝ) * φ) by
              push_cast; ring, Complex.re_ofReal_mul]
        field_simp
      · simp
    rw [hstep1]
    refine Finset.sum_le_sum fun k hk => ?_
    split_ifs
    · have hk_bounds := Finset.mem_Ioo.mp hk
      have hnn : 0 ≤ 1 - (Int.natAbs k : ℝ) / (R : ℝ) := by
        have hle : (Int.natAbs k : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : Int.natAbs k ≤ R)
        have hdiv : (Int.natAbs k : ℝ) / (R : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hR)).mpr hle
        linarith
      have hre_le : (eCircle (-(k : ℝ) * φ)).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq (norm_eCircle _)
      nlinarith
    · exact le_rfl
  refine hdiv_norm.trans ?_
  by_cases hRp : R ≤ p
  · have honly0 : (∑ k ∈ Finset.Ioo (-(R : ℤ)) (R : ℤ),
        if (p : ℤ) ∣ k then (1 - (Int.natAbs k : ℝ) / (R : ℝ)) else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro k hk hne
        have hkb := Finset.mem_Ioo.mp hk
        have hndvd : ¬ (p : ℤ) ∣ k := by
          rintro ⟨q, rfl⟩
          have hq0 : q ≠ 0 := fun h0 => hne (by simp [h0])
          rcases lt_or_gt_of_ne hq0 with hlt | hgt <;> nlinarith
        simp [hndvd]
      · intro hnot; exfalso; exact hnot (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
    rw [honly0]
    linarith [le_max_left (0 : ℝ) (1 - (p : ℝ) / (R : ℝ))]
  · have hpR : p < R := by omega
    have hfilt : (Finset.Ioo (-(R : ℤ)) (R : ℤ)).filter (fun k : ℤ => (p : ℤ) ∣ k) =
        {-(p : ℤ), 0, (p : ℤ)} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨q, rfl⟩⟩
        have hq_bounds : -1 ≤ q ∧ q ≤ 1 := by
          constructor <;> by_contra h <;> nlinarith
        have : q = -1 ∨ q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, ⟨-1, by ring⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨0, by ring⟩⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨1, by ring⟩⟩
    rw [← Finset.sum_filter, hfilt]
    have hne1 : -(p : ℤ) ≠ 0 := by omega
    have hne2 : -(p : ℤ) ≠ (p : ℤ) := by omega
    have hne3 : (0 : ℤ) ≠ (p : ℤ) := by omega
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero]
    linarith [le_max_right (0 : ℝ) (1 - (p : ℝ) / (R : ℝ))]

/-- **[A1.1b]** Exact finite modulus-`p` `L¹` bound for `trapKernel A B c`. -/
theorem trapezoidal_prime_L1_bound
    {p A B c : ℕ} (hp : 0 < p) (hB : 0 < B) (hBp : B ≤ p) (hBA : B < A) (hA2p : A < 2 * p)
    (φ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) := by
  have hABpos : (0 : ℝ) < ((A - B : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hApos : 0 < A := by omega
  have hB2p : B < 2 * p := by omega
  have hpt : ∀ ξ : Fin p,
      ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
        ((A : ℝ) / ((A - B : ℕ) : ℝ)) * ‖fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ)‖ +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) * ‖fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖ := by
    intro ξ
    unfold trapKernel
    rw [norm_mul, norm_eCircle, one_mul, norm_div, Complex.norm_natCast]
    have htri : ‖(A : ℂ) * fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ) -
        (B : ℂ) * fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖ ≤
        (A : ℝ) * ‖fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ)‖ +
        (B : ℝ) * ‖fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖ := by
      calc ‖(A : ℂ) * fejerKernel A _ - (B : ℂ) * fejerKernel B _‖
          ≤ ‖(A : ℂ) * fejerKernel A _‖ + ‖(B : ℂ) * fejerKernel B _‖ := norm_sub_le _ _
        _ = (A : ℝ) * ‖fejerKernel A _‖ + (B : ℝ) * ‖fejerKernel B _‖ := by
              rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    calc _ ≤ ((A : ℝ) * ‖fejerKernel A _‖ + (B : ℝ) * ‖fejerKernel B _‖) / ((A - B : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right htri hABpos.le
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hpt ξ
  have hA_avg := fejerKernel_prime_avg_le hp hApos hA2p φ
  have hB_avg := fejerKernel_prime_avg_le hp hB hB2p φ
  have hB_max : max (0 : ℝ) (1 - (p : ℝ) / (B : ℝ)) = 0 := by
    apply max_eq_left
    have : (1 : ℝ) ≤ (p : ℝ) / (B : ℝ) := (one_le_div (Nat.cast_pos.mpr hB)).mpr (by exact_mod_cast hBp)
    linarith
  rw [hB_max, mul_zero, add_zero] at hB_avg
  calc (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - φ)‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          (((A : ℝ) / ((A - B : ℕ) : ℝ)) * ‖fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ)‖ +
           ((B : ℝ) / ((A - B : ℕ) : ℝ)) * ‖fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((A : ℝ) / ((A - B : ℕ) : ℝ)) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖fejerKernel A ((ξ.val : ℝ) / (p : ℝ) - φ)‖) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖fejerKernel B ((ξ.val : ℝ) / (p : ℝ) - φ)‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) * 1 := by
        gcongr
    _ = _ := by ring

/-- Exact Fourier coefficient expansion of `trapKernel A B c`. -/
lemma trapKernel_fourier_expand {A B c : ℕ} (hB : 0 < B) (hBA : B < A) (φ : ℝ) :
    trapKernel A B c φ =
      ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
        ((if Int.natAbs k ≤ B then (1 : ℝ)
          else ((A : ℝ) - (Int.natAbs k : ℝ)) / ((A - B : ℕ) : ℝ) : ℝ) : ℂ) *
          eCircle ((((c : ℤ) + k : ℤ) : ℝ) * φ) := by
  have hABne : (((A - B : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : A - B ≠ 0)
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hsub : Finset.Ioo (-(B : ℤ)) (B : ℤ) ⊆ Finset.Ioo (-(A : ℤ)) (A : ℤ) := by
    intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
  have hB_ext :
      (B : ℂ) * fejerKernel B φ =
        ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
          (if Int.natAbs k < B then (((B : ℝ) - (Int.natAbs k : ℝ) : ℝ) : ℂ) else 0) *
            eCircle ((k : ℝ) * φ) := by
    unfold fejerKernel
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : Int.natAbs k < B := by have := Finset.mem_Ioo.mp hk; omega
      rw [ite_eq_left hlt, ← mul_assoc]
      congr 1
      have hBne : (B : ℂ) ≠ 0 := by exact_mod_cast hBpos.ne'
      push_cast; field_simp
    · intro k _ hnot
      have hge : ¬ Int.natAbs k < B := by
        intro hlt; exact hnot (Finset.mem_Ioo.mpr (by omega))
      simp [hge]
  have hA_ext :
      (A : ℂ) * fejerKernel A φ =
        ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
          (((A : ℝ) - (Int.natAbs k : ℝ) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ) := by
    unfold fejerKernel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc]
    congr 1
    have hAne : (A : ℂ) ≠ 0 := by exact_mod_cast hApos.ne'
    push_cast; field_simp
  unfold trapKernel
  rw [hA_ext, hB_ext, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hAB_R : ((A - B : ℕ) : ℝ) = (A : ℝ) - (B : ℝ) := Nat.cast_sub hBA.le
  have hAB_C : ((A - B : ℕ) : ℂ) = ((A : ℂ) - (B : ℂ)) := by exact_mod_cast hAB_R
  have hAB_neC : (A : ℂ) - (B : ℂ) ≠ 0 := by rw [← hAB_C]; exact_mod_cast (by omega : A - B ≠ 0)
  have he : eCircle ((c : ℝ) * φ) * eCircle ((k : ℝ) * φ) = eCircle ((((c : ℤ) + k : ℤ) : ℝ) * φ) := by
    rw [← eCircle_add]; congr 1; push_cast; ring
  by_cases hkB : Int.natAbs k < B
  · rw [ite_eq_left hkB, ite_eq_left hkB.le]
    rw [show (((A : ℝ) - (Int.natAbs k : ℝ) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ) -
        (((B : ℝ) - (Int.natAbs k : ℝ) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ) =
        ((A : ℂ) - (B : ℂ)) * eCircle ((k : ℝ) * φ) by push_cast; ring]
    rw [hAB_C, mul_div_cancel_left₀ _ hAB_neC, he]; simp
  · rw [ite_eq_right hkB, zero_mul, sub_zero]
    by_cases hkBeq : Int.natAbs k = B
    · rw [ite_eq_left hkBeq.le, hkBeq]
      rw [show (((A : ℝ) - (B : ℝ) : ℝ) : ℂ) = ((A : ℂ) - (B : ℂ)) by push_cast; rfl]
      rw [hAB_C, mul_div_cancel_left₀ _ hAB_neC, he]; simp
    · have hgt : ¬ Int.natAbs k ≤ B := by omega
      rw [ite_eq_right hgt]
      rw [show eCircle ((c : ℝ) * φ) *
          ((((A : ℝ) - (Int.natAbs k : ℝ) : ℝ) : ℂ) * eCircle ((k : ℝ) * φ) / ((A - B : ℕ) : ℂ)) =
          ((((A : ℝ) - (Int.natAbs k : ℝ)) / ((A - B : ℕ) : ℝ) : ℝ) : ℂ) *
            (eCircle ((c : ℝ) * φ) * eCircle ((k : ℝ) * φ)) by push_cast; ring, he]

/-- **[A1.1a — General]** Exact zero-aliasing finite-sum reproduction for ANY degree-`< N`
trigonometric polynomial `∑_{x < N} coeff x * e(x θ)` on `Fin M` by `trapKernel A B c`. -/
theorem trapezoidal_exact_reproduction_general
    {N A B c M : ℕ} (hB : 0 < B) (hBA : B < A) (hM : 0 < M)
    (hCovL : c ≤ B) (hCovR : N ≤ c + B + 1)
    (hAliasU : c + A ≤ M) (hAliasL : A + N ≤ M + c + 1)
    (coeff : Fin N → ℂ) (θ : ℝ) :
    (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * θ)) =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M,
          (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
            trapKernel A B c (θ - (t.val : ℝ) / (M : ℝ)) := by
  have hMne : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let trC : ℤ → ℂ := fun k =>
    ((if Int.natAbs k ≤ B then (1 : ℝ)
      else ((A : ℝ) - (Int.natAbs k : ℝ)) / ((A - B : ℕ) : ℝ) : ℝ) : ℂ)
  have hinner :
      (∑ t : Fin M,
        (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
          trapKernel A B c (θ - (t.val : ℝ) / (M : ℝ))) =
      ∑ x : Fin N, coeff x * ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
        trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * θ) *
          ∑ t : Fin M, eCircle ((((x.val : ℤ) - ((c : ℤ) + k) : ℤ) : ℝ) * (t.val : ℝ) / (M : ℝ)) := by
    simp_rw [trapKernel_fourier_expand hB hBA]
    have h1 : ∀ t : Fin M,
        (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
          (∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
            trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ)))) =
        ∑ x : Fin N, ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
          coeff x * (trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * θ) *
            eCircle ((((x.val : ℤ) - ((c : ℤ) + k) : ℤ) : ℝ) * (t.val : ℝ) / (M : ℝ))) := by
      intro t
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have he : eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
          eCircle ((((c : ℤ) + k : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ))) =
          eCircle ((((c : ℤ) + k : ℤ) : ℝ) * θ) *
            eCircle ((((x.val : ℤ) - ((c : ℤ) + k) : ℤ) : ℝ) * (t.val : ℝ) / (M : ℝ)) := by
        rw [← eCircle_add, ← eCircle_add]; congr 1; push_cast; ring
      rw [show coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
          (trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ)))) =
          coeff x * trC k * (eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ))) *
            eCircle ((((c : ℤ) + k : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ)))) by ring, he]
      ring
    have hstep :
        (∑ t : Fin M,
          (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
            ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
              trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ)))) =
        ∑ t : Fin M, ∑ x : Fin N, ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
          coeff x * (trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * θ) *
            eCircle ((((x.val : ℤ) - ((c : ℤ) + k) : ℤ) : ℝ) * (t.val : ℝ) / (M : ℝ))) :=
      Finset.sum_congr rfl fun t _ => h1 t
    change (∑ t : Fin M,
        (∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * ((t.val : ℝ) / (M : ℝ)))) *
          ∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
            trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * (θ - (t.val : ℝ) / (M : ℝ)))) = _
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hk_eval :
      (∑ k ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ),
        trC k * eCircle ((((c : ℤ) + k : ℤ) : ℝ) * θ) *
          ∑ t : Fin M, eCircle ((((x.val : ℤ) - ((c : ℤ) + k) : ℤ) : ℝ) * (t.val : ℝ) / (M : ℝ))) =
      (M : ℂ) * eCircle ((x.val : ℝ) * θ) := by
    have hxlt := x.isLt
    set k0 : ℤ := (x.val : ℤ) - (c : ℤ)
    have hk0_abs : Int.natAbs k0 ≤ B := by omega
    have hk0_mem : k0 ∈ Finset.Ioo (-(A : ℤ)) (A : ℤ) := Finset.mem_Ioo.mpr (by omega)
    rw [Finset.sum_eq_single k0]
    · rw [sum_eCircle_fin_eq M hM]
      have h0 : (x.val : ℤ) - ((c : ℤ) + k0) = 0 := by omega
      rw [h0, ite_eq_left (dvd_zero _)]
      have hck : (c : ℤ) + k0 = (x.val : ℤ) := by omega
      have htr : trC k0 = 1 := by simp [trC, hk0_abs]
      rw [htr, hck, one_mul]; push_cast; ring
    · intro k hk hne
      rw [sum_eCircle_fin_eq M hM]
      have hkb := Finset.mem_Ioo.mp hk
      have hndvd : ¬ (M : ℤ) ∣ ((x.val : ℤ) - ((c : ℤ) + k)) := by
        rintro ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
        rcases lt_or_gt_of_ne hq0 with hlt | hgt <;> nlinarith
      rw [ite_eq_right hndvd, mul_zero]
    · intro hnot; exact absurd hk0_mem hnot
  rw [hk_eval]
  rw [show ((M : ℝ) : ℂ)⁻¹ * (coeff x * ((M : ℂ) * eCircle ((x.val : ℝ) * θ))) =
      (((M : ℝ) : ℂ)⁻¹ * ((M : ℝ) : ℂ)) * (coeff x * eCircle ((x.val : ℝ) * θ)) by push_cast; ring,
    inv_mul_cancel₀ hMne, one_mul]

/-- **[A1.1a — Subset Riesz]** Exact zero-aliasing reproduction for every `subsetRieszProd S a`
(and hence every `walshRieszSum a`) on `Fin M` when `B = 2^(m-1)`, `B < A`, `A + 2^(m-1) ≤ M`. -/
theorem trapezoidal_exact_reproduction_subset
    {m A B M : ℕ} (hm : 1 ≤ m) (hB : B = 2 ^ (m - 1)) (hBA : B < A)
    (hAlias : A + 2 ^ (m - 1) ≤ M) (hM : 0 < M)
    (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) :
    subsetRieszProd S a θ =
      ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M, subsetRieszProd S a ((t.val : ℝ) / (M : ℝ)) *
          trapKernel A B (2 ^ (m - 1)) (θ - (t.val : ℝ) / (M : ℝ)) := by
  let e := Equiv.ofBijective _ (@bitDecode_bijective_fin m)
  let coeff : Fin (2 ^ m) → ℂ := fun n =>
    if ∀ j : Fin m, j ∉ S → e.symm n j = false then (z2SignR (bitInner a (e.symm n)) : ℂ) else 0
  have hpoly : ∀ φ : ℝ, subsetRieszProd S a φ =
      ∑ n : Fin (2 ^ m), coeff n * eCircle ((n.val : ℝ) * φ) := by
    intro φ
    rw [subsetRieszProd_eq_trigPoly]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hev : (e x).val = bitDecode x := rfl
    simp [coeff, hev]
  rw [hpoly θ]
  simp_rw [hpoly]
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hBpos : 0 < B := by rw [hB]; positivity
  exact trapezoidal_exact_reproduction_general hBpos hBA hM (by omega) (by omega)
    (by omega) (by omega) coeff θ

/-- Universal prime/modulus `L¹` transfer for ANY degree-`< N` trigonometric polynomial:
`(1/p) ∑_{ξ < p} ‖P(ξ/p)‖ ≤ K(p, A, B) * (1/M) ∑_{t < M} ‖P(t/M)‖`. -/
theorem trigPoly_modulus_L1_le_grid_L1
    {N p A B c M : ℕ} (hp : 0 < p) (hB : 0 < B) (hBp : B ≤ p) (hBA : B < A) (hA2p : A < 2 * p)
    (hM : 0 < M) (hCovL : c ≤ B) (hCovR : N ≤ c + B + 1)
    (hAliasU : c + A ≤ M) (hAliasL : A + N ≤ M + c + 1)
    (coeff : Fin N → ℂ) :
    let P : ℝ → ℂ := fun θ => ∑ x : Fin N, coeff x * eCircle ((x.val : ℝ) * θ)
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖P ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      (((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ))) *
      ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖) := by
  intro P
  set K : ℝ := ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
      ((B : ℝ) / ((A - B : ℕ) : ℝ))
  have hpt : ∀ ξ : Fin p,
      ‖P ((ξ.val : ℝ) / (p : ℝ))‖ ≤
        (M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
          ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖ := by
    intro ξ
    have hrep := trapezoidal_exact_reproduction_general hB hBA hM hCovL hCovR hAliasU hAliasL
      coeff ((ξ.val : ℝ) / (p : ℝ))
    change ‖P ((ξ.val : ℝ) / (p : ℝ))‖ ≤ _
    rw [show P ((ξ.val : ℝ) / (p : ℝ)) = ((M : ℝ) : ℂ)⁻¹ *
        ∑ t : Fin M, P ((t.val : ℝ) / (M : ℝ)) *
          trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ)) from hrep]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg M)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ t : Fin M, P _ * trapKernel A B c _‖
        ≤ ∑ t : Fin M, ‖P _ * trapKernel A B c _‖ := norm_sum_le _ _
      _ = ∑ t : Fin M, ‖P _‖ * ‖trapKernel A B c _‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
  calc (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖P ((ξ.val : ℝ) / (p : ℝ))‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
            ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => hpt ξ) (by positivity)
    _ = (M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
          ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) := by
        have h1 : (p : ℝ)⁻¹ * ∑ ξ : Fin p, ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
            ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) =
            (M : ℝ)⁻¹ * ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ *
            ‖trapKernel A B c ((ξ.val : ℝ) / (p : ℝ) - (t.val : ℝ) / (M : ℝ))‖) := by
          rw [← Finset.mul_sum]; ring
        rw [h1, Finset.sum_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ (M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖ * K := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (trapezoidal_prime_L1_bound hp hB hBp hBA hA2p ((t.val : ℝ) / (M : ℝ))) (norm_nonneg _)
    _ = K * ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖P ((t.val : ℝ) / (M : ℝ))‖) := by
        rw [← Finset.sum_mul]; ring

end Section1TrapKernel

/-! ## Section 2: 1-Term Rational Lyapunov Certificate (`λ = 53/40`) & Dirichlet `L¹` (`A1.2`) -/

section Section2Lyapunov

lemma lyapunovW_periodic (θ : ℝ) : lyapunovW (θ + 1) = lyapunovW θ := by
  unfold lyapunovW
  rw [mul_add, mul_one, Real.sin_add_pi, abs_neg]

lemma lyapunovW_ge_one (θ : ℝ) : 1 ≤ lyapunovW θ := by
  unfold lyapunovW; linarith [abs_nonneg (Real.sin (Real.pi * θ))]

lemma lyapunovW_le_nine_sevenths (θ : ℝ) : lyapunovW θ ≤ 9 / 7 := by
  unfold lyapunovW
  have h1 : |Real.sin (Real.pi * θ)| ≤ 1 := Real.abs_sin_le_one _
  linarith

lemma lyapunovW_eq_sin_on_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    lyapunovW θ = 1 + (2 / 7 : ℝ) * Real.sin (Real.pi * θ) := by
  unfold lyapunovW
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos]))]

/-- **[A1.2a]** Exact 1-term rational Lyapunov transfer step (`c = 2/7`, `λ = 53/40`) for ALL `θ : ℝ`
and BOTH `ε ∈ {false, true}`: driven by `(11236 s² - 16708 s + 6281) / 78400 > 0` (`disc = -3,136,000`). -/
theorem lyapunov_transfer_step (θ : ℝ) (ε : Bool) :
    (if ε then
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW (θ / 2) +
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW (θ / 2 + 1 / 2)
      else
        |Real.cos (Real.pi * (θ / 2))| * lyapunovW (θ / 2) +
        |Real.sin (Real.pi * (θ / 2))| * lyapunovW (θ / 2 + 1 / 2)) ≤
      (53 / 40 : ℝ) * lyapunovW θ := by
  set α : ℝ := Real.pi * (θ / 2)
  set u : ℝ := |Real.cos α|
  set v : ℝ := |Real.sin α|
  set s : ℝ := |Real.sin (Real.pi * θ)|
  have hu : 0 ≤ u := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    rw [sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq α
  have hs_eq : s = 2 * u * v := by
    dsimp only [s, u, v, α]
    rw [show Real.pi * θ = 2 * (Real.pi * (θ / 2)) by ring, Real.sin_two_mul,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have huv_sum_sq : (u + v) ^ 2 = 1 + s := by nlinarith
  have hw_half : lyapunovW (θ / 2) = 1 + (2 / 7 : ℝ) * v := rfl
  have hw_shift : lyapunovW (θ / 2 + 1 / 2) = 1 + (2 / 7 : ℝ) * u := by
    unfold lyapunovW
    rw [show Real.pi * (θ / 2 + 1 / 2) = α + Real.pi / 2 by dsimp [α]; ring,
      Real.sin_add_pi_div_two]
  have hmain : u + v + (2 / 7 : ℝ) ≤ (53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s) := by
    have hdiff_nn : 0 ≤ (53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s) - (2 / 7 : ℝ) := by linarith
    have hsq_pos : (u + v) ^ 2 ≤ ((53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s) - (2 / 7 : ℝ)) ^ 2 := by
      rw [huv_sum_sq]
      nlinarith [sq_nonneg (11236 * s - 8354)]
    nlinarith
  change (if ε then v * lyapunovW (θ / 2) + u * lyapunovW (θ / 2 + 1 / 2)
    else u * lyapunovW (θ / 2) + v * lyapunovW (θ / 2 + 1 / 2)) ≤ (53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s)
  rw [hw_half, hw_shift]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]
    nlinarith
  · simp only [↓reduceIte]
    nlinarith

/-- Gap averaging bound: `(1/2)(w(θ/2) + w(θ/2 + 1/2)) ≤ 1683 / 1400` for ALL `θ : ℝ`. -/
lemma lyapunov_gap_avg_le (θ : ℝ) :
    (1 / 2 : ℝ) * (lyapunovW (θ / 2) + lyapunovW (θ / 2 + 1 / 2)) ≤ 1683 / 1400 := by
  set α : ℝ := Real.pi * (θ / 2)
  set u : ℝ := |Real.cos α|
  set v : ℝ := |Real.sin α|
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]; rw [sq_abs, sq_abs]; exact Real.cos_sq_add_sin_sq α
  have huv_le : u + v ≤ 283 / 200 := by
    have h2 : (u + v) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (u - v)]
    nlinarith [abs_nonneg (Real.cos α), abs_nonneg (Real.sin α)]
  have hw_half : lyapunovW (θ / 2) = 1 + (2 / 7 : ℝ) * v := rfl
  have hw_shift : lyapunovW (θ / 2 + 1 / 2) = 1 + (2 / 7 : ℝ) * u := by
    unfold lyapunovW
    rw [show Real.pi * (θ / 2 + 1 / 2) = α + Real.pi / 2 by dsimp [α]; ring,
      Real.sin_add_pi_div_two]
  rw [hw_half, hw_shift]
  linarith

/-- Active bit immediately following a gap (`g ≥ 1`):
`(u + v) * (1683 / 1400) ≤ (53 / 40) * lyapunovW θ` for ALL `θ : ℝ`! -/
lemma lyapunov_post_gap_step (θ : ℝ) :
    (|Real.cos (Real.pi * (θ / 2))| + |Real.sin (Real.pi * (θ / 2))|) * (1683 / 1400 : ℝ) ≤
      (53 / 40 : ℝ) * lyapunovW θ := by
  set α : ℝ := Real.pi * (θ / 2)
  set u : ℝ := |Real.cos α|
  set v : ℝ := |Real.sin α|
  set s : ℝ := |Real.sin (Real.pi * θ)|
  have hu : 0 ≤ u := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have hs0 : 0 ≤ s := abs_nonneg _
  have hs1 : s ≤ 1 := Real.abs_sin_le_one _
  have huv_sq : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]; rw [sq_abs, sq_abs]; exact Real.cos_sq_add_sin_sq α
  have hs_eq : s = 2 * u * v := by
    dsimp only [s, u, v, α]
    rw [show Real.pi * θ = 2 * (Real.pi * (θ / 2)) by ring, Real.sin_two_mul,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have huv_sum_sq : (u + v) ^ 2 = 1 + s := by nlinarith
  have hsq : ((u + v) * (1683 / 1400 : ℝ)) ^ 2 ≤ ((53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s)) ^ 2 := by
    rw [mul_pow, huv_sum_sq]
    set t : ℝ := 1 - s
    have ht0 : 0 ≤ t := by linarith
    have hs_t : s = 1 - t := by linarith
    rw [hs_t]
    nlinarith [sq_nonneg t]
  change (u + v) * (1683 / 1400 : ℝ) ≤ (53 / 40 : ℝ) * (1 + (2 / 7 : ℝ) * s)
  nlinarith

/-- Norm of one Riesz factor `1 + (-1)^ε e(θ)` equals `2 |sin(π θ)|` or `2 |cos(π θ)|`. -/
lemma norm_one_add_sign_eCircle (ε : Bool) (θ : ℝ) :
    ‖1 + (z2SignR (boolToZ2 ε) : ℂ) * eCircle θ‖ =
      2 * (if ε then |Real.sin (Real.pi * θ)| else |Real.cos (Real.pi * θ)|) := by
  have hhalf : 1 + (z2SignR (boolToZ2 ε) : ℂ) * eCircle θ =
      eCircle (θ / 2) * (eCircle (-(θ / 2)) + (z2SignR (boolToZ2 ε) : ℂ) * eCircle (θ / 2)) := by
    rw [mul_add, ← eCircle_add, ← mul_assoc, mul_comm (eCircle (θ / 2)), mul_assoc, ← eCircle_add]
    simp [show θ / 2 + -(θ / 2) = 0 by ring, show θ / 2 + θ / 2 = θ by ring, eCircle_zero]
  rw [hhalf, norm_mul, norm_eCircle, one_mul]
  have he_pos : eCircle (θ / 2) = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) +
      ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    unfold eCircle
    rw [show 2 * Real.pi * Complex.I * ((θ / 2 : ℝ) : ℂ) = ((Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he_neg : eCircle (-(θ / 2)) = ((Real.cos (Real.pi * θ) : ℝ) : ℂ) -
      ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    rw [← eCircle_conj, he_pos]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  cases ε
  · simp only [boolToZ2, z2SignR_zero, Complex.ofReal_one, one_mul, Bool.false_eq_true, ↓reduceIte]
    rw [he_neg, he_pos]
    rw [show (((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I) +
        (((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.cos (Real.pi * θ) : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · simp only [boolToZ2, z2SignR_one, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, ↓reduceIte]
    rw [he_neg, he_pos]
    rw [show (((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I) +
        -(((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I) =
        ((-2 * Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- 1-periodicity of `subsetRieszProd S a`. -/
lemma subsetRieszProd_periodic {m : ℕ} (S : Finset (Fin m)) (a : Fin m → Bool) (θ : ℝ) :
    subsetRieszProd S a (θ + 1) = subsetRieszProd S a θ := by
  unfold subsetRieszProd
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_add, mul_one]
  have hInt : (((2 ^ j.val : ℕ) : ℝ)) = ((2 ^ j.val : ℤ) : ℝ) := by norm_cast
  rw [hInt, eCircle_add_int]

/-- Dyadic halving identity on `Fin (2 * N)`: pairing `t` and `t + N`. -/
lemma sum_fin_two_mul (N : ℕ) (f : ℕ → ℝ) :
    (∑ t : Fin (2 * N), f t.val) = ∑ t : Fin N, (f t.val + f (t.val + N)) := by
  rw [Fin.sum_univ_eq_sum_range f (2 * N), Fin.sum_univ_eq_sum_range (fun t => f t + f (t + N)) N]
  rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => by rw [add_comm]

/-- 2-state weighted shifted-grid inductive theorem for arbitrary bit-subsets `S ⊆ Fin m`:
for EVERY `m`, `q ≥ 1`, `S ⊆ Fin m`, mask `a`, real shift `α`, and state `b : Bool`,
using `W false θ = lyapunovW θ` and `W true θ = 1683/1400`, the weighted dyadic average is
bounded by `(9/7) * (53/40)^S.card`. -/
theorem subsetRiesz_weighted_shifted_dyadic_avg_le
    {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) (a : Fin m → Bool) (α : ℝ) (b : Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m),
        ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
          (if b then (1683 / 1400 : ℝ) else lyapunovW ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))) ≤
      (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  induction m generalizing b with
  | zero =>
    have hS : S = ∅ := by ext i; exact Fin.elim0 i
    subst hS
    simp only [Finset.card_empty, pow_zero, mul_one, subsetRieszProd, Finset.prod_empty, norm_one,
      one_mul]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hpt : ∀ t : Fin (q * 2 ^ 0),
        (if b then (1683 / 1400 : ℝ) else lyapunovW ((α + (t.val : ℝ)) / (q : ℝ))) ≤ 9 / 7 := by
      intro t
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact lyapunovW_le_nine_sevenths _
      · simp only [↓reduceIte]; norm_num
    calc (q : ℝ)⁻¹ * ∑ t : Fin (q * 2 ^ 0),
            (if b then (1683 / 1400 : ℝ) else lyapunovW ((α + (t.val : ℝ)) / (q : ℝ)))
        ≤ (q : ℝ)⁻¹ * ∑ _t : Fin (q * 2 ^ 0), (9 / 7 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hpt t) (by positivity)
      _ = 9 / 7 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            pow_zero, mul_one]
          have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
          field_simp
  | succ m ih =>
    set N : ℕ := q * 2 ^ m
    have hNpos : 0 < N := by positivity
    have h2N : q * 2 ^ (m + 1) = 2 * N := by dsimp [N]; ring
    let S' : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.succ ∈ S)
    let a' : Fin m → Bool := fun j => a j.succ
    let W : Bool → ℝ → ℝ := fun st φ => if st then (1683 / 1400 : ℝ) else lyapunovW φ
    have hdecomp_prod : ∀ φ : ℝ,
        ‖subsetRieszProd S a φ‖ =
          (if (0 : Fin (m + 1)) ∈ S then
            2 * (if a 0 then |Real.sin (Real.pi * φ)| else |Real.cos (Real.pi * φ)|)
           else 1) * ‖subsetRieszProd S' a' (2 * φ)‖ := by
      intro φ
      have hsplit : subsetRieszProd S a φ =
          (if (0 : Fin (m + 1)) ∈ S then
            (1 + (z2SignR (boolToZ2 (a 0)) : ℂ) * eCircle φ)
           else 1) * subsetRieszProd S' a' (2 * φ) := by
        unfold subsetRieszProd
        have hbi : ∏ j ∈ S.erase 0,
            (1 + (z2SignR (boolToZ2 (a j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * φ)) =
            ∏ j ∈ S',
            (1 + (z2SignR (boolToZ2 (a' j)) : ℂ) * eCircle (((2 ^ j.val : ℕ) : ℝ) * (2 * φ))) := by
          refine Finset.prod_bij (fun j hj => j.pred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
            have hj' := Finset.mem_erase.mp hj
            simpa [Fin.succ_pred] using hj'.2
          · intro j₁ hj₁ j₂ hj₂ hEq
            have := congrArg Fin.succ hEq
            simpa [Fin.succ_pred] using this
          · intro j hj
            exact ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
              (Finset.mem_filter.mp hj).2⟩, Fin.pred_succ j⟩
          · intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            dsimp only [a']
            rw [Fin.succ_pred j hne]
            have hval : j.val = (j.pred hne).val + 1 := by
              have := Fin.val_succ (j.pred hne)
              rw [Fin.succ_pred j hne] at this; exact this
            rw [hval, pow_succ]
            push_cast
            congr 3; ring
        by_cases h0 : (0 : Fin (m + 1)) ∈ S
        · rw [ite_eq_left h0, ← Finset.mul_prod_erase S _ h0, hbi]
          simp [pow_zero]
        · rw [ite_eq_right h0, one_mul, ← Finset.erase_eq_of_notMem h0, hbi]
      rw [hsplit, norm_mul]
      congr 1
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · rw [ite_eq_left h0, ite_eq_left h0]
        exact norm_one_add_sign_eCircle (a 0) φ
      · rw [ite_eq_right h0, ite_eq_right h0, norm_one]
    -- Reindex `Fin (q * 2^(m+1))` as `Fin (2 * N)` and pair `t` with `t + N`.
    have hreidx :
        ((q * 2 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ t : Fin (q * 2 ^ (m + 1)),
            ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
              W b ((α + (t.val : ℝ)) / ((q * 2 ^ (m + 1) : ℕ) : ℝ)) =
        ((N : ℝ)⁻¹) * ∑ t : Fin N,
          ‖subsetRieszProd S' a' ((α + (t.val : ℝ)) / (N : ℝ))‖ *
            ((1 / 2 : ℝ) *
              ((if (0 : Fin (m + 1)) ∈ S then
                  2 * (if a 0 then |Real.sin (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|
                       else |Real.cos (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|)
                else 1) * W b (((α + (t.val : ℝ)) / (N : ℝ)) / 2) +
               (if (0 : Fin (m + 1)) ∈ S then
                  2 * (if a 0 then |Real.cos (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|
                       else |Real.sin (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|)
                else 1) * W b (((α + (t.val : ℝ)) / (N : ℝ)) / 2 + 1 / 2))) := by
      have hcast_eq : (∑ t : Fin (q * 2 ^ (m + 1)),
          ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
            W b ((α + (t.val : ℝ)) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))) =
          ∑ t : Fin (2 * N),
          ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((2 * N : ℕ) : ℝ))‖ *
            W b ((α + (t.val : ℝ)) / ((2 * N : ℕ) : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
            ‖subsetRieszProd S a ((α + (t : ℝ)) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
              W b ((α + (t : ℝ)) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))),
          Fin.sum_univ_eq_sum_range (fun t : ℕ =>
            ‖subsetRieszProd S a ((α + (t : ℝ)) / ((2 * N : ℕ) : ℝ))‖ *
              W b ((α + (t : ℝ)) / ((2 * N : ℕ) : ℝ))), h2N]
      rw [hcast_eq, h2N,
        sum_fin_two_mul N (fun t : ℕ =>
          ‖subsetRieszProd S a ((α + (t : ℝ)) / ((2 * N : ℕ) : ℝ))‖ *
            W b ((α + (t : ℝ)) / ((2 * N : ℕ) : ℝ)))]
      have h2N_R : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [h2N_R, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      set θ : ℝ := (α + (t.val : ℝ)) / (N : ℝ)
      have hφ1 : (α + (t.val : ℝ)) / (2 * (N : ℝ)) = θ / 2 := by dsimp [θ]; ring
      have hφ2 : (α + ((t.val + N : ℕ) : ℝ)) / (2 * (N : ℝ)) = θ / 2 + 1 / 2 := by
        dsimp [θ]; push_cast
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
        field_simp; ring
      rw [hφ1, hφ2, hdecomp_prod (θ / 2), hdecomp_prod (θ / 2 + 1 / 2)]
      have h2φ1 : 2 * (θ / 2) = θ := by ring
      have h2φ2 : 2 * (θ / 2 + 1 / 2) = θ + 1 := by ring
      rw [h2φ1, h2φ2, subsetRieszProd_periodic]
      have hsin_shift : |Real.sin (Real.pi * (θ / 2 + 1 / 2))| = |Real.cos (Real.pi * (θ / 2))| := by
        rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two]
      have hcos_shift : |Real.cos (Real.pi * (θ / 2 + 1 / 2))| = |Real.sin (Real.pi * (θ / 2))| := by
        rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, abs_neg]
      rw [hsin_shift, hcos_shift]
      ring
    -- Apply the 2-state transfer step!
    change ((q * 2 ^ (m + 1) : ℕ) : ℝ)⁻¹ * ∑ t : Fin (q * 2 ^ (m + 1)),
      ‖subsetRieszProd S a _‖ * W b _ ≤ _
    rw [hreidx]
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hcardS : S.card = S'.card + 1 := by
        have hbij : (S.erase 0).card = S'.card := by
          refine Finset.card_bij (fun j hj => j.pred (Finset.mem_erase.mp hj).1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
            simpa [Fin.succ_pred] using (Finset.mem_erase.mp hj).2
          · intro j₁ hj₁ j₂ hj₂ hEq
            have := congrArg Fin.succ hEq
            simpa [Fin.succ_pred] using this
          · intro j hj
            exact ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
              (Finset.mem_filter.mp hj).2⟩, Fin.pred_succ j⟩
        rw [← hbij, Finset.card_erase_of_mem h0]
        have := Finset.card_pos.mpr ⟨0, h0⟩; omega
      have hstep : ∀ t : Fin N,
          (1 / 2 : ℝ) *
            ((if (0 : Fin (m + 1)) ∈ S then
                2 * (if a 0 then |Real.sin (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|
                     else |Real.cos (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|)
              else 1) * W b (((α + (t.val : ℝ)) / (N : ℝ)) / 2) +
             (if (0 : Fin (m + 1)) ∈ S then
                2 * (if a 0 then |Real.cos (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|
                     else |Real.sin (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|)
              else 1) * W b (((α + (t.val : ℝ)) / (N : ℝ)) / 2 + 1 / 2)) ≤
          (53 / 40 : ℝ) * W false ((α + (t.val : ℝ)) / (N : ℝ)) := by
        intro t
        simp only [h0, ↓reduceIte]
        set θ : ℝ := (α + (t.val : ℝ)) / (N : ℝ)
        cases b
        · simp only [W, Bool.false_eq_true, ↓reduceIte]
          have htr := lyapunov_transfer_step θ (a 0)
          cases ha0 : a 0 <;> simp only [ha0, Bool.false_eq_true, ↓reduceIte] at htr ⊢ <;> linarith
        · simp only [W, ↓reduceIte, Bool.false_eq_true]
          have hpg := lyapunov_post_gap_step θ
          cases ha0 : a 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
      calc (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd S' a' _‖ * _
          ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd S' a' ((α + (t.val : ℝ)) / (N : ℝ))‖ *
              ((53 / 40 : ℝ) * W false ((α + (t.val : ℝ)) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hstep t) (norm_nonneg _))
              (by positivity)
        _ = (53 / 40 : ℝ) * (((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
              ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd S' a' ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                W false ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))) := by
            simp only [N]
            have hpull : (∑ t : Fin (q * 2 ^ m),
                ‖subsetRieszProd S' a' ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                  ((53 / 40 : ℝ) * W false ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ)))) =
                (53 / 40 : ℝ) * ∑ t : Fin (q * 2 ^ m),
                  ‖subsetRieszProd S' a' ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                    W false ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
            rw [hpull]; ring
        _ ≤ (53 / 40 : ℝ) * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S'.card) :=
            mul_le_mul_of_nonneg_left (ih S' a' false) (by norm_num)
        _ = (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by rw [hcardS, pow_succ]; ring
    · have hcardS : S.card = S'.card := by
        refine Finset.card_bij (fun j hj => j.pred (fun h => h0 (h ▸ hj))) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
          simpa [Fin.succ_pred] using hj
        · intro j₁ hj₁ j₂ hj₂ hEq
          have := congrArg Fin.succ hEq
          simpa [Fin.succ_pred] using this
        · intro j hj
          exact ⟨j.succ, (Finset.mem_filter.mp hj).2, Fin.pred_succ j⟩
      have hstep : ∀ t : Fin N,
          (1 / 2 : ℝ) *
            ((if (0 : Fin (m + 1)) ∈ S then
                2 * (if a 0 then |Real.sin (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|
                     else |Real.cos (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|)
              else 1) * W b (((α + (t.val : ℝ)) / (N : ℝ)) / 2) +
             (if (0 : Fin (m + 1)) ∈ S then
                2 * (if a 0 then |Real.cos (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|
                     else |Real.sin (Real.pi * (((α + (t.val : ℝ)) / (N : ℝ)) / 2))|)
              else 1) * W b (((α + (t.val : ℝ)) / (N : ℝ)) / 2 + 1 / 2)) ≤
          W true ((α + (t.val : ℝ)) / (N : ℝ)) := by
        intro t
        simp only [h0, ↓reduceIte, one_mul]
        cases b
        · simp only [W, Bool.false_eq_true, ↓reduceIte]
          exact lyapunov_gap_avg_le _
        · simp only [W, ↓reduceIte]; norm_num
      calc (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd S' a' _‖ * _
          ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd S' a' ((α + (t.val : ℝ)) / (N : ℝ))‖ *
              W true ((α + (t.val : ℝ)) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hstep t) (norm_nonneg _))
              (by positivity)
        _ ≤ (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S'.card := ih S' a' true
        _ = (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by rw [hcardS]

/-- **[A1.2b — Shifted Uniform Subset]** For EVERY subset `S ⊆ Fin m`, EVERY mask `a`,
EVERY `q ≥ 1`, and EVERY real shift `α : ℝ`:
`(1 / (q * 2^m)) ∑_{t < q * 2^m} ‖subsetRieszProd S a ((α + t) / (q * 2^m))‖ ≤ (9/7) * (53/40)^|S|`. -/
theorem subset_riesz_shifted_dyadic_L1_le
    {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) (a : Fin m → Bool) (α : ℝ) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  have h1 : ∑ t : Fin (q * 2 ^ m),
      ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
      ∑ t : Fin (q * 2 ^ m),
        ‖subsetRieszProd S a ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
          lyapunovW ((α + (t.val : ℝ)) / ((q * 2 ^ m : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    exact le_mul_of_one_le_right (norm_nonneg _) (lyapunovW_ge_one _)
  have h2 := subsetRiesz_weighted_shifted_dyadic_avg_le hq S a α false
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

/-- **[A1.2b — Unshifted Uniform Subset]** Standard unshifted form (`α = 0`). -/
theorem subset_riesz_dyadic_L1_le
    {m q : ℕ} (hq : 1 ≤ q) (S : Finset (Fin m)) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd S a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  simpa using subset_riesz_shifted_dyadic_L1_le hq S a 0

/-- Tighter full-cube (`S = Finset.univ`) weighted average keeping the exact base-grid `q` average! -/
theorem walsh_riesz_weighted_dyadic_avg_le
    {m q : ℕ} (hq : 1 ≤ q) (a : Fin m → Bool) :
    ((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (q * 2 ^ m),
        ‖walshRieszSum a ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
          lyapunovW ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)) ≤
      ((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW ((r.val : ℝ) / (q : ℝ))) * (53 / 40 : ℝ) ^ m := by
  simp_rw [walshRieszSum_eq_subsetRieszProd_univ]
  induction m with
  | zero =>
    simp only [subsetRieszProd, Finset.univ_eq_empty, Finset.prod_empty, norm_one, one_mul,
      pow_zero, mul_one]
    have hsum : (∑ t : Fin (q * 2 ^ 0), lyapunovW ((t.val : ℝ) / (q : ℝ))) =
        ∑ r : Fin q, lyapunovW ((r.val : ℝ) / (q : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => lyapunovW ((t : ℝ) / (q : ℝ))),
        Fin.sum_univ_eq_sum_range (fun r : ℕ => lyapunovW ((r : ℝ) / (q : ℝ)))]
      simp
    rw [hsum]
  | succ m ih =>
    set N : ℕ := q * 2 ^ m
    have hNpos : 0 < N := by positivity
    have h2N : q * 2 ^ (m + 1) = 2 * N := by dsimp [N]; ring
    let a' : Fin m → Bool := fun j => a j.succ
    have hdecomp : ∀ φ : ℝ,
        ‖subsetRieszProd Finset.univ a φ‖ =
          2 * (if a 0 then |Real.sin (Real.pi * φ)| else |Real.cos (Real.pi * φ)|) *
            ‖subsetRieszProd Finset.univ a' (2 * φ)‖ := by
      intro φ
      unfold subsetRieszProd
      rw [Fin.prod_univ_succ, norm_mul, Fin.val_zero, pow_zero, Nat.cast_one, one_mul,
        norm_one_add_sign_eCircle (a 0) φ]
      congr 1
      refine congrArg norm (Finset.prod_congr rfl fun j _ => ?_)
      simp only [a', Fin.val_succ, pow_succ]
      congr 3; push_cast; ring
    have hreidx :
        ((q * 2 ^ (m + 1) : ℕ) : ℝ)⁻¹ *
          ∑ t : Fin (q * 2 ^ (m + 1)),
            ‖subsetRieszProd Finset.univ a ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
              lyapunovW ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ)) =
        (N : ℝ)⁻¹ * ∑ t : Fin N,
          ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / (N : ℝ))‖ *
            ((if a 0 then
                |Real.sin (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                  lyapunovW (((t.val : ℝ) / (N : ℝ)) / 2) +
                |Real.cos (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                  lyapunovW (((t.val : ℝ) / (N : ℝ)) / 2 + 1 / 2)
              else
                |Real.cos (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                  lyapunovW (((t.val : ℝ) / (N : ℝ)) / 2) +
                |Real.sin (Real.pi * (((t.val : ℝ) / (N : ℝ)) / 2))| *
                  lyapunovW (((t.val : ℝ) / (N : ℝ)) / 2 + 1 / 2))) := by
      have hcast_eq : (∑ t : Fin (q * 2 ^ (m + 1)),
          ‖subsetRieszProd Finset.univ a ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
            lyapunovW ((t.val : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))) =
          ∑ t : Fin (2 * N),
          ‖subsetRieszProd Finset.univ a ((t.val : ℝ) / ((2 * N : ℕ) : ℝ))‖ *
            lyapunovW ((t.val : ℝ) / ((2 * N : ℕ) : ℝ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t : ℕ =>
            ‖subsetRieszProd Finset.univ a ((t : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))‖ *
              lyapunovW ((t : ℝ) / ((q * 2 ^ (m + 1) : ℕ) : ℝ))),
          Fin.sum_univ_eq_sum_range (fun t : ℕ =>
            ‖subsetRieszProd Finset.univ a ((t : ℝ) / ((2 * N : ℕ) : ℝ))‖ *
              lyapunovW ((t : ℝ) / ((2 * N : ℕ) : ℝ))), h2N]
      rw [hcast_eq, h2N,
        sum_fin_two_mul N (fun t : ℕ =>
          ‖subsetRieszProd Finset.univ a ((t : ℝ) / ((2 * N : ℕ) : ℝ))‖ *
            lyapunovW ((t : ℝ) / ((2 * N : ℕ) : ℝ)))]
      have h2N_R : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [h2N_R, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      set θ : ℝ := (t.val : ℝ) / (N : ℝ)
      have hφ1 : (t.val : ℝ) / (2 * (N : ℝ)) = θ / 2 := by dsimp [θ]; ring
      have hφ2 : ((t.val + N : ℕ) : ℝ) / (2 * (N : ℝ)) = θ / 2 + 1 / 2 := by
        dsimp [θ]; push_cast
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
        field_simp
      rw [hφ1, hφ2, hdecomp (θ / 2), hdecomp (θ / 2 + 1 / 2)]
      rw [show 2 * (θ / 2) = θ by ring, show 2 * (θ / 2 + 1 / 2) = θ + 1 by ring,
        subsetRieszProd_periodic]
      have hsin_shift : |Real.sin (Real.pi * (θ / 2 + 1 / 2))| = |Real.cos (Real.pi * (θ / 2))| := by
        rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two]
      have hcos_shift : |Real.cos (Real.pi * (θ / 2 + 1 / 2))| = |Real.sin (Real.pi * (θ / 2))| := by
        rw [show Real.pi * (θ / 2 + 1 / 2) = Real.pi * (θ / 2) + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, abs_neg]
      rw [hsin_shift, hcos_shift]
      cases a 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    rw [hreidx]
    calc (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd Finset.univ a' _‖ * _
        ≤ (N : ℝ)⁻¹ * ∑ t : Fin N, ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / (N : ℝ))‖ *
            ((53 / 40 : ℝ) * lyapunovW ((t.val : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (lyapunov_transfer_step _ (a 0)) (norm_nonneg _))
            (by positivity)
      _ = (53 / 40 : ℝ) * (((q * 2 ^ m : ℕ) : ℝ)⁻¹ *
            ∑ t : Fin (q * 2 ^ m), ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
              lyapunovW ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))) := by
          simp only [N]
          have hpull : (∑ t : Fin (q * 2 ^ m),
              ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                ((53 / 40 : ℝ) * lyapunovW ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)))) =
              (53 / 40 : ℝ) * ∑ t : Fin (q * 2 ^ m),
                ‖subsetRieszProd Finset.univ a' ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ))‖ *
                  lyapunovW ((t.val : ℝ) / ((q * 2 ^ m : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
          rw [hpull]; ring
      _ ≤ (53 / 40 : ℝ) * (((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW ((r.val : ℝ) / (q : ℝ))) *
            (53 / 40 : ℝ) ^ m) := mul_le_mul_of_nonneg_left (ih a') (by norm_num)
      _ = ((q : ℝ)⁻¹ * ∑ r : Fin q, lyapunovW ((r.val : ℝ) / (q : ℝ))) * (53 / 40 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; ring

/-- Tight `q = 4` base-grid prefactor: `(1/4) ∑_{r < 4} w(r/4) = 1 + (1 + √2)/14 ≤ 164143 / 140000`. -/
lemma lyapunovW_avg_q4_le :
    (4 : ℝ)⁻¹ * ∑ r : Fin 4, lyapunovW ((r.val : ℝ) / 4) ≤ 164143 / 140000 := by
  have hsum : (∑ r : Fin 4, lyapunovW ((r.val : ℝ) / 4)) =
      lyapunovW 0 + lyapunovW (1 / 4) + lyapunovW (1 / 2) + lyapunovW (3 / 4) := by
    rw [Fin.sum_univ_four]
    norm_num
  have h0 : lyapunovW 0 = 1 := by simp [lyapunovW]
  have h2 : lyapunovW (1 / 2) = 9 / 7 := by
    unfold lyapunovW
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have h1 : lyapunovW (1 / 4) = 1 + (2 / 7 : ℝ) * (Real.sqrt 2 / 2) := by
    unfold lyapunovW
    rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      abs_of_nonneg (by positivity)]
  have h3 : lyapunovW (3 / 4) = 1 + (2 / 7 : ℝ) * (Real.sqrt 2 / 2) := by
    unfold lyapunovW
    rw [show Real.pi * (3 / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
  have hsqrt2 : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [hsum, h0, h1, h2, h3]
  linarith

/-- Tight full-cube (`q = 4`) dyadic `L¹` bound for `walshRieszSum`: `≤ (164143 / 140000) * (53/40)^m`. -/
theorem walsh_riesz_q4_dyadic_L1_le {m : ℕ} (a : Fin m → Bool) :
    ((4 * 2 ^ m : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (4 * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((4 * 2 ^ m : ℕ) : ℝ))‖ ≤
        (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ m := by
  have h1 : ∑ t : Fin (4 * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((4 * 2 ^ m : ℕ) : ℝ))‖ ≤
      ∑ t : Fin (4 * 2 ^ m), ‖walshRieszSum a ((t.val : ℝ) / ((4 * 2 ^ m : ℕ) : ℝ))‖ *
        lyapunovW ((t.val : ℝ) / ((4 * 2 ^ m : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun t _ => le_mul_of_one_le_right (norm_nonneg _) (lyapunovW_ge_one _)
  calc _ ≤ ((4 * 2 ^ m : ℕ) : ℝ)⁻¹ * ∑ t : Fin (4 * 2 ^ m),
            ‖walshRieszSum a ((t.val : ℝ) / ((4 * 2 ^ m : ℕ) : ℝ))‖ *
              lyapunovW ((t.val : ℝ) / ((4 * 2 ^ m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ((4 : ℝ)⁻¹ * ∑ r : Fin 4, lyapunovW ((r.val : ℝ) / 4)) * (53 / 40 : ℝ) ^ m :=
        walsh_riesz_weighted_dyadic_avg_le (by omega) a
    _ ≤ (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right lyapunovW_avg_q4_le (by positivity)

/-- **[A1.2c — Half-Cube Tight Modulus `L¹` Bound]** For ANY modulus `p` with `2^m < p < 2^(m+1)`
and ANY mask `a : Fin m → Bool` (ZERO `MeasureTheory`!):
`(1/p) ∑_{ξ < p} ‖walshRieszSum a (ξ/p)‖ ≤ K_half * (164143 / 140000) * (53/40)^m`. -/
theorem modulus_walsh_riesz_L1_le_tight
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (a : Fin m → Bool) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ m := by
  let e := Equiv.ofBijective _ (@bitDecode_bijective_fin m)
  let coeff : Fin (2 ^ m) → ℂ := fun n => (z2SignR (bitInner a (e.symm n)) : ℂ)
  have hpoly : ∀ φ : ℝ, walshRieszSum a φ =
      ∑ n : Fin (2 ^ m), coeff n * eCircle ((n.val : ℝ) * φ) := by
    intro φ
    unfold walshRieszSum
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hev : (e x).val = bitDecode x := rfl
    simp [coeff, hev]
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h2mp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  set B : ℕ := 2 ^ (m - 1)
  set A : ℕ := 2 ^ (m + 1)
  set M : ℕ := 4 * 2 ^ m
  have hp_pos : 0 < p := by omega
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBp : B ≤ p := by omega
  have hBA : B < A := by omega
  have hA2p : A < 2 * p := by omega
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have htr := trigPoly_modulus_L1_le_grid_L1 hp_pos hB_pos hBp hBA hA2p hM_pos
    (c := B) (N := 2 ^ m) (by omega) (by omega) (by omega) (by omega) coeff
  dsimp only at htr
  simp_rw [← hpoly] at htr
  have hAB : (A - B : ℕ) = 3 * B := by omega
  have hA4B : A = 4 * B := by omega
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hK_eq :
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) =
      (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have hmax : max (0 : ℝ) (1 - (p : ℝ) / (A : ℝ)) = 1 - (p : ℝ) / (A : ℝ) := by
      apply max_eq_right
      have : (p : ℝ) / (A : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hhi.le)
      linarith
    have hA_eq : (A : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := rfl
    rw [hmax, ← hA_eq, hAB, hA4B]
    push_cast
    field_simp
    ring
  rw [hK_eq] at htr
  have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have : (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast hhi.le)
    linarith
  calc _ ≤ _ * ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖) := htr
    _ ≤ _ * ((164143 / 140000 : ℝ) * (53 / 40 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (walsh_riesz_q4_dyadic_L1_le a) hKnn
    _ = _ := by ring

/-- **[A1.2c — Arbitrary Subset Half-Cube Modulus `L¹` Bound]** For ANY `S ⊆ Fin m` and `2^m < p < 2^(m+1)`. -/
theorem modulus_subset_riesz_L1_le
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (S : Finset (Fin m)) (a : Fin m → Bool) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖subsetRieszProd S a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card := by
  let e := Equiv.ofBijective _ (@bitDecode_bijective_fin m)
  let coeff : Fin (2 ^ m) → ℂ := fun n =>
    if ∀ j : Fin m, j ∉ S → e.symm n j = false then (z2SignR (bitInner a (e.symm n)) : ℂ) else 0
  have hpoly : ∀ φ : ℝ, subsetRieszProd S a φ =
      ∑ n : Fin (2 ^ m), coeff n * eCircle ((n.val : ℝ) * φ) := by
    intro φ
    rw [subsetRieszProd_eq_trigPoly]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hev : (e x).val = bitDecode x := rfl
    simp [coeff, hev]
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h2mp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  set B : ℕ := 2 ^ (m - 1)
  set A : ℕ := 2 ^ (m + 1)
  set M : ℕ := 4 * 2 ^ m
  have hp_pos : 0 < p := by omega
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have htr := trigPoly_modulus_L1_le_grid_L1 (N := 2 ^ m) (p := p) (A := A) (B := B) (c := B) (M := M)
    hp_pos hB_pos (by omega) (by omega) (by omega)
    hM_pos (by omega) (by omega) (by omega) (by omega) coeff
  dsimp only at htr
  simp_rw [← hpoly] at htr
  have hAB : (A - B : ℕ) = 3 * B := by omega
  have hA4B : A = 4 * B := by omega
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hK_eq :
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) =
      (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have hmax : max (0 : ℝ) (1 - (p : ℝ) / (A : ℝ)) = 1 - (p : ℝ) / (A : ℝ) := by
      apply max_eq_right
      have : (p : ℝ) / (A : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hhi.le)
      linarith
    have hA_eq : (A : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := rfl
    rw [hmax, ← hA_eq, hAB, hA4B]
    push_cast; field_simp; ring
  rw [hK_eq] at htr
  have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have : (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast hhi.le)
    linarith
  calc _ ≤ _ * ((M : ℝ)⁻¹ * ∑ t : Fin M, ‖subsetRieszProd S a ((t.val : ℝ) / (M : ℝ))‖) := htr
    _ ≤ _ * ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ S.card) :=
        mul_le_mul_of_nonneg_left (subset_riesz_dyadic_L1_le (by omega) S a) hKnn
    _ = _ := by ring

/-! ### Elementary Sharp Discrete Dirichlet `L¹` Bounds (`(2/π) ln L + 2`) -/

/-- Elementary sharp sine reciprocal bound on `(0, π/2]`: `1 / sin x ≤ 1 / x + x / 3`. -/
lemma inv_sin_le_inv_add_div_three {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ Real.pi / 2) :
    (Real.sin x)⁻¹ ≤ x⁻¹ + x / 3 := by
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcube : x - x ^ 3 / 6 < Real.sin x := Real.sin_gt_sub_cube hx0
  have hpi_le : Real.pi / 2 ≤ 1.6 := by linarith [Real.pi_lt_d2]
  have hx_sq : x ^ 2 ≤ 3 := by nlinarith
  have hmul : x ≤ (1 + x ^ 2 / 3) * Real.sin x := by
    have hpoly : x ≤ (1 + x ^ 2 / 3) * (x - x ^ 3 / 6) := by
      have : (1 + x ^ 2 / 3) * (x - x ^ 3 / 6) - x = x ^ 3 * (3 - x ^ 2) / 18 := by ring
      nlinarith [pow_pos hx0 3]
    nlinarith [sq_nonneg x]
  have hrew : x⁻¹ + x / 3 = (1 + x ^ 2 / 3) / x := by field_simp
  rw [hrew, inv_eq_one_div, div_le_div_iff₀ hsin_pos hx0]
  linarith

/-- Harmonic sum upper bound: `∑_{k=1}^n (1/k : ℝ) ≤ Real.log n + 1` for `1 ≤ n`. -/
lemma harmonic_sum_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ ≤ Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have ihm := ih hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hmp1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h1 : (1 : ℝ) - ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hmp1_pos)
          linarith
        rw [Real.log_div hm_pos.ne' hmp1_pos.ne'] at h1
        have hdiff : (1 : ℝ) - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- Geometric-sum bound `‖∑_{v=0}^{Q-1} e(v φ)‖ ≤ 1 / |sin(π φ)|` whenever `sin(π φ) ≠ 0`. -/
lemma norm_dirichlet_le_inv_abs_sin (Q : ℕ) {φ : ℝ} (hsin : Real.sin (Real.pi * φ) ≠ 0) :
    ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * φ)‖ ≤ |Real.sin (Real.pi * φ)|⁻¹ := by
  set z : ℂ := eCircle φ
  have h1z_norm : ‖z - 1‖ = 2 * |Real.sin (Real.pi * φ)| := by
    have hfac : z - 1 = eCircle (φ / 2) * (eCircle (φ / 2) - eCircle (-(φ / 2))) := by
      rw [mul_sub, ← eCircle_add, ← eCircle_add]
      simp [z, show φ / 2 + φ / 2 = φ by ring, show φ / 2 + -(φ / 2) = 0 by ring, eCircle_zero]
    rw [hfac, norm_mul, norm_eCircle, one_mul]
    have he_pos : eCircle (φ / 2) = ((Real.cos (Real.pi * φ) : ℝ) : ℂ) +
        ((Real.sin (Real.pi * φ) : ℝ) : ℂ) * Complex.I := by
      unfold eCircle
      rw [show 2 * Real.pi * Complex.I * ((φ / 2 : ℝ) : ℂ) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have he_neg : eCircle (-(φ / 2)) = ((Real.cos (Real.pi * φ) : ℝ) : ℂ) -
        ((Real.sin (Real.pi * φ) : ℝ) : ℂ) * Complex.I := by
      rw [← eCircle_conj, he_pos]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [he_pos, he_neg]
    rw [show (((Real.cos (Real.pi * φ) : ℝ) : ℂ) + ((Real.sin (Real.pi * φ) : ℝ) : ℂ) * Complex.I) -
        (((Real.cos (Real.pi * φ) : ℝ) : ℂ) - ((Real.sin (Real.pi * φ) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.sin (Real.pi * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hz_ne : z ≠ 1 := by
    intro h
    have : ‖z - 1‖ = 0 := by simp [h]
    rw [h1z_norm] at this
    exact hsin (abs_eq_zero.mp (by linarith))
  have hsum : ∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * φ) = ∑ v ∈ Finset.range Q, z ^ v :=
    Finset.sum_congr rfl fun v _ => eCircle_mul_nat v φ
  rw [hsum]
  have hgeom := geom_sum_mul z Q
  have hnorm_mul : ‖∑ v ∈ Finset.range Q, z ^ v‖ * ‖z - 1‖ = ‖z ^ Q - 1‖ := by
    rw [← norm_mul, hgeom]
  have hnum_le : ‖z ^ Q - 1‖ ≤ 2 := by
    calc ‖z ^ Q - 1‖ ≤ ‖z ^ Q‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ Q + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_eCircle, one_pow]; norm_num
  have hsin_pos : 0 < |Real.sin (Real.pi * φ)| := abs_pos.mpr hsin
  rw [h1z_norm] at hnorm_mul
  rw [inv_eq_one_div, le_div_iff₀ hsin_pos]
  linarith

/-- Sharp discrete Dirichlet `L¹` bound on an even grid `Fin (2 * H)` (`H ≥ 1`, `Q ≤ 2 * H`):
`(1 / (2 * H)) ∑_{t < 2 * H} ‖∑_{v < Q} e(v t / (2 * H))‖ ≤ (2 / π) ln (2 * H) + 2`. -/
theorem discrete_dirichlet_even_grid_L1_le {H Q : ℕ} (hH : 1 ≤ H) (hQH : Q ≤ 2 * H) :
    ((2 * H : ℕ) : ℝ)⁻¹ *
      ∑ t : Fin (2 * H), ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t.val : ℝ) / ((2 * H : ℕ) : ℝ)))‖ ≤
        (2 / Real.pi) * Real.log ((2 * H : ℕ) : ℝ) + 2 := by
  set L : ℕ := 2 * H
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hsplit : (∑ t : Fin L, ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t.val : ℝ) / (L : ℝ)))‖) =
      ‖∑ v ∈ Finset.range Q, eCircle 0‖ +
      ∑ t ∈ Finset.Icc 1 (L - 1), ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t : ℝ) / (L : ℝ)))‖ := by
    rw [Fin.sum_univ_eq_sum_range (fun t => ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t : ℝ) / (L : ℝ)))‖) L]
    have hL1 : L = (L - 1) + 1 := by omega
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < L)]
    rw [show Finset.Ico 1 L = Finset.Icc 1 (L - 1) by ext k; simp; omega]
    simp
  have ht0 : ‖∑ v ∈ Finset.range Q, eCircle 0‖ ≤ (L : ℝ) := by
    simp only [eCircle_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    exact_mod_cast hQH
  have hmid :
      (∑ t ∈ Finset.Icc 1 (L - 1),
        ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t : ℝ) / (L : ℝ)))‖) ≤
      2 * ∑ t ∈ Finset.Icc 1 H, (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ := by
    have hpt : ∀ t ∈ Finset.Icc 1 (L - 1),
        ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t : ℝ) / (L : ℝ)))‖ ≤
          (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ := by
      intro t ht
      have htb := Finset.mem_Icc.mp ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
      have hpos : 0 < Real.sin (Real.pi * ((t : ℝ) / (L : ℝ))) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by
            have hlt : (t : ℝ) / (L : ℝ) < 1 := (div_lt_one hLpos).mpr (by exact_mod_cast (by omega : t < L))
            nlinarith [Real.pi_pos])
      have hle := norm_dirichlet_le_inv_abs_sin Q hpos.ne'
      rw [abs_of_pos hpos, ← mul_div_assoc] at hle
      exact hle
    have h1 := Finset.sum_le_sum hpt
    have hpart : Finset.Icc 1 (L - 1) = Finset.Icc 1 (H - 1) ∪ {H} ∪ Finset.Icc (H + 1) (L - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hsym : ∑ t ∈ Finset.Icc (H + 1) (L - 1), (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ =
        ∑ t ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ := by
      refine Finset.sum_bij (fun t _ => L - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        exact ⟨L - s, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro t ht
        have htb := Finset.mem_Icc.mp ht
        have hle : t ≤ L := by omega
        rw [Nat.cast_sub hle, show Real.pi * ((L : ℝ) - (t : ℝ)) / (L : ℝ) =
            Real.pi - Real.pi * (t : ℝ) / (L : ℝ) by field_simp, Real.sin_pi_sub]
    have hsinH : (Real.sin (Real.pi * (H : ℝ) / (L : ℝ)))⁻¹ = 1 := by
      rw [show Real.pi * (H : ℝ) / (L : ℝ) = Real.pi / 2 by dsimp [L]; push_cast; field_simp,
        Real.sin_pi_div_two, inv_one]
    have hsum_full :
        ∑ t ∈ Finset.Icc 1 (L - 1), (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ =
        2 * (∑ t ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹) + 1 := by
      rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, hsym, hsinH]
      · ring
      · rw [Finset.disjoint_singleton_right]; simp; omega
      · rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hk1 hk2; omega
    have hsum_H :
        ∑ t ∈ Finset.Icc 1 H, (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ =
        (∑ t ∈ Finset.Icc 1 (H - 1), (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹) + 1 := by
      have hH_eq : H = (H - 1) + 1 := by omega
      conv_lhs => rw [hH_eq]
      rw [Finset.sum_Icc_succ_top (by omega), ← hH_eq, hsinH]
    linarith
  have hsum_H_bound :
      (2 / (L : ℝ)) * ∑ t ∈ Finset.Icc 1 H, (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ ≤
      (2 / Real.pi) * Real.log (L : ℝ) + 1 := by
    have hpt : ∀ t ∈ Finset.Icc 1 H,
        (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ ≤
          ((L : ℝ) / Real.pi) * (t : ℝ)⁻¹ + Real.pi * (t : ℝ) / (3 * (L : ℝ)) := by
      intro t ht
      have htb := Finset.mem_Icc.mp ht
      have hx0 : 0 < Real.pi * (t : ℝ) / (L : ℝ) := by
        have ht0' : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
        positivity
      have hx1 : Real.pi * (t : ℝ) / (L : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hLpos (by norm_num)]
        have : (2 * t : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * t ≤ L)
        nlinarith [Real.pi_pos]
      have hinv := inv_sin_le_inv_add_div_three hx0 hx1
      rw [show (Real.pi * (t : ℝ) / (L : ℝ))⁻¹ = ((L : ℝ) / Real.pi) * (t : ℝ)⁻¹ by field_simp,
        show Real.pi * (t : ℝ) / (L : ℝ) / 3 = Real.pi * (t : ℝ) / (3 * (L : ℝ)) by ring] at hinv
      exact hinv
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hharm := harmonic_sum_le_log_add_one hH
    have hlin_sum : ∑ t ∈ Finset.Icc 1 H, Real.pi * (t : ℝ) / (3 * (L : ℝ)) ≤
        Real.pi * (H + 1 : ℝ) / 12 := by
      have hrew : ∑ t ∈ Finset.Icc 1 H, Real.pi * (t : ℝ) / (3 * (L : ℝ)) =
          (Real.pi / (3 * (L : ℝ))) * ∑ t ∈ Finset.Icc 1 H, (t : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      have hgauss_aux : ∀ n : ℕ, 1 ≤ n → ∑ t ∈ Finset.Icc 1 n, (t : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
        intro n hn
        induction n with
        | zero => omega
        | succ k ihk =>
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · norm_num
          · rw [Finset.sum_Icc_succ_top (by omega), ihk hk]; push_cast; ring
      have hgauss := hgauss_aux H hH
      rw [hrew, hgauss]
      have hL2H : (L : ℝ) = 2 * (H : ℝ) := by dsimp [L]; push_cast; ring
      rw [hL2H]; field_simp; ring_nf; exact le_rfl
    have hlog_split : Real.log (H : ℝ) = Real.log (L : ℝ) - Real.log 2 := by
      have hL2H : (L : ℝ) = 2 * (H : ℝ) := by dsimp [L]; push_cast; ring
      rw [hL2H, Real.log_mul two_ne_zero hHpos.ne']; ring
    have hconst : (2 / Real.pi) * (1 - Real.log 2) + Real.pi / 6 ≤ 1 := by
      have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
      have hlog2_lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1' : (2 / Real.pi) * (1 - Real.log 2) < 0.25 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]; linarith
      linarith
    have hH1_div : (2 / (L : ℝ)) * (Real.pi * ((H : ℝ) + 1) / 12) ≤ Real.pi / 6 := by
      have hL2H : (L : ℝ) = 2 * (H : ℝ) := by dsimp [L]; push_cast; ring
      rw [hL2H]
      have h1leH : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have h2 : ((H : ℝ) + 1) / (H : ℝ) ≤ 2 := by rw [div_le_iff₀ hHpos]; linarith
      have hrew : (2 / (2 * (H : ℝ))) * (Real.pi * ((H : ℝ) + 1) / 12) =
          (Real.pi / 12) * (((H : ℝ) + 1) / (H : ℝ)) := by field_simp
      rw [hrew]; nlinarith [Real.pi_pos]
    calc (2 / (L : ℝ)) * ∑ t ∈ Finset.Icc 1 H, (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹
        ≤ (2 / (L : ℝ)) * (((L : ℝ) / Real.pi) * ∑ t ∈ Finset.Icc 1 H, (t : ℝ)⁻¹ +
            ∑ t ∈ Finset.Icc 1 H, Real.pi * (t : ℝ) / (3 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / Real.pi) * (∑ t ∈ Finset.Icc 1 H, (t : ℝ)⁻¹) +
          (2 / (L : ℝ)) * (∑ t ∈ Finset.Icc 1 H, Real.pi * (t : ℝ) / (3 * (L : ℝ))) := by
          field_simp
      _ ≤ (2 / Real.pi) * (Real.log (H : ℝ) + 1) +
          (2 / (L : ℝ)) * (Real.pi * ((H : ℝ) + 1) / 12) := by
          gcongr
      _ ≤ (2 / Real.pi) * (Real.log (L : ℝ) - Real.log 2 + 1) + Real.pi / 6 := by
          rw [hlog_split]; linarith
      _ = (2 / Real.pi) * Real.log (L : ℝ) + ((2 / Real.pi) * (1 - Real.log 2) + Real.pi / 6) := by
          ring
      _ ≤ (2 / Real.pi) * Real.log (L : ℝ) + 1 := by linarith
  rw [hsplit]
  have hfinal : (L : ℝ)⁻¹ * (‖∑ v ∈ Finset.range Q, eCircle 0‖ +
      ∑ t ∈ Finset.Icc 1 (L - 1), ‖∑ v ∈ Finset.range Q, eCircle ((v : ℝ) * ((t : ℝ) / (L : ℝ)))‖) ≤
      1 + (2 / (L : ℝ)) * ∑ t ∈ Finset.Icc 1 H, (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ := by
    have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
    calc _ ≤ (L : ℝ)⁻¹ * ((L : ℝ) + 2 * ∑ t ∈ Finset.Icc 1 H, (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹) :=
          mul_le_mul_of_nonneg_left (add_le_add ht0 hmid) (by positivity)
      _ = 1 + (2 / (L : ℝ)) * ∑ t ∈ Finset.Icc 1 H, (Real.sin (Real.pi * (t : ℝ) / (L : ℝ)))⁻¹ := by
          field_simp
  linarith

/-- Prime/odd-modulus shifted geometric-sum `L¹` bound for arbitrary frequency `θ : ℝ`:
`(1/p) ∑_{ξ < p} ‖∑_{x < p} e(x (θ - ξ/p))‖ ≤ Real.log p + 3` for every odd `p ≥ 3`. -/
theorem shifted_geometric_modulus_L1_le {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) (θ : ℝ) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (θ - (ξ.val : ℝ) / (p : ℝ)))‖ ≤
      Real.log (p : ℝ) + 3 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hodd_k : ∃ H : ℕ, p = 2 * H + 1 ∧ 1 ≤ H := by
    rcases hodd with ⟨H, rfl⟩; exact ⟨H, rfl, by omega⟩
  rcases hodd_k with ⟨H, hp_eq, hH⟩
  -- Pick integer `k₀ = ⌊p * θ⌋` so `p * θ - k₀ ∈ [0, 1)`.
  set k₀ : ℤ := ⌊(p : ℝ) * θ⌋
  set δ : ℝ := (p : ℝ) * θ - (k₀ : ℝ)
  have hδ0 : 0 ≤ δ := Int.fract_nonneg _
  have hδ1 : δ < 1 := Int.fract_lt_one _
  -- Reindex `ξ : Fin p` by `r = (ξ - k₀) mod p` on `Fin p`.
  have hp_posZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (by omega)
  have hp_neZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  let e : Fin p ≃ Fin p :=
    { toFun := fun ξ => ⟨Int.toNat (((ξ.val : ℤ) - k₀) % (p : ℤ)), by
        have hlt := Int.emod_lt_of_pos ((ξ.val : ℤ) - k₀) hp_posZ
        have hnn := Int.emod_nonneg ((ξ.val : ℤ) - k₀) hp_neZ
        omega⟩
      invFun := fun r => ⟨Int.toNat (((r.val : ℤ) + k₀) % (p : ℤ)), by
        have hlt := Int.emod_lt_of_pos ((r.val : ℤ) + k₀) hp_posZ
        have hnn := Int.emod_nonneg ((r.val : ℤ) + k₀) hp_neZ
        omega⟩
      left_inv := fun ξ => by
        ext; dsimp
        have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
        have hnn1 := Int.emod_nonneg ((ξ.val : ℤ) - k₀) hp_ne
        rw [Int.toNat_of_nonneg hnn1, Int.emod_add_emod, sub_add_cancel,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr ξ.isLt), Int.toNat_natCast]
      right_inv := fun r => by
        ext; dsimp
        have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
        have hnn1 := Int.emod_nonneg ((r.val : ℤ) + k₀) hp_ne
        rw [Int.toNat_of_nonneg hnn1, Int.emod_sub_emod, add_sub_cancel_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt), Int.toNat_natCast] }
  have hreidx :
      (∑ ξ : Fin p, ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * (θ - (ξ.val : ℝ) / (p : ℝ)))‖) =
      ∑ r : Fin p, ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * ((δ - (r.val : ℝ)) / (p : ℝ)))‖ := by
    refine Fintype.sum_equiv e _ _ fun ξ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hnn := Int.emod_nonneg ((ξ.val : ℤ) - k₀) hp_ne
    have hmod_eq : ((e ξ).val : ℤ) = ((ξ.val : ℤ) - k₀) % (p : ℤ) := Int.toNat_of_nonneg hnn
    set q : ℤ := ((ξ.val : ℤ) - k₀) / (p : ℤ)
    have hdiv : (ξ.val : ℤ) - k₀ = (p : ℤ) * q + ((e ξ).val : ℤ) := by
      rw [hmod_eq]; exact (Int.mul_ediv_add_emod _ _).symm
    have hangle : (x : ℝ) * (θ - (ξ.val : ℝ) / (p : ℝ)) =
        (x : ℝ) * ((δ - ((e ξ).val : ℝ)) / (p : ℝ)) + (-(x : ℤ) * q : ℤ) := by
      have hdivR : (ξ.val : ℝ) - (k₀ : ℝ) = (p : ℝ) * (q : ℝ) + ((e ξ).val : ℝ) := by exact_mod_cast hdiv
      have hθ : θ = ((k₀ : ℝ) + δ) / (p : ℝ) := by dsimp [δ]; field_simp; ring
      rw [hθ]; push_cast
      have h1 : ((k₀ : ℝ) + δ) / (p : ℝ) - (ξ.val : ℝ) / (p : ℝ) =
          (δ - ((e ξ).val : ℝ)) / (p : ℝ) - (q : ℝ) := by
        rw [show ((k₀ : ℝ) + δ) / (p : ℝ) - (ξ.val : ℝ) / (p : ℝ) =
            (δ - ((ξ.val : ℝ) - (k₀ : ℝ))) / (p : ℝ) by ring, hdivR]
        field_simp; ring
      rw [h1]; ring
    rw [hangle, eCircle_add_int]
  rw [hreidx]
  -- Bound each `r : Fin p`: `r = 0, 1` contribute `≤ p` each; `2 ≤ r ≤ H` gives `1 / sin(π(r-1)/p)`;
  -- `H + 1 ≤ r ≤ 2H` gives `1 / sin(π(p - r)/p)`!
  have htriv : ∀ r : Fin p,
      ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * ((δ - (r.val : ℝ)) / (p : ℝ)))‖ ≤ (p : ℝ) := by
    intro r
    calc _ ≤ ∑ x ∈ Finset.range p, ‖eCircle _‖ := norm_sum_le _ _
      _ = (p : ℝ) := by simp [norm_eCircle]
  have hmid_lo : ∀ r : ℕ, 2 ≤ r → r ≤ H →
      ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * ((δ - (r : ℝ)) / (p : ℝ)))‖ ≤
        (p : ℝ) / (2 * ((r : ℝ) - 1)) := by
    intro r hr2 hrH
    have ha_pos : 0 < ((r : ℝ) - δ) / (p : ℝ) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      exact div_pos (by linarith) hp_pos
    have ha_le_half : ((r : ℝ) - δ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      have : (2 * r : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * r ≤ p)
      linarith
    have hsin_lb : 2 * (((r : ℝ) - 1) / (p : ℝ)) ≤ |Real.sin (Real.pi * ((δ - (r : ℝ)) / (p : ℝ)))| := by
      rw [show Real.pi * ((δ - (r : ℝ)) / (p : ℝ)) = -(Real.pi * (((r : ℝ) - δ) / (p : ℝ))) by ring,
        Real.sin_neg, abs_neg]
      have harg_le : Real.pi * (((r : ℝ) - δ) / (p : ℝ)) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have harg_nn : 0 ≤ Real.pi * (((r : ℝ) - δ) / (p : ℝ)) := by nlinarith [Real.pi_pos]
      have hjord := Real.mul_le_sin harg_nn harg_le
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn (by linarith [Real.pi_pos]))]
      have h1 : (2 / Real.pi) * (Real.pi * (((r : ℝ) - δ) / (p : ℝ))) = 2 * (((r : ℝ) - δ) / (p : ℝ)) := by
        field_simp
      have h2 : ((r : ℝ) - 1) / (p : ℝ) ≤ ((r : ℝ) - δ) / (p : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hp_pos.le
      linarith
    have hlb_pos : 0 < 2 * (((r : ℝ) - 1) / (p : ℝ)) := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      positivity
    have hsin_ne : Real.sin (Real.pi * ((δ - (r : ℝ)) / (p : ℝ))) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_lb; linarith
    calc _ ≤ |Real.sin (Real.pi * ((δ - (r : ℝ)) / (p : ℝ)))|⁻¹ := norm_dirichlet_le_inv_abs_sin p hsin_ne
      _ ≤ (2 * (((r : ℝ) - 1) / (p : ℝ)))⁻¹ := inv_anti₀ hlb_pos hsin_lb
      _ = (p : ℝ) / (2 * ((r : ℝ) - 1)) := by field_simp
  have hmid_hi : ∀ r : ℕ, H + 1 ≤ r → r < p →
      ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * ((δ - (r : ℝ)) / (p : ℝ)))‖ ≤
        (p : ℝ) / (2 * ((p : ℝ) - (r : ℝ))) := by
    intro r hrH hrp
    have hshift : ∀ x : ℕ, eCircle ((x : ℝ) * ((δ - (r : ℝ)) / (p : ℝ))) =
        eCircle ((x : ℝ) * ((((p : ℝ) - (r : ℝ)) + δ) / (p : ℝ))) := by
      intro x
      rw [show (x : ℝ) * ((((p : ℝ) - (r : ℝ)) + δ) / (p : ℝ)) =
          (x : ℝ) * ((δ - (r : ℝ)) / (p : ℝ)) + ((x : ℤ) : ℝ) by
        push_cast; field_simp; ring, eCircle_add_int]
    simp_rw [hshift]
    set a : ℝ := (((p : ℝ) - (r : ℝ)) + δ) / (p : ℝ)
    have ha_pos : 0 < a := by
      have : (r : ℝ) < p := by exact_mod_cast hrp
      exact div_pos (by linarith) hp_pos
    have ha_lt_one : a < 1 := by
      dsimp [a]; rw [div_lt_one hp_pos]
      have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      linarith
    have hsin_lb : 2 * (((p : ℝ) - (r : ℝ)) / (p : ℝ)) ≤ |Real.sin (Real.pi * a)| := by
      by_cases ha_half : a ≤ 1 / 2
      · have hj := Real.mul_le_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos] : Real.pi * a ≤ Real.pi / 2)
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))]
        have h1 : (2 / Real.pi) * (Real.pi * a) = 2 * a := by field_simp
        have h2 : ((p : ℝ) - (r : ℝ)) / (p : ℝ) ≤ a := div_le_div_of_nonneg_right (by linarith) hp_pos.le
        linarith
      · -- `1/2 < a < 1`, so `0 < 1 - a < 1/2`, and `1 - a = (r - δ) / p ≥ (H + 1 - 1) / p = H / p ≥ (p - r) / p`!
        have h1a_pos : 0 < 1 - a := by linarith
        have h1a_half : 1 - a ≤ 1 / 2 := by linarith
        have hsin_eq : Real.sin (Real.pi * a) = Real.sin (Real.pi * (1 - a)) := by
          rw [show Real.pi * a = Real.pi - Real.pi * (1 - a) by ring, Real.sin_pi_sub]
        rw [hsin_eq]
        have hj := Real.mul_le_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos] : Real.pi * (1 - a) ≤ Real.pi / 2)
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))]
        have h1 : (2 / Real.pi) * (Real.pi * (1 - a)) = 2 * (1 - a) := by field_simp
        have h1a_ge : ((p : ℝ) - (r : ℝ)) / (p : ℝ) ≤ 1 - a := by
          have h1a_val : 1 - a = ((r : ℝ) - δ) / (p : ℝ) := by dsimp [a]; field_simp; ring
          rw [h1a_val]
          refine div_le_div_of_nonneg_right ?_ hp_pos.le
          have hnat : p + 1 ≤ 2 * r := by omega
          have hreal : (p : ℝ) + 1 ≤ 2 * (r : ℝ) := by exact_mod_cast hnat
          linarith
        linarith
    have hlb_pos : 0 < 2 * (((p : ℝ) - (r : ℝ)) / (p : ℝ)) := by
      have : (r : ℝ) < p := by exact_mod_cast hrp
      positivity
    have hsin_ne : Real.sin (Real.pi * a) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_lb; linarith
    calc _ ≤ |Real.sin (Real.pi * a)|⁻¹ := norm_dirichlet_le_inv_abs_sin p hsin_ne
      _ ≤ (2 * (((p : ℝ) - (r : ℝ)) / (p : ℝ)))⁻¹ := inv_anti₀ hlb_pos hsin_lb
      _ = (p : ℝ) / (2 * ((p : ℝ) - (r : ℝ))) := by field_simp
  -- Sum over `Fin p` split into `{0, 1}`, `Icc 2 H`, and `Icc (H + 1) (p - 1)`.
  let f : ℕ → ℝ := fun r => ‖∑ x ∈ Finset.range p, eCircle ((x : ℝ) * ((δ - (r : ℝ)) / (p : ℝ)))‖
  have hsum_eq : ∑ r : Fin p, f r.val =
      f 0 + f 1 + (∑ r ∈ Finset.Icc 2 H, f r) + ∑ r ∈ Finset.Icc (H + 1) (p - 1), f r := by
    rw [Fin.sum_univ_eq_sum_range f p]
    have hpart : Finset.range p = ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 H ∪ Finset.Icc (H + 1) (p - 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc]; omega
    rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  have hlo_sum : ∑ r ∈ Finset.Icc 2 H, f r ≤ ((p : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 H, (k : ℝ)⁻¹ := by
    calc ∑ r ∈ Finset.Icc 2 H, f r
        ≤ ∑ r ∈ Finset.Icc 2 H, (p : ℝ) / (2 * ((r : ℝ) - 1)) :=
          Finset.sum_le_sum fun r hr => hmid_lo r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      _ = ((p : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 (H - 1), (k : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro r hr
            have h1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
            have hr1ne : (r : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hr).1
              linarith
            rw [Nat.cast_sub h1, Nat.cast_one]; field_simp
      _ ≤ ((p : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 H, (k : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by positivity)
          intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hhi_sum : ∑ r ∈ Finset.Icc (H + 1) (p - 1), f r ≤ ((p : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 H, (k : ℝ)⁻¹ := by
    calc ∑ r ∈ Finset.Icc (H + 1) (p - 1), f r
        ≤ ∑ r ∈ Finset.Icc (H + 1) (p - 1), (p : ℝ) / (2 * ((p : ℝ) - (r : ℝ))) :=
          Finset.sum_le_sum fun r hr => hmid_hi r (Finset.mem_Icc.mp hr).1 (by have := (Finset.mem_Icc.mp hr).2; omega)
      _ = ((p : ℝ) / 2) * ∑ k ∈ Finset.Icc 1 H, (k : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ heq; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨p - k, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro r hr
            have hle : r ≤ p := by have := (Finset.mem_Icc.mp hr).2; omega
            have hprne : (p : ℝ) - (r : ℝ) ≠ 0 := by
              have : (r : ℝ) < p := by exact_mod_cast (by have := (Finset.mem_Icc.mp hr).2; omega : r < p)
              linarith
            rw [Nat.cast_sub hle]; field_simp
  have hf0 : f 0 ≤ p := htriv ⟨0, by omega⟩
  have hf1 : f 1 ≤ p := htriv ⟨1, by omega⟩
  have hharm := harmonic_sum_le_log_add_one hH
  have hlogH : Real.log (H : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hH) (by exact_mod_cast (by omega : H ≤ p))
  change (p : ℝ)⁻¹ * ∑ r : Fin p, f r.val ≤ _
  rw [hsum_eq]
  have hpne : (p : ℝ) ≠ 0 := hp_pos.ne'
  calc (p : ℝ)⁻¹ * (f 0 + f 1 + (∑ r ∈ Finset.Icc 2 H, f r) + ∑ r ∈ Finset.Icc (H + 1) (p - 1), f r)
      ≤ (p : ℝ)⁻¹ * ((p : ℝ) + (p : ℝ) + ((p : ℝ) / 2) * (Real.log (p : ℝ) + 1) +
          ((p : ℝ) / 2) * (Real.log (p : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlo' : ∑ r ∈ Finset.Icc 2 H, f r ≤ ((p : ℝ) / 2) * (Real.log (p : ℝ) + 1) :=
          hlo_sum.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        have hhi' : ∑ r ∈ Finset.Icc (H + 1) (p - 1), f r ≤ ((p : ℝ) / 2) * (Real.log (p : ℝ) + 1) :=
          hhi_sum.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        linarith
    _ = Real.log (p : ℝ) + 3 := by field_simp; ring

end Section2Lyapunov

/-! ## Section 3: Affine-Subspace Collapse, `MAJ ∘ XOR`, Minorants, & Smooth-Cubic Non-Squareness (`A1.3`) -/

section Section3CollapseAndMinorants

/-- Boolean degree `≤ d` predicate on `(Fin m → Bool) → ZMod 2` via `(d + 1)`-st discrete derivative. -/
def HasBoolDegLe {m : ℕ} : ℕ → ((Fin m → Bool) → ZMod 2) → Prop
  | 0, f => ∃ c : ZMod 2, ∀ x, f x = c
  | d + 1, f => ∀ h : Fin m → Bool,
      HasBoolDegLe d (fun x => f (fun i => xor (x i) (h i)) + f x)

/-- Depth-2 majority of `s` arbitrary Boolean polynomials of `𝔽₂`-degree `≤ d` (`MAJ_s ∘ Poly_d`). -/
def ComputedByMajOfPolyDeg {m : ℕ} (d s : ℕ) (target : (Fin m → Bool) → ℝ) : Prop :=
  ∃ (polys : Fin s → (Fin m → Bool) → ZMod 2),
    (∀ i, HasBoolDegLe d (polys i)) ∧
    (∀ x, target x ≠ 0 → 0 < target x * ∑ i : Fin s, z2SignR (polys i x))

/-- An `MCCircuit m 1` agrees with a Boolean target on a promise set `P ⊆ (Fin m → Bool)`. -/
def ComputesOnPromise {m : ℕ} (C : MCCircuit m 1) (P : Finset (Fin m → Bool))
    (target : (Fin m → Bool) → Bool) : Prop :=
  ∀ x ∈ P, C.eval x ⟨0, Nat.zero_lt_one⟩ = target x

/-- Equivalence between `Fin m → Bool` and the `𝔽₂`-vector space `Fin m → ZMod 2`. -/
def boolToVec {m : ℕ} (x : Fin m → Bool) : Fin m → ZMod 2 := fun i => boolToZ2 (x i)

def vecToBool {m : ℕ} (v : Fin m → ZMod 2) : Fin m → Bool := fun i => z2ToBool (v i)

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
  simp only [Pi.add_apply, RhoFloor.Frontier.Track25.boolToZ2_z2ToBool, add_mul]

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
              rw [add_assoc, RhoFloor.Frontier.Track25.z2_add_self, add_zero]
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
      rw [RhoFloor.Frontier.Track25.boolToZ2_xor, mul_add]
    rw [hadd]
    calc (bitInner a x + bitInner a h + b) + (bitInner a x + b)
        = bitInner a h + (bitInner a x + bitInner a x) + (b + b) := by ring
      _ = bitInner a h := by simp [RhoFloor.Frontier.Track25.z2_add_self]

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
      rcases RhoFloor.Frontier.Track25.z2_eq_zero_or_one (bitInner (vecToBool w₀) x) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    set S : ℝ := ∑ w : K, z2SignR (bitInner (vecToBool w.1) x)
    have hneg : S = -S := by
      let e : K ≃ K :=
        { toFun := fun w => ⟨w.1 + w₀, K.add_mem w.2 hw₀⟩
          invFun := fun w => ⟨w.1 + w₀, K.add_mem w.2 hw₀⟩
          left_inv := fun w => by
            ext i; simp only [Pi.add_apply]
            rw [add_assoc, RhoFloor.Frontier.Track25.z2_add_self, add_zero]
          right_inv := fun w => by
            ext i; simp only [Pi.add_apply]
            rw [add_assoc, RhoFloor.Frontier.Track25.z2_add_self, add_zero] }
      have hshift : S = ∑ w : K, z2SignR (bitInner (vecToBool (w.1 + w₀)) x) :=
        Fintype.sum_equiv e (fun w => z2SignR (bitInner (vecToBool w.1) x))
          (fun w => z2SignR (bitInner (vecToBool (w.1 + w₀)) x))
          (fun w => by
            have hinv : (e w).1 + w₀ = w.1 := by
              funext i; change (w.1 i + w₀ i) + w₀ i = w.1 i
              rw [add_assoc, RhoFloor.Frontier.Track25.z2_add_self, add_zero]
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
      rw [RhoFloor.Frontier.Track25.mcAffine_eval_z2]
      have hterm : ∀ i : Fin (m + k),
          boolToZ2 (L.mask i) * boolToZ2 (prev.evalWires x i) =
          boolToZ2 (L.mask i) * bitInner (u i) x + boolToZ2 (L.mask i) * c i := fun i => by
        rw [hagree x hx i, mul_add]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hdot : ∑ i : Fin (m + k), boolToZ2 (L.mask i) * bitInner (u i) x =
          bitInner (vecToBool (evalAffVec L)) x := by
        unfold bitInner vecToBool evalAffVec
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          RhoFloor.Frontier.Track25.boolToZ2_z2ToBool, Finset.sum_mul]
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
        RhoFloor.Frontier.Track25.boolToZ2_and]
      rw [haff_eval gate.left x hx, haff_eval gate.right x hx, hvL0, zero_add]
      change cL * (bitInner (vecToBool vR) x + cR) = bitInner u_new x + c_new
      have hu_new : bitInner u_new x = cL * bitInner (vecToBool vR) x := by
        unfold u_new bitInner vecToBool
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, RhoFloor.Frontier.Track25.boolToZ2_z2ToBool]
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
  rw [RhoFloor.Frontier.Track25.mcAffine_eval_z2]
  have hterm : ∀ i : Fin (m + C.mcSize),
      boolToZ2 (L.mask i) * boolToZ2 (C.prog.evalWires x i) =
      boolToZ2 (L.mask i) * bitInner (u i) x + boolToZ2 (L.mask i) * c i := fun i => by
    rw [hagree x hx i, mul_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdot : ∑ i : Fin (m + C.mcSize), boolToZ2 (L.mask i) * bitInner (u i) x =
      bitInner (vecToBool aVec) x := by
    unfold bitInner vecToBool aVec
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      RhoFloor.Frontier.Track25.boolToZ2_z2ToBool, Finset.sum_mul]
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
          rcases RhoFloor.Frontier.Track25.z2_eq_zero_or_one (w.1 i₀) with h0 | h1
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
            rw [hflip0, RhoFloor.Frontier.Track25.boolToZ2_z2ToBool, hi₀1, one_mul,
              RhoFloor.Frontier.Track25.boolToZ2_not]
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

/-- Anti-aliased sine parity mask `s_q(t) = -sin(2π ((q-1)/2) t / q)` on `ZMod q`. -/
noncomputable def sineMask (q : ℕ) (t : ZMod q) : ℝ :=
  -Real.sin (2 * Real.pi * (((q - 1) / 2 : ℕ) : ℝ) * (t.val : ℝ) / (q : ℝ))

/-- Half-frequency `h_q = (q - 1) / 2` in `ZMod q`. -/
def halfFreq (q : ℕ) : ZMod q := (((q - 1) / 2 : ℕ) : ZMod q)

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


end RhoFloor.Frontier.Track33
