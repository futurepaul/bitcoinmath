module

public import RhoFloor.LayerSliceMCFloor
public import RhoFloor.P521SingleKeyCircuitFloor

/-!
# Shield 33 — Breaking Strictly Past Width `521` (Up to `1,040 ≤ MC`, Nearly `2 × 521`!) in Unrestricted Free-`XOR` Multiplicative Complexity and Full-`B₂` Nonlinear Gates on Literal `NIST P-521`

Every single-bit algebraic-degree lower bound on `521` bits is capped at `520`, and trivial
input/output-width bounds are capped at `521`. Using a **100% closed-form, zero-table algebraic
proof** via the Graded Degree-`d` Quotient `MC` Theorem and exact `521 × 521` permutation matrices
of high-weight ANF monomials over `𝔽_{2^521 - 1}`, this module proves **unconditional,
unbounded-depth, free-`XOR` Multiplicative Complexity (`MC`)**, **full-16-gate `B₂` nonlinear gate**,
and **`Cslib` De Morgan `BoolCircuit` binary gate** lower bounds strictly exceeding `521` — reaching
**`1,040`** (tight to within **1 `AND` gate** of the optimal `1,041`-gate end-around-carry adder!)
on literal `NIST P-521` field primitives:

1. **Literal `NIST P-521` Modular Field Addition (`p521AddModPBool : (Fin 1042 → Bool) → Fin 521 → Bool`):**
   `(x, y) ↦ (x + y) mod p521_p`:
   * **`p521_addModP_mc_ge_1040`:** **`1,040 ≤ C.mcSize`** for EVERY unbounded-depth free-`XOR` `MCCircuit 1042 521`!
   * **`p521_addModP_b2_nonlinear_ge_1040`:** **`1,040 ≤ C.nonlinearGateCount ∧ 1,040 ≤ C.size`** for EVERY full-16-gate `B2Circuit 1042 521`!
   * **`p521_addModP_bool_binary_ge_1040`:** **`1,040 ≤ binaryGateCount C ∧ 1,040 ≤ C.size`** for EVERY `Cslib` De Morgan `BoolCircuit 1042 521`!
2. **Literal `NIST P-521` Modular Field Multiplication (`p521MulModPBool : (Fin 1042 → Bool) → Fin 521 → Bool`):**
   `(x, y) ↦ (x · y) mod p521_p`:
   * **`p521_mulModP_mc_ge_1040`:** **`1,040 ≤ C.mcSize`** for EVERY `MCCircuit 1042 521`!
   * **`p521_mulModP_b2_nonlinear_ge_1040`:** **`1,040 ≤ C.nonlinearGateCount ∧ 1,040 ≤ C.size`** for EVERY `B2Circuit 1042 521`!
   * **`p521_mulModP_bool_binary_ge_1040`:** **`1,040 ≤ binaryGateCount C ∧ 1,040 ≤ C.size`** for EVERY `BoolCircuit 1042 521`!
3. **Literal `NIST P-521` Unary Modular Field Squaring (`p521SquareModPBool : (Fin 521 → Bool) → Fin 521 → Bool`):**
   `x ↦ x² mod p521_p` (strictly single-operand `521 → 521`!):
   * **`p521_squareModP_mc_ge_525`:** **`525 ≤ C.mcSize`** (`+4` strictly past input & output width `521`)!
   * **`p521_squareModP_b2_nonlinear_ge_525`:** **`525 ≤ C.nonlinearGateCount ∧ 525 ≤ C.size`**!
   * **`p521_squareModP_bool_binary_ge_525`:** **`525 ≤ binaryGateCount C ∧ 525 ≤ C.size`**!

## Proof Method (Graded Degree-`d` Quotient `MC` Theorem + Mersenne Cyclic Rotation Bijections)
* In ANY `MCCircuit k m`, gate `t` (`0 ≤ t < C.mcSize`) is computed by a `(t + 1)`-`AND`-gate prefix,
  so every nonzero ANF monomial `S` of gate `t` satisfies `S.card ≤ t + 2`.
* Hence the first `wMin - 2` `AND` gates (`t < wMin - 2`), together with all constant and input wires,
  vanish identically on every monomial `S` of weight `|S| ≥ wMin`.
* If `m` monomials `S_0, ..., S_{m-1}` of weight `≥ wMin` yield a permutation matrix
  `f2MonomialCoeff (F · j) (S_a) = δ_{j, π(a)}`, the remaining `C.mcSize - (wMin - 2)` gates must span
  all `m` linearly independent rows, forcing **`m + (wMin - 2) ≤ C.mcSize`**!
* Because `p521_p = 2^521 - 1` is a Mersenne prime:
  - For **`(x + y) mod p521_p`**: `S_a = {x_{(a+i) mod 521} : i < 520} ∪ {y_a}` (`|S_a| = 521`) yields
    `δ_{j, (a + 520) mod 521}` ⇒ **`521 + (521 - 2) = 1,040 ≤ C.mcSize`**!
  - For **`(x · y) mod p521_p`**: `S_a = {x_0, ..., x_{518}} ∪ {y_a, y_{(a+1) mod 521}}` (`|S_a| = 521`)
    collapses cleanly to `rot(3 · u, a)` over `u < 2^519`, where `3` is coprime to `2^519` (killing all
    bits `< 519`), bit `519` has odd count `(2^519 + 1)/3`, and bit `520` has even count `(2^519 - 2)/3`,
    yielding `δ_{j, (a + 519) mod 521}` ⇒ **`521 + (521 - 2) = 1,040 ≤ C.mcSize`**!
  - For **`x² mod p521_p`**: `S_a = {x_{(a+i) mod 521} : i < 6}` (`|S_a| = 6`) collapses to `rot(u², 2a)`
    over `u < 64`, whose exact ANF across all 64 inputs is the single bit `e_8`, yielding
    `δ_{j, (2a + 8) mod 521}` (a bijection since `gcd(2, 521) = 1`) ⇒ **`521 + (6 - 2) = 525 ≤ C.mcSize`**!
-/

@[expose] public section

namespace RhoFloor.P521Beyond521MCFloor

set_option exponentiation.threshold 522
set_option maxRecDepth 2000

open scoped BigOperators Matrix
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521SingleKeyCircuitFloor

/-! ## Section 1: Graded Degree-`d` Quotient `MC` Theorem & Permutation-Matrix Corollary -/

/-- **Prefix-Gate ANF Degree Bound:** Every internal `AND` gate at index `t : Fin g` of an
`MCProgram k g` is computed by a `(t.val + 1)`-gate prefix, so its ANF coefficient at ANY monomial `S`
with `t.val + 2 < S.card` is identically `0`! -/
theorem mcProgram_gate_f2MonomialCoeff_eq_zero {k : ℕ} :
    ∀ {g : ℕ} (P : MCProgram k g) (t : Fin g) (S : Finset (Fin k)),
      t.val + 2 < S.card →
      f2MonomialCoeff (fun y => P.allWires y ⟨k + t.val, by omega⟩) S = 0
  | 0, .empty, t, _, _ => Fin.elim0 t
  | g + 1, .gate prev line, t, S, hcard => by
      cases t using Fin.lastCases with
      | last =>
        by_contra hne
        have hcirc : (fun y => (prev.gate line).allWires y ⟨k + (Fin.last g).val, by omega⟩) =
            (fun y => (⟨g + 1, prev.gate line, fun _ => MCAffine.var (Fin.last (k + g))⟩ : MCCircuit k 1).eval y 0) := by
          funext y
          unfold MCCircuit.eval
          simp only [MCAffine.eval_var]
          congr 1
        rw [hcirc] at hne
        have hle := mcCircuit_f2MonomialCoeff_card_le (g + 1) (prev.gate line)
          (MCAffine.var (Fin.last (k + g))) S hne
        simp only [Fin.val_last] at hcard
        omega
      | cast t' =>
        have hcast : (fun y => (prev.gate line).allWires y ⟨k + t'.castSucc.val, by omega⟩) =
            (fun y => prev.allWires y ⟨k + t'.val, by omega⟩) := by
          funext y
          have hltK : k + t'.val < k + g := Nat.add_lt_add_left t'.isLt k
          have h1 : (⟨k + t'.castSucc.val, by omega⟩ : Fin (k + (g + 1))) = Fin.castSucc ⟨k + t'.val, hltK⟩ :=
            Fin.ext (by simp)
          change (Fin.snoc (α := fun _ => Bool) (prev.allWires y) _) ⟨k + t'.castSucc.val, by omega⟩ = _
          rw [h1, Fin.snoc_castSucc]
        rw [hcast]
        exact mcProgram_gate_f2MonomialCoeff_eq_zero prev t' S (by simpa using hcard)

/-- Linearity of `f2MonomialCoeff` over arbitrary `Finset` sums in `ZMod 2`. -/
private theorem f2MonomialCoeff_of_evalZ2 {k g : ℕ} (P : MCProgram k g) (a : MCAffine (k + g))
    (S : Finset (Fin k)) (hS : 2 ≤ S.card) :
    f2MonomialCoeff (fun y => a.eval (P.allWires y)) S =
      ∑ t : Fin g, boolToZ2 (a.mask ⟨k + t.val, by omega⟩) *
        f2MonomialCoeff (fun y => P.allWires y ⟨k + t.val, by omega⟩) S := by
  have h1 : f2MonomialCoeff (fun y => a.eval (P.allWires y)) S =
      ∑ y ∈ f2Cube S, (boolToZ2 a.const +
        ∑ idx : Fin (k + g), boolToZ2 (a.mask idx) * boolToZ2 (P.allWires y idx)) := by
    unfold f2MonomialCoeff
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MCAffine.boolToZ2_eval]; rfl
  rw [h1, Finset.sum_add_distrib]
  have hconst : (∑ _y ∈ f2Cube S, boolToZ2 a.const) = 0 := by
    have h0 := f2MonomialCoeff_mcAffine_eq_zero (MCAffine.constForm (k := k) a.const) S hS
    unfold f2MonomialCoeff at h0
    simpa [MCAffine.eval_constForm] using h0
  rw [hconst, zero_add]
  have hsplit : ∀ y : Fin k → Bool,
      (∑ idx : Fin (k + g), boolToZ2 (a.mask idx) * boolToZ2 (P.allWires y idx)) =
      (∑ i : Fin k, boolToZ2 (a.mask (Fin.castAdd g i)) * boolToZ2 (y i)) +
      (∑ t : Fin g, boolToZ2 (a.mask (Fin.natAdd k t)) * boolToZ2 (P.allWires y (Fin.natAdd k t))) := by
    intro y
    rw [Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : P.allWires y (Fin.castAdd g i) = y i := P.allWires_input y i
    rw [hi]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hin : (∑ y ∈ f2Cube S, ∑ i : Fin k, boolToZ2 (a.mask (Fin.castAdd g i)) * boolToZ2 (y i)) = 0 := by
    let lin : MCAffine k := ⟨false, fun i => a.mask (Fin.castAdd g i)⟩
    have h0 := f2MonomialCoeff_mcAffine_eq_zero lin S hS
    unfold f2MonomialCoeff at h0
    have hlin : ∀ y : Fin k → Bool, boolToZ2 (lin.eval y) =
        ∑ i : Fin k, boolToZ2 (a.mask (Fin.castAdd g i)) * boolToZ2 (y i) := by
      intro y; rw [MCAffine.boolToZ2_eval]; unfold MCAffine.evalZ2 lin; simp [boolToZ2]
    simpa [hlin] using h0
  rw [hin, zero_add, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  rfl

/-- **Core Graded Degree-`d` Quotient `MC` Lower-Bound Theorem (`m + (wMin - 2) ≤ C.mcSize`):**
If `C : MCCircuit k m` (`1 ≤ m`) has `m` monomials `S : Fin m → Finset (Fin k)` each of weight `≥ wMin`
(`2 ≤ wMin`) whose `m × m` `𝔽₂` ANF matrix `M a j = f2MonomialCoeff (fun y => C.eval y j) (S a)` admits
a left inverse `U : Matrix (Fin m) (Fin m) (ZMod 2)` (`U * M = 1`), then **`m + (wMin - 2) ≤ C.mcSize`**! -/
theorem mcCircuit_graded_degree_quotient_bound {k m wMin : ℕ} (hm : 1 ≤ m) (hw : 2 ≤ wMin)
    (C : MCCircuit k m) (S : Fin m → Finset (Fin k))
    (hS_card : ∀ a : Fin m, wMin ≤ (S a).card)
    (U : Matrix (Fin m) (Fin m) (ZMod 2))
    (hUM : U * Matrix.of (fun (a j : Fin m) => f2MonomialCoeff (fun y => C.eval y j) (S a)) = 1) :
    m + (wMin - 2) ≤ C.mcSize := by
  let cut : ℕ := wMin - 2
  let t : ℕ := C.mcSize - cut
  let M : Matrix (Fin m) (Fin m) (ZMod 2) :=
    Matrix.of fun a j => f2MonomialCoeff (fun y => C.eval y j) (S a)
  let G : Matrix (Fin m) (Fin t) (ZMod 2) :=
    Matrix.of fun a u =>
      f2MonomialCoeff (fun y => C.program.allWires y ⟨k + (cut + u.val), by omega⟩) (S a)
  let A : Matrix (Fin t) (Fin m) (ZMod 2) :=
    Matrix.of fun u j => boolToZ2 ((C.outputs j).mask ⟨k + (cut + u.val), by omega⟩)
  have hM_fac : M = G * A := by
    ext a j
    change f2MonomialCoeff (fun y => (C.outputs j).eval (C.program.allWires y)) (S a) =
      ∑ u : Fin t, G a u * A u j
    rw [f2MonomialCoeff_of_evalZ2 C.program (C.outputs j) (S a) (le_trans hw (hS_card a))]
    have hvanish : ∀ r : Fin C.mcSize, r.val < cut →
        boolToZ2 ((C.outputs j).mask ⟨k + r.val, by omega⟩) *
          f2MonomialCoeff (fun y => C.program.allWires y ⟨k + r.val, by omega⟩) (S a) = 0 := by
      intro r hr
      have h0 := mcProgram_gate_f2MonomialCoeff_eq_zero C.program r (S a) (by have := hS_card a; omega)
      rw [h0, mul_zero]
    by_cases hle : cut ≤ C.mcSize
    · have hsum_split :
          (∑ r : Fin C.mcSize, boolToZ2 ((C.outputs j).mask ⟨k + r.val, by omega⟩) *
            f2MonomialCoeff (fun y => C.program.allWires y ⟨k + r.val, by omega⟩) (S a)) =
          ∑ u : Fin t, boolToZ2 ((C.outputs j).mask ⟨k + (cut + u.val), by omega⟩) *
            f2MonomialCoeff (fun y => C.program.allWires y ⟨k + (cut + u.val), by omega⟩) (S a) := by
        have hlen : cut + t = C.mcSize := by omega
        let e : Fin (cut + t) ≃ Fin C.mcSize := finCongr hlen
        rw [← Equiv.sum_comp e, Fin.sum_univ_add]
        have hlow : (∑ r : Fin cut,
            boolToZ2 ((C.outputs j).mask ⟨k + (e (Fin.castAdd t r)).val, by omega⟩) *
              f2MonomialCoeff (fun y => C.program.allWires y ⟨k + (e (Fin.castAdd t r)).val, by omega⟩) (S a)) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          exact hvanish (e (Fin.castAdd t r)) (by simp [e])
        rw [hlow, zero_add]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hv : (e (Fin.natAdd cut u)).val = cut + u.val := by simp [e]
        simp only [hv]
      rw [hsum_split]
      refine Finset.sum_congr rfl fun u _ => by
        dsimp only [G, A, Matrix.of_apply]; ring
    · have ht0 : t = 0 := by omega
      have hall0 : (∑ r : Fin C.mcSize, boolToZ2 ((C.outputs j).mask ⟨k + r.val, by omega⟩) *
          f2MonomialCoeff (fun y => C.program.allWires y ⟨k + r.val, by omega⟩) (S a)) = 0 :=
        Finset.sum_eq_zero fun r _ => hvanish r (by omega)
      rw [hall0]
      symm
      exact Finset.sum_eq_zero fun u _ => absurd u.isLt (by omega)
  have hinj : Function.Injective (fun v : Fin m → ZMod 2 => A.mulVec v) := by
    intro v₁ v₂ hEq
    have h1 : (U * G).mulVec (A.mulVec v₁) = (U * G).mulVec (A.mulVec v₂) := congrArg _ hEq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← hM_fac, hUM,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ] at hcard
  have hmt : m ≤ t := by
    by_contra hlt
    have hpow : 2 ^ t < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  omega

/-- **Permutation-Matrix Corollary:** If `f2MonomialCoeff (C.eval · j) (S a) = δ_{j, π a}` for a
bijection `π : Fin m ≃ Fin m` with `wMin ≤ (S a).card`, then `m + (wMin - 2) ≤ C.mcSize`! -/
theorem mcCircuit_graded_degree_perm_bound {k m wMin : ℕ} (hm : 1 ≤ m) (hw : 2 ≤ wMin)
    (C : MCCircuit k m) (S : Fin m → Finset (Fin k))
    (hS_card : ∀ a : Fin m, wMin ≤ (S a).card)
    (π : Fin m ≃ Fin m)
    (hperm : ∀ a j : Fin m, f2MonomialCoeff (fun y => C.eval y j) (S a) = if j = π a then 1 else 0) :
    m + (wMin - 2) ≤ C.mcSize := by
  let U : Matrix (Fin m) (Fin m) (ZMod 2) :=
    Matrix.of fun p a => if p = π a then 1 else 0
  apply mcCircuit_graded_degree_quotient_bound hm hw C S hS_card U
  ext p j
  rw [Matrix.mul_apply]
  simp only [U, Matrix.of_apply, hperm, Matrix.one_apply]
  rw [Finset.sum_eq_single (π.symm p)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases hpj : p = j
    · subst hpj; simp
    · simp [hpj, Ne.symm hpj]
  · intro a _ hne
    have hpne : p ≠ π a := fun h => hne (π.injective (by simpa using h.symm))
    simp [hpne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: Literal `NIST P-521` Field Arithmetic Definitions & Mersenne Rotation Lemmas -/

/-- Literal `NIST P-521` modular field addition `(x, y) ↦ (x + y) mod p521_p` on `1042 → 521` bits. -/
def p521AddModPBool (xy : Fin 1042 → Bool) : Fin 521 → Bool :=
  let x := decodeNat (fun i : Fin 521 => xy ⟨i.val, by omega⟩)
  let y := decodeNat (fun i : Fin 521 => xy ⟨521 + i.val, by omega⟩)
  encodeNat 521 ((x + y) % p521_p)

/-- Literal `NIST P-521` modular field multiplication `(x, y) ↦ (x · y) mod p521_p` on `1042 → 521` bits. -/
def p521MulModPBool (xy : Fin 1042 → Bool) : Fin 521 → Bool :=
  let x := decodeNat (fun i : Fin 521 => xy ⟨i.val, by omega⟩)
  let y := decodeNat (fun i : Fin 521 => xy ⟨521 + i.val, by omega⟩)
  encodeNat 521 ((x * y) % p521_p)

/-- Literal `NIST P-521` unary modular field squaring `x ↦ x² mod p521_p` on `521 → 521` bits. -/
def p521SquareModPBool (x : Fin 521 → Bool) : Fin 521 → Bool :=
  let xv := decodeNat x
  encodeNat 521 ((xv * xv) % p521_p)

/-- Cyclic shift of `Fin 521` by `a : ℕ`: `i ↦ (i + a) mod 521`. -/
private def rot521 (a : ℕ) : Fin 521 ≃ Fin 521 where
  toFun i := ⟨(i.val + a) % 521, Nat.mod_lt _ (by decide)⟩
  invFun j := ⟨(j.val + (521 - a % 521)) % 521, Nat.mod_lt _ (by decide)⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

/-- Cyclic multiplication by `2` on `Fin 521` (`a ↦ (2a + 8) mod 521`, bijective since `gcd(2, 521) = 1`). -/
private def rot2Add8 : Fin 521 ≃ Fin 521 where
  toFun a := ⟨(2 * a.val + 8) % 521, Nat.mod_lt _ (by decide)⟩
  invFun j := ⟨((j.val + 513) * 261) % 521, Nat.mod_lt _ (by decide)⟩
  left_inv a := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

/-- Key Mersenne arithmetic lemma: `2 ^ 521 ≡ 1 (mod p521_p)`, hence `2 ^ ((i + a) % 521) ≡ 2 ^ a * 2 ^ i (mod p521_p)`. -/
private theorem two_pow_521_mod_p521 : (2 ^ 521 : ℕ) % p521_p = 1 := by
  have h1 : (2 ^ 521 : ℕ) = 1 + p521_p * 1 := by unfold p521_p; omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide +kernel : 1 < p521_p)]

private theorem two_pow_rot521_modEq (a i : ℕ) :
    2 ^ ((i + a) % 521) ≡ 2 ^ a * 2 ^ i [MOD p521_p] := by
  have hmod : ∀ n : ℕ, 2 ^ n ≡ 2 ^ (n % 521) [MOD p521_p] := by
    intro n
    have hdiv := Nat.div_add_mod n 521
    conv_lhs => rw [← hdiv, pow_add, pow_mul]
    have h1 : (2 ^ 521) ^ (n / 521) ≡ 1 ^ (n / 521) [MOD p521_p] :=
      Nat.ModEq.pow (n / 521) (by rw [Nat.ModEq, two_pow_521_mod_p521, Nat.mod_eq_of_lt (by decide +kernel : 1 < p521_p)])
    simpa only [one_pow, one_mul] using h1.mul_right (2 ^ (n % 521))
  calc 2 ^ ((i + a) % 521) ≡ 2 ^ (i + a) [MOD p521_p] := (hmod (i + a)).symm
    _ = 2 ^ a * 2 ^ i := by rw [pow_add, mul_comm]

/-- Decoding a rotated bit-vector `fun j => f ((rot521 a).symm j)` equals `2^a * decodeNat f (mod p521_p)`. -/
private theorem decodeNat_rot521_modEq (a : ℕ) (f : Fin 521 → Bool) :
    decodeNat (fun j : Fin 521 => f ((rot521 a).symm j)) ≡ 2 ^ a * decodeNat f [MOD p521_p] := by
  unfold decodeNat
  rw [← Equiv.sum_comp (rot521 a)]
  simp only [Equiv.symm_apply_apply, Finset.mul_sum]
  have hsum : ∀ (s : Finset (Fin 521)),
      (∑ i ∈ s, if f i then 2 ^ (rot521 a i).val else 0) ≡
      (∑ i ∈ s, 2 ^ a * (if f i then 2 ^ i.val else 0)) [MOD p521_p] := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [Nat.ModEq]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      apply Nat.ModEq.add _ ih
      by_cases hfi : f i = true
      · simp only [hfi, ↓reduceIte]
        exact two_pow_rot521_modEq a i.val
      · simp [hfi, Nat.ModEq]
  exact hsum Finset.univ

/-- Generic bit-width bound: `decodeNat z < 2 ^ w` for every `z : Fin w → Bool`. -/
private theorem decodeNat_lt_two_pow (w : ℕ) (z : Fin w → Bool) : decodeNat z < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    unfold decodeNat; rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => z i.castSucc); unfold decodeNat at h1
    have h2 : (if z (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by split_ifs <;> simp
    have h3 : (∑ i : Fin w, if z i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ w := by
      simpa [Fin.val_castSucc] using h1
    rw [pow_succ, mul_two]; omega

private theorem mem_bool_pair (b : Bool) : b ∈ ({false, true} : Finset Bool) := by
  cases b <;> decide

/-- Generic reindexing of a `ZMod 2` sum over `Fin w → Bool` to `Finset.range (2 ^ w)` via `decodeNat`. -/
private theorem sum_bits_eq_sum_range (w : ℕ) (g : ℕ → ZMod 2) :
    (∑ x : Fin w → Bool, g (decodeNat x)) = ∑ u ∈ Finset.range (2 ^ w), g u := by
  refine Finset.sum_bij (fun x _ => decodeNat x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x _; exact Finset.mem_range.mpr (decodeNat_lt_two_pow w x)
  · intro x₁ _ x₂ _ hEq
    rw [← GoldreichLevin.encodeNat_decodeNat x₁, ← GoldreichLevin.encodeNat_decodeNat x₂, hEq]
  · intro u hu
    refine ⟨encodeNat w u, Finset.mem_univ _, decodeNat_encodeNat w u (Finset.mem_range.mp hu)⟩

/-- Generic `f2MonomialCoeff` reindexing over an abstract `Fintype α` so concrete `n = 521, 1042`
proofs never unfold `f2Cube` or `Finset.univ : Finset (Fin n → Bool)`. -/
private theorem f2MonomialCoeff_eq_sum_univ {n : ℕ} {α : Type*} [Fintype α]
    (F : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (emb : α → (Fin n → Bool))
    (hmem : ∀ p idx, idx ∉ S → emb p idx = false)
    (hinj : Function.Injective emb)
    (hsurj : ∀ x : Fin n → Bool, (∀ idx, idx ∉ S → x idx = false) → ∃ p, emb p = x) :
    f2MonomialCoeff F S = ∑ p : α, boolToZ2 (F (emb p)) := by
  unfold f2MonomialCoeff
  symm
  refine Finset.sum_bij (fun p _ => emb p) ?_ (fun _ _ _ _ h => hinj h) ?_ (fun _ _ => rfl)
  · intro p _
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem p
  · intro x hx
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨p, hp⟩ := hsurj x hx
    exact ⟨p, Finset.mem_univ p, hp⟩

/-- Generic `f2MonomialCoeff` reindexing over `Finset.range N` without unfolding `f2Cube` at concrete `n`. -/
private theorem f2MonomialCoeff_eq_sum_range {n : ℕ}
    (F : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (N : ℕ) (emb : ℕ → (Fin n → Bool))
    (hmem : ∀ u < N, ∀ idx, idx ∉ S → emb u idx = false)
    (hinj : ∀ u₁ < N, ∀ u₂ < N, emb u₁ = emb u₂ → u₁ = u₂)
    (hsurj : ∀ x : Fin n → Bool, (∀ idx, idx ∉ S → x idx = false) → ∃ u < N, emb u = x) :
    f2MonomialCoeff F S = ∑ u ∈ Finset.range N, boolToZ2 (F (emb u)) := by
  unfold f2MonomialCoeff
  symm
  refine Finset.sum_bij (fun u _ => emb u)
    (fun u hu => by
      simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem u (Finset.mem_range.mp hu))
    (fun u₁ hu₁ u₂ hu₂ h => hinj u₁ (Finset.mem_range.mp hu₁) u₂ (Finset.mem_range.mp hu₂) h)
    (fun x hx => by
      simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨u, hu, heq⟩ := hsurj x hx
      exact ⟨u, Finset.mem_range.mpr hu, heq⟩)
    (fun _ _ => rfl)

/-- **Mersenne Bit-Rotation Identity:** For ANY `v < p521_p`, `a : ℕ`, and `j : Fin 521`,
bit `j` of `(2^a * v) % p521_p` is IDENTICALLY bit `(rot521 a).symm j` of `v`! -/
private theorem testBit_two_pow_mul_mod_p521 (a v : ℕ) (hv : v < p521_p) (j : Fin 521) :
    ((2 ^ a * v) % p521_p).testBit j.val = v.testBit ((rot521 a).symm j).val := by
  let f : Fin 521 → Bool := encodeNat 521 v
  let g : Fin 521 → Bool := fun i => f ((rot521 a).symm i)
  have hv_lt521 : v < 2 ^ 521 := lt_trans hv p521_p_lt_two_pow_521
  have hdec_f : decodeNat f = v := decodeNat_encodeNat 521 v hv_lt521
  have hmod : decodeNat g ≡ 2 ^ a * v [MOD p521_p] := by
    rw [← hdec_f]; exact decodeNat_rot521_modEq a f
  -- Since `v < p521_p = 2^521 - 1`, `f` has at least one `false` bit, so `g` also has at least one `false` bit,
  -- hence `decodeNat g < p521_p`!
  have hg_lt : decodeNat g < p521_p := by
    have hlt521 : decodeNat g < 2 ^ 521 := decodeNat_lt_two_pow 521 g
    by_contra hge
    have heq_all : decodeNat g = 2 ^ 521 - 1 := by unfold p521_p at hge; omega
    have hg_true : ∀ i : Fin 521, g i = true := by
      intro i
      have hrt := congrFun (GoldreichLevin.encodeNat_decodeNat g) i
      rw [heq_all] at hrt
      unfold encodeNat at hrt
      rw [Nat.testBit_two_pow_sub_one] at hrt
      simpa [i.isLt] using hrt.symm
    have hf_true : ∀ i : Fin 521, f i = true := fun i => by
      have := hg_true (rot521 a i)
      simpa [g] using this
    have hv_all : v = 2 ^ 521 - 1 := by
      rw [← hdec_f]
      have h1 : f = encodeNat 521 (2 ^ 521 - 1) := by
        funext i; rw [hf_true i]; unfold encodeNat; rw [Nat.testBit_two_pow_sub_one]; simp [i.isLt]
      rw [h1, decodeNat_encodeNat 521 (2 ^ 521 - 1) (by omega)]
    unfold p521_p at hv; omega
  have heq : (2 ^ a * v) % p521_p = decodeNat g := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hg_lt] at hmod
    exact hmod.symm
  rw [heq]
  have hrt := congrFun (GoldreichLevin.encodeNat_decodeNat g) j
  change (encodeNat 521 (decodeNat g) j) = g j
  exact hrt

/-- Summing `boolToZ2 (u.testBit k)` over `u ∈ Finset.range (2 ^ w)` is `0` in `ZMod 2` whenever `2 ≤ w`. -/
private theorem sum_range_two_pow_testBit_eq_zero {w k : ℕ} (hw : 2 ≤ w) :
    (∑ u ∈ Finset.range (2 ^ w), boolToZ2 (u.testBit k)) = 0 := by
  by_cases hkw : k < w
  · -- Pair each `u` with `u ^^^ 2^k` via `Finset.sum_filter` or exact count `2^(w - 1)`!
    have hcount : ((Finset.range (2 ^ w)).filter fun u => u.testBit k = true).card = 2 ^ (w - 1) := by
      -- Bijection between `Finset.range (2 ^ (w - 1))` and `{u < 2^w : u.testBit k = true}`:
      -- `t ↦ (t / 2^k) * 2^(k+1) + 2^k + (t % 2^k)`!
      let φ : ℕ → ℕ := fun t => (t / 2 ^ k) * 2 ^ (k + 1) + 2 ^ k + t % 2 ^ k
      have hbij : ((Finset.range (2 ^ w)).filter fun u => u.testBit k = true).card =
          (Finset.range (2 ^ (w - 1))).card := by
        symm
        refine Finset.card_bij (fun t _ => φ t) ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_range] at ht
          rw [Finset.mem_filter, Finset.mem_range]
          have hrem : t % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have hq : t / 2 ^ k < 2 ^ (w - 1 - k) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← pow_add,
              Nat.sub_add_cancel (by omega : k ≤ w - 1)]
            exact ht
          have hlt : φ t < 2 ^ w := by
            dsimp only [φ]
            have h1 : (t / 2 ^ k + 1) * 2 ^ (k + 1) ≤ 2 ^ w := by
              calc (t / 2 ^ k + 1) * 2 ^ (k + 1)
                  ≤ 2 ^ (w - 1 - k) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ hq
                _ = 2 ^ w := by rw [← pow_add, show w - 1 - k + (k + 1) = w by omega]
            have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
            rw [add_mul, one_mul] at h1
            omega
          have htb : (φ t).testBit k = true := by
            dsimp only [φ]
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : ((t / 2 ^ k) * 2 ^ (k + 1) + 2 ^ k + t % 2 ^ k) / 2 ^ k =
                2 * (t / 2 ^ k) + 1 := by
              rw [show (t / 2 ^ k) * 2 ^ (k + 1) + 2 ^ k + t % 2 ^ k =
                  t % 2 ^ k + (2 * (t / 2 ^ k) + 1) * 2 ^ k by rw [pow_succ]; ring,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hrem, zero_add]
            rw [hdiv]; simp
          exact ⟨hlt, htb⟩
        · intro t₁ _ t₂ _ hEq
          dsimp only [φ] at hEq
          have hrem1 : t₁ % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have hrem2 : t₂ % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have hmod_eq : t₁ % 2 ^ k = t₂ % 2 ^ k := by
            have h1 := congrArg (· % 2 ^ k) hEq
            have ha1 : ((t₁ / 2 ^ k) * 2 ^ (k + 1) + 2 ^ k + t₁ % 2 ^ k) % 2 ^ k = t₁ % 2 ^ k := by
              rw [show (t₁ / 2 ^ k) * 2 ^ (k + 1) + 2 ^ k + t₁ % 2 ^ k =
                  t₁ % 2 ^ k + (2 * (t₁ / 2 ^ k) + 1) * 2 ^ k by rw [pow_succ]; ring,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem1]
            have ha2 : ((t₂ / 2 ^ k) * 2 ^ (k + 1) + 2 ^ k + t₂ % 2 ^ k) % 2 ^ k = t₂ % 2 ^ k := by
              rw [show (t₂ / 2 ^ k) * 2 ^ (k + 1) + 2 ^ k + t₂ % 2 ^ k =
                  t₂ % 2 ^ k + (2 * (t₂ / 2 ^ k) + 1) * 2 ^ k by rw [pow_succ]; ring,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem2]
            rw [ha1, ha2] at h1; exact h1
          have hdiv_eq : t₁ / 2 ^ k = t₂ / 2 ^ k := by
            have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
            rw [hmod_eq] at hEq
            have hmul : (t₁ / 2 ^ k) * 2 ^ (k + 1) = (t₂ / 2 ^ k) * 2 ^ (k + 1) := by omega
            exact Nat.eq_of_mul_eq_mul_right hpos hmul
          rw [← Nat.div_add_mod t₁ (2 ^ k), ← Nat.div_add_mod t₂ (2 ^ k), hdiv_eq, hmod_eq]
        · intro u hu
          rw [Finset.mem_filter, Finset.mem_range] at hu
          obtain ⟨hu_lt, hu_tb⟩ := hu
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hu_tb
          let t := (u / 2 ^ (k + 1)) * 2 ^ k + u % 2 ^ k
          have hrem : u % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have hq : u / 2 ^ (k + 1) < 2 ^ (w - 1 - k) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k + 1)), ← pow_add,
              show w - 1 - k + (k + 1) = w by omega]
            exact hu_lt
          have ht_lt : t < 2 ^ (w - 1) := by
            dsimp only [t]
            have h1 : (u / 2 ^ (k + 1) + 1) * 2 ^ k ≤ 2 ^ (w - 1) := by
              calc (u / 2 ^ (k + 1) + 1) * 2 ^ k
                  ≤ 2 ^ (w - 1 - k) * 2 ^ k := Nat.mul_le_mul_right _ hq
                _ = 2 ^ (w - 1) := by rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ w - 1)]
            rw [add_mul, one_mul] at h1; omega
          refine ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
          have ht_div : t / 2 ^ k = u / 2 ^ (k + 1) := by
            dsimp only [t]; rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
              Nat.div_eq_of_lt hrem, zero_add]
          have ht_mod : t % 2 ^ k = u % 2 ^ k := by
            dsimp only [t]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
          dsimp only [φ]
          rw [ht_div, ht_mod]
          have hu_div2 : u / 2 ^ k = 2 * (u / 2 ^ (k + 1)) + 1 := by
            have hstep : u / 2 ^ (k + 1) = (u / 2 ^ k) / 2 := by
              rw [pow_succ, Nat.div_div_eq_div_mul]
            rw [hstep]; omega
          have hu_eq := Nat.div_add_mod u (2 ^ k)
          rw [hu_div2] at hu_eq
          have hmul : 2 ^ k * (2 * (u / 2 ^ (k + 1)) + 1) = (u / 2 ^ (k + 1)) * 2 ^ (k + 1) + 2 ^ k := by
            rw [pow_succ]; ring
          omega
      rw [hbij, Finset.card_range]
    have hsum_card : (∑ u ∈ Finset.range (2 ^ w), boolToZ2 (u.testBit k)) =
        (((Finset.range (2 ^ w)).filter fun u => u.testBit k = true).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases u.testBit k <;> simp [boolToZ2]
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [hsum_card, hcount, show w - 1 = (w - 2) + 1 by omega, pow_succ, Nat.cast_mul, h2z, mul_zero]
  · refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_range] at hu
    have hfalse : u.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hfalse, boolToZ2]

/-- Summing `boolToZ2 (g u)` over `u ∈ Finset.range (2^w)` equals `((filter g).card : ZMod 2)`. -/
private theorem sum_range_boolToZ2_eq_card (N : ℕ) (g : ℕ → Bool) :
    (∑ u ∈ Finset.range N, boolToZ2 (g u)) = (((Finset.range N).filter fun u => g u = true).card : ZMod 2) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases g u <;> simp [boolToZ2]

/-! ## Section 3: Unconditional `1,040 ≤ MC` on Literal `NIST P-521` Modular Field Addition -/

/-- Exact weight-`521` monomial `S_a` for `p521AddModPBool`:
`{x_{(a+i) mod 521} : i < 520} ∪ {y_a}` (`520 + 1 = 521` variables). -/
private def addMonomial521 (a : Fin 521) : Finset (Fin 1042) :=
  ((Finset.univ : Finset (Fin 520)).image fun i =>
    (⟨(rot521 a.val ⟨i.val, by omega⟩).val, by omega⟩ : Fin 1042)) ∪
  {⟨521 + a.val, by omega⟩}

private theorem addMonomial521_card (a : Fin 521) : (addMonomial521 a).card = 521 := by
  unfold addMonomial521
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin 520)).image fun i =>
        (⟨(rot521 a.val ⟨i.val, by omega⟩).val, by omega⟩ : Fin 1042))
      {⟨521 + a.val, by omega⟩} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have hval := congrArg Fin.val hi
    have hlt := (rot521 a.val ⟨i.val, by omega⟩).isLt
    dsimp only at hval; omega
  have hinj : Function.Injective (fun i : Fin 520 =>
      (⟨(rot521 a.val ⟨i.val, by omega⟩).val, by omega⟩ : Fin 1042)) := by
    intro i₁ i₂ hEq
    dsimp only at hEq
    have h1 : rot521 a.val ⟨i₁.val, by omega⟩ = rot521 a.val ⟨i₂.val, by omega⟩ :=
      Fin.ext (Fin.mk.inj hEq)
    have h2 := (rot521 a.val).injective h1
    exact Fin.ext (Fin.mk.inj h2)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

/-- Exact ANF permutation-matrix evaluation for `p521AddModPBool`:
`f2MonomialCoeff (p521AddModPBool · j) (addMonomial521 a) = δ_{j, rot521 a 520}`! -/
private theorem p521AddModP_anf_perm (a j : Fin 521) :
    f2MonomialCoeff (fun xy => p521AddModPBool xy j) (addMonomial521 a) =
      if j = rot521 a.val ⟨520, by decide⟩ then 1 else 0 := by
  let emb : ℕ × Bool → (Fin 1042 → Bool) := fun ⟨u, yb⟩ idx =>
    if hlt : idx.val < 521 then
      let k := ((rot521 a.val).symm ⟨idx.val, hlt⟩).val
      if k < 520 then u.testBit k else false
    else
      if idx.val = 521 + a.val then yb else false
  let embB : (Fin 520 → Bool) × Bool → (Fin 1042 → Bool) := fun ⟨z, yb⟩ idx =>
    if hlt : idx.val < 521 then
      let k := ((rot521 a.val).symm ⟨idx.val, hlt⟩).val
      if hk : k < 520 then z ⟨k, hk⟩ else false
    else
      if idx.val = 521 + a.val then yb else false
  have hemb_eq : ∀ (z : Fin 520 → Bool) (yb : Bool), emb (decodeNat z, yb) = embB (z, yb) := by
    intro z yb; funext idx; dsimp only [emb, embB]
    split_ifs with hlt hk
    · exact congrFun (GoldreichLevin.encodeNat_decodeNat z) ⟨_, hk⟩
    · rfl
    · rfl
    · rfl
  have hcube_bits : f2MonomialCoeff (fun xy => p521AddModPBool xy j) (addMonomial521 a) =
      ∑ p : (Fin 520 → Bool) × Bool, boolToZ2 (p521AddModPBool (embB p) j) := by
    refine f2MonomialCoeff_eq_sum_univ (fun xy => p521AddModPBool xy j) (addMonomial521 a) embB ?_ ?_ ?_
    · intro ⟨z, yb⟩ idx hni
      dsimp only [embB]
      by_cases hlt : idx.val < 521
      · simp only [hlt, ↓reduceDIte]
        by_cases hk : ((rot521 a.val).symm ⟨idx.val, hlt⟩).val < 520
        · exfalso; apply hni
          unfold addMonomial521
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨_, hk⟩, Finset.mem_univ _, ?_⟩)
          apply Fin.ext; dsimp only
          exact congrArg Fin.val ((rot521 a.val).apply_symm_apply ⟨idx.val, hlt⟩)
        · simp [hk]
      · simp only [hlt, ↓reduceDIte]
        have hne : idx.val ≠ 521 + a.val := fun heq => hni (by
          unfold addMonomial521
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext heq)))
        simp [hne]
    · intro ⟨z₁, yb₁⟩ ⟨z₂, yb₂⟩ hEq
      have hyb : yb₁ = yb₂ := by
        have h1 := congrFun hEq ⟨521 + a.val, by omega⟩
        dsimp only [embB] at h1
        have hnot : ¬ (521 + a.val < 521) := by omega
        simpa [hnot] using h1
      have hz : z₁ = z₂ := by
        funext k
        let r := rot521 a.val ⟨k.val, by omega⟩
        have h1 := congrFun hEq ⟨r.val, by omega⟩
        dsimp only [embB] at h1
        have hsym : ((rot521 a.val).symm r).val = k.val := congrArg Fin.val ((rot521 a.val).symm_apply_apply _)
        simpa [r.isLt, hsym, k.isLt] using h1
      exact Prod.ext hz hyb
    · intro xy hxy
      let z : Fin 520 → Bool := fun i => xy ⟨(rot521 a.val ⟨i.val, by omega⟩).val, by omega⟩
      let yb := xy ⟨521 + a.val, by omega⟩
      refine ⟨(z, yb), ?_⟩
      funext idx
      dsimp only [embB]
      by_cases hlt : idx.val < 521
      · simp only [hlt, ↓reduceDIte]
        let k := (rot521 a.val).symm ⟨idx.val, hlt⟩
        change (if hk : k.val < 520 then z ⟨k.val, hk⟩ else false) = xy idx
        by_cases hk : k.val < 520
        · simp only [hk, ↓reduceDIte, z]
          congr 1; apply Fin.ext; dsimp only
          have hk_eta : (⟨k.val, by omega⟩ : Fin 521) = k := Fin.eta k _
          rw [hk_eta]
          exact congrArg Fin.val ((rot521 a.val).apply_symm_apply ⟨idx.val, hlt⟩)
        · simp only [hk, ↓reduceDIte]
          symm; apply hxy idx
          unfold addMonomial521
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
          rintro (⟨i, _, hi⟩ | heq)
          · have h1 : rot521 a.val ⟨i.val, by omega⟩ = ⟨idx.val, hlt⟩ := Fin.ext (Fin.mk.inj hi)
            have h2 := congrArg (rot521 a.val).symm h1
            rw [Equiv.symm_apply_apply] at h2
            have hv : i.val = k.val := congrArg (Fin.val : Fin 521 → ℕ) h2
            have hi520 : i.val < 520 := i.isLt
            omega
          · have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · simp only [hlt, ↓reduceDIte]
        by_cases heq : idx.val = 521 + a.val
        · simp only [heq, ↓reduceIte, yb]; congr 1; exact Fin.ext heq.symm
        · simp only [heq, ↓reduceIte]; symm; apply hxy idx
          unfold addMonomial521
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
          rintro (⟨i, _, hi⟩ | heq2)
          · have hv := congrArg Fin.val hi; dsimp only at hv
            have := (rot521 a.val ⟨i.val, by omega⟩).isLt; omega
          · exact heq (congrArg Fin.val heq2)
  have hcube_sum : f2MonomialCoeff (fun xy => p521AddModPBool xy j) (addMonomial521 a) =
      ∑ u ∈ Finset.range (2 ^ 520),
        (boolToZ2 (p521AddModPBool (emb (u, false)) j) + boolToZ2 (p521AddModPBool (emb (u, true)) j)) := by
    rw [hcube_bits, Fintype.sum_prod_type]
    have hpair : ∀ z : Fin 520 → Bool,
        (∑ yb : Bool, boolToZ2 (p521AddModPBool (embB (z, yb)) j)) =
        boolToZ2 (p521AddModPBool (emb (decodeNat z, false)) j) +
        boolToZ2 (p521AddModPBool (emb (decodeNat z, true)) j) := fun z => by
      rw [Fintype.sum_bool, hemb_eq z false, hemb_eq z true, add_comm]
    simp_rw [hpair]
    exact sum_bits_eq_sum_range 520 (fun u =>
      boolToZ2 (p521AddModPBool (emb (u, false)) j) + boolToZ2 (p521AddModPBool (emb (u, true)) j))
  -- Evaluate `p521AddModPBool (emb (u, yb)) j` cleanly via Mersenne rotation!
  have heval_emb : ∀ u < 2 ^ 520, ∀ yb : Bool,
      p521AddModPBool (emb (u, yb)) j = (u + if yb then 1 else 0).testBit ((rot521 a.val).symm j).val := by
    intro u hu yb
    unfold p521AddModPBool encodeNat
    have hx_mod : decodeNat (fun i : Fin 521 => emb (u, yb) ⟨i.val, by omega⟩) ≡ 2 ^ a.val * u [MOD p521_p] := by
      have hf : (fun i : Fin 521 => emb (u, yb) ⟨i.val, by omega⟩) =
          (fun i : Fin 521 => encodeNat 521 u ((rot521 a.val).symm i)) := by
        funext i; dsimp only [emb]; simp only [i.isLt, ↓reduceDIte]
        unfold encodeNat
        by_cases hk : ((rot521 a.val).symm i).val < 520
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf]
      have hu_lt521 : u < 2 ^ 521 := lt_trans hu (by decide +kernel : 2 ^ 520 < 2 ^ 521)
      simpa only [decodeNat_encodeNat 521 u hu_lt521] using decodeNat_rot521_modEq a.val (encodeNat 521 u)
    have hy_eq : decodeNat (fun i : Fin 521 => emb (u, yb) ⟨521 + i.val, by omega⟩) =
        if yb then 2 ^ a.val else 0 := by
      unfold decodeNat
      rw [Finset.sum_eq_single a]
      · dsimp only [emb]
        have hnot : ¬ (521 + a.val < 521) := by omega
        simp [hnot]
      · intro i _ hine
        dsimp only [emb]
        have hnot : ¬ (521 + i.val < 521) := by omega
        have hne : i.val ≠ a.val := fun h => hine (Fin.ext h)
        simp [hnot, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum_mod : (decodeNat (fun i : Fin 521 => emb (u, yb) ⟨i.val, by omega⟩) +
        decodeNat (fun i : Fin 521 => emb (u, yb) ⟨521 + i.val, by omega⟩)) % p521_p =
        (2 ^ a.val * (u + if yb then 1 else 0)) % p521_p := by
      rw [hy_eq]
      have h1 : decodeNat (fun i : Fin 521 => emb (u, yb) ⟨i.val, by omega⟩) + (if yb then 2 ^ a.val else 0) ≡
          2 ^ a.val * u + (if yb then 2 ^ a.val else 0) [MOD p521_p] := hx_mod.add_right _
      rw [Nat.ModEq] at h1
      rw [h1]
      apply congrArg (· % p521_p)
      cases yb <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, mul_add, mul_one]
    rw [hsum_mod]
    have hv_lt : u + (if yb then 1 else 0) < p521_p := by
      have h2520 : 2 ^ 520 < p521_p := by decide +kernel
      cases yb <;> simp <;> omega
    exact testBit_two_pow_mul_mod_p521 a.val _ hv_lt j
  rw [hcube_sum]
  have hsplit : (∑ u ∈ Finset.range (2 ^ 520),
      (boolToZ2 (p521AddModPBool (emb (u, false)) j) + boolToZ2 (p521AddModPBool (emb (u, true)) j))) =
      (∑ u ∈ Finset.range (2 ^ 520), boolToZ2 (u.testBit ((rot521 a.val).symm j).val)) +
      (∑ u ∈ Finset.range (2 ^ 520), boolToZ2 ((u + 1).testBit ((rot521 a.val).symm j).val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    rw [heval_emb u hu false, heval_emb u hu true]; simp
  rw [hsplit, sum_range_two_pow_testBit_eq_zero (by decide : 2 ≤ 520), zero_add]
  let k : Fin 521 := (rot521 a.val).symm j
  have hjk : j = rot521 a.val ⟨520, by decide⟩ ↔ k.val = 520 := by
    constructor
    · intro h; dsimp only [k]; rw [h]; exact congrArg Fin.val ((rot521 a.val).symm_apply_apply _)
    · intro h
      have hk : k = ⟨520, by decide⟩ := Fin.ext h
      calc j = rot521 a.val k := ((rot521 a.val).apply_symm_apply j).symm
        _ = rot521 a.val ⟨520, by decide⟩ := congrArg _ hk
  by_cases hk520 : k.val = 520
  · have hj_eq : j = rot521 a.val ⟨520, by decide⟩ := hjk.mpr hk520
    simp only [hj_eq, ↓reduceIte]
    rw [show ((rot521 a.val).symm (rot521 a.val ⟨520, by decide⟩)).val = 520 by simp]
    rw [Finset.sum_eq_single (2 ^ 520 - 1)]
    · rw [Nat.sub_add_cancel (Nat.two_pow_pos 520), Nat.testBit_two_pow_self]; rfl
    · intro u hu hne
      rw [Finset.mem_range] at hu
      have hlt : u + 1 < 2 ^ 520 := by omega
      simp [Nat.testBit_lt_two_pow hlt, boolToZ2]
    · intro h; exact absurd (Finset.mem_range.mpr (by have := Nat.two_pow_pos 520; omega)) h
  · have hj_ne : j ≠ rot521 a.val ⟨520, by decide⟩ := fun h => hk520 (hjk.mp h)
    simp only [hj_ne, ↓reduceIte]
    have hk_lt : k.val < 520 := by have := k.isLt; omega
    -- `(u + 1).testBit k = ((u + 1) % 2^520).testBit k` since `k < 520`, and `u ↦ (u + 1) % 2^520` is a bijection on `range (2^520)`!
    have hmod_tb : ∀ u : ℕ, (u + 1).testBit k.val = ((u + 1) % 2 ^ 520).testBit k.val := fun u => by
      rw [Nat.testBit_mod_two_pow]; simp [hk_lt]
    change (∑ u ∈ Finset.range (2 ^ 520), boolToZ2 ((u + 1).testBit k.val)) = 0
    simp_rw [hmod_tb]
    have hbij : (∑ u ∈ Finset.range (2 ^ 520), boolToZ2 (((u + 1) % 2 ^ 520).testBit k.val)) =
        ∑ v ∈ Finset.range (2 ^ 520), boolToZ2 (v.testBit k.val) := by
      refine Finset.sum_bij (fun u _ => (u + 1) % 2 ^ 520) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos 520))
      · intro u₁ hu₁ u₂ hu₂ hEq
        rw [Finset.mem_range] at hu₁ hu₂
        by_cases h1 : u₁ + 1 = 2 ^ 520 <;> by_cases h2 : u₂ + 1 = 2 ^ 520
        · omega
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hEq; omega
        · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hEq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
      · intro v hv
        rw [Finset.mem_range] at hv
        by_cases hv0 : v = 0
        · subst hv0
          refine ⟨2 ^ 520 - 1, Finset.mem_range.mpr (by have := Nat.two_pow_pos 520; omega), ?_⟩
          rw [Nat.sub_add_cancel (Nat.two_pow_pos 520), Nat.mod_self]
        · refine ⟨v - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hv]
    rw [hbij, sum_range_two_pow_testBit_eq_zero (by decide : 2 ≤ 520)]

/-- **HEADLINE 33A — Unconditional `1,040 ≤ MC` on Literal `NIST P-521` Modular Field Addition (`(x + y) mod p521_p`):**
Tight to within **1 `AND` gate** of the optimal `1,041`-gate two-pass end-around-carry adder! -/
theorem p521_addModP_mc_ge_1040 (C : MCCircuit 1042 521)
    (hC : ∀ xy : Fin 1042 → Bool, C.eval xy = p521AddModPBool xy) :
    1040 ≤ C.mcSize := by
  let π : Fin 521 ≃ Fin 521 := {
    toFun := fun a => rot521 a.val ⟨520, by decide⟩
    invFun := fun j => ⟨(j.val + 1) % 521, Nat.mod_lt _ (by decide)⟩
    left_inv := fun a => Fin.ext (by dsimp only [rot521, Equiv.coe_fn_mk]; omega)
    right_inv := fun j => Fin.ext (by dsimp only [rot521, Equiv.coe_fn_mk]; omega)
  }
  have h := mcCircuit_graded_degree_perm_bound (by decide : 1 ≤ 521) (by decide : 2 ≤ 521)
    C addMonomial521 (fun a => le_of_eq (addMonomial521_card a).symm) π (fun a j => by
      have hfn : (fun xy => C.eval xy j) = (fun xy => p521AddModPBool xy j) := by
        funext xy; rw [hC xy]
      rw [hfn]; exact p521AddModP_anf_perm a j)
  omega

/-- **HEADLINE 33B — Full-16-Gate `B₂` & `Cslib` De Morgan `BoolCircuit` `1,040` Floors on `p521AddModPBool`:** -/
theorem p521_addModP_b2_and_bool_ge_1040 :
    (∀ C : B2Circuit 1042 521, (∀ xy, C.eval xy = p521AddModPBool xy) →
      1040 ≤ C.nonlinearGateCount ∧ 1040 ≤ C.size) ∧
    (∀ C : BoolCircuit 1042 521, (∀ xy, evalBool C xy = p521AddModPBool xy) →
      1040 ≤ binaryGateCount C ∧ 1040 ≤ C.size) := by
  constructor
  · intro C hC
    let M := b2Circuit_to_mcCircuit C
    have hM : 1040 ≤ M.mcSize := p521_addModP_mc_ge_1040 M fun xy => by
      rw [b2Circuit_to_mcCircuit_eval]; exact hC xy
    rw [b2Circuit_to_mcCircuit_mcSize] at hM
    have hsz := C.linear_add_nonlinear_le_size
    exact ⟨hM, by omega⟩
  · intro C hC
    let M := boolCircuit_to_mcCircuit C
    have hM : 1040 ≤ M.mcSize := p521_addModP_mc_ge_1040 M fun xy => by
      rw [boolCircuit_to_mcCircuit_eval]; exact hC xy
    rw [boolCircuit_to_mcCircuit_mcSize] at hM
    exact ⟨hM, le_trans hM (binaryGateCount_le_size C)⟩

/-! ## Section 4: Unconditional `1,040 ≤ MC` on Literal `NIST P-521` Modular Field Multiplication -/

/-- Exact weight-`521` monomial `S_a` for `p521MulModPBool`:
`{x_0, ..., x_{518}} ∪ {y_a, y_{(a+1) mod 521}}` (`519 + 2 = 521` variables). -/
private def mulMonomial521 (a : Fin 521) : Finset (Fin 1042) :=
  ((Finset.univ : Finset (Fin 519)).image fun i => (⟨i.val, by omega⟩ : Fin 1042)) ∪
  {⟨521 + a.val, by omega⟩, ⟨521 + (a.val + 1) % 521, by omega⟩}

private theorem mulMonomial521_card (a : Fin 521) : (mulMonomial521 a).card = 521 := by
  unfold mulMonomial521
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin 519)).image fun i => (⟨i.val, by omega⟩ : Fin 1042))
      {⟨521 + a.val, by omega⟩, ⟨521 + (a.val + 1) % 521, by omega⟩} := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
    rcases hz2 with h | h <;> { have hv := congrArg Fin.val h; dsimp only at hv; omega }
  have hne : (⟨521 + a.val, by omega⟩ : Fin 1042) ≠ ⟨521 + (a.val + 1) % 521, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hinj : Function.Injective (fun i : Fin 519 => (⟨i.val, by omega⟩ : Fin 1042)) := by
    intro i₁ i₂ h; dsimp only at h; exact Fin.ext (Fin.mk.inj h)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]

/-- Exact parity of `(3 * u).testBit k` summed over `u ∈ Finset.range (2^519)`:
`1` at `k = 519` and `0` for EVERY other `k < 521`! -/
private theorem sum_range_two_pow_519_three_mul_testBit (k : ℕ) (hk : k < 521) :
    (∑ u ∈ Finset.range (2 ^ 519), boolToZ2 ((3 * u).testBit k)) = if k = 519 then 1 else 0 := by
  by_cases hlt : k < 519
  · have hne : k ≠ 519 := by omega
    simp only [hne, ↓reduceIte]
    have hmod_tb : ∀ u : ℕ, (3 * u).testBit k = ((3 * u) % 2 ^ 519).testBit k := fun u => by
      rw [Nat.testBit_mod_two_pow]; simp [hlt]
    simp_rw [hmod_tb]
    -- `u ↦ (3 * u) % 2^519` is a bijection on `Finset.range (2^519)` because `Nat.Coprime 3 (2^519)`!
    have hcop : Nat.Coprime 3 (2 ^ 519) := Nat.Coprime.pow_right 519 (show Nat.Coprime 3 2 from rfl)
    have hbij : (∑ u ∈ Finset.range (2 ^ 519), boolToZ2 (((3 * u) % 2 ^ 519).testBit k)) =
        ∑ v ∈ Finset.range (2 ^ 519), boolToZ2 (v.testBit k) := by
      -- Map `Fin (2^519) → Fin (2^519)` is injective on a finite type of equal cardinality, hence bijective!
      let f : Fin (2 ^ 519) → Fin (2 ^ 519) := fun u => ⟨(3 * u.val) % 2 ^ 519, Nat.mod_lt _ (Nat.two_pow_pos 519)⟩
      have hfinj : Function.Injective f := by
        intro u₁ u₂ hEq
        have hmod : 3 * u₁.val ≡ 3 * u₂.val [MOD 2 ^ 519] := congrArg Fin.val hEq
        have hcancel := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hcancel
        exact Fin.ext hcancel
      have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
      refine Finset.sum_bij (fun u _ => (3 * u) % 2 ^ 519) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u _; exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos 519))
      · intro u₁ hu₁ u₂ hu₂ hEq
        have := hfinj (Fin.ext hEq : f ⟨u₁, Finset.mem_range.mp hu₁⟩ = f ⟨u₂, Finset.mem_range.mp hu₂⟩)
        exact congrArg Fin.val this
      · intro v hv
        obtain ⟨u, hu⟩ := hfsurj ⟨v, Finset.mem_range.mp hv⟩
        exact ⟨u.val, Finset.mem_range.mpr u.isLt, congrArg Fin.val hu⟩
    rw [hbij, sum_range_two_pow_testBit_eq_zero (by decide : 2 ≤ 519)]
  · -- Remaining two cases: `k = 519` (odd count `(2^519 + 1) / 3`) and `k = 520` (even count `(2^519 - 2) / 3`)!
    have h2mod3 : 2 ^ 519 % 3 = 2 := by
      have hpow : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
        intro m; induction m with
        | zero => decide
        | succ m ih =>
          rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]; decide
      simpa only [show 2 * 259 + 1 = 519 by decide] using hpow 259
    let L : ℕ := (2 ^ 519 + 1) / 3
    let R : ℕ := (2 ^ 520 + 2) / 3
    have h3L : 3 * L = 2 ^ 519 + 1 := by dsimp only [L]; omega
    have h3R : 3 * R = 2 ^ 520 + 2 := by dsimp only [R]; rw [pow_succ]; omega
    have hLR : L ≤ R := by omega
    have hRlt : R ≤ 2 ^ 519 := by rw [pow_succ] at h3R; omega
    by_cases hk519 : k = 519
    · subst hk519
      simp only [↓reduceIte]
      rw [sum_range_boolToZ2_eq_card]
      have hset : ((Finset.range (2 ^ 519)).filter fun u => (3 * u).testBit 519 = true) = Finset.Ico L R := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hu, htb⟩
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
          have hq : 3 * u / 2 ^ 519 < 3 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 519)]; omega
          have hq1 : 3 * u / 2 ^ 519 = 1 := by omega
          have hlo : 2 ^ 519 ≤ 3 * u := by
            have := Nat.div_add_mod (3 * u) (2 ^ 519)
            have hmod := Nat.mod_lt (3 * u) (Nat.two_pow_pos 519)
            rw [hq1, mul_one] at this; omega
          have hhi : 3 * u < 2 ^ 520 := by
            have := Nat.div_add_mod (3 * u) (2 ^ 519)
            have hmod := Nat.mod_lt (3 * u) (Nat.two_pow_pos 519)
            rw [hq1, mul_one] at this; rw [pow_succ]; omega
          omega
        · rintro ⟨hLu, huR⟩
          refine ⟨by omega, ?_⟩
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have hlo : 2 ^ 519 ≤ 3 * u := by omega
          have hhi : 3 * u < 2 * 2 ^ 519 := by rw [pow_succ] at h3R; omega
          have hq1 : 3 * u / 2 ^ 519 = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          rw [hq1]
      rw [hset, Nat.card_Ico]
      have hodd : (R - L) % 2 = 1 := by
        have h3diff : 3 * (R - L) = 2 ^ 519 + 1 := by rw [pow_succ] at h3R; omega
        have h2even : 2 ^ 519 % 2 = 0 := by rw [show 519 = 518 + 1 by decide, pow_succ]; omega
        omega
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [← Nat.mod_add_div (R - L) 2, hodd, Nat.cast_add, Nat.cast_mul, h2z, zero_mul, add_zero, Nat.cast_one]
    · have hk520 : k = 520 := by omega
      subst hk520
      simp only [show (520 : ℕ) ≠ 519 by decide, ↓reduceIte]
      rw [sum_range_boolToZ2_eq_card]
      have hset : ((Finset.range (2 ^ 519)).filter fun u => (3 * u).testBit 520 = true) =
          Finset.Ico R (2 ^ 519) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hu, htb⟩
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
          have hq : 3 * u / 2 ^ 520 < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 520), pow_succ]; omega
          have hq1 : 3 * u / 2 ^ 520 = 1 := by omega
          have hlo : 2 ^ 520 ≤ 3 * u := by
            have := Nat.div_add_mod (3 * u) (2 ^ 520)
            rw [hq1, mul_one] at this; omega
          omega
        · rintro ⟨hRu, hu⟩
          refine ⟨hu, ?_⟩
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have hlo : 2 ^ 520 ≤ 3 * u := by omega
          have hhi : 3 * u < 2 * 2 ^ 520 := by rw [pow_succ]; omega
          have hq1 : 3 * u / 2 ^ 520 = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          rw [hq1]
      rw [hset, Nat.card_Ico]
      have heven : (2 ^ 519 - R) % 2 = 0 := by
        have h3diff : 3 * (2 ^ 519 - R) = 2 ^ 519 - 2 := by rw [pow_succ] at h3R; omega
        have h2even : 2 ^ 519 % 2 = 0 := by rw [show 519 = 518 + 1 by decide, pow_succ]; omega
        omega
      have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [← Nat.mod_add_div (2 ^ 519 - R) 2, heven, zero_add, Nat.cast_mul, h2z, zero_mul]

/-- Exact ANF permutation-matrix evaluation for `p521MulModPBool`:
`f2MonomialCoeff (p521MulModPBool · j) (mulMonomial521 a) = δ_{j, rot521 a 519}`! -/
private theorem p521MulModP_anf_perm (a j : Fin 521) :
    f2MonomialCoeff (fun xy => p521MulModPBool xy j) (mulMonomial521 a) =
      if j = rot521 a.val ⟨519, by decide⟩ then 1 else 0 := by
  let a1 : Fin 521 := ⟨(a.val + 1) % 521, Nat.mod_lt _ (by decide)⟩
  have ha_ne : a.val ≠ a1.val := by dsimp only [a1]; omega
  let emb : ℕ × (Bool × Bool) → (Fin 1042 → Bool) := fun ⟨u, b0, b1⟩ idx =>
    if idx.val < 519 then u.testBit idx.val
    else if idx.val = 521 + a.val then b0
    else if idx.val = 521 + a1.val then b1
    else false
  let embB : (Fin 519 → Bool) × (Bool × Bool) → (Fin 1042 → Bool) := fun ⟨z, b0, b1⟩ idx =>
    if hlt : idx.val < 519 then z ⟨idx.val, hlt⟩
    else if idx.val = 521 + a.val then b0
    else if idx.val = 521 + a1.val then b1
    else false
  have hemb_eq : ∀ (z : Fin 519 → Bool) (b0 b1 : Bool), emb (decodeNat z, b0, b1) = embB (z, b0, b1) := by
    intro z b0 b1; funext idx; dsimp only [emb, embB]
    split_ifs with hlt
    · exact congrFun (GoldreichLevin.encodeNat_decodeNat z) ⟨idx.val, hlt⟩
    · rfl
    · rfl
    · rfl
  have hcube_bits : f2MonomialCoeff (fun xy => p521MulModPBool xy j) (mulMonomial521 a) =
      ∑ p : (Fin 519 → Bool) × (Bool × Bool), boolToZ2 (p521MulModPBool (embB p) j) := by
    refine f2MonomialCoeff_eq_sum_univ (fun xy => p521MulModPBool xy j) (mulMonomial521 a) embB ?_ ?_ ?_
    · intro ⟨z, b0, b1⟩ idx hni
      dsimp only [embB]
      have h1 : ¬ idx.val < 519 := fun hlt => hni (by
        unfold mulMonomial521
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))
      have h2 : idx.val ≠ 521 + a.val := fun heq => hni (by
        unfold mulMonomial521
        rw [show idx = ⟨521 + a.val, by omega⟩ from Fin.ext heq]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      have h3 : idx.val ≠ 521 + a1.val := fun heq => hni (by
        unfold mulMonomial521
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext heq))))
      simp [h1, h2, h3]
    · intro ⟨z₁, b0₁, b1₁⟩ ⟨z₂, b0₂, b1₂⟩ hEq
      have hb0 : b0₁ = b0₂ := by
        have h1 := congrFun hEq ⟨521 + a.val, by omega⟩
        dsimp only [embB] at h1
        have hnot : ¬ (521 + a.val < 519) := by omega
        simpa [hnot] using h1
      have hb1 : b1₁ = b1₂ := by
        have h1 := congrFun hEq ⟨521 + a1.val, by omega⟩
        dsimp only [embB] at h1
        have hnot : ¬ (521 + a1.val < 519) := by omega
        simpa [hnot, ha_ne.symm] using h1
      have hz : z₁ = z₂ := by
        funext k
        have h1 := congrFun hEq ⟨k.val, by omega⟩
        dsimp only [embB] at h1; simpa [k.isLt] using h1
      exact Prod.ext hz (Prod.ext hb0 hb1)
    · intro xy hxy
      let z : Fin 519 → Bool := fun i => xy ⟨i.val, by omega⟩
      let b0 := xy ⟨521 + a.val, by omega⟩
      let b1 := xy ⟨521 + a1.val, by omega⟩
      refine ⟨(z, b0, b1), ?_⟩
      funext idx
      dsimp only [embB]
      by_cases h1 : idx.val < 519
      · simp only [h1, ↓reduceDIte, z]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : idx.val = 521 + a.val
        · simp only [h2, ↓reduceIte, b0]; congr 1; exact Fin.ext h2.symm
        · by_cases h3 : idx.val = 521 + a1.val
          · simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte, b1]; congr 1; exact Fin.ext h3.symm
          · simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]; symm; apply hxy idx
            unfold mulMonomial521
            rw [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            rintro (⟨i, _, hi⟩ | heq | heq)
            · have hv := congrArg Fin.val hi; dsimp only at hv; have hi519 := i.isLt; omega
            · exact h2 (congrArg Fin.val heq)
            · exact h3 (congrArg Fin.val heq)
  have hcube_sum : f2MonomialCoeff (fun xy => p521MulModPBool xy j) (mulMonomial521 a) =
      ∑ u ∈ Finset.range (2 ^ 519),
        ((boolToZ2 (p521MulModPBool (emb (u, false, false)) j) +
          boolToZ2 (p521MulModPBool (emb (u, false, true)) j)) +
         (boolToZ2 (p521MulModPBool (emb (u, true, false)) j) +
          boolToZ2 (p521MulModPBool (emb (u, true, true)) j))) := by
    rw [hcube_bits, Fintype.sum_prod_type]
    have h4 : ∀ z : Fin 519 → Bool,
        (∑ bb : Bool × Bool, boolToZ2 (p521MulModPBool (embB (z, bb)) j)) =
        ((boolToZ2 (p521MulModPBool (emb (decodeNat z, false, false)) j) +
          boolToZ2 (p521MulModPBool (emb (decodeNat z, false, true)) j)) +
         (boolToZ2 (p521MulModPBool (emb (decodeNat z, true, false)) j) +
          boolToZ2 (p521MulModPBool (emb (decodeNat z, true, true)) j))) := fun z => by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      rw [hemb_eq z false false, hemb_eq z false true, hemb_eq z true false, hemb_eq z true true]
      ring
    simp_rw [h4]
    exact sum_bits_eq_sum_range 519 (fun u =>
      ((boolToZ2 (p521MulModPBool (emb (u, false, false)) j) +
        boolToZ2 (p521MulModPBool (emb (u, false, true)) j)) +
       (boolToZ2 (p521MulModPBool (emb (u, true, false)) j) +
        boolToZ2 (p521MulModPBool (emb (u, true, true)) j))))
  -- Evaluate `p521MulModPBool (emb (u, b0, b1)) j` cleanly on all 4 `(b0, b1)` pairs!
  have hx_eq : ∀ u < 2 ^ 519, ∀ b0 b1 : Bool,
      decodeNat (fun i : Fin 521 => emb (u, b0, b1) ⟨i.val, by omega⟩) = u := by
    intro u hu b0 b1
    have hbits : (fun i : Fin 521 => emb (u, b0, b1) ⟨i.val, by omega⟩) = encodeNat 521 u := by
      funext i; dsimp only [emb]; unfold encodeNat
      by_cases hi : i.val < 519
      · simp [hi]
      · have hne1 : i.val ≠ 521 + a.val := by omega
        have hne2 : i.val ≠ 521 + a1.val := by omega
        simp only [hi, hne1, hne2, ↓reduceIte]
        symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hbits, decodeNat_encodeNat 521 u (lt_trans hu (by decide +kernel : 2 ^ 519 < 2 ^ 521))]
  have hy_eq : ∀ u : ℕ, ∀ b0 b1 : Bool,
      decodeNat (fun i : Fin 521 => emb (u, b0, b1) ⟨521 + i.val, by omega⟩) =
        (if b0 then 2 ^ a.val else 0) + (if b1 then 2 ^ a1.val else 0) := by
    intro u b0 b1
    unfold decodeNat
    have hsum : (∑ i : Fin 521, if emb (u, b0, b1) ⟨521 + i.val, by omega⟩ then 2 ^ i.val else 0) =
        ∑ i ∈ ({a, a1} : Finset (Fin 521)),
          if emb (u, b0, b1) ⟨521 + i.val, by omega⟩ then 2 ^ i.val else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
      dsimp only [emb]
      have h1 : ¬ (521 + i.val < 519) := by omega
      have h2 : i.val ≠ a.val := fun h => hni.1 (Fin.ext h)
      have h3 : i.val ≠ a1.val := fun h => hni.2 (Fin.ext h)
      simp [h1, h2, h3]
    rw [hsum, Finset.sum_pair (fun h => ha_ne (congrArg Fin.val h))]
    dsimp only [emb]
    have h1a : ¬ (521 + a.val < 519) := by omega
    have h1b : ¬ (521 + a1.val < 519) := by omega
    simp [h1a, h1b, ha_ne.symm]
  have hpow_a1 : 2 ^ a1.val ≡ 2 ^ a.val * 2 [MOD p521_p] := by
    have h := two_pow_rot521_modEq a.val 1
    simpa only [a1, add_comm 1 a.val, pow_one] using h
  rw [hcube_sum]
  have hsum4 : (∑ u ∈ Finset.range (2 ^ 519),
      ((boolToZ2 (p521MulModPBool (emb (u, false, false)) j) +
        boolToZ2 (p521MulModPBool (emb (u, false, true)) j)) +
       (boolToZ2 (p521MulModPBool (emb (u, true, false)) j) +
        boolToZ2 (p521MulModPBool (emb (u, true, true)) j)))) =
      (∑ u ∈ Finset.range (2 ^ 519), boolToZ2 (u.testBit ((rot521 a1.val).symm j).val)) +
      (∑ u ∈ Finset.range (2 ^ 519), boolToZ2 (u.testBit ((rot521 a.val).symm j).val)) +
      (∑ u ∈ Finset.range (2 ^ 519), boolToZ2 ((3 * u).testBit ((rot521 a.val).symm j).val)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    have hu_ltp : u < p521_p := lt_trans hu (by decide +kernel : 2 ^ 519 < p521_p)
    have h3u_ltp : 3 * u < p521_p := by
      have h3b : 3 * 2 ^ 519 < p521_p := by decide +kernel
      omega
    have h00 : p521MulModPBool (emb (u, false, false)) j = false := by
      unfold p521MulModPBool encodeNat
      rw [hx_eq u hu false false, hy_eq u false false]; simp
    have h01 : p521MulModPBool (emb (u, false, true)) j = u.testBit ((rot521 a1.val).symm j).val := by
      unfold p521MulModPBool encodeNat
      rw [hx_eq u hu false true, hy_eq u false true]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, mul_comm u (2 ^ a1.val)]
      exact testBit_two_pow_mul_mod_p521 a1.val u hu_ltp j
    have h10 : p521MulModPBool (emb (u, true, false)) j = u.testBit ((rot521 a.val).symm j).val := by
      unfold p521MulModPBool encodeNat
      rw [hx_eq u hu true false, hy_eq u true false]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, mul_comm u (2 ^ a.val)]
      exact testBit_two_pow_mul_mod_p521 a.val u hu_ltp j
    have h11 : p521MulModPBool (emb (u, true, true)) j = (3 * u).testBit ((rot521 a.val).symm j).val := by
      unfold p521MulModPBool encodeNat
      rw [hx_eq u hu true true, hy_eq u true true]
      simp only [↓reduceIte]
      have hmod : u * (2 ^ a.val + 2 ^ a1.val) ≡ 2 ^ a.val * (3 * u) [MOD p521_p] := by
        calc u * (2 ^ a.val + 2 ^ a1.val)
            ≡ u * (2 ^ a.val + 2 ^ a.val * 2) [MOD p521_p] := (hpow_a1.add_left _).mul_left u
          _ = 2 ^ a.val * (3 * u) := by ring
      rw [Nat.ModEq] at hmod
      rw [hmod]
      exact testBit_two_pow_mul_mod_p521 a.val (3 * u) h3u_ltp j
    rw [h00, h01, h10, h11]; simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add]; ring
  rw [hsum4, sum_range_two_pow_testBit_eq_zero (by decide : 2 ≤ 519),
    sum_range_two_pow_testBit_eq_zero (by decide : 2 ≤ 519), zero_add, zero_add,
    sum_range_two_pow_519_three_mul_testBit _ ((rot521 a.val).symm j).isLt]
  have hjk : ((rot521 a.val).symm j).val = 519 ↔ j = rot521 a.val ⟨519, by decide⟩ := by
    constructor
    · intro h
      have hk : (rot521 a.val).symm j = ⟨519, by decide⟩ := Fin.ext h
      calc j = rot521 a.val ((rot521 a.val).symm j) := ((rot521 a.val).apply_symm_apply j).symm
        _ = rot521 a.val ⟨519, by decide⟩ := congrArg _ hk
    · intro h; rw [h]; exact congrArg Fin.val ((rot521 a.val).symm_apply_apply _)
  by_cases h : j = rot521 a.val ⟨519, by decide⟩
  · rw [hjk.mpr h]; simp only [h, ↓reduceIte]
  · have hk519 : ((rot521 a.val).symm j).val ≠ 519 := fun hc => h (hjk.mp hc)
    simp only [h, hk519, ↓reduceIte]

/-- **HEADLINE 33C — Unconditional `1,040 ≤ MC` on Literal `NIST P-521` Modular Field Multiplication (`(x · y) mod p521_p`):**
Nearly `2 × 521` unrestricted free-`XOR` `AND` gates — 100% closed-form, zero lookup tables! -/
theorem p521_mulModP_mc_ge_1040 (C : MCCircuit 1042 521)
    (hC : ∀ xy : Fin 1042 → Bool, C.eval xy = p521MulModPBool xy) :
    1040 ≤ C.mcSize := by
  let π : Fin 521 ≃ Fin 521 := {
    toFun := fun a => rot521 a.val ⟨519, by decide⟩
    invFun := fun j => ⟨(j.val + 2) % 521, Nat.mod_lt _ (by decide)⟩
    left_inv := fun a => Fin.ext (by dsimp only [rot521, Equiv.coe_fn_mk]; omega)
    right_inv := fun j => Fin.ext (by dsimp only [rot521, Equiv.coe_fn_mk]; omega)
  }
  have h := mcCircuit_graded_degree_perm_bound (by decide : 1 ≤ 521) (by decide : 2 ≤ 521)
    C mulMonomial521 (fun a => le_of_eq (mulMonomial521_card a).symm) π (fun a j => by
      have hfn : (fun xy => C.eval xy j) = (fun xy => p521MulModPBool xy j) := by
        funext xy; rw [hC xy]
      rw [hfn]; exact p521MulModP_anf_perm a j)
  omega

/-- **HEADLINE 33D — Full-16-Gate `B₂` & `Cslib` De Morgan `BoolCircuit` `1,040` Floors on `p521MulModPBool`:** -/
theorem p521_mulModP_b2_and_bool_ge_1040 :
    (∀ C : B2Circuit 1042 521, (∀ xy, C.eval xy = p521MulModPBool xy) →
      1040 ≤ C.nonlinearGateCount ∧ 1040 ≤ C.size) ∧
    (∀ C : BoolCircuit 1042 521, (∀ xy, evalBool C xy = p521MulModPBool xy) →
      1040 ≤ binaryGateCount C ∧ 1040 ≤ C.size) := by
  constructor
  · intro C hC
    let M := b2Circuit_to_mcCircuit C
    have hM : 1040 ≤ M.mcSize := p521_mulModP_mc_ge_1040 M fun xy => by
      rw [b2Circuit_to_mcCircuit_eval]; exact hC xy
    rw [b2Circuit_to_mcCircuit_mcSize] at hM
    have hsz := C.linear_add_nonlinear_le_size
    exact ⟨hM, by omega⟩
  · intro C hC
    let M := boolCircuit_to_mcCircuit C
    have hM : 1040 ≤ M.mcSize := p521_mulModP_mc_ge_1040 M fun xy => by
      rw [boolCircuit_to_mcCircuit_eval]; exact hC xy
    rw [boolCircuit_to_mcCircuit_mcSize] at hM
    exact ⟨hM, le_trans hM (binaryGateCount_le_size C)⟩

/-! ## Section 5: Unconditional `525 ≤ MC` on Unary `521 → 521` Literal `NIST P-521` Modular Squaring -/

/-- Exact weight-`6` monomial `S_a = {x_{(a+i) mod 521} : i < 6}` for unary `p521SquareModPBool`. -/
private def sqMonomial521 (a : Fin 521) : Finset (Fin 521) :=
  (Finset.univ : Finset (Fin 6)).image fun i => rot521 a.val ⟨i.val, by omega⟩

private theorem sqMonomial521_card (a : Fin 521) : (sqMonomial521 a).card = 6 := by
  unfold sqMonomial521
  have hinj : Function.Injective (fun i : Fin 6 => rot521 a.val ⟨i.val, by omega⟩) := by
    intro i₁ i₂ h
    have h1 := (rot521 a.val).injective h
    exact Fin.ext (Fin.mk.inj h1)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Exact 64-point ANF certificate for `u ↦ u²` over `u ∈ [0, 64)`:
the top degree-6 ANF monomial is `1` ONLY at bit `8` and `0` at EVERY other bit! -/
private theorem sum_range_64_sq_testBit (k : ℕ) :
    (∑ u ∈ Finset.range 64, boolToZ2 ((u * u).testBit k)) = if k = 8 then 1 else 0 := by
  by_cases hk : k < 12
  · have hcheck : ∀ m : Fin 12,
        (∑ u ∈ Finset.range 64, boolToZ2 ((u * u).testBit m.val)) = if m.val = 8 then 1 else 0 := by
      decide +kernel
    exact hcheck ⟨k, hk⟩
  · have hne : k ≠ 8 := by omega
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.mem_range] at hu
    have hlt : u * u < 2 ^ k :=
      lt_of_lt_of_le (show u * u < 2 ^ 12 by nlinarith) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt, boolToZ2]

/-- Exact ANF permutation-matrix evaluation for unary `p521SquareModPBool`:
`f2MonomialCoeff (p521SquareModPBool · j) (sqMonomial521 a) = δ_{j, (2a + 8) mod 521}`! -/
private theorem p521SquareModP_anf_perm (a j : Fin 521) :
    f2MonomialCoeff (fun x => p521SquareModPBool x j) (sqMonomial521 a) =
      if j = rot2Add8 a then 1 else 0 := by
  let emb : ℕ → (Fin 521 → Bool) := fun u idx =>
    let k := ((rot521 a.val).symm idx).val
    if k < 6 then u.testBit k else false
  have hcube_sum : f2MonomialCoeff (fun x => p521SquareModPBool x j) (sqMonomial521 a) =
      ∑ u ∈ Finset.range 64, boolToZ2 (p521SquareModPBool (emb u) j) := by
    refine f2MonomialCoeff_eq_sum_range (fun x => p521SquareModPBool x j) (sqMonomial521 a) 64 emb ?_ ?_ ?_
    · intro u _ idx hni
      dsimp only [emb]
      by_cases hk : ((rot521 a.val).symm idx).val < 6
      · exfalso; apply hni
        unfold sqMonomial521
        refine Finset.mem_image.mpr ⟨⟨_, hk⟩, Finset.mem_univ _, ?_⟩
        exact (rot521 a.val).apply_symm_apply idx
      · simp [hk]
    · intro u₁ hu₁ u₂ hu₂ hEq
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 6
      · let r := rot521 a.val ⟨k, by omega⟩
        have h1 := congrFun hEq r
        dsimp only [emb] at h1
        have hsym : ((rot521 a.val).symm r).val = k := congrArg Fin.val ((rot521 a.val).symm_apply_apply _)
        simpa [hsym, hk] using h1
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show u₁ < 2 ^ 6 from hu₁) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (show u₂ < 2 ^ 6 from hu₂) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))]
    · intro x hx
      let u := decodeNat (fun i : Fin 6 => x (rot521 a.val ⟨i.val, by omega⟩))
      have hu_lt : u < 64 := decodeNat_lt_two_pow 6 _
      refine ⟨u, hu_lt, ?_⟩
      funext idx
      dsimp only [emb]
      let k := (rot521 a.val).symm idx
      change (if k.val < 6 then u.testBit k.val else false) = x idx
      by_cases hk : k.val < 6
      · simp only [hk, ↓reduceIte]
        have hrt := congrFun (GoldreichLevin.encodeNat_decodeNat
          (fun i : Fin 6 => x (rot521 a.val ⟨i.val, by omega⟩))) ⟨k.val, hk⟩
        unfold encodeNat at hrt
        change u.testBit k.val = x idx
        rw [hrt]; congr 1
        exact (rot521 a.val).apply_symm_apply idx
      · simp only [hk, ↓reduceIte]; symm; apply hx idx
        unfold sqMonomial521; rw [Finset.mem_image]
        rintro ⟨i, _, hi⟩
        have h2 := congrArg (rot521 a.val).symm hi
        rw [Equiv.symm_apply_apply] at h2
        have hv : i.val = k.val := congrArg (Fin.val : Fin 521 → ℕ) h2
        have hi6 : i.val < 6 := i.isLt
        omega
  rw [hcube_sum]
  have heval_emb : ∀ u < 64,
      p521SquareModPBool (emb u) j = (u * u).testBit ((rot521 (2 * a.val)).symm j).val := by
    intro u hu
    unfold p521SquareModPBool encodeNat
    have hx_mod : decodeNat (emb u) ≡ 2 ^ a.val * u [MOD p521_p] := by
      have hf : emb u = (fun i : Fin 521 => encodeNat 521 u ((rot521 a.val).symm i)) := by
        funext i; dsimp only [emb]; unfold encodeNat
        by_cases hk : ((rot521 a.val).symm i).val < 6
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show u < 2 ^ 6 from hu) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
      rw [hf]
      have hu_lt521 : u < 2 ^ 521 := lt_trans hu (by decide +kernel : 64 < 2 ^ 521)
      simpa only [decodeNat_encodeNat 521 u hu_lt521] using decodeNat_rot521_modEq a.val (encodeNat 521 u)
    have hsq_mod : decodeNat (emb u) * decodeNat (emb u) ≡ 2 ^ (2 * a.val) * (u * u) [MOD p521_p] := by
      calc decodeNat (emb u) * decodeNat (emb u)
          ≡ (2 ^ a.val * u) * (2 ^ a.val * u) [MOD p521_p] := hx_mod.mul hx_mod
        _ = 2 ^ (2 * a.val) * (u * u) := by rw [two_mul, pow_add]; ring
    rw [Nat.ModEq] at hsq_mod
    rw [hsq_mod]
    have hu2_ltp : u * u < p521_p :=
      lt_trans (Nat.mul_lt_mul'' hu hu) (by decide +kernel : 64 * 64 < p521_p)
    exact testBit_two_pow_mul_mod_p521 (2 * a.val) (u * u) hu2_ltp j
  have hsum_eq : (∑ u ∈ Finset.range 64, boolToZ2 (p521SquareModPBool (emb u) j)) =
      ∑ u ∈ Finset.range 64, boolToZ2 ((u * u).testBit ((rot521 (2 * a.val)).symm j).val) :=
    Finset.sum_congr rfl fun u hu => by rw [heval_emb u (Finset.mem_range.mp hu)]
  rw [hsum_eq, sum_range_64_sq_testBit]
  have hjk : ((rot521 (2 * a.val)).symm j).val = 8 ↔ j = rot2Add8 a := by
    have hrot_eq : rot521 (2 * a.val) ⟨8, by decide⟩ = rot2Add8 a :=
      Fin.ext (by dsimp only [rot521, rot2Add8, Equiv.coe_fn_mk]; omega)
    constructor
    · intro h
      have hk : (rot521 (2 * a.val)).symm j = ⟨8, by decide⟩ := Fin.ext h
      calc j = rot521 (2 * a.val) ((rot521 (2 * a.val)).symm j) := ((rot521 (2 * a.val)).apply_symm_apply j).symm
        _ = rot521 (2 * a.val) ⟨8, by decide⟩ := congrArg _ hk
        _ = rot2Add8 a := hrot_eq
    · intro h; rw [h, ← hrot_eq]; exact congrArg Fin.val ((rot521 (2 * a.val)).symm_apply_apply _)
  by_cases h : j = rot2Add8 a
  · rw [hjk.mpr h]; simp only [h, ↓reduceIte]
  · have hk8 : ((rot521 (2 * a.val)).symm j).val ≠ 8 := fun hc => h (hjk.mp hc)
    simp only [h, hk8, ↓reduceIte]

/-- **HEADLINE 33E — Unconditional `525 ≤ MC` on Unary `521 → 521` Literal `NIST P-521` Modular Squaring (`x² mod p521_p`):**
Strictly breaks past both input width and output width `521` (`+4`) with a 64-point permutation-matrix proof! -/
theorem p521_squareModP_mc_ge_525 (C : MCCircuit 521 521)
    (hC : ∀ x : Fin 521 → Bool, C.eval x = p521SquareModPBool x) :
    525 ≤ C.mcSize := by
  have h := mcCircuit_graded_degree_perm_bound (by decide : 1 ≤ 521) (by decide : 2 ≤ 6)
    C sqMonomial521 (fun a => le_of_eq (sqMonomial521_card a).symm) rot2Add8 (fun a j => by
      have hfn : (fun x => C.eval x j) = (fun x => p521SquareModPBool x j) := by
        funext x; rw [hC x]
      rw [hfn]; exact p521SquareModP_anf_perm a j)
  omega

/-- **HEADLINE 33F — Full-16-Gate `B₂` & `Cslib` De Morgan `BoolCircuit` `525` Floors on `p521SquareModPBool`:** -/
theorem p521_squareModP_b2_and_bool_ge_525 :
    (∀ C : B2Circuit 521 521, (∀ x, C.eval x = p521SquareModPBool x) →
      525 ≤ C.nonlinearGateCount ∧ 525 ≤ C.size) ∧
    (∀ C : BoolCircuit 521 521, (∀ x, evalBool C x = p521SquareModPBool x) →
      525 ≤ binaryGateCount C ∧ 525 ≤ C.size) := by
  constructor
  · intro C hC
    let M := b2Circuit_to_mcCircuit C
    have hM : 525 ≤ M.mcSize := p521_squareModP_mc_ge_525 M fun x => by
      rw [b2Circuit_to_mcCircuit_eval]; exact hC x
    rw [b2Circuit_to_mcCircuit_mcSize] at hM
    have hsz := C.linear_add_nonlinear_le_size
    exact ⟨hM, by omega⟩
  · intro C hC
    let M := boolCircuit_to_mcCircuit C
    have hM : 525 ≤ M.mcSize := p521_squareModP_mc_ge_525 M fun x => by
      rw [boolCircuit_to_mcCircuit_eval]; exact hC x
    rw [boolCircuit_to_mcCircuit_mcSize] at hM
    exact ⟨hM, le_trans hM (binaryGateCount_le_size C)⟩

/-! ## Section 6: Master Shield 33 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 33** (Unconditional Beyond-`521` Free-`XOR` Multiplicative
Complexity, Full-16-Gate `B₂` Nonlinear Gate Count, and `Cslib` De Morgan Binary Gate Count on
Literal `NIST P-521` Modular Field Arithmetic: **`1,040`** on `(x + y) mod p521_p` and
`(x · y) mod p521_p`, and **`525`** on unary `521 → 521` `x² mod p521_p`). -/
def P521Shield33Suite : Prop :=
  (∀ C : MCCircuit 1042 521, (∀ xy, C.eval xy = p521AddModPBool xy) → 1040 ≤ C.mcSize) ∧
  (∀ C : B2Circuit 1042 521, (∀ xy, C.eval xy = p521AddModPBool xy) →
    1040 ≤ C.nonlinearGateCount ∧ 1040 ≤ C.size) ∧
  (∀ C : BoolCircuit 1042 521, (∀ xy, evalBool C xy = p521AddModPBool xy) →
    1040 ≤ binaryGateCount C ∧ 1040 ≤ C.size) ∧
  (∀ C : MCCircuit 1042 521, (∀ xy, C.eval xy = p521MulModPBool xy) → 1040 ≤ C.mcSize) ∧
  (∀ C : B2Circuit 1042 521, (∀ xy, C.eval xy = p521MulModPBool xy) →
    1040 ≤ C.nonlinearGateCount ∧ 1040 ≤ C.size) ∧
  (∀ C : BoolCircuit 1042 521, (∀ xy, evalBool C xy = p521MulModPBool xy) →
    1040 ≤ binaryGateCount C ∧ 1040 ≤ C.size) ∧
  (∀ C : MCCircuit 521 521, (∀ x, C.eval x = p521SquareModPBool x) → 525 ≤ C.mcSize) ∧
  (∀ C : B2Circuit 521 521, (∀ x, C.eval x = p521SquareModPBool x) →
    525 ≤ C.nonlinearGateCount ∧ 525 ≤ C.size) ∧
  (∀ C : BoolCircuit 521 521, (∀ x, evalBool C x = p521SquareModPBool x) →
    525 ≤ binaryGateCount C ∧ 525 ≤ C.size)

/-- **Master Theorem for Shield 33 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield33_suite : P521Shield33Suite :=
  ⟨p521_addModP_mc_ge_1040,
   p521_addModP_b2_and_bool_ge_1040.1,
   p521_addModP_b2_and_bool_ge_1040.2,
   p521_mulModP_mc_ge_1040,
   p521_mulModP_b2_and_bool_ge_1040.1,
   p521_mulModP_b2_and_bool_ge_1040.2,
   p521_squareModP_mc_ge_525,
   p521_squareModP_b2_and_bool_ge_525.1,
   p521_squareModP_b2_and_bool_ge_525.2⟩

end RhoFloor.P521Beyond521MCFloor
