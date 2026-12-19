module

public import RhoFloor.CircuitDefs
public import RhoFloor.FullBasisGateElimFloor
public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521SchnorrAGMForkingSecurity

/-!
# Unconditional Single-Key `NIST P-521` Input-Support Floors & Group-Blindness Twin

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
establishes the single-key general Boolean circuit (`BoolCircuit 1043 521` / `B2Circuit 1043 521`)
predicates, witness-free input-support floors (support size, not gate count), and honest
group-blindness twin on literal `NIST P-521`:

1. **Canonical 1043-Bit Encoding (`encodeP521Point`, `encodeP521Point_injective`):**
   Injective uncompressed encoding of `p521_affCurve.Point` (infinity bit + 521-bit `x` + 521-bit `y`).
2. **Unconditional Single-Key General-Circuit Input-Support Floors:**
   * `p521_exact_inputSupport_ge_521`: EVERY unrestricted De Morgan circuit `BoolCircuit 1043 521`
     solving exact `NIST P-521` ECDLP depends on at least **`521`** distinct input bits.
   * `p521_exact_b2_inputSupport_ge_521`: same for full 16-gate `B₂` circuits `B2Circuit 1043 521`.
   * `p521_exactNonzero_inputSupport_ge_521`: same even if correctness is required only on the
     `p521_n - 1` nonzero scalars.
3. **Honest Group-Blindness Twin (`zmodAdd_exact_inputSupport_ge_521`):**
   Proves the identical `521 ≤ C.inputSupport.card` floor on the trivially invertible additive
   group `(ZMod p521_n, +)` with generator `1` (`dlog = id`), making formal why pure counting /
   input-support / element-distinctness arguments are group-blind.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 32768
set_option exponentiation.threshold 2048

namespace RhoFloor.P521SingleKeyCircuitFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521SchnorrAGMForkingSecurity

/-! ## 1. Canonical 1043-Bit Encoding of `NIST P-521` Points (`p = 2^521 - 1 < 2^521`) -/

/-- Canonical `1043 = 2 * 521 + 1`-bit encoding of a `NIST P-521` affine point
(bit `0` = infinity flag, then `x`, then `y`, little-endian 521-bit words). -/
def encodeP521Point (P : p521_affCurve.Point) : Fin 1043 → Bool :=
  encodeAffinePoint (W := p521_affCurve) 521 P

theorem p521_p_lt_two_pow_521 : p521_p < 2 ^ 521 := by
  unfold p521_p
  exact Nat.sub_lt (by positivity) (by norm_num)

theorem encodeP521Point_injective : Function.Injective encodeP521Point :=
  encodeAffinePoint_injective (W := p521_affCurve) 521 p521_p_lt_two_pow_521

/-! ## 2. Single-Key Exact `NIST P-521` ECDLP Solvers -/

/-- `C` recovers the scalar `k` from `k • G` on literal `NIST P-521`. -/
def solvesP521At (C : BoolCircuit 1043 521) (k : ZMod p521_n) : Prop :=
  (decodeNat (evalBool C (encodeP521Point (zmodSMul p521_n k p521_G))) : ZMod p521_n) = k

/-- `C` solves `NIST P-521` ECDLP on EVERY scalar (`p521_n` is prime, cofactor `1`).
Deliberately allows any 521-bit word congruent to `k` modulo `p521_n` (strengthening lower bounds). -/
def SolvesP521Exact (C : BoolCircuit 1043 521) : Prop :=
  ∀ k : ZMod p521_n, solvesP521At C k

/-- Nonzero-scalar variant (`1 ≤ k < p521_n`), comparable with arithmetic-model statements. -/
def SolvesP521ExactNonzero (C : BoolCircuit 1043 521) : Prop :=
  ∀ k : ZMod p521_n, k ≠ 0 → solvesP521At C k

theorem SolvesP521Exact.toNonzero {C : BoolCircuit 1043 521} (h : SolvesP521Exact C) :
    SolvesP521ExactNonzero C :=
  fun k _ => h k

/-- Full-16-gate `B₂` twin. -/
def solvesP521AtB2 (C : B2Circuit 1043 521) (k : ZMod p521_n) : Prop :=
  (decodeNat (C.eval (encodeP521Point (zmodSMul p521_n k p521_G))) : ZMod p521_n) = k

def SolvesP521ExactB2 (C : B2Circuit 1043 521) : Prop :=
  ∀ k : ZMod p521_n, solvesP521AtB2 C k

theorem SolvesP521ExactB2.toBoolCircuit {C : B2Circuit 1043 521} (hC : SolvesP521ExactB2 C) :
    SolvesP521Exact (b2Circuit_to_boolCircuit C) := by
  intro k
  unfold solvesP521At
  rw [b2Circuit_to_boolCircuit_eval]
  exact hC k

/-! ## 3. Witness-Free Input-Support Floors (`521 ≤ C.inputSupport.card`) -/

theorem two_pow_520_lt_p521_n : 2 ^ 520 < p521_n := by unfold p521_n; norm_num

/-- **100% UNCONDITIONAL Single-Key `NIST P-521` General-Circuit Input-Support Floor:**
Every unrestricted De Morgan circuit `BoolCircuit 1043 521` solving `NIST P-521` ECDLP exactly
depends on at least `521` distinct input bits. -/
theorem p521_exact_inputSupport_ge_521 (C : BoolCircuit 1043 521) (hC : SolvesP521Exact C) :
    521 ≤ C.inputSupport.card := by
  let f : ZMod p521_n → (C.inputSupport → Bool) :=
    fun k i => encodeP521Point (zmodSMul p521_n k p521_G) i.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hagree : ∀ i ∈ (C.inputSupport : Set (Fin 1043)),
        encodeP521Point (zmodSMul p521_n x p521_G) i =
          encodeP521Point (zmodSMul p521_n y p521_G) i :=
      fun i hi => congrFun hxy ⟨i, hi⟩
    have heval : evalBool C (encodeP521Point (zmodSMul p521_n x p521_G)) =
        evalBool C (encodeP521Point (zmodSMul p521_n y p521_G)) :=
      C.dependsOn_eval Boolean.interpretation hagree
    have hx := hC x
    have hy := hC y
    unfold solvesP521At at hx hy
    rw [← hx, ← hy, heval]
  have hcard_le : p521_n ≤ 2 ^ C.inputSupport.card := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    exact h1
  have hpow : 2 ^ 520 < 2 ^ C.inputSupport.card := lt_of_lt_of_le two_pow_520_lt_p521_n hcard_le
  have hlt : 520 < C.inputSupport.card := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

theorem p521_exact_b2_inputSupport_ge_521 (C : B2Circuit 1043 521) (hC : SolvesP521ExactB2 C) :
    521 ≤ (b2Circuit_to_boolCircuit C).inputSupport.card :=
  p521_exact_inputSupport_ge_521 _ hC.toBoolCircuit

theorem two_pow_520_add_one_lt_p521_n : 2 ^ 520 + 1 < p521_n := by unfold p521_n; norm_num

/-- Same floor for solvers only required to be correct on the `p521_n - 1` nonzero scalars. -/
theorem p521_exactNonzero_inputSupport_ge_521 (C : BoolCircuit 1043 521)
    (hC : SolvesP521ExactNonzero C) :
    521 ≤ C.inputSupport.card := by
  classical
  let f : ZMod p521_n → (C.inputSupport → Bool) :=
    fun k i => encodeP521Point (zmodSMul p521_n k p521_G) i.1
  have hinj : Set.InjOn f ((Finset.univ : Finset (ZMod p521_n)).erase 0 : Set (ZMod p521_n)) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := by simpa using hx
    have hy0 : y ≠ 0 := by simpa using hy
    have hagree : ∀ i ∈ (C.inputSupport : Set (Fin 1043)),
        encodeP521Point (zmodSMul p521_n x p521_G) i =
          encodeP521Point (zmodSMul p521_n y p521_G) i :=
      fun i hi => congrFun hxy ⟨i, hi⟩
    have heval : evalBool C (encodeP521Point (zmodSMul p521_n x p521_G)) =
        evalBool C (encodeP521Point (zmodSMul p521_n y p521_G)) :=
      C.dependsOn_eval Boolean.interpretation hagree
    have hx' := hC x hx0
    have hy' := hC y hy0
    unfold solvesP521At at hx' hy'
    rw [← hx', ← hy', heval]
  have hcard := Finset.card_le_card_of_injOn f
    (t := (Finset.univ : Finset (C.inputSupport → Bool))) (fun _ _ => Finset.mem_univ _) hinj
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
    ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  have hn := two_pow_520_add_one_lt_p521_n
  have hpow : 2 ^ 520 < 2 ^ C.inputSupport.card := by omega
  have hlt : 520 < C.inputSupport.card := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

/-! ## 4. Group-Blind Twin on `(ZMod p521_n, +)` (`dlog = id`) -/

/-- 1043-bit encoding of a scalar of the additive group `ZMod p521_n`. -/
def encodeZmodAdd (k : ZMod p521_n) : Fin 1043 → Bool :=
  fun i => k.val.testBit i.val

theorem p521_n_lt_two_pow_1043 : p521_n < 2 ^ 1043 :=
  lt_trans (by unfold p521_n; norm_num : p521_n < 2 ^ 521)
    (Nat.pow_lt_pow_right (by decide) (by decide))

theorem encodeZmodAdd_injective : Function.Injective encodeZmodAdd := by
  intro x y hxy
  have hx : x.val < 2 ^ 1043 := lt_trans (ZMod.val_lt x) p521_n_lt_two_pow_1043
  have hy : y.val < 2 ^ 1043 := lt_trans (ZMod.val_lt y) p521_n_lt_two_pow_1043
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 1043
  · exact congrFun hxy ⟨i, hi⟩
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- `C` "solves dlog" in `(ZMod p521_n, +)` w.r.t. generator `1` (`dlog = id`). -/
def SolvesZmodAddExact (C : BoolCircuit 1043 521) : Prop :=
  ∀ k : ZMod p521_n, (decodeNat (evalBool C (encodeZmodAdd k)) : ZMod p521_n) = k

/-- **Group-blindness twin (formal):** the identical `521 ≤ inputSupport.card` floor holds for the
trivially invertible additive group — counting arguments never see the elliptic-curve law. -/
theorem zmodAdd_exact_inputSupport_ge_521 (C : BoolCircuit 1043 521) (hC : SolvesZmodAddExact C) :
    521 ≤ C.inputSupport.card := by
  let f : ZMod p521_n → (C.inputSupport → Bool) := fun k i => encodeZmodAdd k i.1
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hagree : ∀ i ∈ (C.inputSupport : Set (Fin 1043)),
        encodeZmodAdd x i = encodeZmodAdd y i :=
      fun i hi => congrFun hxy ⟨i, hi⟩
    have heval : evalBool C (encodeZmodAdd x) = evalBool C (encodeZmodAdd y) :=
      C.dependsOn_eval Boolean.interpretation hagree
    have hx := hC x
    have hy := hC y
    rw [← hx, ← hy, heval]
  have hcard_le : p521_n ≤ 2 ^ C.inputSupport.card := by
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
    exact h1
  have hpow : 2 ^ 520 < 2 ^ C.inputSupport.card := lt_of_lt_of_le two_pow_520_lt_p521_n hcard_le
  have hlt : 520 < C.inputSupport.card := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  omega

end RhoFloor.P521SingleKeyCircuitFloor
