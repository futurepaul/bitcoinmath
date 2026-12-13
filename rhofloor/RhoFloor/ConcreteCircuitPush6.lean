module

public import RhoFloor.ConcreteCircuitPush5
public import RhoFloor.HasseProof

/-!
# Concrete 256-Bit Bitcoin `secp256k1` ECDLP Silicon Push #6

Breaks the `2n` barrier in full 16-gate `B_2` (`512 ≤ C.size`, `+63` gates) AND breaks the `3n`
barrier in unrestricted raw `Cslib` `U_2` (`768 ≤ binaryGateCount C`, `1 ≤ notGateCount C`,
`769 ≤ C.size`, `+320` gates) on exact 256-bit `secp256k1` ECDLP (`SolvesSecpExact` /
`SolvesSecpExactB2`). (The companion curve-check pushes on `isValidSecpXBool` live in the
independently cached modules `RhoFloor.NearP16Cert` and `RhoFloor.CurveCheckPush6`.)

* **Information-Theoretic `I_2`-Output Bottleneck Cut `(C1')`**: Cuts the circuit at the 1-bit
  outputs of `I_2` gates (rather than their 2 direct inputs) together with the deduplicated
  direct-input set `S_direct := (L_mix ∪ (I_1A \ R_MM) ∪ I_1L).biUnion gateDirectInputs`,
  sharpening `(C1)` from `2 * I_2.card` to **`1 * I_2.card`**:
  `256 + A_MM.card ≤ L_mix.card + I_2.card + I_1A.card + I_1L.card`.
* **Full `B_2` (`512 ≤ C.size`)**: Summing `1*(C1') + 1*(C2) + 1*(C5)` cancels `A_MM + A_MN + A_NN + L_mix`
  identically to give `512 ≤ 2 * (I.card + e)`, hence `256 ≤ I.card + e` and **`512 ≤ C.size`**
  (`secp256k1_exact_b2_sym_size_ge_512`, `secp256k1_exact_b2_size_ge_512`)!
* **Unrestricted `U_2` Binary-Gate Floor (`768 ≤ binaryGateCount C`)**: Every gate emitted by
  `boolProgramToB2Acc C.program` is AND-type (`isAndTypeB2Op = true`), and `b2SimplifyProgramOv`
  preserves all-AND-type structure (`b2SimplifyProgramOv_allAndType`). With zero linear gates,
  `A_out = O` (`256 = A_MM + A_MN + A_NN`), so `(C1') + (C5)` yields `512 ≤ I.card`, giving
  **`768 ≤ binaryGateCount C`** (`secp256k1_exact_u2_binaryGateCount_ge_768`) and
  **`768 ≤ C.size`** for zero-linear `B_2` circuits (`secp256k1_exact_b2_noLinear_size_ge_768`)!
* **Unconditional `U_2` Inversion Floor (`1 ≤ notGateCount C`) & `769 ≤ C.size`**:
  Exhibits the concrete point `P₁ = (x₄₈, 48)` on `secp256k1` together with its two GLV
  conjugates `P₂ = (β·x₄₈, 48) = lam • P₁` and `P₃ = (β²·x₄₈, 48) = lam² • P₁` (with subgroup
  membership `P₁ ∈ Subgroup` discharged directly via `RhoFloor.HasseProof.secp256k1_subgroup_eq_top`).
  All three satisfy `48 ≤_bit (p - 48)`, hence `enc(Pᵢ) ≤_bit enc(-Pᵢ)`. A monotone circuit
  (`notGateCount C = 0`) forces `dᵢ ≤_bit dᵢ'` on all three conjugates, which by exact 2D GLV
  lattice reduction in `(0, 2^256 - n)²` reduces to only two lattice points `(1, 0)` and `(1, 1)`,
  both violating `k ≤_bit 2n - k`! Stacking with `binaryGateCount_add_notGateCount_le_size`
  yields **`769 ≤ C.size`** (`secp256k1_exact_u2_size_ge_769`)!
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.ConcreteCircuitPush6

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.AC0Floor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteHardnessPush2
open RhoFloor.ConcreteCircuitPush3
open RhoFloor.ConcreteCircuitPush4
open RhoFloor.ConcreteCircuitPush5
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.DecisionTreeSpectralFloor

/-! ## Part 1: Breaking `512` (Full `B_2`) and `768`/`769` (Unrestricted `U_2`) on `SolvesSecpExact` -/

/-! ### 1a. Basic Bit & Program Utilities -/

theorem decodeNat_lt_p6 {w : ℕ} (bits : Fin w → Bool) : decodeNat bits < 2 ^ w := by
  unfold decodeNat
  have hle : (∑ i : Fin w, if bits i = true then 2 ^ i.val else 0) ≤
      ∑ i : Fin w, 2 ^ i.val := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_refl _
    · exact Nat.zero_le _
  have hgeom : (∑ i : Fin w, 2 ^ i.val) + 1 = 2 ^ w := by
    clear bits hle
    induction w with
    | zero => simp
    | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [pow_succ, mul_two, ← ih]
        omega
  omega

theorem encodeNat_decodeNat_p6 : ∀ {w : ℕ} (bits : Fin w → Bool),
    encodeNat w (decodeNat bits) = bits
  | 0, bits => funext fun i => Fin.elim0 i
  | w + 1, bits => by
      have hsplit : decodeNat bits =
          (if bits 0 then 1 else 0) + 2 * decodeNat (fun i : Fin w => bits i.succ) := by
        unfold decodeNat
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · unfold encodeNat; rw [hsplit, Fin.val_zero, Nat.testBit_zero]
        cases bits 0 <;> simp
      · unfold encodeNat; rw [hsplit, Fin.val_succ, Nat.testBit_succ]
        have hdiv : ((if bits 0 then 1 else 0) + 2 * decodeNat (fun i : Fin w => bits i.succ)) / 2 =
            decodeNat (fun i : Fin w => bits i.succ) := by
          cases bits 0
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte]; omega
        rw [hdiv]
        exact congrFun (encodeNat_decodeNat_p6 (fun i : Fin w => bits i.succ)) j

private theorem exact_b2_eval_at_unique_p6 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    {k : ℕ} (hlo : 2 ^ 256 - Secp256k1.n ≤ k) (hhi : k < Secp256k1.n) (j : Fin 256) :
    C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j = k.testBit j.val := by
  have hsol := hC (k : ZMod Secp256k1.n)
  unfold solvesSecpAtB2 at hsol
  set d := decodeNat (C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)))
  have hd_lt : d < 2 ^ 256 := decodeNat_lt_p6 _
  have hmod : d % Secp256k1.n = k := by
    have hv := congrArg ZMod.val hsol
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hhi] at hv
    exact hv
  have hn_big : 2 ^ 256 < Secp256k1.n * 2 := by decide
  have hd_eq : d = k := by
    have hdiv := Nat.div_add_mod d Secp256k1.n
    rw [hmod] at hdiv
    have hq : d / Secp256k1.n < 2 := Nat.div_lt_of_lt_mul (lt_trans hd_lt hn_big)
    interval_cases (d / Secp256k1.n) <;> omega
  have hbits : C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) = encodeNat 256 k := by
    have he := encodeNat_decodeNat_p6 (C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)))
    change encodeNat 256 d = _ at he
    rw [hd_eq] at he
    exact he.symm
  rw [hbits]; rfl

private theorem zmod_ne_zero_of_unique_range_p6 {k : ℕ}
    (hlo : 2 ^ 256 - Secp256k1.n ≤ k) (hhi : k < Secp256k1.n) :
    (k : ZMod Secp256k1.n) ≠ 0 := by
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hhi, ZMod.val_zero] at hv
  have hpos : 0 < 2 ^ 256 - Secp256k1.n := by decide
  omega

theorem andType_unique_minority_p6 {op : B2Op} (hand : isAndTypeB2Op op = true) :
    ∃ cL cR maj : Bool, ∀ a b : Bool, op a b = !maj ↔ (a = !cL ∧ b = !cR) := by
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true
  all_goals
    unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at hand
    simp [h00, h01, h10, h11] at hand
  · exact ⟨false, false, false, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩
  · exact ⟨false, true, false, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩
  · exact ⟨true, false, false, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩
  · exact ⟨true, true, true, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩
  · exact ⟨true, true, false, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩
  · exact ⟨true, false, true, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩
  · exact ⟨false, true, true, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩
  · exact ⟨false, false, true, fun a b => by cases a <;> cases b <;> simp [h00, h01, h10, h11]⟩

theorem andType_ctrl_left_p6 {op : B2Op} {cL cR maj : Bool}
    (hmin : ∀ a b : Bool, op a b = !maj ↔ (a = !cL ∧ b = !cR)) (b : Bool) :
    op cL b = maj := by
  by_contra hne
  have h1 : op cL b = !maj := by cases h : op cL b <;> cases maj <;> simp_all
  have h2 := ((hmin cL b).mp h1).1
  cases cL <;> simp at h2

theorem andType_ctrl_right_p6 {op : B2Op} {cL cR maj : Bool}
    (hmin : ∀ a b : Bool, op a b = !maj ↔ (a = !cL ∧ b = !cR)) (a : Bool) :
    op a cR = maj := by
  by_contra hne
  have h1 : op a cR = !maj := by cases h : op a cR <;> cases maj <;> simp_all
  have h2 := ((hmin a cR).mp h1).2
  cases cR <;> simp at h2

private theorem essential_surjective_p6 {op : B2Op} (hess : isEssentialB2Op op = true) (y : Bool) :
    ∃ a b : Bool, op a b = y := by
  rcases (isEssentialB2Op_iff_linear_or_andType op).mp hess with hlin | hand
  · obtain ⟨c, hc⟩ := linear_eq_xor_const hlin
    exact ⟨false, xor c y, by rw [hc]; cases c <;> cases y <;> rfl⟩
  · obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    by_cases hy : y = maj
    · subst hy; exact ⟨cL, cR, andType_ctrl_left_p6 hmin cR⟩
    · have hy' : y = !maj := by cases y <;> cases maj <;> simp_all
      subst hy'; exact ⟨!cL, !cR, (hmin (!cL) (!cR)).mpr ⟨rfl, rfl⟩⟩

private theorem materializeOutputsAux_nonlinearGateCount_eq_p6 {n k : ℕ} (hn : 0 < n) (P : B2Program n k) :
    ∀ (m : ℕ) (outs : Fin m → B2SymWire n k),
      (materializeOutputsAux hn P m outs).program.nonlinearGateCount = P.nonlinearGateCount
  | 0, _ => rfl
  | m + 1, outs => by
      rw [materializeOutputsAux]
      set prev := materializeOutputsAux hn P m (fun j => outs j.castSucc)
      have ih : prev.program.nonlinearGateCount = P.nonlinearGateCount :=
        materializeOutputsAux_nonlinearGateCount_eq_p6 hn P m (fun j => outs j.castSucc)
      dsimp only
      split
      · exact ih
      · dsimp only
        rw [B2Program.nonlinearGateCount_gate]
        have hnot_and : isAndTypeB2Op (fun a _ => !a) = false := by decide
        rw [hnot_and]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih
      · rename_i b _
        dsimp only
        rw [B2Program.nonlinearGateCount_gate]
        have hconst_and : isAndTypeB2Op (fun _ _ => b) = false := by cases b <;> decide
        rw [hconst_and]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih

private def inMapTrue0P6 : Fin 513 → B2SymWire 513 0 :=
  fun i => if i.val = 0 then .const true else .wire false (.input i)

private theorem b2SymUnary_no_input0_p6 {k : ℕ} (f : Bool → Bool) (w : B2Wire 513 k)
    (hw : ∀ a : Fin 513, w = .input a → 1 ≤ a.val) :
    ∀ neg a, b2SymUnary f w = .wire neg (.input a) → 1 ≤ a.val := by
  unfold b2SymUnary
  cases f false <;> cases f true <;> intro neg a heq <;> simp at heq
  · exact hw a heq.2
  · exact hw a heq.2

private theorem b2SimplifyProgramOv_no_input0_aux_p6 :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program 513 g),
      (∀ w neg a, (b2SimplifyProgramOv inMapTrue0P6 gateOv P).env w = .wire neg (.input a) → 1 ≤ a.val) ∧
      (∀ u : Fin (b2SimplifyProgramOv inMapTrue0P6 gateOv P).size,
        (∀ a, ((b2SimplifyProgramOv inMapTrue0P6 gateOv P).program.lines u).left = .input a → 1 ≤ a.val) ∧
        (∀ a, ((b2SimplifyProgramOv inMapTrue0P6 gateOv P).program.lines u).right = .input a → 1 ≤ a.val))
  | 0, _, .empty => by
      refine ⟨fun w neg a h => ?_, fun u => Fin.elim0 u⟩
      cases w with
      | gate u => exact Fin.elim0 u
      | input i =>
          simp only [b2SimplifyProgramOv, inMapTrue0P6] at h
          by_cases hi : i.val = 0
          · simp [hi] at h
          · simp only [hi, ↓reduceIte, B2SymWire.wire.injEq, B2Wire.input.injEq] at h
            omega
  | g + 1, gateOv, .gate prev line => by
      obtain ⟨ih_env, ih_lines⟩ := b2SimplifyProgramOv_no_input0_aux_p6 (fun v => gateOv v.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMapTrue0P6 (fun v => gateOv v.castSucc) prev
      cases hOv : gateOv (Fin.last g) with
      | some b =>
          dsimp only
          refine ⟨fun w neg a hw => ?_, ih_lines⟩
          cases w with
          | input i => exact ih_env (.input i) neg a hw
          | gate u =>
              cases u using Fin.lastCases with
              | last => simp [b2WireLastCases] at hw
              | cast u' => exact ih_env (.gate u') neg a (by simpa [b2WireLastCases] using hw)
      | none =>
          dsimp only
          cases hsim : b2SimplifyGate prevS.env line with
          | elim val =>
              dsimp only
              have hval : ∀ neg a, val = .wire neg (.input a) → 1 ≤ a.val := by
                unfold b2SimplifyGate at hsim
                cases hl : prevS.env line.left with
                | const c₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ => simp [hl, hr] at hsim; subst hsim; intro _ _ h; cases h
                    | wire neg₂ w₂ =>
                        simp [hl, hr] at hsim; subst hsim
                        exact b2SymUnary_no_input0_p6 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
                | wire neg₁ w₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ =>
                        simp [hl, hr] at hsim; subst hsim
                        exact b2SymUnary_no_input0_p6 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                    | wire neg₂ w₂ =>
                        simp only [hl, hr] at hsim
                        split_ifs at hsim
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_p6 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_p6 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0_p6 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
              refine ⟨fun w neg a hw => ?_, ih_lines⟩
              cases w with
              | input i => exact ih_env (.input i) neg a (by simpa [b2WireLastCases] using hw)
              | gate u =>
                  cases u using Fin.lastCases with
                  | last => exact hval neg a (by simpa [b2WireLastCases] using hw)
                  | cast u' => exact ih_env (.gate u') neg a (by simpa [b2WireLastCases] using hw)
          | keep line' =>
              dsimp only
              have hline' : (∀ a, line'.left = .input a → 1 ≤ a.val) ∧
                  (∀ a, line'.right = .input a → 1 ≤ a.val) := by
                unfold b2SimplifyGate at hsim
                cases hl : prevS.env line.left with
                | const c₁ =>
                    cases hr : prevS.env line.right <;> simp [hl, hr] at hsim
                | wire neg₁ w₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ => simp [hl, hr] at hsim
                    | wire neg₂ w₂ =>
                        simp only [hl, hr] at hsim
                        split_ifs at hsim
                        injection hsim with hk; subst hk
                        exact ⟨fun a ha => ih_env line.left neg₁ a (by dsimp only at ha; rw [hl, ha]),
                               fun a ha => ih_env line.right neg₂ a (by dsimp only at ha; rw [hr, ha])⟩
              refine ⟨fun w neg a hw => ?_, fun u => ?_⟩
              · cases w with
                | input i =>
                    have hw' : (prevS.env (.input i)).castSucc = .wire neg (.input a) := by
                      simpa [b2WireLastCases] using hw
                    cases hprev : prevS.env (.input i) with
                    | const _ => rw [hprev] at hw'; cases hw'
                    | wire n₀ w₀ =>
                        rw [hprev] at hw'
                        cases w₀ with
                        | gate _ => cases hw'
                        | input a₀ =>
                            simp [B2SymWire.castSucc, B2Wire.castSucc] at hw'
                            exact ih_env (.input i) n₀ a (by rw [hprev, hw'.2])
                | gate u =>
                    cases u using Fin.lastCases with
                    | last => simp [b2WireLastCases] at hw
                    | cast u' =>
                        have hw' : (prevS.env (.gate u')).castSucc = .wire neg (.input a) := by
                          simpa [b2WireLastCases] using hw
                        cases hprev : prevS.env (.gate u') with
                        | const _ => rw [hprev] at hw'; cases hw'
                        | wire n₀ w₀ =>
                            rw [hprev] at hw'
                            cases w₀ with
                            | gate _ => cases hw'
                            | input a₀ =>
                                simp [B2SymWire.castSucc, B2Wire.castSucc] at hw'
                                exact ih_env (.gate u') n₀ a (by rw [hprev, hw'.2])
              · cases u using Fin.lastCases with
                | last =>
                    simp only [B2Program.lines_gate_last, B2Gate.mapWires]
                    constructor
                    · intro a ha
                      cases hL : line'.left with
                      | gate _ => rw [hL] at ha; cases ha
                      | input a₀ =>
                          rw [hL, B2Wire.castSucc] at ha
                          injection ha with ha'; subst ha'
                          exact hline'.1 a₀ hL
                    · intro a ha
                      cases hR : line'.right with
                      | gate _ => rw [hR] at ha; cases ha
                      | input a₀ =>
                          rw [hR, B2Wire.castSucc] at ha
                          injection ha with ha'; subst ha'
                          exact hline'.2 a₀ hR
                | cast u' =>
                    simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                    constructor
                    · intro a ha
                      cases hL : (prevS.program.lines u').left with
                      | gate _ => rw [hL] at ha; cases ha
                      | input a₀ =>
                          rw [hL, B2Wire.castSucc] at ha
                          injection ha with ha'; subst ha'
                          exact (ih_lines u').1 a₀ hL
                    · intro a ha
                      cases hR : (prevS.program.lines u').right with
                      | gate _ => rw [hR] at ha; cases ha
                      | input a₀ =>
                          rw [hR, B2Wire.castSucc] at ha
                          injection ha with ha'; subst ha'
                          exact (ih_lines u').2 a₀ hR

def gateDirectInputsP6 {n g : ℕ} (P : B2Program n g) (u : Fin g) : Finset (Fin n) :=
  (match (P.lines u).left with | .input a => {a} | .gate _ => ∅) ∪
  (match (P.lines u).right with | .input b => {b} | .gate _ => ∅)

private def symEnvP6 {g s : ℕ} (env : B2Wire 513 g → B2SymWire 513 s) :
    B2SymWire 513 g → B2SymWire 513 s
  | .const c => .const c
  | .wire neg w =>
      match env w with
      | .const c => .const (xor neg c)
      | .wire neg' w' => .wire (xor neg neg') w'

private theorem symEnvP6_eval {g s : ℕ} (P : B2Program 513 g) (Q : B2Program 513 s)
    (env : B2Wire 513 g → B2SymWire 513 s) (xb : Fin 513 → Bool)
    (hsound : ∀ w, (env w).eval Q xb = P.trace xb w) (sw : B2SymWire 513 g) :
    (symEnvP6 env sw).eval Q xb = sw.eval P xb := by
  cases sw with
  | const c => rfl
  | wire neg w =>
      unfold symEnvP6
      have h := hsound w
      cases he : env w with
      | const c =>
          rw [he, B2SymWire.eval] at h
          simp only [he, B2SymWire.eval, ← h]
      | wire neg' w' =>
          rw [he, B2SymWire.eval] at h
          simp only [he, B2SymWire.eval, ← h]
          cases neg <;> cases neg' <;> cases Q.trace xb w' <;> rfl

/-- Every gate emitted by `boolProgramToB2Acc P` is AND-type (`isAndTypeB2Op = true`). -/
theorem boolProgramToB2Acc_allAndType {n : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature n g),
      ∀ u : Fin (boolProgramToB2Acc P).size,
        isAndTypeB2Op ((boolProgramToB2Acc P).program.lines u).op = true
  | 0, .empty => fun u => Fin.elim0 u
  | _ + 1, .gate prev ⟨op, wires⟩ => by
      have ih := boolProgramToB2Acc_allAndType prev
      cases op with
      | const b => exact ih
      | not => exact ih
      | and =>
          rw [boolProgramToB2Acc]
          dsimp only
          split
          · exact ih
          · exact ih
          · exact ih
          · intro u
            cases u using Fin.lastCases with
            | last =>
                simp only [B2Program.lines_gate_last, B2Gate.mapWires_op]
                have hand_ok : ∀ a b : Bool,
                    isAndTypeB2Op (B2Op.flipInputs (fun x y => x && y) a b) = true := by decide
                exact hand_ok _ _
            | cast u' =>
                simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires_op]
                exact ih u'
      | or =>
          rw [boolProgramToB2Acc]
          dsimp only
          split
          · exact ih
          · exact ih
          · exact ih
          · intro u
            cases u using Fin.lastCases with
            | last =>
                simp only [B2Program.lines_gate_last, B2Gate.mapWires_op]
                have hor_ok : ∀ a b : Bool,
                    isAndTypeB2Op (B2Op.flipInputs (fun x y => x || y) a b) = true := by decide
                exact hor_ok _ _
            | cast u' =>
                simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires_op]
                exact ih u'

/-- `b2SimplifyProgramOv` preserves the all-AND-type invariant (`∀ u, isAndTypeB2Op = true`). -/
theorem b2SimplifyProgramOv_allAndType {n n' : ℕ} (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g),
      (∀ u : Fin g, isAndTypeB2Op (P.lines u).op = true) →
      ∀ u : Fin (b2SimplifyProgramOv inMap gateOv P).size,
        isAndTypeB2Op ((b2SimplifyProgramOv inMap gateOv P).program.lines u).op = true
  | 0, _, .empty, _ => fun u => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, hall => by
      have hprev : ∀ v : Fin g, isAndTypeB2Op (prev.lines v).op = true := fun v => by
        have hv := hall v.castSucc
        simpa [B2Program.lines_gate_castSucc, B2Gate.mapWires_op] using hv
      have hlast : isAndTypeB2Op line.op = true := by
        have hl := hall (Fin.last g)
        simpa [B2Program.lines_gate_last, B2Gate.mapWires_op] using hl
      have ih := b2SimplifyProgramOv_allAndType inMap (fun v => gateOv v.castSucc) prev hprev
      rw [b2SimplifyProgramOv]
      split
      · exact ih
      · dsimp only
        split
        · exact ih
        · rename_i line' hsim
          dsimp only
          intro u
          cases u using Fin.lastCases with
          | last =>
              simp only [B2Program.lines_gate_last, B2Gate.mapWires_op]
              have hspec := b2SimplifyGate_keep_spec _ line line' hsim
              rw [hspec.2.2.2.1, hlast]
          | cast u' =>
              simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires_op]
              exact ih u'

/-! ### 1b. Structural Lemmas & The Information-Theoretic `I_2`-Output Bottleneck Cut `(C1')` -/

private theorem secp256k1_exact_all4_output_pair_p6 (j₁ j₂ : Fin 256) (hne : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ := by
  have hex3 : ∃ j₃ : Fin 256, j₁ ≠ j₃ ∧ j₂ ≠ j₃ := by
    let S : Finset (Fin 256) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
    let T : Finset (Fin 256) := {j₁, j₂}
    have hS : S.card = 3 := by decide
    have hT : T.card ≤ 2 := Finset.card_insert_le _ _
    have hpos : 0 < (S \ T).card := by
      have hsum := Finset.card_sdiff_add_card_inter S T
      have hsub := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
      omega
    obtain ⟨j₃, hj₃⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff] at hj₃
    exact ⟨j₃, fun h => hj₃.2 (by simp [T, h]), fun h => hj₃.2 (by simp [T, h])⟩
  obtain ⟨j₃, h13, h23⟩ := hex3
  obtain ⟨k, hlo, hhi, hk1, hk2, _⟩ := secp256k1_exact_all8_output_triple j₁ j₂ j₃ hne h13 h23 b₁ b₂ false
  exact ⟨k, hlo, hhi, hk1, hk2⟩

private theorem star_leaf_injection_card_p6 {α : Type*} [DecidableEq α]
    (E : Finset α) (fL fR : α → α)
    (hneq : ∀ u ∈ E, fL u ≠ fR u)
    (hno_two_deg2 : ∀ u ∈ E,
      ¬ (2 ≤ (E.filter fun w => fL w = fL u ∨ fR w = fL u).card ∧
         2 ≤ (E.filter fun w => fL w = fR u ∨ fR w = fR u).card)) :
    E.card + (if E.Nonempty then 1 else 0) ≤
      (E.biUnion fun u => ({fL u, fR u} : Finset α)).card := by
  classical
  let V : Finset α := E.biUnion fun u => {fL u, fR u}
  change E.card + (if E.Nonempty then 1 else 0) ≤ V.card
  let deg : α → ℕ := fun z => (E.filter fun w => fL w = z ∨ fR w = z).card
  let V₁ : Finset α := V.filter fun z => deg z = 1
  have hmem_deg_pos : ∀ u ∈ E, 1 ≤ deg (fL u) ∧ 1 ≤ deg (fR u) := by
    intro u hu
    constructor
    · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, Or.inl rfl⟩⟩
    · exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, Or.inr rfl⟩⟩
  have hex_leaf : ∀ u ∈ E, ∃ z ∈ V₁, fL u = z ∨ fR u = z := by
    intro u hu
    have hpos := hmem_deg_pos u hu
    have hnot2 := hno_two_deg2 u hu
    by_cases hL1 : deg (fL u) = 1
    · refine ⟨fL u, Finset.mem_filter.mpr ⟨?_, hL1⟩, Or.inl rfl⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩
    · have hL2 : 2 ≤ deg (fL u) := by omega
      have hR1 : deg (fR u) = 1 := by
        by_contra hRne
        have hR2 : 2 ≤ deg (fR u) := by omega
        exact hnot2 ⟨hL2, hR2⟩
      refine ⟨fR u, Finset.mem_filter.mpr ⟨?_, hR1⟩, Or.inr rfl⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩
  have hE_le_V1 : E.card ≤ V₁.card := by
    choose leaf hleaf using hex_leaf
    have hinj : ∀ u₁ (hu₁ : u₁ ∈ E) u₂ (hu₂ : u₂ ∈ E),
        leaf u₁ hu₁ = leaf u₂ hu₂ → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      set z := leaf u₁ hu₁
      have hz1 : deg z = 1 := (Finset.mem_filter.mp (hleaf u₁ hu₁).1).2
      have hm1 : u₁ ∈ E.filter fun w => fL w = z ∨ fR w = z :=
        Finset.mem_filter.mpr ⟨hu₁, (hleaf u₁ hu₁).2⟩
      have hm2 : u₂ ∈ E.filter fun w => fL w = z ∨ fR w = z :=
        Finset.mem_filter.mpr ⟨hu₂, by have h2 := (hleaf u₂ hu₂).2; rw [← heq] at h2; exact h2⟩
      exact Finset.card_le_one_iff.mp (le_of_eq hz1) hm1 hm2
    exact Finset.card_le_card_of_injOn (fun u => if hu : u ∈ E then leaf u hu else u)
      (fun u hu => by
        have hu' : u ∈ E := Finset.mem_coe.mp hu
        simp only [hu', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hleaf u hu').1)
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have hu₁' : u₁ ∈ E := Finset.mem_coe.mp hu₁
        have hu₂' : u₂ ∈ E := Finset.mem_coe.mp hu₂
        simp only [hu₁', hu₂', ↓reduceDIte] at heq
        exact hinj u₁ hu₁' u₂ hu₂' heq)
  by_cases hne : E.Nonempty
  · simp only [hne, ↓reduceIte]
    have hV1_le : V₁.card ≤ V.card := Finset.card_le_card (Finset.filter_subset _ _)
    by_cases hlt : V₁.card < V.card
    · omega
    · have hEq_card : V₁.card = V.card := by omega
      have hEq_set : V₁ = V := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hEq_card.symm)
      have hdeg_all1 : ∀ z ∈ V, deg z = 1 := fun z hz => by
        have hz1 : z ∈ V₁ := by rw [hEq_set]; exact hz
        exact (Finset.mem_filter.mp hz1).2
      have hsum_V : ∑ z ∈ V, deg z = V.card := by
        calc ∑ z ∈ V, deg z = ∑ z ∈ V, 1 := Finset.sum_congr rfl hdeg_all1
          _ = V.card := by simp
      have hsum_double : ∑ z ∈ V, deg z = 2 * E.card := by
        have hstep : ∀ z ∈ V, deg z = ∑ u ∈ E, (if fL u = z ∨ fR u = z then 1 else 0) :=
          fun z _ => Finset.card_filter _ _
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        have hper : ∀ u ∈ E, (∑ z ∈ V, if fL u = z ∨ fR u = z then 1 else 0) = 2 := by
          intro u hu
          have hsub : ({fL u, fR u} : Finset α) ⊆ V := by
            intro z hz; exact Finset.mem_biUnion.mpr ⟨u, hu, hz⟩
          have hflt : V.filter (fun z => fL u = z ∨ fR u = z) = {fL u, fR u} := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
            · rintro (rfl | rfl)
              · exact ⟨hsub (by simp), Or.inl rfl⟩
              · exact ⟨hsub (by simp), Or.inr rfl⟩
          rw [← Finset.card_filter, hflt, Finset.card_pair (hneq u hu)]
        rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
      have hEpos : 1 ≤ E.card := Finset.card_pos.mpr hne
      omega
  · simp only [hne, ↓reduceIte]
    have hE0 : E.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega

private theorem b2_exact_i1a_partner_isolated_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild : Fin s → Fin s)
    (A_out I_1A : Finset (Fin s))
    (hAout_def : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u)
    (hI1A_input_ctrl : ∀ v ∈ I_1A, ∃ (a : Fin 513) (ca cv : Bool),
      1 ≤ a.val ∧
      gateDirectInputsP6 P v = {a} ∧
      ∀ x : ZMod Secp256k1.n,
        encodeSecpPoint (x • Secp256k1.gen) a = ca →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = cv) :
    ∀ u₁ ∈ A_out, ∀ v z : Fin s,
      ((leftChild u₁ = v ∧ rightChild u₁ = z) ∨ (leftChild u₁ = z ∧ rightChild u₁ = v)) →
      v ∈ I_1A →
      ∀ u₂ ∈ A_out, u₂ ≠ u₁ → leftChild u₂ ≠ z ∧ rightChild u₂ ≠ z := by
  intro u₁ hu₁ v z hvz hvI1A u₂ hu₂ hne_u
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₁) with ⟨hu₁O, hand₁⟩
  rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
  rcases Finset.mem_filter.mp (hAout_def ▸ hu₂) with ⟨hu₂O, hand₂⟩
  rcases Finset.mem_image.mp hu₂O with ⟨j₂, _, rfl⟩
  have hjne : j₁ ≠ j₂ := fun h => hne_u (congrArg gOut h.symm)
  obtain ⟨hL1, hR1, _⟩ := hAout_children_gates (gOut j₁) hu₁
  obtain ⟨hL2, hR2, _⟩ := hAout_children_gates (gOut j₂) hu₂
  obtain ⟨cL1, cR1, maj1, hmin1⟩ := andType_unique_minority_p6 hand₁
  obtain ⟨cL2, cR2, maj2, hmin2⟩ := andType_unique_minority_p6 hand₂
  let majOut2 := xor (neg j₂) maj2
  obtain ⟨a, ca, cv, ha1, _, hv_ctrl⟩ := hI1A_input_ctrl v hvI1A
  let a' : Fin 512 := ⟨a.val - 1, by omega⟩
  have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
  have hz_det : ∃ fz : Bool → Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      encodeSecpPoint (x • Secp256k1.gen) a = ca →
      Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ =
        fz (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z)) := by
    rcases hvz with ⟨hLv, hRz⟩ | ⟨hLz, hRv⟩
    · refine ⟨fun bz => xor (neg j₁) ((P.lines (gOut j₁)).op cv bz), fun x hx hxa => ?_⟩
      have htr := htrace_out x hx j₁
      rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1, hLv, hRz, hv_ctrl x hxa] at htr
      exact (bool_xor_eq_iff (neg j₁) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁) _).mp htr.symm
    · refine ⟨fun bz => xor (neg j₁) ((P.lines (gOut j₁)).op bz cv), fun x hx hxa => ?_⟩
      have htr := htrace_out x hx j₁
      rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1, hLz, hRv, hv_ctrl x hxa] at htr
      exact (bool_xor_eq_iff (neg j₁) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁) _).mp htr.symm
  obtain ⟨fz, hfz⟩ := hz_det
  constructor
  · intro hL2z
    obtain ⟨k, hlo, hhi, hk1, hk2, hxa⟩ :=
      secp256k1_exact_all8_pair_output_coord j₁ j₂ hjne a' (!(fz (!cL2))) (!majOut2) ca
    rw [ha_eq] at hxa
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have htr2 := htrace_out (k : ZMod Secp256k1.n) hne0 j₂
    rw [B2Program.trace_gate, P.eval_eq_lines, hL2, hR2, hL2z,
      exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₂, hk2] at htr2
    have htr2' : (P.lines (gOut j₂)).op
        (P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z))
        (P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (rightChild (gOut j₂)))) = !maj2 := by
      rw [htr2]; dsimp only [majOut2]; cases neg j₂ <;> cases maj2 <;> rfl
    have hzv : P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z) = !cL2 :=
      ((hmin2 _ _).mp htr2').1
    have h1 := hfz (k : ZMod Secp256k1.n) hne0 hxa
    rw [hzv, exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₁, hk1] at h1
    cases fz (!cL2) <;> simp at h1
  · intro hR2z
    obtain ⟨k, hlo, hhi, hk1, hk2, hxa⟩ :=
      secp256k1_exact_all8_pair_output_coord j₁ j₂ hjne a' (!(fz (!cR2))) (!majOut2) ca
    rw [ha_eq] at hxa
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have htr2 := htrace_out (k : ZMod Secp256k1.n) hne0 j₂
    rw [B2Program.trace_gate, P.eval_eq_lines, hL2, hR2, hR2z,
      exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₂, hk2] at htr2
    have htr2' : (P.lines (gOut j₂)).op
        (P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (leftChild (gOut j₂))))
        (P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z)) = !maj2 := by
      rw [htr2]; dsimp only [majOut2]; cases neg j₂ <;> cases maj2 <;> rfl
    have hzv : P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z) = !cR2 :=
      ((hmin2 _ _).mp htr2').2
    have h1 := hfz (k : ZMod Secp256k1.n) hne0 hxa
    rw [hzv, exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₁, hk1] at h1
    cases fz (!cR2) <;> simp at h1

private theorem b2_exact_ann_star_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild : Fin s → Fin s)
    (A_out I_1A : Finset (Fin s))
    (hAout_def : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u) :
    let A_NN : Finset (Fin s) := A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A
    let P_NN : Finset (Fin s) := A_NN.biUnion fun u => {leftChild u, rightChild u}
    A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ P_NN.card := by
  classical
  intro A_NN P_NN
  have hANN_no_dup_edge : ∀ u₁ ∈ A_NN, ∀ u₂ ∈ A_NN, u₁ ≠ u₂ →
      ¬ ((leftChild u₁ = leftChild u₂ ∧ rightChild u₁ = rightChild u₂) ∨
         (leftChild u₁ = rightChild u₂ ∧ rightChild u₁ = leftChild u₂)) := by
    intro u₁ hu₁ u₂ hu₂ hne hsame
    have hu₁A := (Finset.mem_filter.mp hu₁).1
    have hu₂A := (Finset.mem_filter.mp hu₂).1
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₁A) with ⟨hu₁O, hand₁⟩
    rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₂A) with ⟨hu₂O, hand₂⟩
    rcases Finset.mem_image.mp hu₂O with ⟨j₂, _, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h => hne (congrArg gOut h)
    obtain ⟨hL1, hR1, _⟩ := hAout_children_gates (gOut j₁) hu₁A
    obtain ⟨hL2, hR2, _⟩ := hAout_children_gates (gOut j₂) hu₂A
    obtain ⟨cL1, cR1, maj1, hmin1⟩ := andType_unique_minority_p6 hand₁
    let majOut1 := xor (neg j₁) maj1
    let forced2 : Bool := xor (neg j₂) (
      if leftChild (gOut j₁) = leftChild (gOut j₂) then
        (P.lines (gOut j₂)).op (!cL1) (!cR1)
      else
        (P.lines (gOut j₂)).op (!cR1) (!cL1))
    obtain ⟨k, hlo, hhi, hk1, hk2⟩ := secp256k1_exact_all4_output_pair_p6 j₁ j₂ hjne (!majOut1) (!forced2)
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have htr1 := htrace_out (k : ZMod Secp256k1.n) hne0 j₁
    rw [B2Program.trace_gate, P.eval_eq_lines, hL1, hR1,
      exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₁, hk1] at htr1
    have htr1' : (P.lines (gOut j₁)).op
        (P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (leftChild (gOut j₁))))
        (P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate (rightChild (gOut j₁)))) = !maj1 := by
      rw [htr1]; dsimp only [majOut1]; cases neg j₁ <;> cases maj1 <;> rfl
    have hvals := (hmin1 _ _).mp htr1'
    have htr2 := htrace_out (k : ZMod Secp256k1.n) hne0 j₂
    rw [B2Program.trace_gate, P.eval_eq_lines, hL2, hR2,
      exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₂, hk2] at htr2
    rcases hsame with ⟨hLL, hRR⟩ | ⟨hLR, hRL⟩
    · rw [← hLL, ← hRR, hvals.1, hvals.2] at htr2
      dsimp only [forced2] at htr2; simp only [hLL, ↓reduceIte] at htr2
      cases neg j₂ <;> cases (P.lines (gOut j₂)).op (!cL1) (!cR1) <;> simp at htr2
    · have hneqLL : leftChild (gOut j₁) ≠ leftChild (gOut j₂) := by
        rw [hLR]; exact (hAout_children_gates (gOut j₂) hu₂A).2.2.symm
      rw [← hRL, ← hLR, hvals.1, hvals.2] at htr2
      dsimp only [forced2] at htr2; simp only [hneqLL, ↓reduceIte] at htr2
      cases neg j₂ <;> cases (P.lines (gOut j₂)).op (!cR1) (!cL1) <;> simp at htr2
  have hANN_no_two_deg2 : ∀ u ∈ A_NN,
      ¬ (2 ≤ (A_NN.filter fun w => leftChild w = leftChild u ∨ rightChild w = leftChild u).card ∧
         2 ≤ (A_NN.filter fun w => leftChild w = rightChild u ∨ rightChild w = rightChild u).card) := by
    intro u hu ⟨hdL, hdR⟩
    have huA := (Finset.mem_filter.mp hu).1
    rcases Finset.mem_filter.mp (hAout_def ▸ huA) with ⟨huO, hand⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    obtain ⟨hL, hR, hLR_ne⟩ := hAout_children_gates (gOut j) huA
    obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    let majOut := xor (neg j) maj
    have hex1 : ∃ u₁ ∈ A_NN, u₁ ≠ gOut j ∧ (leftChild u₁ = leftChild (gOut j) ∨ rightChild u₁ = leftChild (gOut j)) := by
      have hpos : 0 < ((A_NN.filter fun w => leftChild w = leftChild (gOut j) ∨ rightChild w = leftChild (gOut j)).erase (gOut j)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, Or.inl rfl⟩)]; omega
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_filter] at hu₁
      exact ⟨u₁, hu₁.2.1, hu₁.1, hu₁.2.2⟩
    have hex3 : ∃ u₃ ∈ A_NN, u₃ ≠ gOut j ∧ (leftChild u₃ = rightChild (gOut j) ∨ rightChild u₃ = rightChild (gOut j)) := by
      have hpos : 0 < ((A_NN.filter fun w => leftChild w = rightChild (gOut j) ∨ rightChild w = rightChild (gOut j)).erase (gOut j)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, Or.inr rfl⟩)]; omega
      obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_erase, Finset.mem_filter] at hu₃
      exact ⟨u₃, hu₃.2.1, hu₃.1, hu₃.2.2⟩
    obtain ⟨u₁, hu₁, hu₁_ne, hu₁_read⟩ := hex1
    obtain ⟨u₃, hu₃, hu₃_ne, hu₃_read⟩ := hex3
    have hu13_ne : u₁ ≠ u₃ := by
      rintro rfl
      apply hANN_no_dup_edge u₁ hu₁ (gOut j) hu hu₁_ne
      rcases hu₁_read with h1 | h1 <;> rcases hu₃_read with h3 | h3
      · exfalso; exact hLR_ne (h1.symm.trans h3)
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h3, h1⟩
      · exfalso; exact hLR_ne (h1.symm.trans h3)
    have hu₁A := (Finset.mem_filter.mp hu₁).1
    have hu₃A := (Finset.mem_filter.mp hu₃).1
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₁A) with ⟨hu₁O, _⟩
    rcases Finset.mem_image.mp hu₁O with ⟨j₁, _, rfl⟩
    rcases Finset.mem_filter.mp (hAout_def ▸ hu₃A) with ⟨hu₃O, _⟩
    rcases Finset.mem_image.mp hu₃O with ⟨j₃, _, rfl⟩
    have hj1j : j₁ ≠ j := fun h => hu₁_ne (congrArg gOut h)
    have hj3j : j₃ ≠ j := fun h => hu₃_ne (congrArg gOut h)
    have hj13 : j₁ ≠ j₃ := fun h => hu13_ne (congrArg gOut h)
    have hsame_ctrl : ∀ (j' : Fin 256), j' ≠ j → gOut j' ∈ A_out →
        ∀ (z : Fin s) (cz : Bool),
        (∀ x : ZMod Secp256k1.n, x ≠ 0 →
          P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = cz →
          Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) →
        (leftChild (gOut j') = z ∨ rightChild (gOut j') = z) →
        ∃ m' : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !m' →
          P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz := by
      intro j' hj' hu' z cz hctrl_j hread
      have hand' := (Finset.mem_filter.mp (hAout_def ▸ hu')).2
      obtain ⟨hL', hR', _⟩ := hAout_children_gates (gOut j') hu'
      obtain ⟨cL', cR', maj', hmin'⟩ := andType_unique_minority_p6 hand'
      let m' := xor (neg j') maj'
      have hforce_z : ∃ cz' : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j' = !m' →
          P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz' := by
        rcases hread with hLz | hRz
        · refine ⟨cL', fun x hx hm => ?_⟩
          have htr := htrace_out x hx j'
          rw [B2Program.trace_gate, P.eval_eq_lines, hL', hR', hLz, hm] at htr
          have htr' : (P.lines (gOut j')).op
              (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z))
              (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (rightChild (gOut j')))) = !maj' := by
            rw [htr]; dsimp only [m']; cases neg j' <;> cases maj' <;> rfl
          exact ((hmin' _ _).mp htr').1
        · refine ⟨cR', fun x hx hm => ?_⟩
          have htr := htrace_out x hx j'
          rw [B2Program.trace_gate, P.eval_eq_lines, hL', hR', hRz, hm] at htr
          have htr' : (P.lines (gOut j')).op
              (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (leftChild (gOut j'))))
              (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z)) = !maj' := by
            rw [htr]; dsimp only [m']; cases neg j' <;> cases maj' <;> rfl
          exact ((hmin' _ _).mp htr').2
      obtain ⟨cz', hcz'⟩ := hforce_z
      have hcz_eq : cz' = cz := by
        by_contra hne_c
        have hnot_eq : (!cz') = cz := by cases cz' <;> cases cz <;> simp_all
        obtain ⟨k, hlo, hhi, hk1, hk2⟩ := secp256k1_exact_all4_output_pair_p6 j' j hj' (!m') (!majOut)
        have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
        have h1 : Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j' = !m' := by
          rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j', hk1]
        have hz_eq := (hcz' (k : ZMod Secp256k1.n) hne0 h1).trans hnot_eq
        have hj_forced := hctrl_j (k : ZMod Secp256k1.n) hne0 hz_eq
        rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hk2] at hj_forced
        cases majOut <;> simp at hj_forced
      subst hcz_eq
      exact ⟨m', hcz'⟩
    have hctrl_L : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (leftChild (gOut j))) = cL →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut := by
      intro x hx hzc
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR, hzc, andType_ctrl_left_p6 hmin] at htr
      exact (bool_xor_eq_iff (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) maj).mp htr.symm
    have hctrl_R : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (rightChild (gOut j))) = cR →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut := by
      intro x hx hzc
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR, hzc, andType_ctrl_right_p6 hmin] at htr
      exact (bool_xor_eq_iff (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) maj).mp htr.symm
    obtain ⟨m₁, hm₁⟩ := hsame_ctrl j₁ hj1j hu₁A (leftChild (gOut j)) cL hctrl_L hu₁_read
    obtain ⟨m₃, hm₃⟩ := hsame_ctrl j₃ hj3j hu₃A (rightChild (gOut j)) cR hctrl_R hu₃_read
    obtain ⟨k, hlo, hhi, hk1, hkj, hk3⟩ :=
      secp256k1_exact_all8_output_triple j₁ j j₃ hj1j hj13 hj3j.symm (!m₁) majOut (!m₃)
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have hval1 : Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j₁ = !m₁ := by
      rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₁, hk1]
    have hval3 : Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j₃ = !m₃ := by
      rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₃, hk3]
    have hzL := hm₁ (k : ZMod Secp256k1.n) hne0 hval1
    have hzR := hm₃ (k : ZMod Secp256k1.n) hne0 hval3
    have htr := htrace_out (k : ZMod Secp256k1.n) hne0 j
    rw [B2Program.trace_gate, P.eval_eq_lines, hL, hR, hzL, hzR,
      (hmin (!cL) (!cR)).mpr ⟨rfl, rfl⟩,
      exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hkj] at htr
    dsimp only [majOut] at htr
    cases neg j <;> cases maj <;> simp at htr
  exact star_leaf_injection_card_p6 A_NN leftChild rightChild
    (fun u hu => (hAout_children_gates u (Finset.mem_filter.mp hu).1).2.2)
    hANN_no_two_deg2

private theorem b2_exact_lmix_child_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2)
    (lmixChild : Fin s → Fin s)
    (hlmix_def : lmixChild = fun u =>
      match (P.lines u).left, (P.lines u).right with
      | .gate v, .input _ => v
      | .input _, .gate v => v
      | _, _ => u)
    (L_mix : Finset (Fin s))
    (hLmix_struct : ∀ u ∈ L_mix, ∃ (j : Fin 256) (v : Fin s) (a : Fin 513) (c : Bool),
      u = gOut j ∧ 1 ≤ a.val ∧
      ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
       (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          xor c (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                     (encodeSecpPoint (x • Secp256k1.gen) a))) :
    (∀ u ∈ L_mix, lmixChild u ∈
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
          (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true) ∪
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
          (gateDirectInputsP6 P v).card = 0)) ∧
    Set.InjOn lmixChild L_mix := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let I_1A : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true
  constructor
  · intro u hu
    obtain ⟨j, v, a, c, rfl, ha1, hlr, hev⟩ := hLmix_struct u hu
    have hlc : lmixChild (gOut j) = v := by
      rw [hlmix_def]; rcases hlr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rw [hlc]
    have hv_I : v ∈ I := by
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hvO => ?_⟩
      rcases Finset.mem_image.mp hvO with ⟨j', _, hv_eq⟩
      have hne_jj : j ≠ j' := by
        rintro rfl
        rcases hlr with ⟨hl, _⟩ | ⟨_, hr⟩
        · have hlt := P.lines_left_lt (gOut j); rw [hl, ← hv_eq] at hlt; exact lt_irrefl _ hlt
        · have hlt := P.lines_right_lt (gOut j); rw [hr, ← hv_eq] at hlt; exact lt_irrefl _ hlt
      obtain ⟨k', hlo', hhi', hk1, hk2, hxa⟩ :=
        secp256k1_exact_all8_pair_output_coord j j' hne_jj ⟨a.val - 1, by omega⟩
          false (!(xor c (xor (neg j') false))) false
      have ha_eq : (⟨(⟨a.val - 1, by omega⟩ : Fin 512).val + 1, by omega⟩ : Fin 513) = a :=
        Fin.ext (by dsimp; omega)
      rw [ha_eq] at hxa
      have hne0' := zmod_ne_zero_of_unique_range_p6 hlo' hhi'
      have he1 := hev (k' : ZMod Secp256k1.n) hne0'
      have he2 := htrace_out (k' : ZMod Secp256k1.n) hne0' j'
      rw [hv_eq] at he2; rw [he2, hxa,
        exact_b2_eval_at_unique_p6 Cmat hCmat hlo' hhi' j,
        exact_b2_eval_at_unique_p6 Cmat hCmat hlo' hhi' j', hk1, hk2] at he1
      cases c <;> cases neg j' <;> simp at he1
    have hforb := secp256k1_exact_b2_lmix_child_forbidden Cmat hCmat P v j a ha1 c hev
    have hv_not_I2 : v ∉ I_2 := by
      intro hv2
      have hcard2 := (Finset.mem_filter.mp hv2).2
      cases hl : (P.lines v).left with
      | gate _ =>
          have : (gateDirectInputsP6 P v).card ≤ 1 := by
            unfold gateDirectInputsP6; rw [hl]; cases (P.lines v).right <;> simp
          omega
      | input b =>
          cases hr : (P.lines v).right with
          | gate _ =>
              have : (gateDirectInputsP6 P v).card ≤ 1 := by
                unfold gateDirectInputsP6; rw [hl, hr]; simp
              omega
          | input d =>
              have hbd : b ≠ d := fun h => (hnorm v).1 (by rw [hl, hr, h])
              exact hforb.1 b d ((hno0 v).1 b hl) ((hno0 v).2 d hr) hbd (hnorm v).2 hl hr
    have hv_not_I1A : v ∉ I_1A := by
      intro hv1a
      rcases (Finset.mem_filter.mp hv1a).2 with ⟨_, hand⟩
      cases hl : (P.lines v).left with
      | input b => exact hforb.2 hand b ((hno0 v).1 b hl) (Or.inl hl)
      | gate _ =>
          cases hr : (P.lines v).right with
          | input b => exact hforb.2 hand b ((hno0 v).2 b hr) (Or.inr hr)
          | gate _ =>
              have hcard1 := (Finset.mem_filter.mp hv1a).2.1
              have : (gateDirectInputsP6 P v).card = 0 := by
                unfold gateDirectInputsP6; rw [hl, hr]; simp
              omega
    have hle := hdirect_le2 v
    by_cases hc0 : (gateDirectInputsP6 P v).card = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv_I, hc0⟩)
    · have hc1 : (gateDirectInputsP6 P v).card = 1 := by
        by_contra hne1
        exact hv_not_I2 (Finset.mem_filter.mpr ⟨hv_I, by omega⟩)
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm v).2 with hlin | hand
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv_I, hc1, hlin⟩)
      · exact absurd (Finset.mem_filter.mpr ⟨hv_I, hc1, hand⟩) hv_not_I1A
  · intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne_u
    obtain ⟨j₁, v₁, a₁, c₁, rfl, ha₁, hlr₁, hev₁⟩ := hLmix_struct u₁ hu₁
    obtain ⟨j₂, v₂, a₂, c₂, rfl, ha₂, hlr₂, hev₂⟩ := hLmix_struct u₂ hu₂
    have hv_eq : v₁ = v₂ := by
      have h1 : lmixChild (gOut j₁) = v₁ := by rw [hlmix_def]; rcases hlr₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      have h2 : lmixChild (gOut j₂) = v₂ := by rw [hlmix_def]; rcases hlr₂ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
      rw [← h1, ← h2]; exact heq
    subst hv_eq
    have hjne : j₁ ≠ j₂ := fun h => hne_u (congrArg gOut h)
    obtain ⟨k, hlo, hhi, hneq⟩ :=
      secp256k1_exact_no_pair_xor_coord2_nonzero j₁ j₂ hjne a₁ a₂ ha₁ ha₂ (xor c₁ c₂)
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have h1 := hev₁ (k : ZMod Secp256k1.n) hne0
    have h2 := hev₂ (k : ZMod Secp256k1.n) hne0
    rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₁] at h1
    rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₂] at h2
    apply hneq
    rw [h1, h2]
    generalize P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate v₁) = tv
    generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) a₁ = xa1
    generalize encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) a₂ = xa2
    cases c₁ <;> cases c₂ <;> cases tv <;> cases xa1 <;> cases xa2 <;> rfl

private theorem b2_exact_aout_child_spec_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2)
    (leftChild rightChild lmixChild : Fin s → Fin s)
    (hlmix_def : lmixChild = fun u =>
      match (P.lines u).left, (P.lines u).right with
      | .gate v, .input _ => v
      | .input _, .gate v => v
      | _, _ => u)
    (hLmix_struct : ∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0),
      ∃ (j : Fin 256) (v : Fin s) (a : Fin 513) (c : Bool),
        u = gOut j ∧ 1 ≤ a.val ∧
        ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
         (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                       (encodeSecpPoint (x • Secp256k1.gen) a)))
    (hAout_children_gates : ∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isAndTypeB2Op (P.lines u).op = true),
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u) :
    ∀ u ∈ ((Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true),
      ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) →
      z ∈ ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
          (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true) ∨
      z ∈ ((((Finset.univ \ Finset.univ.image gOut).filter fun v =>
              (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true) ∪
            ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
              (gateDirectInputsP6 P v).card = 0)) \
           (((Finset.univ.image gOut).filter fun u =>
              isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0).image lmixChild)) := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let L_mix : Finset (Fin s) := O.filter fun u =>
    isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let F_L : Finset (Fin s) := L_mix.image lmixChild
  intro u hu z hz
  rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩
  rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨hL_eq, hR_eq, _⟩ := hAout_children_gates (gOut j) hu
  obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
  let majOut := xor (neg j) maj
  have hctrl_z : ∃ cz : Bool, ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = cz →
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = majOut) ∧
      (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j = !majOut →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z) = !cz) := by
    rcases hz with hLz | hRz
    · refine ⟨cL, fun x hx => ?_⟩
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL_eq, hR_eq, hLz] at htr
      constructor
      · intro hzc
        rw [hzc, andType_ctrl_left_p6 hmin] at htr
        exact (bool_xor_eq_iff (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) maj).mp htr.symm
      · intro hne_m
        have htr' : (P.lines (gOut j)).op
            (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z))
            (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (rightChild (gOut j)))) = !maj := by
          rw [htr, hne_m]; dsimp only [majOut]; cases neg j <;> cases maj <;> rfl
        exact ((hmin _ _).mp htr').1
    · refine ⟨cR, fun x hx => ?_⟩
      have htr := htrace_out x hx j
      rw [B2Program.trace_gate, P.eval_eq_lines, hL_eq, hR_eq, hRz] at htr
      constructor
      · intro hzc
        rw [hzc, andType_ctrl_right_p6 hmin] at htr
        exact (bool_xor_eq_iff (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) maj).mp htr.symm
      · intro hne_m
        have htr' : (P.lines (gOut j)).op
            (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (leftChild (gOut j))))
            (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate z)) = !maj := by
          rw [htr, hne_m]; dsimp only [majOut]; cases neg j <;> cases maj <;> rfl
        exact ((hmin _ _).mp htr').2
  obtain ⟨cz, hcz⟩ := hctrl_z
  have hz_I : z ∈ I := by
    rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hzO => ?_⟩
    rcases Finset.mem_image.mp hzO with ⟨j', _, hz_eq⟩
    have hne_jj : j' ≠ j := by
      intro hEq; subst hEq
      rcases hz with hLz | hRz
      · have hlt := P.lines_left_lt (gOut j'); rw [hL_eq, hLz, ← hz_eq] at hlt; exact lt_irrefl _ hlt
      · have hlt := P.lines_right_lt (gOut j'); rw [hR_eq, hRz, ← hz_eq] at hlt; exact lt_irrefl _ hlt
    obtain ⟨k, hlo, hhi, hk1, hk2⟩ :=
      secp256k1_exact_all4_output_pair_p6 j' j hne_jj (xor (neg j') cz) (!majOut)
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have htr' := htrace_out (k : ZMod Secp256k1.n) hne0 j'
    rw [hz_eq, exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j', hk1] at htr'
    have hzc : P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z) = cz := by
      rw [htr']; cases neg j' <;> cases cz <;> rfl
    have hforced := (hcz (k : ZMod Secp256k1.n) hne0).1 hzc
    rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hk2] at hforced
    cases majOut <;> simp at hforced
  have hz_not_I2 : z ∉ I_2 := by
    intro hz2
    have hcard2 := (Finset.mem_filter.mp hz2).2
    cases hl : (P.lines z).left with
    | gate _ =>
        have : (gateDirectInputsP6 P z).card ≤ 1 := by
          unfold gateDirectInputsP6; rw [hl]; cases (P.lines z).right <;> simp
        omega
    | input a =>
        cases hr : (P.lines z).right with
        | gate _ =>
            have : (gateDirectInputsP6 P z).card ≤ 1 := by
              unfold gateDirectInputsP6; rw [hl, hr]; simp
            omega
        | input b =>
            have ha1 := (hno0 z).1 a hl
            have hb1 := (hno0 z).2 b hr
            have hab : a ≠ b := fun h => (hnorm z).1 (by rw [hl, hr, h])
            let a' : Fin 512 := ⟨a.val - 1, by omega⟩
            let b' : Fin 512 := ⟨b.val - 1, by omega⟩
            have hab' : a' ≠ b' := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
            have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
            have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 513) = b := Fin.ext (by dsimp [b']; omega)
            obtain ⟨ba, bb, hop⟩ := essential_surjective_p6 (hnorm z).2 cz
            obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ :=
              secp256k1_exact_all_octants j a' b' hab' (!majOut) ba bb
            rw [ha_eq] at hxa; rw [hb_eq] at hxb
            have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
            have hzc : P.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) (.gate z) = cz := by
              rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr,
                B2Program.trace_input, B2Program.trace_input, hxa, hxb, hop]
            have hforced := (hcz (k : ZMod Secp256k1.n) hne0).1 hzc
            rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hkj] at hforced
            cases majOut <;> simp at hforced
  have hz_not_FL : z ∉ F_L := by
    intro hzFL
    rcases Finset.mem_image.mp hzFL with ⟨u₂, hu₂, hlc⟩
    obtain ⟨j₂, v₂, a, c₂, rfl, ha1, hlr₂, hev₂⟩ := hLmix_struct u₂ hu₂
    have hv₂_eq : v₂ = z := by
      have h1 : lmixChild (gOut j₂) = v₂ := by rw [hlmix_def]; rcases hlr₂ with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]
      rw [← h1, hlc]
    subst hv₂_eq
    have hjne : j ≠ j₂ := by
      rintro rfl
      have hlin2 := (Finset.mem_filter.mp hu₂).2.1
      unfold isAndTypeB2Op at hand; simp [hlin2] at hand
    let a' : Fin 512 := ⟨a.val - 1, by omega⟩
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
    obtain ⟨k, hlo, hhi, hk1, hk2, hxa⟩ :=
      secp256k1_exact_all8_pair_output_coord j j₂ hjne a' (!majOut) (!(xor c₂ (xor (!cz) false))) false
    rw [ha_eq] at hxa
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have hval1 : Cmat.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j = !majOut := by
      rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hk1]
    have hz_forced := (hcz (k : ZMod Secp256k1.n) hne0).2 hval1
    have hval2 := hev₂ (k : ZMod Secp256k1.n) hne0
    rw [hz_forced, hxa, exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₂, hk2] at hval2
    cases c₂ <;> cases cz <;> simp at hval2
  have hle := hdirect_le2 z
  by_cases hc0 : (gateDirectInputsP6 P z).card = 0
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz_I, hc0⟩), hz_not_FL⟩)
  · have hc1 : (gateDirectInputsP6 P z).card = 1 := by
      by_contra hne1
      exact hz_not_I2 (Finset.mem_filter.mpr ⟨hz_I, by omega⟩)
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm z).2 with hlin | hand'
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz_I, hc1, hlin⟩), hz_not_FL⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hz_I, hc1, hand'⟩)

private theorem b2_exact_output_direct_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) :
    (∀ j : Fin 256, isAndTypeB2Op (P.lines (gOut j)).op = true →
      ∀ a : Fin 513, (P.lines (gOut j)).left ≠ .input a ∧ (P.lines (gOut j)).right ≠ .input a) ∧
    (∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0),
      ∃ (j : Fin 256) (v : Fin s) (a : Fin 513) (c : Bool),
        u = gOut j ∧ 1 ≤ a.val ∧
        ((P.lines u).left = .gate v ∧ (P.lines u).right = .input a ∨
         (P.lines u).left = .input a ∧ (P.lines u).right = .gate v) ∧
        ∀ x : ZMod Secp256k1.n, x ≠ 0 →
          Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
            xor c (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                       (encodeSecpPoint (x • Secp256k1.gen) a))) := by
  have hAnd_no_in : ∀ j : Fin 256, isAndTypeB2Op (P.lines (gOut j)).op = true →
      ∀ a : Fin 513, (P.lines (gOut j)).left ≠ .input a ∧ (P.lines (gOut j)).right ≠ .input a := by
    intro j hand a
    obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    let majOut := xor (neg j) maj
    constructor
    · intro hl
      have ha1 : 1 ≤ a.val := (hno0 (gOut j)).1 a hl
      let a' : Fin 512 := ⟨a.val - 1, by omega⟩
      let d' : Fin 512 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have had : a' ≠ d' := by
        intro h; have hv := congrArg Fin.val h
        by_cases h0 : a'.val = 0 <;> simp [d', h0] at hv
      have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
      obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ := secp256k1_exact_all_octants j a' d' had (!majOut) cL false
      rw [ha_eq] at hxa
      have htr := htrace_out (k : ZMod Secp256k1.n) (zmod_ne_zero_of_unique_range_p6 hlo hhi) j
      rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, hxa,
        andType_ctrl_left_p6 hmin, exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hkj] at htr
      dsimp only [majOut] at htr; cases neg j <;> cases maj <;> simp at htr
    · intro hr
      have ha1 : 1 ≤ a.val := (hno0 (gOut j)).2 a hr
      let a' : Fin 512 := ⟨a.val - 1, by omega⟩
      let d' : Fin 512 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have had : a' ≠ d' := by
        intro h; have hv := congrArg Fin.val h
        by_cases h0 : a'.val = 0 <;> simp [d', h0] at hv
      have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
      obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ := secp256k1_exact_all_octants j a' d' had (!majOut) cR false
      rw [ha_eq] at hxa
      have htr := htrace_out (k : ZMod Secp256k1.n) (zmod_ne_zero_of_unique_range_p6 hlo hhi) j
      rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, hxa,
        andType_ctrl_right_p6 hmin, exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hkj] at htr
      dsimp only [majOut] at htr; cases neg j <;> cases maj <;> simp at htr
  have hLin_not_both_in : ∀ j : Fin 256, isLinearB2Op (P.lines (gOut j)).op = true →
      ∀ a b : Fin 513, (P.lines (gOut j)).left = .input a →
        (P.lines (gOut j)).right = .input b → False := by
    intro j hlin a b hl hr
    obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hlin
    let w : Fin 513 → ZMod 2 := fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0)
    apply secp256k1_exact_b2_no_affine_output Cmat hCmat j (b2z (xor (neg j) c₀)) w
    intro x hx
    have htr := htrace_out x hx j
    rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr,
      B2Program.trace_input, B2Program.trace_input, hc₀] at htr
    have h2 := (bool_xor_eq_iff (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) _).mp htr.symm
    rw [h2]
    have hbx : ∀ p q : Bool, b2z (xor p q) = b2z p + b2z q := fun p q => by cases p <;> cases q <;> decide
    simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hbx]
    ring
  refine ⟨hAnd_no_in, fun u hu => ?_⟩
  rcases Finset.mem_filter.mp hu with ⟨huO, hlin, hne0⟩
  rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
  obtain ⟨c0, hc0⟩ := linear_eq_xor_const hlin
  cases hl : (P.lines (gOut j)).left with
  | gate v =>
      cases hr : (P.lines (gOut j)).right with
      | gate _ => exfalso; apply hne0; simp [gateDirectInputsP6, hl, hr]
      | input a =>
          have ha1 : 1 ≤ a.val := (hno0 (gOut j)).2 a hr
          refine ⟨j, v, a, xor (neg j) c0, rfl, ha1, Or.inl ⟨rfl, rfl⟩, fun x hx => ?_⟩
          have htr := htrace_out x hx j
          rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
          have h2 := (bool_xor_eq_iff (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) _).mp htr.symm
          rw [h2]
          cases neg j <;> cases c0 <;>
            cases P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) <;>
            cases encodeSecpPoint (x • Secp256k1.gen) a <;> rfl
  | input a =>
      cases hr : (P.lines (gOut j)).right with
      | input b => exact absurd hr (hLin_not_both_in j hlin a b hl)
      | gate v =>
          have ha1 : 1 ≤ a.val := (hno0 (gOut j)).1 a hl
          refine ⟨j, v, a, xor (neg j) c0, rfl, ha1, Or.inr ⟨rfl, rfl⟩, fun x hx => ?_⟩
          have htr := htrace_out x hx j
          rw [B2Program.trace_gate, P.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
          have h2 := (bool_xor_eq_iff (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) _).mp htr.symm
          rw [h2]
          cases neg j <;> cases c0 <;>
            cases P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) <;>
            cases encodeSecpPoint (x • Secp256k1.gen) a <;> rfl

private theorem b2_exact_c5_zmn_pnn_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild : Fin s → Fin s)
    (A_out I_1A I_non1A_fA : Finset (Fin s))
    (hA_eq : A_out = (Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true)
    (hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u)
    (hAout_child_spec : ∀ u ∈ A_out, ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) →
      z ∈ I_1A ∨ z ∈ I_non1A_fA)
    (hI1A_partner_isolated : ∀ u₁ ∈ A_out, ∀ (v z : Fin s),
      ((leftChild u₁ = v ∧ rightChild u₁ = z) ∨ (leftChild u₁ = z ∧ rightChild u₁ = v)) →
      v ∈ I_1A →
      ∀ u₂ ∈ A_out, u₂ ≠ u₁ → leftChild u₂ ≠ z ∧ rightChild u₂ ≠ z) :
    (A_out.filter fun u =>
      (leftChild u ∈ I_1A ∧ rightChild u ∉ I_1A) ∨ (leftChild u ∉ I_1A ∧ rightChild u ∈ I_1A)).card +
    (A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A).card +
    (if (A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A).Nonempty then 1 else 0) ≤
    I_non1A_fA.card := by
  let A_MN : Finset (Fin s) := A_out.filter fun u =>
    (leftChild u ∈ I_1A ∧ rightChild u ∉ I_1A) ∨ (leftChild u ∉ I_1A ∧ rightChild u ∈ I_1A)
  let A_NN : Finset (Fin s) := A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A
  let zMN : Fin s → Fin s := fun u =>
    if leftChild u ∈ I_1A then rightChild u else leftChild u
  let Z_MN : Finset (Fin s) := A_MN.image zMN
  let P_NN : Finset (Fin s) := A_NN.biUnion fun u => {leftChild u, rightChild u}
  have hZMN_isolated : ∀ u ∈ A_MN, zMN u ∈ I_non1A_fA ∧
      ∀ u₂ ∈ A_out, u₂ ≠ u → leftChild u₂ ≠ zMN u ∧ rightChild u₂ ≠ zMN u := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, hLR⟩
    rcases hLR with ⟨hL1A, hRnot⟩ | ⟨hLnot, hR1A⟩
    · have hz : zMN u = rightChild u := by simp [zMN, hL1A]
      rw [hz]
      refine ⟨?_, hI1A_partner_isolated u huA (leftChild u) (rightChild u) (Or.inl ⟨rfl, rfl⟩) hL1A⟩
      rcases hAout_child_spec u huA (rightChild u) (Or.inr rfl) with h1A | hnon
      · exact absurd h1A hRnot
      · exact hnon
    · have hz : zMN u = leftChild u := by simp [zMN, hLnot]
      rw [hz]
      refine ⟨?_, hI1A_partner_isolated u huA (rightChild u) (leftChild u) (Or.inr ⟨rfl, rfl⟩) hR1A⟩
      rcases hAout_child_spec u huA (leftChild u) (Or.inl rfl) with h1A | hnon
      · exact absurd h1A hLnot
      · exact hnon
  have hZMN_card : Z_MN.card = A_MN.card := by
    refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq => ?_
    by_contra hne
    have hiso := (hZMN_isolated u₁ hu₁).2 u₂ (Finset.mem_filter.mp hu₂).1 (Ne.symm hne)
    rcases (Finset.mem_filter.mp hu₂).2 with ⟨hL2, _⟩ | ⟨hL2, _⟩
    · have hz2 : zMN u₂ = rightChild u₂ := by simp [zMN, hL2]
      exact hiso.2 (hz2.symm.trans heq.symm)
    · have hz2 : zMN u₂ = leftChild u₂ := by simp [zMN, hL2]
      exact hiso.1 (hz2.symm.trans heq.symm)
  have hZMN_sub : Z_MN ⊆ I_non1A_fA := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩; exact (hZMN_isolated u hu).1
  have hPNN_sub : P_NN ⊆ I_non1A_fA := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨u, hu, hzu⟩
    rcases Finset.mem_filter.mp hu with ⟨huA, hLnot, hRnot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
    rcases hzu with rfl | rfl
    · rcases hAout_child_spec u huA (leftChild u) (Or.inl rfl) with h | h
      · exact absurd h hLnot
      · exact h
    · rcases hAout_child_spec u huA (rightChild u) (Or.inr rfl) with h | h
      · exact absurd h hRnot
      · exact h
  have hZMN_PNN_disj : Disjoint Z_MN P_NN := by
    rw [Finset.disjoint_left]
    intro z hzMN hzNN
    rcases Finset.mem_image.mp hzMN with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_biUnion.mp hzNN with ⟨u₂, hu₂, hzu₂⟩
    have hne : u₂ ≠ u₁ := by
      rintro rfl
      have h1 := (Finset.mem_filter.mp hu₁).2
      have h2 := (Finset.mem_filter.mp hu₂).2
      rcases h1 with ⟨hL, _⟩ | ⟨_, hR⟩
      · exact h2.1 hL
      · exact h2.2 hR
    have hiso := (hZMN_isolated u₁ hu₁).2 u₂ (Finset.mem_filter.mp hu₂).1 hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzu₂
    rcases hzu₂ with h | h
    · exact hiso.1 h.symm
    · exact hiso.2 h.symm
  have hANN_star : A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ P_NN.card :=
    b2_exact_ann_star_p6 Cmat hCmat P neg gOut htrace_out
      leftChild rightChild A_out I_1A hA_eq hAout_children_gates
  have hsub : Z_MN ∪ P_NN ⊆ I_non1A_fA := Finset.union_subset hZMN_sub hPNN_sub
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hZMN_PNN_disj, hZMN_card] at hcard
  change A_MN.card + A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ I_non1A_fA.card
  omega

/-- **NEW INFORMATION-THEORETIC `I_2`-OUTPUT BOTTLENECK CUT `(C1')`:**
Instead of counting the `2` direct inputs of each `I_2` gate (`2 * I_2.card`), cuts the circuit at
the **1-bit output** `P.trace x (.gate v)` of each `v ∈ I_2` together with the deduplicated
direct-input set `S_direct := (L_mix ∪ (I_1A \ R_MM) ∪ I_1L).biUnion (gateDirectInputsP6 P)`.
By strong induction on `u.val`, those `I_2.card + S_direct.card` bits uniquely determine ALL
`256` output gates `gOut j`, forcing `n - 1 ≤ 2 ^ (I_2.card + S_direct.card)` and hence
**`256 + A_MM.card ≤ L_mix.card + I_2.card + I_1A.card + I_1L.card`**! -/
private theorem b2_exact_c1_i2_bottleneck_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j))
    (leftChild rightChild : Fin s → Fin s)
    (hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2)
    (hAnd_zero : ∀ u ∈ ((Finset.univ.image gOut).filter fun u => isAndTypeB2Op (P.lines u).op = true),
      (gateDirectInputsP6 P u).card = 0)
    (hLmix_card1 : ∀ u ∈ ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0),
      (gateDirectInputsP6 P u).card ≤ 1)
    (A_MM : Finset (Fin s))
    (hAMM_same_coord : ∀ u ∈ A_MM, gateDirectInputsP6 P (rightChild u) = gateDirectInputsP6 P (leftChild u))
    (hLMM_RMM_disj : Disjoint (A_MM.image leftChild) (A_MM.image rightChild))
    (hLMM_sub : A_MM.image leftChild ⊆ ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true))
    (hRMM_sub : A_MM.image rightChild ⊆ ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true))
    (hRMM_card : (A_MM.image rightChild).card = A_MM.card) :
    256 + A_MM.card ≤
      ((Finset.univ.image gOut).filter fun u =>
        isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0).card +
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 2).card +
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true).card +
      ((Finset.univ \ Finset.univ.image gOut).filter fun v =>
        (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true).card := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let L_mix : Finset (Fin s) := O.filter fun u =>
    isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let I_1A : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true
  let I_1L : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true
  let R_MM : Finset (Fin s) := A_MM.image rightChild
  let S_gates : Finset (Fin s) := L_mix ∪ (I_1A \ R_MM) ∪ I_1L
  let S_direct : Finset (Fin 513) := S_gates.biUnion (gateDirectInputsP6 P)
  have hnonI2_sub : ∀ u : Fin s, u ∉ I_2 → gateDirectInputsP6 P u ⊆ S_direct := by
    intro u hu2 a ha
    have hpos : (gateDirectInputsP6 P u).card ≠ 0 :=
      Finset.card_ne_zero.mpr ⟨a, ha⟩
    by_cases huO : u ∈ O
    · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm u).2 with hlin | hand
      · refine Finset.mem_biUnion.mpr ⟨u, ?_, ha⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huO, hlin, hpos⟩))
      · exact absurd (hAnd_zero u (Finset.mem_filter.mpr ⟨huO, hand⟩)) hpos
    · have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huO⟩
      have hle := hdirect_le2 u
      have hc1 : (gateDirectInputsP6 P u).card = 1 := by
        by_contra hne1
        exact hu2 (Finset.mem_filter.mpr ⟨huI, by omega⟩)
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm u).2 with hlin | hand
      · refine Finset.mem_biUnion.mpr ⟨u, ?_, ha⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, hc1, hlin⟩)
      · have huI1A : u ∈ I_1A := Finset.mem_filter.mpr ⟨huI, hc1, hand⟩
        by_cases huR : u ∈ R_MM
        · rcases Finset.mem_image.mp huR with ⟨u₀, hu₀, rfl⟩
          rw [hAMM_same_coord u₀ hu₀] at ha
          have hL_in : leftChild u₀ ∈ I_1A := hLMM_sub (Finset.mem_image_of_mem leftChild hu₀)
          have hL_notR : leftChild u₀ ∉ R_MM :=
            Finset.disjoint_left.mp hLMM_RMM_disj (Finset.mem_image_of_mem leftChild hu₀)
          refine Finset.mem_biUnion.mpr ⟨leftChild u₀, ?_, ha⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hL_in, hL_notR⟩))
        · refine Finset.mem_biUnion.mpr ⟨u, ?_, ha⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huI1A, huR⟩))
  let nz : Finset (ZMod Secp256k1.n) := Finset.univ.erase 0
  let f : {x : ZMod Secp256k1.n // x ∈ nz} → (I_2 → Bool) × (S_direct → Bool) :=
    fun x =>
      (fun v => P.trace (encodeSecpPoint (x.1 • Secp256k1.gen)) (.gate v.1),
       fun a => encodeSecpPoint (x.1 • Secp256k1.gen) a.1)
  have hfinj : Function.Injective f := by
    intro x₁ x₂ hfeq
    apply Subtype.ext
    have hx₁ : x₁.1 ≠ 0 := Finset.ne_of_mem_erase x₁.2
    have hx₂ : x₂.1 ≠ 0 := Finset.ne_of_mem_erase x₂.2
    set xb₁ := encodeSecpPoint (x₁.1 • Secp256k1.gen)
    set xb₂ := encodeSecpPoint (x₂.1 • Secp256k1.gen)
    have hfst : ∀ v : I_2, P.trace xb₁ (.gate v.1) = P.trace xb₂ (.gate v.1) :=
      fun v => congrFun (congrArg Prod.fst hfeq) v
    have hsnd : ∀ a : S_direct, xb₁ a.1 = xb₂ a.1 :=
      fun a => congrFun (congrArg Prod.snd hfeq) a
    have hall : ∀ (idx : ℕ) (hidx : idx < s),
        P.trace xb₁ (.gate ⟨idx, hidx⟩) = P.trace xb₂ (.gate ⟨idx, hidx⟩) := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
          intro hidx
          let u : Fin s := ⟨idx, hidx⟩
          by_cases hu2 : u ∈ I_2
          · exact hfst ⟨u, hu2⟩
          · rw [B2Program.trace_gate, B2Program.trace_gate, P.eval_eq_lines, P.eval_eq_lines]
            have hL : P.trace xb₁ (P.lines u).left = P.trace xb₂ (P.lines u).left := by
              have hlt := P.lines_left_lt u
              cases hl : (P.lines u).left with
              | gate v =>
                  rw [hl] at hlt
                  exact ih v.val hlt v.isLt
              | input a =>
                  have ha : a ∈ gateDirectInputsP6 P u := by
                    unfold gateDirectInputsP6; rw [hl]; simp
                  exact hsnd ⟨a, hnonI2_sub u hu2 ha⟩
            have hR : P.trace xb₁ (P.lines u).right = P.trace xb₂ (P.lines u).right := by
              have hlt := P.lines_right_lt u
              cases hr : (P.lines u).right with
              | gate v =>
                  rw [hr] at hlt
                  exact ih v.val hlt v.isLt
              | input a =>
                  have ha : a ∈ gateDirectInputsP6 P u := by
                    unfold gateDirectInputsP6; rw [hr]; simp
                  exact hsnd ⟨a, hnonI2_sub u hu2 ha⟩
            rw [hL, hR]
    have heval_eq : Cmat.eval xb₁ = Cmat.eval xb₂ := by
      funext j
      have htr := hall (gOut j).val (gOut j).isLt
      rw [htrace_out x₁.1 hx₁ j, htrace_out x₂.1 hx₂ j] at htr
      exact bool_xor_inj htr
    have h1 := hCmat x₁.1; have h2 := hCmat x₂.1
    unfold solvesSecpAtB2 at h1 h2
    rw [heval_eq] at h1
    exact h1.symm.trans h2
  have hcard_le := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_bool, ← Nat.pow_add] at hcard_le
  have hbits_ge256 : 256 ≤ I_2.card + S_direct.card := by
    by_contra hlt
    have hle255 : I_2.card + S_direct.card ≤ 255 := by omega
    have hpow : 2 ^ (I_2.card + S_direct.card) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) hle255
    have hn_gt : 2 ^ 255 < Secp256k1.n - 1 := by decide
    omega
  have hd1 : Disjoint L_mix (I_1A \ R_MM) := Finset.disjoint_left.mpr fun u h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1).2 (Finset.mem_filter.mp h1).1
  have hd2 : Disjoint (L_mix ∪ (I_1A \ R_MM)) I_1L := Finset.disjoint_left.mpr fun u h1 h2 => by
    have hlin := (Finset.mem_filter.mp h2).2.2
    have huI := (Finset.mem_filter.mp h2).1
    rcases Finset.mem_union.mp h1 with hL | h1A
    · exact (Finset.mem_sdiff.mp huI).2 (Finset.mem_filter.mp hL).1
    · have hand := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1A).1).2.2
      unfold isAndTypeB2Op at hand; simp [hlin] at hand
  have hSdirect_le : S_direct.card ≤ L_mix.card + (I_1A.card - A_MM.card) + I_1L.card := by
    have hb : S_direct.card ≤ ∑ u ∈ S_gates, (gateDirectInputsP6 P u).card := Finset.card_biUnion_le
    simp only [S_gates] at hb
    rw [Finset.sum_union hd2, Finset.sum_union hd1] at hb
    have hs_Lmix : ∑ u ∈ L_mix, (gateDirectInputsP6 P u).card ≤ L_mix.card := by
      calc _ ≤ ∑ _u ∈ L_mix, 1 := Finset.sum_le_sum hLmix_card1
        _ = L_mix.card := by simp
    have hs_I1A : ∑ u ∈ I_1A \ R_MM, (gateDirectInputsP6 P u).card = I_1A.card - A_MM.card := by
      calc _ = ∑ _u ∈ I_1A \ R_MM, 1 := Finset.sum_congr rfl fun u hu =>
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2.1
        _ = (I_1A \ R_MM).card := by simp
        _ = I_1A.card - A_MM.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRMM_sub, hRMM_card]
    have hs_I1L : ∑ u ∈ I_1L, (gateDirectInputsP6 P u).card = I_1L.card := by
      calc _ = ∑ _u ∈ I_1L, 1 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2.1
        _ = I_1L.card := by simp
    omega
  have hAMM_le_I1A : A_MM.card ≤ I_1A.card := by
    rw [← hRMM_card]; exact Finset.card_le_card hRMM_sub
  change 256 + A_MM.card ≤ L_mix.card + I_2.card + I_1A.card + I_1L.card
  omega

/-- Unified core bound on a simplified exact-ECDLP `B2Program`:
proves BOTH `256 ≤ I.card + e` (yielding **`512 ≤ g`** on full `B_2`) AND, when every gate is
AND-type (`∀ u, isAndTypeB2Op = true`), **`512 ≤ I.card`** (yielding **`768 ≤ SN.size ≤ g`**
on unrestricted `U_2` and zero-linear `B_2`!)! -/
private theorem b2_exact_simplified_core_p6 {s : ℕ}
    (Cmat : B2Circuit 513 256) (hCmat : SolvesSecpExactB2 Cmat)
    (P : B2Program 513 s) (e : ℕ)
    (neg : Fin 256 → Bool) (gOut : Fin 256 → Fin s)
    (hO_card : (Finset.univ.image gOut).card = 256)
    (hnl : 256 ≤ P.nonlinearGateCount + e)
    (hnorm : ∀ u : Fin s, (P.lines u).left ≠ (P.lines u).right ∧ isEssentialB2Op (P.lines u).op = true)
    (hno0 : ∀ u : Fin s,
      (∀ a, (P.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, (P.lines u).right = .input a → 1 ≤ a.val))
    (htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j)) :
    256 ≤ (Finset.univ \ (Finset.univ.image gOut)).card + e ∧
    ((∀ u : Fin s, isAndTypeB2Op (P.lines u).op = true) →
      512 ≤ (Finset.univ \ (Finset.univ.image gOut)).card) := by
  let O : Finset (Fin s) := Finset.univ.image gOut
  let I : Finset (Fin s) := Finset.univ \ O
  let A_out : Finset (Fin s) := O.filter fun u => isAndTypeB2Op (P.lines u).op = true
  let L_mix : Finset (Fin s) := O.filter fun u =>
    isLinearB2Op (P.lines u).op = true ∧ (gateDirectInputsP6 P u).card ≠ 0
  let I_2 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 2
  let I_1A : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isAndTypeB2Op (P.lines v).op = true
  let I_1L : Finset (Fin s) := I.filter fun v =>
    (gateDirectInputsP6 P v).card = 1 ∧ isLinearB2Op (P.lines v).op = true
  let I_0 : Finset (Fin s) := I.filter fun v => (gateDirectInputsP6 P v).card = 0
  let I_non1A : Finset (Fin s) := I_1L ∪ I_0
  have hdirect_le2 : ∀ u : Fin s, (gateDirectInputsP6 P u).card ≤ 2 := by
    intro u; unfold gateDirectInputsP6
    cases (P.lines u).left with
    | gate _ => cases (P.lines u).right <;> simp
    | input a =>
        cases (P.lines u).right with
        | gate _ => simp
        | input b => by_cases hab : a = b <;> simp [hab]
  have hI_part : I.card = I_2.card + I_1A.card + I_1L.card + I_0.card := by
    have h12 : Disjoint I_2 I_1A := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have h123 : Disjoint (I_2 ∪ I_1A) I_1L := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_union, Finset.mem_filter, I_2, I_1A, I_1L] at hv1 hv2
      rcases hv1 with ⟨_, h2⟩ | ⟨_, _, hand⟩
      · omega
      · unfold isAndTypeB2Op at hand; simp [hv2.2.2] at hand
    have h1234 : Disjoint (I_2 ∪ I_1A ∪ I_1L) I_0 := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_union, Finset.mem_filter, I_2, I_1A, I_1L, I_0] at hv1 hv2
      rcases hv1 with (⟨_, h⟩ | ⟨_, h, _⟩) | ⟨_, h, _⟩ <;> omega
    have hunion : I = I_2 ∪ I_1A ∪ I_1L ∪ I_0 := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, I_2, I_1A, I_1L, I_0]
      constructor
      · intro hv
        have hle := hdirect_le2 v
        have h012 : (gateDirectInputsP6 P v).card = 0 ∨
            (gateDirectInputsP6 P v).card = 1 ∨
            (gateDirectInputsP6 P v).card = 2 := by omega
        rcases h012 with h0 | h1 | h2
        · exact Or.inr ⟨hv, h0⟩
        · rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm v).2 with hl | ha
          · exact Or.inl (Or.inr ⟨hv, h1, hl⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hv, h1, ha⟩))
        · exact Or.inl (Or.inl (Or.inl ⟨hv, h2⟩))
      · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
    rw [hunion, Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h123,
      Finset.card_union_of_disjoint h12]
  have hI_non1A_card : I_non1A.card = I_1L.card + I_0.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
  obtain ⟨hAnd_no_in, hLmix_struct⟩ :=
    b2_exact_output_direct_p6 Cmat hCmat P neg gOut hno0 htrace_out
  have hAnd_zero : ∀ u ∈ A_out, (gateDirectInputsP6 P u).card = 0 := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    rw [Finset.card_eq_zero]; ext a
    simp only [gateDirectInputsP6, Finset.mem_union, Finset.notMem_empty, iff_false, not_or]
    constructor
    · cases hl : (P.lines (gOut j)).left with
      | gate _ => simp
      | input k => simp only [Finset.mem_singleton]; rintro rfl; exact (hAnd_no_in j hand a).1 hl
    · cases hr : (P.lines (gOut j)).right with
      | gate _ => simp
      | input k => simp only [Finset.mem_singleton]; rintro rfl; exact (hAnd_no_in j hand a).2 hr
  let lmixChild : Fin s → Fin s := fun u =>
    match (P.lines u).left, (P.lines u).right with
    | .gate v, .input _ => v
    | .input _, .gate v => v
    | _, _ => u
  obtain ⟨hLmix_child_mem, hLmix_inj⟩ :=
    b2_exact_lmix_child_p6 Cmat hCmat P neg gOut hnorm hno0 htrace_out hdirect_le2
      lmixChild rfl L_mix hLmix_struct
  let F_L : Finset (Fin s) := L_mix.image lmixChild
  have hFL_card : F_L.card = L_mix.card := Finset.card_image_of_injOn hLmix_inj
  have hFL_sub : F_L ⊆ I_non1A := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact hLmix_child_mem u hu
  let I_non1A_fA : Finset (Fin s) := I_non1A \ F_L
  have hC0 : I_non1A_fA.card + F_L.card = I_1L.card + I_0.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFL_sub, hI_non1A_card]
    have hle : F_L.card ≤ I_1L.card + I_0.card := by
      rw [← hI_non1A_card]; exact Finset.card_le_card hFL_sub
    omega
  let leftChild : Fin s → Fin s := fun u =>
    match (P.lines u).left with | .gate v => v | .input _ => u
  let rightChild : Fin s → Fin s := fun u =>
    match (P.lines u).right with | .gate v => v | .input _ => u
  have hAout_children_gates : ∀ u ∈ A_out,
      (P.lines u).left = .gate (leftChild u) ∧
      (P.lines u).right = .gate (rightChild u) ∧
      leftChild u ≠ rightChild u := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huO, hand⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    cases hl : (P.lines (gOut j)).left with
    | input a => exact absurd hl (hAnd_no_in j hand a).1
    | gate vL =>
        cases hr : (P.lines (gOut j)).right with
        | input b => exact absurd hr (hAnd_no_in j hand b).2
        | gate vR =>
            have hL : leftChild (gOut j) = vL := by simp [leftChild, hl]
            have hR : rightChild (gOut j) = vR := by simp [rightChild, hr]
            refine ⟨by rw [hL], by rw [hR], fun h => (hnorm (gOut j)).1 ?_⟩
            rw [hl, hr, ← hL, ← hR, h]
  have hAout_child_spec : ∀ u ∈ A_out, ∀ z : Fin s, (leftChild u = z ∨ rightChild u = z) →
      z ∈ I_1A ∨ z ∈ I_non1A_fA :=
    b2_exact_aout_child_spec_p6 Cmat hCmat P neg gOut hnorm hno0 htrace_out hdirect_le2
      leftChild rightChild lmixChild rfl hLmix_struct hAout_children_gates
  have hI1A_input_ctrl : ∀ v ∈ I_1A, ∃ (a : Fin 513) (ca cv : Bool),
      1 ≤ a.val ∧
      gateDirectInputsP6 P v = {a} ∧
      ∀ x : ZMod Secp256k1.n,
        encodeSecpPoint (x • Secp256k1.gen) a = ca →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = cv := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨hcard1, hand⟩
    obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 hand
    cases hl : (P.lines v).left with
    | input a =>
        cases hr : (P.lines v).right with
        | input b =>
            exfalso
            have hab : a ≠ b := fun h => (hnorm v).1 (by rw [hl, hr, h])
            have hc2 : (gateDirectInputsP6 P v).card = 2 := by
              unfold gateDirectInputsP6; rw [hl, hr]; exact Finset.card_pair hab
            omega
        | gate _ =>
            refine ⟨a, cL, maj, (hno0 v).1 a hl, ?_, fun x hxa => ?_⟩
            · unfold gateDirectInputsP6; rw [hl, hr]; simp
            · rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, hxa]
              exact andType_ctrl_left_p6 hmin _
    | gate _ =>
        cases hr : (P.lines v).right with
        | gate _ =>
            exfalso
            have hc0 : (gateDirectInputsP6 P v).card = 0 := by
              unfold gateDirectInputsP6; rw [hl, hr]; simp
            omega
        | input a =>
            refine ⟨a, cR, maj, (hno0 v).2 a hr, ?_, fun x hxa => ?_⟩
            · unfold gateDirectInputsP6; rw [hl, hr]; simp
            · rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, hxa]
              exact andType_ctrl_right_p6 hmin _
  have hI1A_partner_isolated := b2_exact_i1a_partner_isolated_p6 Cmat hCmat P neg gOut htrace_out
    leftChild rightChild A_out I_1A rfl hAout_children_gates hI1A_input_ctrl
  let A_MM : Finset (Fin s) := A_out.filter fun u => leftChild u ∈ I_1A ∧ rightChild u ∈ I_1A
  let A_MN : Finset (Fin s) := A_out.filter fun u =>
    (leftChild u ∈ I_1A ∧ rightChild u ∉ I_1A) ∨ (leftChild u ∉ I_1A ∧ rightChild u ∈ I_1A)
  let A_NN : Finset (Fin s) := A_out.filter fun u => leftChild u ∉ I_1A ∧ rightChild u ∉ I_1A
  have hAout_part : A_out.card = A_MM.card + A_MN.card + A_NN.card := by
    have h12 : Disjoint A_MM A_MN := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
      rcases h2 with ⟨_, hRnot⟩ | ⟨hLnot, _⟩
      · exact hRnot h1.2
      · exact hLnot h1.1
    have h123 : Disjoint (A_MM ∪ A_MN) A_NN := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have hN := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu1 with hMM | hMN
      · exact hN.1 (Finset.mem_filter.mp hMM).2.1
      · rcases (Finset.mem_filter.mp hMN).2 with ⟨hL, _⟩ | ⟨_, hR⟩
        · exact hN.1 hL
        · exact hN.2 hR
    have hunion : A_out = A_MM ∪ A_MN ∪ A_NN := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, A_MM, A_MN, A_NN]
      constructor
      · intro hu
        by_cases hL : leftChild u ∈ I_1A
        · by_cases hR : rightChild u ∈ I_1A
          · exact Or.inl (Or.inl ⟨hu, hL, hR⟩)
          · exact Or.inl (Or.inr ⟨hu, Or.inl ⟨hL, hR⟩⟩)
        · by_cases hR : rightChild u ∈ I_1A
          · exact Or.inl (Or.inr ⟨hu, Or.inr ⟨hL, hR⟩⟩)
          · exact Or.inr ⟨hu, hL, hR⟩
      · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
    rw [hunion, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]
  have hAMM_same_coord : ∀ u ∈ A_MM,
      gateDirectInputsP6 P (rightChild u) = gateDirectInputsP6 P (leftChild u) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huA, hL1A, hR1A⟩
    rcases Finset.mem_filter.mp huA with ⟨huO, _⟩
    rcases Finset.mem_image.mp huO with ⟨j, _, rfl⟩
    obtain ⟨hL_eq, hR_eq, _⟩ := hAout_children_gates (gOut j) huA
    obtain ⟨a, ca, cvL, ha1, hdirL, hctrlL⟩ := hI1A_input_ctrl (leftChild (gOut j)) hL1A
    obtain ⟨b, cb, cvR, hb1, hdirR, hctrlR⟩ := hI1A_input_ctrl (rightChild (gOut j)) hR1A
    rw [hdirL, hdirR]
    by_contra hne_set
    have hab : a ≠ b := fun h => hne_set (by rw [h])
    let a' : Fin 512 := ⟨a.val - 1, by omega⟩
    let b' : Fin 512 := ⟨b.val - 1, by omega⟩
    have hab' : a' ≠ b' := fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp [a', b'] at this; omega))
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
    have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 513) = b := Fin.ext (by dsimp [b']; omega)
    let forced : Bool := xor (neg j) ((P.lines (gOut j)).op cvL cvR)
    obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ := secp256k1_exact_all_octants j a' b' hab' (!forced) ca cb
    rw [ha_eq] at hxa; rw [hb_eq] at hxb
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have htr := htrace_out (k : ZMod Secp256k1.n) hne0 j
    rw [B2Program.trace_gate, P.eval_eq_lines, hL_eq, hR_eq,
      hctrlL _ hxa, hctrlR _ hxb, exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j, hkj] at htr
    dsimp only [forced] at htr
    cases neg j <;> cases (P.lines (gOut j)).op cvL cvR <;> simp at htr
  let L_MM : Finset (Fin s) := A_MM.image leftChild
  let R_MM : Finset (Fin s) := A_MM.image rightChild
  have hRMM_inj : Set.InjOn rightChild A_MM := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hA1 := (Finset.mem_filter.mp hu₁).1
    have hA2 := (Finset.mem_filter.mp hu₂).1
    have hL1A := (Finset.mem_filter.mp hu₁).2.1
    exact (hI1A_partner_isolated u₁ hA1 (leftChild u₁) (rightChild u₁) (Or.inl ⟨rfl, rfl⟩) hL1A u₂ hA2 (Ne.symm hne)).2 heq.symm
  have hLMM_RMM_disj : Disjoint L_MM R_MM := by
    rw [Finset.disjoint_left]
    intro w hwL hwR
    rcases Finset.mem_image.mp hwL with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hwR with ⟨u₂, hu₂, heq⟩
    by_cases h12 : u₁ = u₂
    · subst h12
      exact (hAout_children_gates u₁ (Finset.mem_filter.mp hu₁).1).2.2 heq.symm
    · have hA1 := (Finset.mem_filter.mp hu₁).1
      have hA2 := (Finset.mem_filter.mp hu₂).1
      have hR1A := (Finset.mem_filter.mp hu₁).2.2
      exact (hI1A_partner_isolated u₁ hA1 (rightChild u₁) (leftChild u₁) (Or.inr ⟨rfl, rfl⟩) hR1A u₂ hA2 (Ne.symm h12)).2 heq
  have hLMM_sub : L_MM ⊆ I_1A := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2.1
  have hRMM_sub : R_MM ⊆ I_1A := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2.2
  have hRMM_card : R_MM.card = A_MM.card := Finset.card_image_of_injOn hRMM_inj
  -- **(C1')**: `256 + A_MM.card ≤ L_mix.card + I_2.card + I_1A.card + I_1L.card`!
  have hC1' : 256 + A_MM.card ≤ L_mix.card + I_2.card + I_1A.card + I_1L.card :=
    b2_exact_c1_i2_bottleneck_p6 Cmat hCmat P neg gOut hnorm htrace_out leftChild rightChild
      hdirect_le2 hAnd_zero
      (fun u hu => by
        obtain ⟨j, v, a, c, rfl, _, hlr, _⟩ := hLmix_struct u hu
        unfold gateDirectInputsP6; rcases hlr with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q])
      A_MM hAMM_same_coord hLMM_RMM_disj hLMM_sub hRMM_sub hRMM_card
  -- **(C2)**: `256 ≤ A_MM + A_MN + A_NN + I_2 + I_1A + I_0 + e`!
  have hC2 : 256 ≤ A_MM.card + A_MN.card + A_NN.card + I_2.card + I_1A.card + I_0.card + e := by
    have hnl_sub : P.nonlinearGates ⊆ A_out ∪ (I_2 ∪ I_1A ∪ I_0) := by
      intro u hu
      have hand := (Finset.mem_filter.mp hu).2
      by_cases huO : u ∈ O
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huO, hand⟩)
      · apply Finset.mem_union_right
        have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huO⟩
        have hle := hdirect_le2 u
        have h012 : (gateDirectInputsP6 P u).card = 0 ∨
            (gateDirectInputsP6 P u).card = 1 ∨
            (gateDirectInputsP6 P u).card = 2 := by omega
        rcases h012 with h0 | h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, h0⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, h1, hand⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huI, h2⟩))
    have hle := Finset.card_le_card hnl_sub
    have hcard_u : (A_out ∪ (I_2 ∪ I_1A ∪ I_0)).card ≤ A_out.card + I_2.card + I_1A.card + I_0.card := by
      have h1 := Finset.card_union_le A_out (I_2 ∪ I_1A ∪ I_0)
      have h2 := Finset.card_union_le (I_2 ∪ I_1A) I_0
      have h3 := Finset.card_union_le I_2 I_1A
      omega
    unfold B2Program.nonlinearGateCount at hnl
    omega
  -- **(C5)**: `A_MN + A_NN + [A_NN ≠ ∅] ≤ I_non1A_fA`!
  have hC5 : A_MN.card + A_NN.card + (if A_NN.Nonempty then 1 else 0) ≤ I_non1A_fA.card :=
    b2_exact_c5_zmn_pnn_p6 Cmat hCmat P neg gOut htrace_out leftChild rightChild
      A_out I_1A I_non1A_fA rfl hAout_children_gates hAout_child_spec hI1A_partner_isolated
  constructor
  · -- Full `B_2` dual: `1*(C1') + 1*(C2) + 1*(C5)` cancels `A_MM + A_MN + A_NN + L_mix`!
    change 256 ≤ I.card + e
    omega
  · -- All-AND-type (`U_2` / zero-linear `B_2`): `L_mix = ∅`, `I_1L = ∅`, `A_out = O` (`card = 256`)!
    intro hallAnd
    have hLmix0 : L_mix.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hlin := (Finset.mem_filter.mp hu).2.1
      have hand := hallAnd u
      unfold isAndTypeB2Op at hand; simp [hlin] at hand
    have hI1L0 : I_1L.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hlin := (Finset.mem_filter.mp hu).2.2
      have hand := hallAnd u
      unfold isAndTypeB2Op at hand; simp [hlin] at hand
    have hAout_eq_O : A_out = O := by
      ext u; simp only [A_out, Finset.mem_filter, hallAnd u, and_true]
    have hAout_card : A_out.card = 256 := by rw [hAout_eq_O, hO_card]
    change 512 ≤ I.card
    omega

/-- **Shared Exact-ECDLP Setup & Unified Core (`512 ≤ g` Full `B_2`, `768 ≤ g` All-AND-Type):** -/
private theorem secp256k1_exact_b2_sym_both_p6 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs) :
    512 ≤ g ∧ ((∀ u : Fin g, isAndTypeB2Op (P.lines u).op = true) → 768 ≤ g) := by
  classical
  let M := materializeOutputsAux (by decide : 0 < 513) P 256 outs
  let Cmat : B2Circuit 513 256 := ⟨M.size, M.program, M.outputs⟩
  have hCmat_eval : ∀ xb j, Cmat.eval xb j = (outs j).eval P xb := fun xb j => M.output_eval xb j
  have hCmat : SolvesSecpExactB2 Cmat := by
    intro x; unfold solvesSecpAtB2
    have hfun : Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) =
        fun j => (outs j).eval P (encodeSecpPoint (x • Secp256k1.gen)) :=
      funext fun j => hCmat_eval _ j
    rw [hfun]; exact hP x
  have hP_nl : 256 ≤ P.nonlinearGateCount := by
    have h := secp256k1_exact_b2_nonlinear_ge_256 Cmat hCmat
    unfold B2Circuit.nonlinearGateCount at h
    dsimp only [Cmat] at h
    rw [materializeOutputsAux_nonlinearGateCount_eq_p6 (by decide : 0 < 513) P 256 outs] at h
    exact h
  let SN := b2SimplifyProgram inMapTrue0P6 P
  let e : ℕ := SN.eliminated.card
  have hsz_eq : SN.size + e = g :=
    b2SimplifyProgramOv_size_add_eliminated inMapTrue0P6 (fun _ => none) P
  have hnl_SN : 256 ≤ SN.program.nonlinearGateCount + e := by
    have h1 := b2SimplifyProgramOv_nonlinear_add_eliminated inMapTrue0P6 (fun _ => none) P
    have h2 : (P.nonlinearGates ∩ SN.eliminated).card ≤ e :=
      Finset.card_le_card Finset.inter_subset_right
    change SN.program.nonlinearGateCount + (P.nonlinearGates ∩ SN.eliminated).card = P.nonlinearGateCount at h1
    omega
  have hnorm : ∀ u : Fin SN.size,
      (SN.program.lines u).left ≠ (SN.program.lines u).right ∧
      isEssentialB2Op (SN.program.lines u).op = true :=
    b2SimplifyProgramOv_normalized inMapTrue0P6 (fun _ => none) P
  have hno0 := b2SimplifyProgramOv_no_input0_aux_p6 (fun _ => none) P
  have hsound_nz : ∀ (xb : Fin 513 → Bool), xb ⟨0, by decide⟩ = true → ∀ j : Fin 256,
      (symEnvP6 SN.env (outs j)).eval SN.program xb = Cmat.eval xb j := by
    intro xb hxb0 j
    rw [hCmat_eval xb j]
    refine symEnvP6_eval P SN.program SN.env xb (fun w => ?_) (outs j)
    have h := b2SimplifyProgramOv_sound inMapTrue0P6 (fun _ => none) P xb (fun _ _ h => by cases h) w
    have hmap : (fun i => (inMapTrue0P6 i).eval .empty xb) = xb := by
      funext i; unfold inMapTrue0P6
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
        subst hi'; simpa [B2SymWire.eval] using hxb0.symm
      · simp [hi, B2SymWire.eval, B2Program.trace]
    rw [hmap] at h; exact h
  have hsound_x : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      (symEnvP6 SN.env (outs j)).eval SN.program (encodeSecpPoint (x • Secp256k1.gen)) =
        Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j :=
    fun x hx j => hsound_nz _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) j
  have hout_gate : ∀ j : Fin 256, ∃ (neg : Bool) (u : Fin SN.size),
      symEnvP6 SN.env (outs j) = .wire neg (.gate u) := by
    intro j
    cases h : symEnvP6 SN.env (outs j) with
    | const c =>
        exfalso
        apply secp256k1_exact_b2_no_affine_output Cmat hCmat j (b2z c) (fun _ => 0)
        intro x hx
        have hs := hsound_x x hx j
        rw [h, B2SymWire.eval] at hs
        rw [← hs]; simp
    | wire neg w =>
        cases w with
        | gate u => exact ⟨neg, u, rfl⟩
        | input a =>
            exfalso
            apply secp256k1_exact_b2_no_affine_output Cmat hCmat j (b2z neg) (fun i => if i = a then 1 else 0)
            intro x hx
            have hs := hsound_x x hx j
            rw [h, B2SymWire.eval, B2Program.trace_input] at hs
            rw [← hs]
            have hbx : b2z (xor neg (encodeSecpPoint (x • Secp256k1.gen) a)) =
                b2z neg + b2z (encodeSecpPoint (x • Secp256k1.gen) a) := by
              cases neg <;> cases encodeSecpPoint (x • Secp256k1.gen) a <;> decide
            rw [hbx]; simp
  choose neg gOut hgOut using hout_gate
  have htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (Cmat.eval (encodeSecpPoint (x • Secp256k1.gen)) j) := by
    intro x hx j
    have h := hsound_x x hx j
    rw [hgOut j, B2SymWire.eval] at h
    exact (bool_xor_eq_iff (neg j) _ _).mp h
  have hginj : Function.Injective gOut := by
    intro j₁ j₂ heq
    by_contra hne
    obtain ⟨k, hlo, hhi, h1, h2⟩ :=
      secp256k1_exact_all4_output_pair_p6 j₁ j₂ hne false (!(xor (neg j₁) (neg j₂)))
    have hne0 := zmod_ne_zero_of_unique_range_p6 hlo hhi
    have ht1 := htrace_out (k : ZMod Secp256k1.n) hne0 j₁
    have ht2 := htrace_out (k : ZMod Secp256k1.n) hne0 j₂
    rw [heq] at ht1
    have h3 := ht1.symm.trans ht2
    rw [exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₁,
        exact_b2_eval_at_unique_p6 Cmat hCmat hlo hhi j₂, h1, h2] at h3
    cases hn1 : neg j₁ <;> cases hn2 : neg j₂ <;> simp [hn1, hn2] at h3
  let O : Finset (Fin SN.size) := Finset.univ.image gOut
  have hO_card : O.card = 256 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hsz256 : 256 ≤ SN.size := by
    have := Finset.card_le_univ O; rw [hO_card, Fintype.card_fin] at this; exact this
  let I : Finset (Fin SN.size) := Finset.univ \ O
  have hI_card : I.card = SN.size - 256 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hO_card]
  obtain ⟨h256, h512⟩ :=
    b2_exact_simplified_core_p6 Cmat hCmat SN.program e neg gOut hO_card hnl_SN hnorm hno0.2 htrace_out
  have hI_eq : (Finset.univ \ Finset.image gOut Finset.univ).card = SN.size - 256 := hI_card
  constructor
  · omega
  · intro hall
    have hallSN : ∀ u : Fin SN.size, isAndTypeB2Op (SN.program.lines u).op = true :=
      b2SimplifyProgramOv_allAndType inMapTrue0P6 (fun _ => none) P hall
    have hI512 := h512 hallSN
    omega

/-! ### 1c. Headline `512` Full-`B_2` & `768` `U_2`-Binary Breakthrough Theorems -/

/-- **MONSTER FULL-`B_2` BREAKTHROUGH (`512 ≤ g`, `+63` Gates Past Push #5's `449`, Breaking `2n`!):**
Every full-16-gate `B2Program 513 g` with symbolic outputs solving Bitcoin's exact 256-bit
`secp256k1` ECDLP has **at least `512` gates**! -/
theorem secp256k1_exact_b2_sym_size_ge_512 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs) :
    512 ≤ g :=
  (secp256k1_exact_b2_sym_both_p6 P outs hP).1

/-- **MONSTER FULL-`B_2` CIRCUIT BREAKTHROUGH (`512 ≤ C.size`, Breaking the `2n` Barrier!):**
Every unrestricted full-16-gate `B2Circuit 513 256` (unit-cost `XOR`/`XNOR`, arbitrary depth)
solving Bitcoin's exact 256-bit `secp256k1` ECDLP has **at least `512` gates**! -/
theorem secp256k1_exact_b2_size_ge_512 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    512 ≤ C.size :=
  secp256k1_exact_b2_sym_size_ge_512 C.program (fun j => .wire false (C.outputs j)) fun x => by
    have hx := hC x
    unfold solvesSecpAtB2 B2Circuit.eval at hx
    have hfun : (fun j => (B2SymWire.wire false (C.outputs j)).eval C.program
        (encodeSecpPoint (x • Secp256k1.gen))) =
        fun j => C.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs j) := by
      funext j; simp [B2SymWire.eval]
    rw [hfun]; exact hx

/-- **MONSTER ALL-AND-TYPE SYMBOLIC BREAKTHROUGH (`768 ≤ g`, Breaking the `3n` Barrier!):** -/
theorem secp256k1_exact_b2_sym_allAnd_size_ge_768 {g : ℕ} (P : B2Program 513 g)
    (outs : Fin 256 → B2SymWire 513 g) (hP : SolvesSecpExactB2Sym P outs)
    (hall : ∀ u : Fin g, isAndTypeB2Op (P.lines u).op = true) :
    768 ≤ g :=
  (secp256k1_exact_b2_sym_both_p6 P outs hP).2 hall

/-- **ZERO-LINEAR `B_2` BREAKTHROUGH (`768 ≤ C.size`):**
Every `B2Circuit 513 256` with `C.linearGateCount = 0` solving exact 256-bit `secp256k1` ECDLP
has **at least `768` gates**! -/
theorem secp256k1_exact_b2_noLinear_size_ge_768 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (hlin0 : C.linearGateCount = 0) :
    768 ≤ C.size := by
  let S := b2SimplifyProgram (idSymInMap 513) C.program
  have hS_le : S.size ≤ C.size := by
    have h := b2SimplifyProgramOv_size_add_eliminated (idSymInMap 513) (fun _ => none) C.program
    change S.size + S.eliminated.card = C.size at h; omega
  have hS_norm := b2SimplifyProgramOv_normalized (idSymInMap 513) (fun _ => none) C.program
  have hS_lin0 : S.program.linearGateCount = 0 := by
    have h := b2SimplifyProgramOv_linear_add_eliminated (idSymInMap 513) (fun _ => none) C.program
    change S.program.linearGateCount + (C.program.linearGates ∩ S.eliminated).card = C.linearGateCount at h
    omega
  have hS_allAnd : ∀ u : Fin S.size, isAndTypeB2Op (S.program.lines u).op = true := by
    intro u
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hS_norm u).2 with hlin | hand
    · exfalso
      have hmem : u ∈ S.program.linearGates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin⟩
      have hpos : 0 < S.program.linearGateCount := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    · exact hand
  have hS_sym : SolvesSecpExactB2Sym S.program (fun j => S.env (C.outputs j)) := by
    intro x
    have hx := hC x
    unfold solvesSecpAtB2 at hx
    have hfun : (fun j => (S.env (C.outputs j)).eval S.program (encodeSecpPoint (x • Secp256k1.gen))) =
        C.eval (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext j
      have hs := b2SimplifyProgramOv_sound (idSymInMap 513) (fun _ => none) C.program
        (encodeSecpPoint (x • Secp256k1.gen)) (fun _ _ h => by cases h) (C.outputs j)
      have hin : (fun i => (idSymInMap 513 i).eval .empty (encodeSecpPoint (x • Secp256k1.gen))) =
          encodeSecpPoint (x • Secp256k1.gen) := by
        funext i; simp [idSymInMap, B2SymWire.eval]
      rw [hin] at hs; exact hs
    rw [hfun]; exact hx
  exact le_trans (secp256k1_exact_b2_sym_allAnd_size_ge_768 S.program _ hS_sym hS_allAnd) hS_le

/-- **MONSTER `U_2` BINARY-GATE BREAKTHROUGH (`768 ≤ binaryGateCount C`, `+319` Gates Past Push #5's `449`!):**
Every unrestricted `Cslib` De Morgan `BoolCircuit 513 256` solving Bitcoin's concrete 256-bit
`secp256k1` ECDLP has **at least `768` binary (`AND`/`OR`) gates alone** — breaking the `3n` barrier! -/
theorem secp256k1_exact_u2_binaryGateCount_ge_768 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    768 ≤ binaryGateCount C := by
  let acc := boolProgramToB2Acc C.program
  have hsym : SolvesSecpExactB2Sym acc.program (fun j => acc.env (C.outputs j)) := by
    intro x
    have hx := hC x
    unfold solvesSecpAt at hx
    have hfun : (fun j => (acc.env (C.outputs j)).eval acc.program (encodeSecpPoint (x • Secp256k1.gen))) =
        evalBool C (encodeSecpPoint (x • Secp256k1.gen)) := by
      funext j
      exact boolProgramToB2Acc_sound C.program (encodeSecpPoint (x • Secp256k1.gen)) (C.outputs j)
    rw [hfun]; exact hx
  have hall := boolProgramToB2Acc_allAndType C.program
  have h768 := secp256k1_exact_b2_sym_allAnd_size_ge_768 acc.program (fun j => acc.env (C.outputs j)) hsym hall
  exact le_trans h768 (boolProgramToB2Acc_size_le C.program)

/-! ### 1d. Unconditional `1 ≤ notGateCount C` & `769 ≤ C.size` via `y = 48`, GLV Conjugates & Exact 2D GLV Lattice -/

private def x48P6 : ℕ := 0xdea65c9e6afe092a7b1a289ea0f8eb3f867cd01c80d0482bc4526a14b68eb6d0

private theorem zmod_eq_of_mod_eq_p6 {a b : ℕ} (h : a % Secp256k1.p = b % Secp256k1.p) :
    (a : ZMod Secp256k1.p) = (b : ZMod Secp256k1.p) := by
  rw [← ZMod.natCast_mod a Secp256k1.p, ← ZMod.natCast_mod b Secp256k1.p, h]

private theorem zmod_ne_zero_of_mod_ne_zero_p6 {a : ℕ} (h : a % Secp256k1.p ≠ 0) :
    (a : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a Secp256k1.p).mp h0))

private theorem beta_cube_p6 : (Secp256k1.beta : ZMod Secp256k1.p) ^ 3 = 1 := by
  have hm : (Secp256k1.beta ^ 3) % Secp256k1.p = 1 % Secp256k1.p := by decide
  simpa only [Nat.cast_pow, Nat.cast_one] using zmod_eq_of_mod_eq_p6 hm

private theorem beta_ne_zero_p6 : (Secp256k1.beta : ZMod Secp256k1.p) ≠ 0 :=
  zmod_ne_zero_of_mod_ne_zero_p6 (by decide)

private theorem two_ne_zero_p6 : (2 : ZMod Secp256k1.p) ≠ 0 :=
  zmod_ne_zero_of_mod_ne_zero_p6 (by decide)

private theorem affCurve_a₁_p6 : affCurve.a₁ = 0 := rfl
private theorem affCurve_a₂_p6 : affCurve.a₂ = 0 := rfl
private theorem affCurve_a₃_p6 : affCurve.a₃ = 0 := rfl
private theorem affCurve_a₄_p6 : affCurve.a₄ = 0 := rfl
private theorem affCurve_a₆_p6 : affCurve.a₆ = 7 := rfl

private theorem affCurve_negY_p6 (x y : ZMod Secp256k1.p) : affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, affCurve_a₁_p6, affCurve_a₃_p6]; ring

private theorem affCurve_addX_p6 (x₁ x₂ ℓ : ZMod Secp256k1.p) :
    affCurve.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, affCurve_a₁_p6, affCurve_a₂_p6]; ring

private theorem affCurve_addY_p6 (x₁ x₂ y₁ ℓ : ZMod Secp256k1.p) :
    affCurve.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, affCurve_negY_p6, affCurve_addX_p6]

/-- **Cofactor-1 Subgroup Membership:** Every point `P : affCurve.Point` on `secp256k1` lies in
`AddSubgroup.zmultiples Secp256k1.G` (via `RhoFloor.HasseProof.secp256k1_subgroup_eq_top`). -/
theorem mem_subgroup_of_n_nsmul_eq_zero (P : affCurve.Point) (_hnP : Secp256k1.n • P = 0) :
    P ∈ AddSubgroup.zmultiples Secp256k1.G := by
  rw [RhoFloor.HasseProof.secp256k1_subgroup_eq_top]
  trivial

/-- The GLV endomorphism `φ(x, y) = (β·x, y)` on `affCurve.Point`. -/
theorem glv_nonsingular_p6 {x y : ZMod Secp256k1.p} (h : affCurve.Nonsingular x y) :
    affCurve.Nonsingular ((Secp256k1.beta : ZMod Secp256k1.p) * x) y := by
  refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp ?_
  have heq := h.1
  rw [WeierstrassCurve.Affine.equation_iff, affCurve_a₁_p6, affCurve_a₂_p6, affCurve_a₃_p6,
    affCurve_a₄_p6, affCurve_a₆_p6] at heq ⊢
  simp only [zero_mul, add_zero] at heq ⊢
  rw [mul_pow, beta_cube_p6, one_mul]
  exact heq

def glvEndoFn : affCurve.Point → affCurve.Point
  | .zero => .zero
  | .some x y h => .some ((Secp256k1.beta : ZMod Secp256k1.p) * x) y (glv_nonsingular_p6 h)

private theorem glvEndoFn_add (P Q : affCurve.Point) :
    glvEndoFn (P + Q) = glvEndoFn P + glvEndoFn Q := by
  cases P with
  | zero =>
      change glvEndoFn (0 + Q) = 0 + glvEndoFn Q
      rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
          change glvEndoFn (.some x₁ y₁ h₁ + 0) = glvEndoFn (.some x₁ y₁ h₁) + 0
          rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
          dsimp only [glvEndoFn]
          by_cases hx : x₁ = x₂
          · have hbx : (Secp256k1.beta : ZMod Secp256k1.p) * x₁ =
                (Secp256k1.beta : ZMod Secp256k1.p) * x₂ := congrArg _ hx
            by_cases hy : y₁ = affCurve.negY x₂ y₂
            · have hy' : y₁ = affCurve.negY ((Secp256k1.beta : ZMod Secp256k1.p) * x₂) y₂ := by
                rw [affCurve_negY_p6] at hy ⊢; exact hy
              rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy,
                  WeierstrassCurve.Affine.Point.add_of_Y_eq hbx hy']
              rfl
            · have hy' : y₁ ≠ affCurve.negY ((Secp256k1.beta : ZMod Secp256k1.p) * x₂) y₂ := by
                rw [affCurve_negY_p6] at hy ⊢; exact hy
              subst hx
              have hy_eq : y₁ = y₂ := by
                rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with h | h
                · exact h
                · exact absurd h hy
              subst hy_eq
              have h2y_ne : (2 : ZMod Secp256k1.p) * y₁ ≠ 0 := by
                intro h0
                rw [affCurve_negY_p6] at hy
                rcases mul_eq_zero.mp h0 with h2 | hy0
                · exact two_ne_zero_p6 h2
                · apply hy; rw [hy0, neg_zero]
              rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy (h₁ := h₁) (h₂ := h₂),
                  WeierstrassCurve.Affine.Point.add_of_Y_ne hy' (h₁ := glv_nonsingular_p6 h₁) (h₂ := glv_nonsingular_p6 h₂)]
              dsimp only [glvEndoFn]
              have hsl : affCurve.slope x₁ x₁ y₁ y₁ = 3 * x₁ ^ 2 / (2 * y₁) := by
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, affCurve_negY_p6,
                  affCurve_a₁_p6, affCurve_a₂_p6, affCurve_a₄_p6]; congr 1 <;> ring
              have hsl' : affCurve.slope ((Secp256k1.beta : ZMod Secp256k1.p) * x₁)
                  ((Secp256k1.beta : ZMod Secp256k1.p) * x₁) y₁ y₁ =
                  (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * affCurve.slope x₁ x₁ y₁ y₁ := by
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy', affCurve_negY_p6,
                  affCurve_a₁_p6, affCurve_a₂_p6, affCurve_a₄_p6, hsl]
                generalize (Secp256k1.beta : ZMod Secp256k1.p) = β
                field_simp [h2y_ne]; ring
              congr 1
              · rw [affCurve_addX_p6, affCurve_addX_p6, hsl']
                have hβ3 := beta_cube_p6
                generalize (Secp256k1.beta : ZMod Secp256k1.p) = β at hβ3 ⊢
                generalize affCurve.slope x₁ x₁ y₁ y₁ = s
                linear_combination -β * s ^ 2 * hβ3
              · rw [affCurve_addY_p6, affCurve_addY_p6, hsl']
                have hβ3 := beta_cube_p6
                generalize (Secp256k1.beta : ZMod Secp256k1.p) = β at hβ3 ⊢
                generalize affCurve.slope x₁ x₁ y₁ y₁ = s
                linear_combination (s ^ 3 * β ^ 3 + s ^ 3 - 3 * x₁ * s) * hβ3
          · have hbx : (Secp256k1.beta : ZMod Secp256k1.p) * x₁ ≠
                (Secp256k1.beta : ZMod Secp256k1.p) * x₂ := fun h => hx (mul_left_cancel₀ beta_ne_zero_p6 h)
            rw [WeierstrassCurve.Affine.Point.add_some (fun h => hx h.1) (h₁ := h₁) (h₂ := h₂),
                WeierstrassCurve.Affine.Point.add_some (fun h => hbx h.1) (h₁ := glv_nonsingular_p6 h₁) (h₂ := glv_nonsingular_p6 h₂)]
            dsimp only [glvEndoFn]
            have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
            have hbxsub : (Secp256k1.beta : ZMod Secp256k1.p) * x₁ - (Secp256k1.beta : ZMod Secp256k1.p) * x₂ ≠ 0 :=
              sub_ne_zero.mpr hbx
            have hsl : affCurve.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
              WeierstrassCurve.Affine.slope_of_X_ne hx
            have hsl' : affCurve.slope ((Secp256k1.beta : ZMod Secp256k1.p) * x₁)
                ((Secp256k1.beta : ZMod Secp256k1.p) * x₂) y₁ y₂ =
                (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 * affCurve.slope x₁ x₂ y₁ y₂ := by
              rw [WeierstrassCurve.Affine.slope_of_X_ne hbx, hsl]
              have hβ3 := beta_cube_p6
              have hβinv : (Secp256k1.beta : ZMod Secp256k1.p)⁻¹ = (Secp256k1.beta : ZMod Secp256k1.p) ^ 2 :=
                inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hβ3)
              rw [← mul_sub, div_mul_eq_div_div_swap, div_eq_mul_inv ((y₁ - y₂) / (x₁ - x₂)), hβinv]
              exact mul_comm _ _
            congr 1
            · rw [affCurve_addX_p6, affCurve_addX_p6, hsl']
              have hβ3 := beta_cube_p6
              generalize (Secp256k1.beta : ZMod Secp256k1.p) = β at hβ3 ⊢
              generalize affCurve.slope x₁ x₂ y₁ y₂ = s
              linear_combination -β * s ^ 2 * hβ3
            · rw [affCurve_addY_p6, affCurve_addY_p6, hsl']
              have hβ3 := beta_cube_p6
              generalize (Secp256k1.beta : ZMod Secp256k1.p) = β at hβ3 ⊢
              generalize affCurve.slope x₁ x₂ y₁ y₂ = s
              linear_combination (s ^ 3 * β ^ 3 + s ^ 3 - (2 * x₁ + x₂) * s) * hβ3

private def glvEndoHom : affCurve.Point →+ affCurve.Point where
  toFun := glvEndoFn
  map_zero' := rfl
  map_add' := glvEndoFn_add

/-- **GLV Endomorphism Identity on the Entire Prime-Order Subgroup `⟨G⟩`:**
For every `k : ZMod n`, `glvEndoFn ((k • gen).1) = ((lam * k) • gen).1`! -/
theorem glv_endomorphism_subgroup (k : ZMod Secp256k1.n) :
    glvEndoFn ((k • Secp256k1.gen).1) = (((Secp256k1.lam : ZMod Secp256k1.n) * k) • Secp256k1.gen).1 := by
  have hG : glvEndoHom G = glvG := by
    change glvEndoFn (.some (Gx : ZMod Secp256k1.p) (Gy : ZMod Secp256k1.p) G_nonsingular) = glvG
    dsimp only [glvEndoFn, glvG]
    congr 1
  change glvEndoHom (k.val • G) = ((Secp256k1.lam : ZMod Secp256k1.n) * k).val • G
  rw [map_nsmul, hG, ← glv_on_G, ← mul_nsmul', mul_comm]
  have hmod : (Secp256k1.lam * k.val) % Secp256k1.n = ((Secp256k1.lam : ZMod Secp256k1.n) * k).val := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  conv_lhs => rw [← Nat.div_add_mod (Secp256k1.lam * k.val) Secp256k1.n]
  rw [add_nsmul, mul_nsmul, n_nsmul_G, nsmul_zero, zero_add, hmod]

private theorem P48_equation : affCurve.Equation (x48P6 : ZMod Secp256k1.p) (48 : ZMod Secp256k1.p) := by
  rw [WeierstrassCurve.Affine.equation_iff, affCurve_a₁_p6, affCurve_a₂_p6, affCurve_a₃_p6,
    affCurve_a₄_p6, affCurve_a₆_p6]
  simp only [zero_mul, add_zero]
  have h : (48 ^ 2) % Secp256k1.p = (x48P6 ^ 3 + 7) % Secp256k1.p := by decide
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using zmod_eq_of_mod_eq_p6 h

private theorem P48_nonsingular : affCurve.Nonsingular (x48P6 : ZMod Secp256k1.p) (48 : ZMod Secp256k1.p) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp P48_equation

private def P48 : affCurve.Point := .some (x48P6 : ZMod Secp256k1.p) (48 : ZMod Secp256k1.p) P48_nonsingular

private theorem P48_mem_subgroup : P48 ∈ AddSubgroup.zmultiples Secp256k1.G := by
  rw [RhoFloor.HasseProof.secp256k1_subgroup_eq_top]
  trivial

private theorem bitLe_48_p_sub_48 :
    ∀ j : Fin 256, (48 : ℕ).testBit j.val ≤ (Secp256k1.p - 48).testBit j.val := by
  decide

private theorem encodeSecpPoint_le_neg_of_y48 {k : ZMod Secp256k1.n}
    {x : ZMod Secp256k1.p} {hns : affCurve.Nonsingular x (48 : ZMod Secp256k1.p)}
    (hpt : (k • Secp256k1.gen).1 = .some x (48 : ZMod Secp256k1.p) hns) :
    ∀ i : Fin 513,
      encodeSecpPoint (k • Secp256k1.gen) i ≤ encodeSecpPoint ((-k) • Secp256k1.gen) i := by
  have hns_neg : affCurve.Nonsingular x (-(48 : ZMod Secp256k1.p)) := by
    refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp ?_
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff, affCurve_a₁_p6, affCurve_a₂_p6, affCurve_a₃_p6,
      affCurve_a₄_p6, affCurve_a₆_p6] at heq ⊢
    simp only [zero_mul, add_zero, neg_sq] at heq ⊢
    exact heq
  have hneg_pt : ((-k) • Secp256k1.gen).1 =
      .some x (-(48 : ZMod Secp256k1.p)) hns_neg := by
    have h1 : ((-k) • Secp256k1.gen).1 = -(k • Secp256k1.gen).1 := by
      rw [neg_smul]; rfl
    rw [h1, hpt]
    change WeierstrassCurve.Affine.Point.some x (affCurve.negY x 48) _ = _
    simp only [WeierstrassCurve.Affine.Point.some.injEq, true_and]
    exact affCurve_negY_p6 x 48
  have hy1 : (48 : ZMod Secp256k1.p).val = 48 := ZMod.val_natCast_of_lt (by decide)
  have hy2 : (-(48 : ZMod Secp256k1.p)).val = Secp256k1.p - 48 := by
    have hne : (48 : ZMod Secp256k1.p) ≠ 0 := zmod_ne_zero_of_mod_ne_zero_p6 (by decide)
    rw [ZMod.neg_val]; simp [hne, hy1]
  intro i
  unfold encodeSecpPoint
  rw [hpt, hneg_pt]
  unfold encodeAffinePoint
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases hle : i.val ≤ 256
    · simp [h0, hle]
    · simp only [h0, hle, ↓reduceIte, hy1, hy2]
      exact bitLe_48_p_sub_48 ⟨i.val - 1 - 256, by omega⟩

/-- Bitwise ordering on `ℕ`: `a ≤_bit b` iff every bit `j < 256` satisfies `a.testBit j ≤ b.testBit j`. -/
private def BitLe256 (a b : ℕ) : Prop :=
  ∀ j : Fin 256, a.testBit j.val ≤ b.testBit j.val

private theorem BitLe256.le {a b : ℕ} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : BitLe256 a b) :
    a ≤ b := by
  have hda : decodeNat (encodeNat 256 a) = a := decodeNat_encodeNat 256 a ha
  have hdb : decodeNat (encodeNat 256 b) = b := decodeNat_encodeNat 256 b hb
  rw [← hda, ← hdb]
  unfold decodeNat encodeNat
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := h j
  cases ha' : a.testBit j.val <;> cases hb' : b.testBit j.val <;> simp [ha', hb', Bool.le_iff_imp] at hj ⊢

private theorem BitLe256.not_self_add_of_even_check {k : ℕ}
    (hk_pos : 0 < k) (hk_lt : k < Secp256k1.n)
    (h : BitLe256 k (Secp256k1.n - k)) :
    k % 2 = 0 ∧ 2 * k ≤ Secp256k1.n := by
  have hlt256 : Secp256k1.n < 2 ^ 256 := Secp256k1.n_bit_bounds.2
  have hle : k ≤ Secp256k1.n - k := h.le (by omega) (by omega)
  have h0 := h ⟨0, by decide⟩
  simp only [Nat.testBit_zero] at h0
  have hn_odd : Secp256k1.n % 2 = 1 := by decide
  have heven : k % 2 = 0 := by
    by_contra hodd
    have hk1 : k % 2 = 1 := by omega
    have hsub0 : (Secp256k1.n - k) % 2 = 0 := by omega
    simp [hk1, hsub0, Bool.le_iff_imp] at h0
  exact ⟨heven, by omega⟩

/-- **Exact 2D GLV Lattice Classification in `(0, 2^256 - n)²`:**
The ONLY integer pairs `0 < m₁, m₂ < 2^256 - n` satisfying `m₂ ≡ lam * m₁ (mod n)` are the two
basis combinations `(1, 0)` and `(1, 1)`! -/
private theorem glv_small_pair_cases {m₁ m₂ : ℕ}
    (hm1_pos : 0 < m₁) (hm1_lt : m₁ < 2 ^ 256 - Secp256k1.n)
    (hm2_pos : 0 < m₂) (hm2_lt : m₂ < 2 ^ 256 - Secp256k1.n)
    (hmod : (m₂ : ZMod Secp256k1.n) = (Secp256k1.lam : ZMod Secp256k1.n) * (m₁ : ZMod Secp256k1.n)) :
    (m₁ = 0xe4437ed6010e88286f547fa90abfe4c3 ∧ m₂ = 0x3086d221a7d46bcde86c90e49284eb15) ∨
    (m₁ = 0xb3bcacb4593a1c5a86e7eec4783af9ae ∧ m₂ = 0x14551231950b75fc4402da1722fc9baed) := by
  let a1 : ℤ := (0xe4437ed6010e88286f547fa90abfe4c3 : ℕ)
  let b1 : ℤ := (0x3086d221a7d46bcde86c90e49284eb15 : ℕ)
  let a2 : ℤ := -((0x3086d221a7d46bcde86c90e49284eb15 : ℕ) : ℤ)
  let b2 : ℤ := (0x114ca50f7a8e2f3f657c1108d9d44cfd8 : ℕ)
  let N : ℤ := (Secp256k1.n : ℤ)
  have hdet : a1 * b2 - a2 * b1 = N := by decide
  have hcon1 : ((b2 * (m₁ : ℤ) - a2 * (m₂ : ℤ) : ℤ) : ZMod Secp256k1.n) = 0 := by
    have h0 : ((b2 - a2 * (Secp256k1.lam : ℤ) : ℤ) : ZMod Secp256k1.n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ Secp256k1.n).mpr (by decide)
    push_cast at h0 ⊢
    rw [hmod]
    linear_combination (m₁ : ZMod Secp256k1.n) * h0
  have hcon2 : ((-b1 * (m₁ : ℤ) + a1 * (m₂ : ℤ) : ℤ) : ZMod Secp256k1.n) = 0 := by
    have h0 : ((-b1 + a1 * (Secp256k1.lam : ℤ) : ℤ) : ZMod Secp256k1.n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ Secp256k1.n).mpr (by decide)
    push_cast at h0 ⊢
    rw [hmod]
    linear_combination (m₁ : ZMod Secp256k1.n) * h0
  obtain ⟨c1, hc1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Secp256k1.n).mp hcon1
  obtain ⟨c2, hc2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Secp256k1.n).mp hcon2
  have hm1_eq : (m₁ : ℤ) = c1 * a1 + c2 * a2 := by
    have hN : N ≠ 0 := by decide
    apply mul_left_cancel₀ hN
    linear_combination a1 * hc1 + a2 * hc2 - (m₁ : ℤ) * hdet
  have hm2_eq : (m₂ : ℤ) = c1 * b1 + c2 * b2 := by
    have hN : N ≠ 0 := by decide
    apply mul_left_cancel₀ hN
    linear_combination b1 * hc1 + b2 * hc2 - (m₂ : ℤ) * hdet
  -- Exact linear bounds on `c1` and `c2`: `c1 = 1` and `c2 ∈ {0, 1}` (avoiding 256-bit `omega`!)
  let D : ℤ := 0x14551231950b75fc4402da1732fc9bebf
  have hD_val : ((2 ^ 256 - Secp256k1.n : ℕ) : ℤ) = D := by decide
  have hm1_pos_z : (0 : ℤ) < (m₁ : ℤ) := by exact_mod_cast hm1_pos
  have hm2_pos_z : (0 : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm2_pos
  have hm1_lt_z : (m₁ : ℤ) < D := by rw [← hD_val]; exact_mod_cast hm1_lt
  have hm2_lt_z : (m₂ : ℤ) < D := by rw [← hD_val]; exact_mod_cast hm2_lt
  have hc1_eq : c1 = 1 := by
    have h1 : N * c1 = b2 * (m₁ : ℤ) - a2 * (m₂ : ℤ) := hc1.symm
    have hN_pos : 0 < N := by decide
    have hb2_pos : 0 < b2 := by decide
    have ha2_neg : 0 < -a2 := by decide
    have hlow : 0 < N * c1 := by
      rw [h1]
      have p1 : 0 < b2 * (m₁ : ℤ) := mul_pos hb2_pos hm1_pos_z
      have p2 : 0 < (-a2) * (m₂ : ℤ) := mul_pos ha2_neg hm2_pos_z
      linarith
    have hhi : N * c1 < N * 2 := by
      rw [h1]
      have u1 : b2 * (m₁ : ℤ) < b2 * D := mul_lt_mul_of_pos_left hm1_lt_z hb2_pos
      have u2 : (-a2) * (m₂ : ℤ) < (-a2) * D := mul_lt_mul_of_pos_left hm2_lt_z ha2_neg
      have u3 : b2 * D + (-a2) * D ≤ N * 2 := by decide
      linarith
    have hc1_pos : 0 < c1 := by nlinarith
    have hc1_lt2 : c1 < 2 := by nlinarith
    omega
  have hc2_cases : c2 = 0 ∨ c2 = 1 := by
    have h2 : N * c2 = -b1 * (m₁ : ℤ) + a1 * (m₂ : ℤ) := hc2.symm
    have hN_pos : 0 < N := by decide
    have hb1_pos : 0 < b1 := by decide
    have ha1_pos : 0 < a1 := by decide
    have hlow : N * (-1) < N * c2 := by
      rw [h2]
      have l1 : b1 * (m₁ : ℤ) < b1 * D := mul_lt_mul_of_pos_left hm1_lt_z hb1_pos
      have l2 : 0 < a1 * (m₂ : ℤ) := mul_pos ha1_pos hm2_pos_z
      have l3 : b1 * D ≤ N := by decide
      linarith
    have hhi : N * c2 < N * 2 := by
      rw [h2]
      have u1 : 0 < b1 * (m₁ : ℤ) := mul_pos hb1_pos hm1_pos_z
      have u2 : a1 * (m₂ : ℤ) < a1 * D := mul_lt_mul_of_pos_left hm2_lt_z ha1_pos
      have u3 : a1 * D ≤ N * 2 := by decide
      linarith
    have hc2_gt : -1 < c2 := by nlinarith
    have hc2_lt2 : c2 < 2 := by nlinarith
    omega
  rcases hc2_cases with rfl | rfl
  · left
    have hm1v : m₁ = 0xe4437ed6010e88286f547fa90abfe4c3 := by
      rw [hc1_eq] at hm1_eq
      have hz : (m₁ : ℤ) = (0xe4437ed6010e88286f547fa90abfe4c3 : ℕ) := by
        simpa [a1, a2] using hm1_eq
      exact_mod_cast hz
    have hm2v : m₂ = 0x3086d221a7d46bcde86c90e49284eb15 := by
      rw [hc1_eq] at hm2_eq
      have hz : (m₂ : ℤ) = (0x3086d221a7d46bcde86c90e49284eb15 : ℕ) := by
        simpa [b1, b2] using hm2_eq
      exact_mod_cast hz
    exact ⟨hm1v, hm2v⟩
  · right
    have hm1v : m₁ = 0xb3bcacb4593a1c5a86e7eec4783af9ae := by
      rw [hc1_eq] at hm1_eq
      have hz : (m₁ : ℤ) = (0xb3bcacb4593a1c5a86e7eec4783af9ae : ℕ) := by
        have hsub : a1 + a2 = (0xb3bcacb4593a1c5a86e7eec4783af9ae : ℕ) := by decide
        simpa [one_mul, hsub] using hm1_eq
      exact_mod_cast hz
    have hm2v : m₂ = 0x14551231950b75fc4402da1722fc9baed := by
      rw [hc1_eq] at hm2_eq
      have hz : (m₂ : ℤ) = (0x14551231950b75fc4402da1722fc9baed : ℕ) := by
        have hadd : b1 + b2 = (0x14551231950b75fc4402da1722fc9baed : ℕ) := by decide
        simpa [one_mul, hadd] using hm2_eq
      exact_mod_cast hz
    exact ⟨hm1v, hm2v⟩

private theorem glv_no_small_bitLe_pair {m₁ m₂ : ℕ}
    (hm1_pos : 0 < m₁) (hm1_lt : m₁ < 2 ^ 256 - Secp256k1.n)
    (hm2_pos : 0 < m₂) (hm2_lt : m₂ < 2 ^ 256 - Secp256k1.n)
    (hmod : (m₂ : ZMod Secp256k1.n) = (Secp256k1.lam : ZMod Secp256k1.n) * (m₁ : ZMod Secp256k1.n))
    (hbit1 : BitLe256 (Secp256k1.n - m₁) (Secp256k1.n + m₁)) :
    False := by
  rcases glv_small_pair_cases hm1_pos hm1_lt hm2_pos hm2_lt hmod with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact absurd (hbit1 ⟨1, by decide⟩) (by decide)
  · exact absurd (hbit1 ⟨4, by decide⟩) (by decide)

private theorem glv_no_small_even_pair {m₁ m₂ : ℕ}
    (hm1_pos : 0 < m₁) (hm1_lt : m₁ < 2 ^ 256 - Secp256k1.n)
    (hm2_pos : 0 < m₂) (hm2_lt : m₂ < 2 ^ 256 - Secp256k1.n)
    (hmod : (m₂ : ZMod Secp256k1.n) = (Secp256k1.lam : ZMod Secp256k1.n) * (m₁ : ZMod Secp256k1.n))
    (hm2_even : m₂ % 2 = 0) :
    False := by
  rcases glv_small_pair_cases hm1_pos hm1_lt hm2_pos hm2_lt hmod with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    exact absurd hm2_even (by decide)

private theorem eval_monotone_of_no_not_p6 {m k : ℕ} (C : BoolCircuit m k)
    (hnot0 : notGateCount C = 0) (x y : Fin m → Bool) (hxy : ∀ i, x i ≤ y i) (j : Fin k) :
    evalBool C x j ≤ evalBool C y j := by
  have hdrop := program_countDrops_le_two_pow_notGateCount 0 C.program (C.outputs j) [x, y]
    hnot0 ⟨hxy, trivial⟩
  change countDrops (fun z => evalBool C z j) [x, y] + 1 ≤ 2 ^ 0 at hdrop
  unfold countDrops at hdrop
  cases hx : evalBool C x j <;> cases hy : evalBool C y j <;> simp [hx, hy] at hdrop ⊢

/-- **FIRST UNCONDITIONAL `.not`-GATE FLOOR ON EXACT 256-BIT `secp256k1` ECDLP (`1 ≤ notGateCount C`):**
Every `Cslib` De Morgan `BoolCircuit 513 256` solving exact `secp256k1` ECDLP MUST contain at least
one `.not` gate (proved via the concrete `y = 48` GLV triple and exact 2D GLV lattice reduction)! -/
theorem secp256k1_exact_u2_notGateCount_ge_1 (C : BoolCircuit 513 256)
    (hC : SolvesSecpExact C) :
    1 ≤ notGateCount C := by
  by_contra hlt
  have hnot0 : notGateCount C = 0 := by omega
  -- Lift `P48 ∈ Subgroup` to `k₁ : ZMod n` (`k₁ ≠ 0`), and form its 3 GLV conjugates `k₁, k₂, k₃`!
  obtain ⟨k₁, hk₁_eq⟩ := smul_gen_bijective.2 ⟨P48, P48_mem_subgroup⟩
  have hk₁_pt : (k₁ • Secp256k1.gen).1 = P48 := congrArg Subtype.val hk₁_eq
  have hk₁_ne : k₁ ≠ 0 := by
    intro h0; subst h0; rw [zero_smul] at hk₁_pt
    exact WeierstrassCurve.Affine.Point.some_ne_zero P48_nonsingular hk₁_pt.symm
  let lamZ : ZMod Secp256k1.n := (Secp256k1.lam : ZMod Secp256k1.n)
  let k₂ : ZMod Secp256k1.n := lamZ * k₁
  let k₃ : ZMod Secp256k1.n := lamZ * k₂
  have hlam3 : lamZ ^ 3 = 1 := by
    have hm : (Secp256k1.lam ^ 3) % Secp256k1.n = 1 % Secp256k1.n := by decide
    have hz := congrArg (fun m : ℕ => (m : ZMod Secp256k1.n)) hm
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] using hz
  have hlam_sum : 1 + lamZ + lamZ ^ 2 = 0 := by
    have hm : (1 + Secp256k1.lam + Secp256k1.lam ^ 2) % Secp256k1.n = 0 := by decide
    have hz := congrArg (fun m : ℕ => (m : ZMod Secp256k1.n)) hm
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero] using hz
  have hlam_ne : lamZ ≠ 0 := by
    intro h0; rw [h0] at hlam3; norm_num at hlam3
  have hk₂_ne : k₂ ≠ 0 := mul_ne_zero hlam_ne hk₁_ne
  have hk₃_ne : k₃ ≠ 0 := mul_ne_zero hlam_ne hk₂_ne
  have hk_sum0 : k₁ + k₂ + k₃ = 0 := by
    have : k₁ + k₂ + k₃ = (1 + lamZ + lamZ ^ 2) * k₁ := by dsimp only [k₂, k₃]; ring
    rw [this, hlam_sum, zero_mul]
  have hk₁_from_k₃ : lamZ * k₃ = k₁ := by
    have : lamZ * k₃ = lamZ ^ 3 * k₁ := by dsimp only [k₂, k₃]; ring
    rw [this, hlam3, one_mul]
  have hk₂_pt : (k₂ • Secp256k1.gen).1 =
      .some ((Secp256k1.beta : ZMod Secp256k1.p) * (x48P6 : ZMod Secp256k1.p))
        (48 : ZMod Secp256k1.p) (glv_nonsingular_p6 P48_nonsingular) := by
    have h := (glv_endomorphism_subgroup k₁).symm
    rw [hk₁_pt] at h; exact h
  have hk₃_pt : (k₃ • Secp256k1.gen).1 =
      .some ((Secp256k1.beta : ZMod Secp256k1.p) * ((Secp256k1.beta : ZMod Secp256k1.p) * (x48P6 : ZMod Secp256k1.p)))
        (48 : ZMod Secp256k1.p) (glv_nonsingular_p6 (glv_nonsingular_p6 P48_nonsingular)) := by
    have h := (glv_endomorphism_subgroup k₂).symm
    rw [hk₂_pt] at h; exact h
  -- For any `k` with `enc(k·G) ≤_bit enc(-k·G)`, monotonicity gives:
  -- EITHER (`k.val % 2 = 0 ∧ 2 * k.val ≤ n`) OR (`n - k.val < 2^256 - n ∧ BitLe256 k.val (2*n - k.val)`).
  have hcase_of_le : ∀ (k : ZMod Secp256k1.n), k ≠ 0 →
      (∀ i : Fin 513, encodeSecpPoint (k • Secp256k1.gen) i ≤ encodeSecpPoint ((-k) • Secp256k1.gen) i) →
      (k.val % 2 = 0 ∧ 2 * k.val ≤ Secp256k1.n) ∨
      (Secp256k1.n - k.val < 2 ^ 256 - Secp256k1.n ∧
       BitLe256 k.val (2 * Secp256k1.n - k.val)) := by
    intro k hk_ne hle_in
    set d := decodeNat (evalBool C (encodeSecpPoint (k • Secp256k1.gen)))
    set d' := decodeNat (evalBool C (encodeSecpPoint ((-k) • Secp256k1.gen)))
    have hd_lt : d < 2 ^ 256 := decodeNat_lt_p6 _
    have hd'_lt : d' < 2 ^ 256 := decodeNat_lt_p6 _
    have hbit_dd' : BitLe256 d d' := by
      intro j
      have h1 := eval_monotone_of_no_not_p6 C hnot0 _ _ hle_in j
      have he1 := congrFun (encodeNat_decodeNat_p6 (evalBool C (encodeSecpPoint (k • Secp256k1.gen)))) j
      have he2 := congrFun (encodeNat_decodeNat_p6 (evalBool C (encodeSecpPoint ((-k) • Secp256k1.gen)))) j
      change d.testBit j.val = _ at he1
      change d'.testBit j.val = _ at he2
      rw [he1, he2]; exact h1
    have hdd'_le : d ≤ d' := hbit_dd'.le hd_lt hd'_lt
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 => hk_ne ((ZMod.val_eq_zero k).mp h0)
    have hk_lt : k.val < Secp256k1.n := ZMod.val_lt k
    have hn_big : 2 ^ 256 < Secp256k1.n * 2 := by decide
    have hd_mod : d % Secp256k1.n = k.val := by
      have hs := congrArg ZMod.val (hC k)
      rw [ZMod.val_natCast] at hs; exact hs
    have hd'_mod : d' % Secp256k1.n = Secp256k1.n - k.val := by
      have hs := congrArg ZMod.val (hC (-k))
      rw [ZMod.val_natCast, ZMod.neg_val, ite_eq_right_iff.mpr (fun h => absurd h hk_ne)] at hs
      exact hs
    have hd_cases : d = k.val ∨ d = Secp256k1.n + k.val := by
      have hdiv : Secp256k1.n * (d / Secp256k1.n) + d % Secp256k1.n = d := Nat.div_add_mod d Secp256k1.n
      have hq : d / Secp256k1.n < 2 := Nat.div_lt_of_lt_mul (lt_trans hd_lt hn_big)
      generalize d / Secp256k1.n = q at hdiv hq
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · left; omega
      · right; omega
    have hd'_cases : d' = Secp256k1.n - k.val ∨ d' = 2 * Secp256k1.n - k.val := by
      have hdiv : Secp256k1.n * (d' / Secp256k1.n) + d' % Secp256k1.n = d' := Nat.div_add_mod d' Secp256k1.n
      have hq : d' / Secp256k1.n < 2 := Nat.div_lt_of_lt_mul (lt_trans hd'_lt hn_big)
      generalize d' / Secp256k1.n = q at hdiv hq
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · left; omega
      · right; omega
    have h3n : 2 * 2 ^ 256 < 3 * Secp256k1.n := by decide
    have hd_eq : d = k.val := by
      rcases hd_cases with h | h
      · exact h
      · exfalso
        rcases hd'_cases with h' | h' <;> omega
    rw [hd_eq] at hbit_dd' hdd'_le
    rcases hd'_cases with h' | h'
    · left; rw [h'] at hbit_dd'
      exact hbit_dd'.not_self_add_of_even_check hk_pos hk_lt
    · right; rw [h'] at hbit_dd'
      exact ⟨by omega, hbit_dd'⟩
  have hc1 := hcase_of_le k₁ hk₁_ne (encodeSecpPoint_le_neg_of_y48 hk₁_pt)
  have hc2 := hcase_of_le k₂ hk₂_ne (encodeSecpPoint_le_neg_of_y48 hk₂_pt)
  have hc3 := hcase_of_le k₃ hk₃_ne (encodeSecpPoint_le_neg_of_y48 hk₃_pt)
  have hk1_pos : 0 < k₁.val := Nat.pos_of_ne_zero fun h0 => hk₁_ne ((ZMod.val_eq_zero k₁).mp h0)
  have hk2_pos : 0 < k₂.val := Nat.pos_of_ne_zero fun h0 => hk₂_ne ((ZMod.val_eq_zero k₂).mp h0)
  have hk3_pos : 0 < k₃.val := Nat.pos_of_ne_zero fun h0 => hk₃_ne ((ZMod.val_eq_zero k₃).mp h0)
  have hk1_lt : k₁.val < Secp256k1.n := ZMod.val_lt k₁
  have hk2_lt : k₂.val < Secp256k1.n := ZMod.val_lt k₂
  have hk3_lt : k₃.val < Secp256k1.n := ZMod.val_lt k₃
  have hsum_dvd : (k₁.val + k₂.val + k₃.val) % Secp256k1.n = 0 := by
    have h0 : ((k₁.val + k₂.val + k₃.val : ℕ) : ZMod Secp256k1.n) = 0 := by
      push_cast; simp [hk_sum0]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  have hsum_cases : k₁.val + k₂.val + k₃.val = Secp256k1.n ∨
      k₁.val + k₂.val + k₃.val = 2 * Secp256k1.n := by
    have hdiv : Secp256k1.n * ((k₁.val + k₂.val + k₃.val) / Secp256k1.n) +
        (k₁.val + k₂.val + k₃.val) % Secp256k1.n = k₁.val + k₂.val + k₃.val :=
      Nat.div_add_mod (k₁.val + k₂.val + k₃.val) Secp256k1.n
    rw [hsum_dvd, add_zero] at hdiv
    have hq_lt : (k₁.val + k₂.val + k₃.val) / Secp256k1.n < 3 := Nat.div_lt_of_lt_mul (by omega)
    generalize (k₁.val + k₂.val + k₃.val) / Secp256k1.n = q at hdiv hq_lt
    have hq_pos : 0 < q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0] at hdiv; omega
    have hq12 : q = 1 ∨ q = 2 := by omega
    rcases hq12 with rfl | rfl
    · left; omega
    · right; omega
  have hn_odd : Secp256k1.n % 2 = 1 := by decide
  -- Helper to contradict any two conjugates in the large (`2n - k`) branch!
  have hkill_pair : ∀ (u v : ZMod Secp256k1.n), u ≠ 0 → v ≠ 0 → v = lamZ * u →
      Secp256k1.n - u.val < 2 ^ 256 - Secp256k1.n →
      Secp256k1.n - v.val < 2 ^ 256 - Secp256k1.n →
      BitLe256 u.val (2 * Secp256k1.n - u.val) → False := by
    intro u v hu hv hvu hmu hmv hbu
    have hu_lt : u.val < Secp256k1.n := ZMod.val_lt u
    have hv_lt : v.val < Secp256k1.n := ZMod.val_lt v
    have hmod_uv : ((Secp256k1.n - v.val : ℕ) : ZMod Secp256k1.n) =
        lamZ * ((Secp256k1.n - u.val : ℕ) : ZMod Secp256k1.n) := by
      rw [Nat.cast_sub (le_of_lt hv_lt), Nat.cast_sub (le_of_lt hu_lt),
        ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zero_sub, zero_sub,
        hvu, mul_neg]
    have hbit' : BitLe256 (Secp256k1.n - (Secp256k1.n - u.val)) (Secp256k1.n + (Secp256k1.n - u.val)) := by
      have h1 : Secp256k1.n - (Secp256k1.n - u.val) = u.val := by omega
      have h2 : Secp256k1.n + (Secp256k1.n - u.val) = 2 * Secp256k1.n - u.val := by omega
      rwa [h1, h2]
    exact glv_no_small_bitLe_pair (by omega) hmu (by omega) hmv hmod_uv hbit'
  -- Helper to contradict any two conjugates in the small-even (`≤ n/2`) branch when the third is large!
  have hkill_even_pair : ∀ (u v : ZMod Secp256k1.n), 0 < u.val → 0 < v.val → v = lamZ * u →
      u.val < 2 ^ 256 - Secp256k1.n → v.val < 2 ^ 256 - Secp256k1.n →
      v.val % 2 = 0 → False := by
    intro u v hu hv hvu hmu hmv hve
    have hmod_uv : ((v.val : ℕ) : ZMod Secp256k1.n) = lamZ * ((u.val : ℕ) : ZMod Secp256k1.n) := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hvu]
    exact glv_no_small_even_pair hu hmu hv hmv hmod_uv hve
  rcases hc1 with ⟨he1, hle1⟩ | ⟨hm1, hb1⟩
  · rcases hc2 with ⟨he2, hle2⟩ | ⟨hm2, hb2⟩
    · rcases hc3 with ⟨he3, hle3⟩ | ⟨hm3, hb3⟩
      · -- All 3 even and ≤ n/2: sum is even and ≤ 3n/2, impossible!
        rcases hsum_cases with h | h <;> omega
      · -- Only k₃ large: sum = 2n impossible since 2k₁, 2k₂ ≤ n; sum = n forces k₁, k₂ < 2^256 - n (both even), impossible by GLV lattice!
        rcases hsum_cases with h | h
        · exact hkill_even_pair k₁ k₂ hk1_pos hk2_pos rfl (by omega) (by omega) he2
        · omega
    · rcases hc3 with ⟨he3, hle3⟩ | ⟨hm3, hb3⟩
      · rcases hsum_cases with h | h
        · exact hkill_even_pair k₃ k₁ hk3_pos hk1_pos hk₁_from_k₃.symm (by omega) (by omega) he1
        · omega
      · exact hkill_pair k₂ k₃ hk₂_ne hk₃_ne rfl hm2 hm3 hb2
  · rcases hc2 with ⟨he2, hle2⟩ | ⟨hm2, hb2⟩
    · rcases hc3 with ⟨he3, hle3⟩ | ⟨hm3, hb3⟩
      · rcases hsum_cases with h | h
        · exact hkill_even_pair k₂ k₃ hk2_pos hk3_pos rfl (by omega) (by omega) he3
        · omega
      · exact hkill_pair k₃ k₁ hk₃_ne hk₁_ne hk₁_from_k₃.symm hm3 hm1 hb3
    · exact hkill_pair k₁ k₂ hk₁_ne hk₂_ne rfl hm1 hm2 hb1

/-- **MONSTER UNRESTRICTED `U_2` TOTAL-SIZE BREAKTHROUGH (`769 ≤ C.size`, `+320` Gates Past Push #5's `449`!):**
Stacks `768 ≤ binaryGateCount C` with `1 ≤ notGateCount C` via `binaryGateCount_add_notGateCount_le_size`! -/
theorem secp256k1_exact_u2_size_ge_769 (C : BoolCircuit 513 256) (hC : SolvesSecpExact C) :
    769 ≤ C.size := by
  have hbin := secp256k1_exact_u2_binaryGateCount_ge_768 C hC
  have hnot := secp256k1_exact_u2_notGateCount_ge_1 C hC
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega


end RhoFloor.ConcreteCircuitPush6
