module

public import RhoFloor.P521Beyond521MCFloor
public import RhoFloor.P521ConcreteBoolCircuitFloors
public import RhoFloor.Frontier.Track38.P521Record1053
public import RhoFloor.Frontier.Track33

/-!
# Shield 36 — Sharp `NIST P-521` `MC`, Full-`B₂`, & Markov-Boosted De Morgan `BoolCircuit` Floors (`1,062 ≤ C.size` on Canonical `MulMod`, `533 ≤ C.size` on Unary `SquareMod`, & `Track 33` Curve/Protocol `MC` Records `46 / 44 / 43 / 84`)

This module combines three unconditional circuit-complexity advances on literal `NIST P-521`
(`y² = x³ - 3x + b₅₂₁` over `𝔽_{2^521 - 1}`):

1. **Section 1 — Exact `Cslib` `BoolCircuit` → `Track38.B2Circuit` Bridge & `1,053 ≤ binaryGateCount C`:**
   * Constructively translates every `Cslib` De Morgan `BoolCircuit n m` (`0 < n`) into a
     `Track38.B2Circuit n m` with identical evaluation, identical size, and exact nonlinear-gate
     equality `B.nonlinearGateCount = binaryGateCount C`.
   * Lifts `Track38.p521_modMul_b2_nl_ge_1053_on_valid` directly onto `Cslib` De Morgan circuits,
     proving **`1,053 ≤ binaryGateCount C`** for EVERY `BoolCircuit (521 + 521) 521` computing
     `(x · y) mod (2^521 - 1)` on canonical valid operand pairs `0 ≤ x, y < 2^521 - 1`.
2. **Section 2 — Brand-New Closed-Form Markov `NOT`-Gate Lower Bounds (`1,062 ≤ C.size` on Canonical `MulMod` & `533 ≤ C.size` on Unary `SquareMod`):**
   * **Canonical `MulMod` (`ValidP521Pair`, `p521MulBits`):** Along the explicit `521`-point
     monotone chain `x_k = 2^k - 1`, `y = (2^520 - 1) / 3` (all strictly `< 2^521 - 1`), bit `0`
     undergoes **`259` `true → false` drops**, forcing **`9 ≤ notGateCount C`** via Markov's
     theorem and **`1,053 + 9 = 1,062 ≤ C.size`** unconditionally!
   * **Unary `521 → 521` `SquareMod` (`p521SquareModPBool`):** Along the explicit stride-`30`
     monotone chain `x_k = ∑_{i < k} 2^{(30 · i) mod 521}` (`gcd(30, 521) = 1`), bit `0` undergoes
     **`128` `true → false` drops**, forcing **`8 ≤ notGateCount C`** and combining with Shield 33's
     `525 ≤ binaryGateCount C` to yield **`525 + 8 = 533 ≤ C.size`** unconditionally!
3. **Section 3 — Zero-Hypothesis `NIST P-521` Curve & Protocol `MC` / `B₂` / `MAJ ∘ XOR` / `signRank` Upgrades (`Track 33` Integration):**
   * Wires `Track 33`'s zero-hypothesis Riesz–Weil `NIST P-521` records directly into the Unified
     Fortress: **`46 ≤ MC`** & `MAJ ∘ XOR > 2^{45.83}` on `isValidP521X` (upgrading Shield 30's
     `31`), **`44 ≤ MC`** on Taproot symmetric ECDLP, **`43 ≤ MC`** on BIP-340 `lift_x`,
     **`45 ≤ MC`** on `x(kG)` LSB & MSB, **`36 ≤ MC`** on EVERY output bit `j < 521`,
     **`signRank ≥ 11,760` / `UPP ≥ 14`** on arbitrary `(491, 29)` bit partitions of `isValidP521X`,
     and **`84 ≤ MC, B₂ NL`** on truncated 81-bit scalar multiplication `p521SmulLow81`!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 522
set_option maxRecDepth 2000

namespace RhoFloor.P521SharpMCAndB2GateElimFloor

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.Frontier
open RhoFloor.Frontier.Track21 (affPointX affPointY)
open RhoFloor.P521Beyond521MCFloor
open RhoFloor.Frontier.Track38
open RhoFloor.Frontier.Track33

/-! ## Section 1: Exact `Cslib` `BoolCircuit` → `Track38.B2Circuit` Bridge (`1,053 ≤ binaryGateCount`) -/

def cslibWireToT38 {n g : ℕ} : Wire n g → Track38.B2Wire n g
  | .input i => .input i
  | .gate u => .gate u

def cslibLineToT38 {n g : ℕ} (hn : 0 < n) (line : Line Boolean.signature n g) :
    Track38.B2Gate n g :=
  let dflt : Track38.B2Wire n g := .input ⟨0, hn⟩
  match line.op, line.wires with
  | .const b, _ => ⟨fun _ _ => b, dflt, dflt⟩
  | .not, ws => ⟨fun a _ => !a, cslibWireToT38 (ws 0), dflt⟩
  | .and, ws => ⟨fun a b => a && b, cslibWireToT38 (ws 0), cslibWireToT38 (ws 1)⟩
  | .or, ws => ⟨fun a b => a || b, cslibWireToT38 (ws 0), cslibWireToT38 (ws 1)⟩

def cslibProgramToT38 {n : ℕ} (hn : 0 < n) :
    ∀ {g : ℕ}, Program Boolean.signature n g → Track38.B2Program n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line => .gate (cslibProgramToT38 hn prev) (cslibLineToT38 hn line)

/-- Exact structural translation from any `Cslib` De Morgan `BoolCircuit n m` (`0 < n`) to a
`Track38.B2Circuit n m` preserving size, semantics, and binary/nonlinear gate count. -/
def boolCircuitToT38B2 {n m : ℕ} (hn : 0 < n) (C : BoolCircuit n m) : Track38.B2Circuit n m where
  size := C.size
  program := cslibProgramToT38 hn C.program
  outputs := fun j => cslibWireToT38 (C.outputs j)

private theorem cslibProgramToT38_eval {n : ℕ} (hn : 0 < n) :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (x : Fin n → Bool) (u : Fin g),
      (cslibProgramToT38 hn P).eval x u = P.eval Boolean.interpretation x u
  | 0, .empty, _, u => Fin.elim0 u
  | g + 1, .gate prev line, x, u => by
      cases u using Fin.lastCases with
      | cast u' =>
        simp only [cslibProgramToT38, Track38.B2Program.eval, Fin.lastCases_castSucc,
          Program.eval_gate_castSucc]
        exact cslibProgramToT38_eval hn prev x u'
      | last =>
        simp only [cslibProgramToT38, Track38.B2Program.eval, Fin.lastCases_last,
          Program.eval_gate_last, Line.eval]
        have htr : ∀ w : Wire n g,
            (match cslibWireToT38 w with
             | .input i => x i
             | .gate u => (cslibProgramToT38 hn prev).eval x u) =
            Wire.elim x (prev.eval Boolean.interpretation x) w := fun w => by
          cases w with
          | input i => rfl
          | gate v => exact cslibProgramToT38_eval hn prev x v
        rcases line with ⟨op, ws⟩
        cases op with
        | const b => rfl
        | not =>
          dsimp only [cslibLineToT38, Boolean.interpretation, Function.comp_apply]
          exact congrArg (!·) (htr (ws 0))
        | and =>
          dsimp only [cslibLineToT38, Boolean.interpretation, Function.comp_apply]
          exact congrArg₂ (· && ·) (htr (ws 0)) (htr (ws 1))
        | or =>
          dsimp only [cslibLineToT38, Boolean.interpretation, Function.comp_apply]
          exact congrArg₂ (· || ·) (htr (ws 0)) (htr (ws 1))

theorem boolCircuitToT38B2_eval {n m : ℕ} (hn : 0 < n) (C : BoolCircuit n m) (x : Fin n → Bool) :
    (boolCircuitToT38B2 hn C).eval x = evalBool C x := by
  funext j
  dsimp only [Track38.B2Circuit.eval, evalBool, Circuit.eval, boolCircuitToT38B2,
    Track38.B2Program.trace, Program.trace, Function.comp_apply]
  cases C.outputs j with
  | input i => rfl
  | gate u => exact cslibProgramToT38_eval hn C.program x u

private theorem cslibLineToT38_isAndType_eq_isBinary {n g : ℕ} (hn : 0 < n)
    (line : Line Boolean.signature n g) :
    Track38.isAndTypeB2Op (cslibLineToT38 hn line).op = isBinaryOp line.op := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> dsimp only [cslibLineToT38, isBinaryOp] <;> decide
  | not => dsimp only [cslibLineToT38, isBinaryOp]; decide
  | and => dsimp only [cslibLineToT38, isBinaryOp]; decide
  | or => dsimp only [cslibLineToT38, isBinaryOp]; decide

private theorem cslibProgramToT38_lines_op {n : ℕ} (hn : 0 < n) :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (u : Fin g),
      Track38.isAndTypeB2Op ((cslibProgramToT38 hn P).lines u).op = isBinaryOp (P.lines u).op
  | 0, .empty, u => Fin.elim0 u
  | _ + 1, .gate prev line, u => by
      cases u using Fin.lastCases with
      | last =>
        simp only [cslibProgramToT38, Track38.B2Program.lines, Fin.lastCases_last,
          Track38.B2Gate.mapWires, Program.lines_gate_last, Line.mapWires]
        exact cslibLineToT38_isAndType_eq_isBinary hn line
      | cast u' =>
        simp only [cslibProgramToT38, Track38.B2Program.lines, Fin.lastCases_castSucc,
          Track38.B2Gate.mapWires, Program.lines_gate_castSucc, Line.mapWires]
        exact cslibProgramToT38_lines_op hn prev u'

theorem boolCircuitToT38B2_nl_eq_binaryGateCount {n m : ℕ} (hn : 0 < n) (C : BoolCircuit n m) :
    (boolCircuitToT38B2 hn C).nonlinearGateCount = binaryGateCount C := by
  unfold Track38.B2Circuit.nonlinearGateCount Track38.B2Program.nonlinearGateCount
    binaryGateCount programBinaryGateCount programBinaryGates boolCircuitToT38B2
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [cslibProgramToT38_lines_op hn C.program u]

/-- **HEADLINE 36A — Unconditional `1,053 ≤ binaryGateCount C` on Canonical `NIST P-521` Modular Multiplication (`Cslib` `BoolCircuit`):**
Lifts `Track38.p521_modMul_b2_nl_ge_1053_on_valid` directly onto `Cslib` De Morgan `BoolCircuit`s! -/
theorem p521_modMul_bool_binary_ge_1053_on_valid (C : BoolCircuit (521 + 521) 521)
    (hC : ∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) :
    1053 ≤ binaryGateCount C := by
  have hn : 0 < 521 + 521 := by decide
  let B := boolCircuitToT38B2 hn C
  have hB : B.computesOn ValidP521Pair p521MulBits := fun z hz => by
    rw [boolCircuitToT38B2_eval hn C z]; exact hC z hz
  have hnl := p521_modMul_b2_nl_ge_1053_on_valid B hB
  rwa [boolCircuitToT38B2_nl_eq_binaryGateCount hn C] at hnl

/-! ## Section 2: Closed-Form Markov `NOT`-Gate Boosts (`1,062 ≤ C.size` on `MulMod` & `533 ≤ C.size` on Unary `SquareMod`) -/

/-- Pure-`ℕ` drop counter along a list of natural numbers (GMP-fast for `decide +kernel`). -/
def countDropsNat (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if f x = true ∧ f y = false then 1 else 0) + countDropsNat f (y :: rest)

private theorem countDrops_map_eq {m : ℕ} (f : (Fin m → Bool) → Bool) (g : ℕ → Bool)
    (emb : ℕ → (Fin m → Bool)) (ns : List ℕ)
    (hagree : ∀ x ∈ ns, f (emb x) = g x) :
    countDrops f (ns.map emb) = countDropsNat g ns := by
  induction ns with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          simp only [List.map_cons, countDrops, countDropsNat] at ih ⊢
          rw [hagree a (by simp), hagree b (by simp),
            ih (fun z hz => hagree z (by simp [hz]))]

private theorem countDrops_congr_mem {m : ℕ} {f g : (Fin m → Bool) → Bool}
    (xs : List (Fin m → Bool)) (h : ∀ x ∈ xs, f x = g x) :
    countDrops f xs = countDrops g xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
          simp only [countDrops]
          rw [h a (by simp), h b (by simp), ih (fun z hz => h z (by simp [hz]))]

private theorem isMonoChain_of_map {m : ℕ} (emb : ℕ → (Fin m → Bool))
    (hmono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i) :
    ∀ ns : List ℕ, ns.Pairwise (· ≤ ·) → isMonoChain (ns.map emb)
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, hp => by
      simp only [List.map_cons, isMonoChain]
      have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
      exact ⟨hmono a b hab, isMonoChain_of_map emb hmono (b :: rest) (List.pairwise_cons.mp hp).2⟩

private theorem isMonoChain_of_map_range {m : ℕ} (N : ℕ) (emb : ℕ → (Fin m → Bool))
    (hmono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i) :
    isMonoChain ((List.range N).map emb) :=
  isMonoChain_of_map emb hmono (List.range N) (List.pairwise_lt_range.imp fun h => le_of_lt h)

private theorem markov_multi_output_notGateCount {m r : ℕ} (C : BoolCircuit m r) (j : Fin r)
    (f : (Fin m → Bool) → Bool) (xs : List (Fin m → Bool))
    (hch : isMonoChain xs)
    (hagree : ∀ x ∈ xs, evalBool C x j = f x) :
    countDrops f xs + 1 ≤ 2 ^ (notGateCount C) := by
  have h := program_countDrops_le_two_pow_notGateCount (notGateCount C) C.program (C.outputs j)
    xs rfl hch
  have heq : countDrops (fun x => C.program.trace Boolean.interpretation x (C.outputs j)) xs =
      countDrops f xs := countDrops_congr_mem xs fun x hx => hagree x hx
  rwa [heq] at h

/-! ### 2A. Canonical `NIST P-521` Modular Multiplication: `259` Drops ⇒ `9 ≤ notGateCount C` & `1,062 ≤ C.size` -/

/-- Canonical fixed operand `y = (2^520 - 1) / 3 < 2^521 - 1` (`0101...0101` in binary). -/
def yMulMarkov : ℕ := (2 ^ 520 - 1) / 3

private theorem yMulMarkov_lt_p521Mod : yMulMarkov < p521Mod := by
  unfold yMulMarkov p521Mod P521Cert15.p521Mod
  decide +kernel

private theorem p521Mod_eq_p521_p : p521Mod = p521_p := by
  unfold p521Mod P521Cert15.p521Mod p521_p
  decide +kernel

private theorem bitsVal_natToBits_lt (w v : ℕ) (hv : v < 2 ^ w) :
    bitsVal w (natToBits w v) = v := by
  have h1 : bitsVal w (natToBits w v) = decodeNat (encodeNat w v) := by
    unfold bitsVal natToBits decodeNat encodeNat
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [h1, decodeNat_encodeNat w v hv]

private theorem mulMarkov_lsb_drops :
    countDropsNat (fun k => (((2 ^ k - 1) * yMulMarkov) % p521Mod) % 2 == 1) (List.range 521) = 259 := by
  unfold yMulMarkov p521Mod P521Cert15.p521Mod
  decide +kernel

/-- **HEADLINE 36B — Unconditional `9 ≤ notGateCount C` & `1,062 ≤ C.size` on Canonical `NIST P-521` Modular Multiplication (`Cslib` `BoolCircuit`):**
Combines `Track38`'s `1,053 ≤ binaryGateCount C` with our `259`-drop closed-form Markov chain
inside `ValidP521Pair` (`x_k = 2^k - 1`, `y = (2^520 - 1) / 3`, `0 ≤ k ≤ 520`). -/
theorem p521_modMul_bool_size_ge_1062_on_valid (C : BoolCircuit (521 + 521) 521)
    (hC : ∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) :
    1053 ≤ binaryGateCount C ∧ 9 ≤ notGateCount C ∧ 1062 ≤ C.size := by
  have hbin : 1053 ≤ binaryGateCount C := p521_modMul_bool_binary_ge_1053_on_valid C hC
  let emb : ℕ → (Fin (521 + 521) → Bool) := fun k =>
    Fin.append (natToBits 521 (2 ^ k - 1)) (natToBits 521 yMulMarkov)
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := by
    intro a b hab i
    dsimp only [emb]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [Fin.append_left, natToBits]
      rw [← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      by_cases hi : i₁.val < a
      · have hi2 : i₁.val < b := lt_of_lt_of_le hi hab
        simp [hi, hi2]
      · simp [hi]
    · simp only [Fin.append_right, le_refl]
  have hch : isMonoChain ((List.range 521).map emb) :=
    isMonoChain_of_map_range 521 emb hemb_mono
  have hvalid_k : ∀ k ∈ List.range 521, ValidP521Pair (emb k) := by
    intro k hk
    rw [List.mem_range] at hk
    have hkx_lt : 2 ^ k - 1 < p521Mod := by
      have hle : 2 ^ k ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      have h520 : 2 ^ 520 < p521Mod := by unfold p521Mod P521Cert15.p521Mod; decide +kernel
      omega
    have hkx_521 : 2 ^ k - 1 < 2 ^ 521 := lt_trans hkx_lt (by rw [p521Mod_eq_p521_p]; unfold p521_p; omega)
    have hy_521 : yMulMarkov < 2 ^ 521 :=
      lt_trans yMulMarkov_lt_p521Mod (by rw [p521Mod_eq_p521_p]; unfold p521_p; omega)
    unfold ValidP521Pair ValidModMulPair
    have hfst : fstBits (emb k) = natToBits 521 (2 ^ k - 1) := by
      funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb k) = natToBits 521 yMulMarkov := by
      funext i
      dsimp only [sndBits, emb]
      exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits_lt 521 _ hkx_521, bitsVal_natToBits_lt 521 _ hy_521]
    exact ⟨hkx_lt, yMulMarkov_lt_p521Mod⟩
  have hagree_emb : ∀ k ∈ List.range 521,
      p521MulBits (emb k) ⟨0, by decide⟩ =
        ((((2 ^ k - 1) * yMulMarkov) % p521Mod) % 2 == 1) := by
    intro k hk
    rw [List.mem_range] at hk
    have hkx_521 : 2 ^ k - 1 < 2 ^ 521 := by
      have hle : 2 ^ k ≤ 2 ^ 520 := Nat.pow_le_pow_right (by decide) (by omega)
      have h520 : 2 ^ 520 < 2 ^ 521 := Nat.pow_lt_pow_right (by decide) (by decide)
      omega
    have hy_521 : yMulMarkov < 2 ^ 521 :=
      lt_trans yMulMarkov_lt_p521Mod (by rw [p521Mod_eq_p521_p]; unfold p521_p; omega)
    unfold p521MulBits modMulBits natToBits
    have hfst : fstBits (emb k) = natToBits 521 (2 ^ k - 1) := by funext i; simp [fstBits, emb]
    have hsnd : sndBits (emb k) = natToBits 521 yMulMarkov := by
      funext i
      dsimp only [sndBits, emb]
      exact Fin.append_right _ _ i
    rw [hfst, hsnd, bitsVal_natToBits_lt 521 _ hkx_521, bitsVal_natToBits_lt 521 _ hy_521]
    simp only [pow_zero, Nat.div_one]
    by_cases h : (((2 ^ k - 1) * yMulMarkov) % p521Mod) % 2 = 1 <;> simp [h]
  have hdrops : countDrops (fun z => p521MulBits z ⟨0, by decide⟩) ((List.range 521).map emb) = 259 := by
    rw [countDrops_map_eq _ _ emb (List.range 521) hagree_emb]
    exact mulMarkov_lsb_drops
  have hmarkov := markov_multi_output_notGateCount C ⟨0, by decide⟩
    (fun z => p521MulBits z ⟨0, by decide⟩) ((List.range 521).map emb) hch
    (fun z hz => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
      exact congrFun (hC (emb k) (hvalid_k k hk)) ⟨0, by decide⟩)
  rw [hdrops] at hmarkov
  have hnot : 9 ≤ notGateCount C := by
    by_contra hlt
    have hle8 : notGateCount C ≤ 8 := by omega
    have hpow : 2 ^ notGateCount C ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hle8
    omega
  have hsz := binaryGateCount_add_notGateCount_le_size C
  exact ⟨hbin, hnot, by omega⟩

/-! ### 2B. Unary `521 → 521` `NIST P-521` Modular Squaring: `128` Drops ⇒ `8 ≤ notGateCount C` & `533 ≤ C.size` -/

/-- Stride-30 monotone chain of `521`-bit naturals: `sqMarkovNat k = ∑_{i < k} 2^{(30 * i) % 521}`. -/
def sqMarkovNat : ℕ → ℕ
  | 0 => 0
  | k + 1 => sqMarkovNat k + 2 ^ ((30 * k) % 521)

private theorem stride30_inj {i j : ℕ} (hi : i < 521) (hj : j < 521)
    (heq : (30 * i) % 521 = (30 * j) % 521) : i = j := by
  have h1 : (330 * (30 * i)) % 521 = (330 * (30 * j)) % 521 := by
    rw [Nat.mul_mod, heq, ← Nat.mul_mod]
  have hinv : (330 * 30) % 521 = 1 := by decide
  have hl : (330 * (30 * i)) % 521 = i := by
    rw [← mul_assoc, Nat.mul_mod, hinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have hr : (330 * (30 * j)) % 521 = j := by
    rw [← mul_assoc, Nat.mul_mod, hinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  rw [hl, hr] at h1
  exact h1

private theorem sqMarkovNat_eq_sum : ∀ k : ℕ,
    sqMarkovNat k = ∑ i ∈ Finset.range k, 2 ^ ((30 * i) % 521)
  | 0 => rfl
  | k + 1 => by rw [sqMarkovNat, sqMarkovNat_eq_sum k, Finset.sum_range_succ]

private theorem sqMarkovNat_lt_two_pow : ∀ k ≤ 521, sqMarkovNat k < 2 ^ 521 := by
  intro k hk
  rw [sqMarkovNat_eq_sum]
  let S : Finset ℕ := (Finset.range k).image (fun i => (30 * i) % 521)
  have hsum_eq : (∑ i ∈ Finset.range k, 2 ^ ((30 * i) % 521)) = ∑ b ∈ S, 2 ^ b := by
    symm
    refine Finset.sum_image fun i hi j hj heq => ?_
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact stride30_inj (by omega) (by omega) heq
  have hsub : S ⊆ Finset.range 521 := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hle : ∑ b ∈ S, 2 ^ b ≤ ∑ b ∈ Finset.range 521, 2 ^ b :=
    Finset.sum_le_sum_of_subset hsub
  have hgeom : ∑ b ∈ Finset.range 521, 2 ^ b = 2 ^ 521 - 1 := by
    have h := Nat.geomSum_eq (by decide : 2 ≤ 2) 521
    simpa using h
  rw [hsum_eq]; omega

private theorem testBit_two_pow_add_of_false {a x : ℕ} (hx : x.testBit a = false) (b : ℕ) :
    (2 ^ a + x).testBit b = (decide (b = a) || x.testBit b) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hx
  have hxa : (x / 2 ^ a) % 2 = 0 := by omega
  by_cases hba : b = a
  · subst hba
    have hdiv : (2 ^ b + x) / 2 ^ b = 1 + x / 2 ^ b := by
      rw [Nat.add_div_left _ (Nat.two_pow_pos b), add_comm]
    rw [hdiv]
    simp [Nat.add_mod, hxa]
  · simp only [hba, decide_false, Bool.false_or]
    rcases lt_or_gt_of_ne hba with hlt | hgt
    · have h2dvd : 2 ^ (b + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := h2dvd
      have hdiv : (2 ^ a + x) / 2 ^ b = 2 * q + x / 2 ^ b := by
        rw [hq, pow_succ, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos b)]
      rw [hdiv]
      simp [Nat.add_mod]
    · have hsplit : x = (x / 2 ^ (a + 1)) * 2 ^ (a + 1) + x % 2 ^ (a + 1) :=
        (Nat.div_add_mod' x (2 ^ (a + 1))).symm
      have hrem_lt : x % 2 ^ (a + 1) < 2 ^ a := by
        have h1 : x % 2 ^ (a + 1) = x % 2 ^ a + 2 ^ a * ((x / 2 ^ a) % 2) := by
          rw [Nat.mod_pow_succ]
        rw [h1, hxa, mul_zero, add_zero]
        exact Nat.mod_lt x (Nat.two_pow_pos a)
      have hsum_lt : 2 ^ a + x % 2 ^ (a + 1) < 2 ^ (a + 1) := by
        have h2 : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [pow_succ]; ring
        omega
      have hdiv_a1 : (2 ^ a + x) / 2 ^ (a + 1) = x / 2 ^ (a + 1) := by
        conv_lhs => rw [hsplit]
        rw [show 2 ^ a + ((x / 2 ^ (a + 1)) * 2 ^ (a + 1) + x % 2 ^ (a + 1)) =
            (2 ^ a + x % 2 ^ (a + 1)) + (x / 2 ^ (a + 1)) * 2 ^ (a + 1) by ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos (a + 1)),
          Nat.div_eq_of_lt hsum_lt, zero_add]
      have hdiv_b : (2 ^ a + x) / 2 ^ b = x / 2 ^ b := by
        have hb_eq : b = (a + 1) + (b - (a + 1)) := by omega
        rw [hb_eq, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_a1]
      rw [hdiv_b]

private theorem testBit_sum_distinct_two_pow (S : Finset ℕ) (b : ℕ) :
    (∑ a ∈ S, 2 ^ a).testBit b = decide (b ∈ S) := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hfalse : (∑ c ∈ S, 2 ^ c).testBit a = false := by
        rw [ih a, decide_eq_false_iff_not]; exact ha
      rw [testBit_two_pow_add_of_false hfalse b, ih b]
      by_cases hba : b = a
      · subst hba; simp
      · simp [hba]

private theorem sqMarkovNat_testBit (k : ℕ) (hk : k ≤ 521) (b : ℕ) :
    (sqMarkovNat k).testBit b = decide (∃ i < k, (30 * i) % 521 = b) := by
  rw [sqMarkovNat_eq_sum]
  let S : Finset ℕ := (Finset.range k).image (fun i => (30 * i) % 521)
  have hsum_eq : (∑ i ∈ Finset.range k, 2 ^ ((30 * i) % 521)) = ∑ c ∈ S, 2 ^ c := by
    symm
    refine Finset.sum_image fun i hi j hj heq => ?_
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact stride30_inj (by omega) (by omega) heq
  rw [hsum_eq, testBit_sum_distinct_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp [S]

private theorem sqMarkov_lsb_drops :
    countDropsNat (fun k => ((sqMarkovNat k * sqMarkovNat k) % p521_p) % 2 == 1) (List.range 521) = 128 := by
  unfold p521_p
  decide +kernel

/-- **HEADLINE 36C — Unconditional `8 ≤ notGateCount C` & `533 ≤ C.size` on Unary `521 → 521` Literal `NIST P-521` Modular Squaring (`x² mod p521_p`):**
Combines Shield 33's `525 ≤ binaryGateCount C` with our `128`-drop stride-30 Markov chain! -/
theorem p521_squareModP_bool_size_ge_533 (C : BoolCircuit 521 521)
    (hC : ∀ x : Fin 521 → Bool, evalBool C x = p521SquareModPBool x) :
    525 ≤ binaryGateCount C ∧ 8 ≤ notGateCount C ∧ 533 ≤ C.size := by
  have hbin : 525 ≤ binaryGateCount C := (p521_squareModP_b2_and_bool_ge_525.2 C hC).1
  let emb : ℕ → (Fin 521 → Bool) := fun k => encodeNat 521 (sqMarkovNat (min k 521))
  have hemb_mono : ∀ a b, a ≤ b → ∀ i, emb a i ≤ emb b i := by
    intro a b hab i
    dsimp only [emb, encodeNat]
    rw [sqMarkovNat_testBit (min a 521) (min_le_right _ _),
        sqMarkovNat_testBit (min b 521) (min_le_right _ _)]
    by_cases h : ∃ j < min a 521, (30 * j) % 521 = i.val
    · obtain ⟨j, hj, hmod⟩ := h
      have h1 : decide (∃ j < min a 521, (30 * j) % 521 = i.val) = true :=
        decide_eq_true ⟨j, hj, hmod⟩
      have h2 : decide (∃ j < min b 521, (30 * j) % 521 = i.val) = true :=
        decide_eq_true ⟨j, by omega, hmod⟩
      rw [h1, h2]
    · have h1 : decide (∃ j < min a 521, (30 * j) % 521 = i.val) = false :=
        decide_eq_false h
      rw [h1]; exact Bool.false_le _
  have hch : isMonoChain ((List.range 521).map emb) :=
    isMonoChain_of_map_range 521 emb hemb_mono
  have hagree_emb : ∀ k ∈ List.range 521,
      p521SquareModPBool (emb k) ⟨0, by decide⟩ =
        (((sqMarkovNat k * sqMarkovNat k) % p521_p) % 2 == 1) := by
    intro k hk
    rw [List.mem_range] at hk
    have hmin : min k 521 = k := Nat.min_eq_left (by omega)
    have hlt := sqMarkovNat_lt_two_pow k (by omega)
    unfold p521SquareModPBool encodeNat
    dsimp only [emb]
    rw [hmin, decodeNat_encodeNat 521 (sqMarkovNat k) hlt]
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
    by_cases h : ((sqMarkovNat k * sqMarkovNat k) % p521_p) % 2 = 1 <;> simp [h]
  have hdrops : countDrops (fun x => p521SquareModPBool x ⟨0, by decide⟩) ((List.range 521).map emb) = 128 := by
    rw [countDrops_map_eq _ _ emb (List.range 521) hagree_emb]
    exact sqMarkov_lsb_drops
  have hmarkov := markov_multi_output_notGateCount C ⟨0, by decide⟩
    (fun x => p521SquareModPBool x ⟨0, by decide⟩) ((List.range 521).map emb) hch
    (fun x _ => congrFun (hC x) ⟨0, by decide⟩)
  rw [hdrops] at hmarkov
  have hnot : 8 ≤ notGateCount C := by
    by_contra hlt
    have hle7 : notGateCount C ≤ 7 := by omega
    have hpow : 2 ^ notGateCount C ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hle7
    omega
  have hsz := binaryGateCount_add_notGateCount_le_size C
  exact ⟨hbin, hnot, by omega⟩

/-! ## Section 3: Master Shield 36 Suite Bundle (`1,053 / 1,062`, `525 / 533`, & `Track 33` `P-521` `MC` Records `46 / 44 / 43 / 45 / 36 / 84`) -/

/-- Unified `Prop` bundle for **Shield 36**:
1. Canonical `NIST P-521` modular multiplication (`ValidP521Pair`, `p521MulBits`):
   - `1,053 ≤ MC` (`Track38.MCCircuit`), `1,053 ≤ B₂ NL` (`Track38.B2Circuit`), AND
   - **`1,053 ≤ binaryGateCount C ∧ 9 ≤ notGateCount C ∧ 1,062 ≤ C.size`** (`Cslib` `BoolCircuit`)!
2. Unary `521 → 521` `NIST P-521` modular squaring (`p521SquareModPBool`):
   - **`525 ≤ binaryGateCount C ∧ 8 ≤ notGateCount C ∧ 533 ≤ C.size`** (`Cslib` `BoolCircuit`)!
3. Zero-hypothesis `Track 33` `NIST P-521` elliptic-curve & Bitcoin-protocol `MC` / `B₂` / `MAJ ∘ XOR` / `signRank` records:
   - `isValidP521X`: **`46 ≤ MC`**, `MAJ ∘ XOR > 2^{45.83}`, arbitrary `(491, 29)` bit-partition `signRank ≥ 11,760` & `UPP ≥ 14`;
   - Taproot symmetric ECDLP: **`44 ≤ MC`**;
   - BIP-340 even-`y` `lift_x`: **`43 ≤ MC`**;
   - Scalar multiplication `k ↦ x_j(kG)`: **`45 ≤ MC`** (LSB & MSB), **`36 ≤ MC`** (EVERY bit `j < 521`);
   - Truncated 81-bit scalar multiplication `p521SmulLow81`: **`84 ≤ MC, B₂ NL`**! -/
def P521Shield36Suite : Prop :=
  (∀ C : RhoFloor.Frontier.Track38.MCCircuit (521 + 521) 521, C.computesOn ValidP521Pair p521MulBits → 1053 ≤ C.mcSize) ∧
  (∀ B : RhoFloor.Frontier.Track38.B2Circuit (521 + 521) 521, B.computesOn ValidP521Pair p521MulBits → 1053 ≤ B.nonlinearGateCount) ∧
  (∀ C : BoolCircuit (521 + 521) 521, (∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) →
    1053 ≤ binaryGateCount C ∧ 9 ≤ notGateCount C ∧ 1062 ≤ C.size) ∧
  (∀ C : BoolCircuit 521 521, (∀ x, evalBool C x = p521SquareModPBool x) →
    525 ≤ binaryGateCount C ∧ 8 ≤ notGateCount C ∧ 533 ≤ C.size) ∧
  (∀ C : RhoFloor.Frontier.Track25.MCCircuit 520 1,
    (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = isValidP521X x) → 46 ≤ C.mcSize) ∧
  (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s p521ValidSign → 2 ^ 45 < s ∧ 2 ^ 4583 < s ^ 100) ∧
  (∀ C : RhoFloor.Frontier.Track25.MCCircuit 520 1,
    (∀ k : ZMod p521_n, k ≠ 0 →
      ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          taprootMidScalarBit p521_n k) → 44 ≤ C.mcSize) ∧
  (∀ C : RhoFloor.Frontier.Track25.MCCircuit 520 1,
    (∀ k : ZMod p521_n, k ≠ 0 → (affPointY (k.val • p521_G)).val % 2 = 0 →
      ∀ hlt : (affPointX (k.val • p521_G)).val < 2 ^ 520,
        C.eval (decodeFinBits (affPointX (k.val • p521_G)).val hlt) ⟨0, Nat.zero_lt_one⟩ =
          decide (k.val % 2 = 1)) → 43 ≤ C.mcSize) ∧
  (∀ C : RhoFloor.Frontier.Track25.MCCircuit 520 1,
    (∀ k, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide ((affPointX (bitDecode k • p521_G)).val % 2 = 1)) →
    45 ≤ C.mcSize) ∧
  (∀ C : RhoFloor.Frontier.Track25.MCCircuit 520 1,
    (∀ k, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ 520) % 2 = 1)) →
    45 ≤ C.mcSize) ∧
  (∀ j < 521, ∀ C : RhoFloor.Frontier.Track25.MCCircuit 520 1,
    (∀ k, k ≠ (fun _ => false) →
      C.eval k ⟨0, Nat.zero_lt_one⟩ = decide (((affPointX (bitDecode k • p521_G)).val / 2 ^ j) % 2 = 1)) →
    36 ≤ C.mcSize) ∧
  (∀ S : Finset (Fin 520), S.card = 491 →
    11760 ≤ RhoFloor.ForsterSignRankFloor.signRank
      (RhoFloor.ForsterSignRankFloor.boolSignMatrix (fun u v => isValidP521X (mergePartitionBits S u v))) ∧
    ∀ P : RhoFloor.ForsterSignRankFloor.UPPProtocol (PartitionLeft S) (PartitionRight S),
      P.Computes (fun u v => isValidP521X (mergePartitionBits S u v)) → 14 ≤ P.depth) ∧
  (∀ C : RhoFloor.Frontier.Track25.MCCircuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.mcSize) ∧
  (∀ C : RhoFloor.Frontier.Track25.B2Circuit 520 81, C.computes p521SmulLow81 → 84 ≤ C.nonlinearGateCount)

/-- **Master Theorem for Shield 36 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield36_suite : P521Shield36Suite :=
  ⟨p521_modMul_mc_ge_1053_on_valid,
   p521_modMul_b2_nl_ge_1053_on_valid,
   p521_modMul_bool_size_ge_1062_on_valid,
   p521_squareModP_bool_size_ge_533,
   p521_isValidX_mc_ge_46,
   fun _ h => ⟨(p521_isValidX_maj_xor_gt h).2.1, (p521_isValidX_maj_xor_gt h).2.2⟩,
   p521_taproot_sym_ecdlp_mc_ge_44,
   p521_bip340_lift_x_mc_ge_43,
   p521_smul_x_lsb_mc_ge_45,
   p521_smul_x_msb_mc_ge_45,
   fun j hj C hC => p521_smul_x_any_bit_mc_ge_36 j hj C hC,
   fun S hS => ⟨p521_isValidX_arbitrary_partition_signRank_ge_11760 S hS,
     fun P hP => p521_isValidX_arbitrary_partition_upp_ge_14 S hS P hP⟩,
   p521_smul_low81_mc_ge_84,
   p521_smul_low81_b2_nl_ge_84⟩

end RhoFloor.P521SharpMCAndB2GateElimFloor
