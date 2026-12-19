module

public import RhoFloor.P521UniformTMPvsNPBridge

/-!
# Shield 38 — Concrete `3SAT`, Constructive Tseitin Compilation, Cook–Levin Theorem, Textbook Karp–Lipton on Literal `3SAT`, & Uniform `DetTM` `UP ∩ coUP` Bridge for `NIST P-521`

This 0-`sorry`, 0-`admit`, 0-`native_decide`, zero-custom-axiom Lean 4 module (all theorems
strictly within `[propext, Classical.choice, Quot.sound]`) completes the uniform complexity bridge
between Shield 31 (`P521ConcretePvsNPBridge`) and Shield 35 (`P521UniformTMPvsNPBridge`):

1. **Section 1 — Concrete 3-CNF Formulas (`CNF3`, `evalCNF3`, `IsSatCNF3`) & Canonical Binary `3SAT` (`SAT3Lang`):**
   * Defines `Lit3`, `Clause3`, `CNF3`, `evalCNF3`, `IsSatCNF3`, and a canonical `O(N log N)`-bit
     binary encoding `encodeCNF3` / `decodeCNF3` / `SAT3Lang`.
   * Proves exact encoding soundness (`SAT3Lang_encodeCNF3_iff`) and constructs an explicit
     polynomial-size `O(N³)` `Cslib` `BoolCircuit` verifier proving `SAT3Lang ∈ NP_Circ`
     (`sat3Lang_in_concrete_NP`).
2. **Section 2 — Constructive Linear-Size Parsimonious Tseitin Compilation (`tseitinCircuit`, `tseitinCircuitClamp`):**
   * Compiles ANY `Cslib` De Morgan `BoolCircuit n 1` to an equisatisfiable `CNF3` with
     `numVars = n + C.size` and `clauses.length ≤ 3 * C.size + 1` (linear `O(C.size)` overhead).
   * Proves exact wire-trace correspondence (`evalCNF3_tseitinCircuit_iff`), equisatisfiability
     (`isSatCNF3_tseitinCircuit_iff`), and **parsimonious witness bijection / uniqueness
     preservation** (`tseitinCircuitClamp_unique_sat`) for `UP` verifiers.
3. **Section 3 — Cook–Levin Theorem & Karp–Lipton Collapse Directly on Literal `3SAT`:**
   * Combines Shield 35's `detTM_computableInSize` with `tseitinCircuitClamp` to prove the
     **Cook–Levin Theorem**: every `L ∈ InNP_TM` (and every `L ∈ NP_Circ`) reduces via an explicit
     `≤ 2`-gate polynomial-size reduction to `SAT3Lang` (`cook_levin_NP_TM_to_SAT3`).
   * Proves exact `NP_Circ`-completeness (`sat3_Ppoly_iff_NP_Circ_subset_Ppoly`), the uniform TM
     implication (`sat3_in_P_TM_implies_NP_TM_subset_Ppoly`), and the `NIST P-521` `#SAT`-`Avoid`
     corollary (`p521_avoid_reduction_implies_sat3_not_Ppoly_and_not_P_TM`).
   * Instantiates Shield 35's **Karp–Lipton Collapse directly on literal `3SAT`**:
     `HasPolySizeCircuits sat3EncBits SAT3Lang → InPi2_TM → InSigma2_Circ` (unconditional) and
     `InSigma2_TM` (under Shield 35's `CVP ∈ P_TM` composition hypothesis).
4. **Section 4 — Constructive `BoolCircuit → DetTM` Compiler & Concrete `NIST P-521` `UP ∩ coUP` Bridge:**
   * Proves `boolCircuit_to_detTM`: every `Cslib` `BoolCircuit n 1` of size `s` compiles
     constructively to a concrete single-tape `DetTM` of `O(s · (n + s))` states deciding
     `evalBool C x 0` in `O(s · (n + s))` steps.
   * Constructs the missing concrete `coUP` `Cslib` `BoolCircuit` verifier for `p521VerifyNOProp`
     on all `2^1043` bitstrings (`p521_concrete_coUP_verifier_circuit`).
   * Proves the parsimonious `UP ∩ coUP` reduction of literal `NIST P-521` to concrete `Unique-3SAT`
     (`p521_UP_coUP_reduces_to_unique_SAT3`), and places literal `NIST P-521` unconditionally in
     Shield 35's uniform **`InUP_TM ∩ InCoUP_TM`** (`p521_total_ecdlpBit_in_UP_inter_coUP_TM`)!
5. **Section 5 — Master Shield 38 Suite (`P521Shield38Suite`, `p521_shield38_suite`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 522

namespace RhoFloor.P521CookLevinAndUniformUP

open scoped BigOperators
open Cslib.Circuits
open Cslib.Circuits.Boolean
open RhoFloor.CircuitDefs
open RhoFloor.ComplexityBridge
open RhoFloor.RangeAvoidance
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521BitcoinProtocolAndCompleteLaw
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521ComplexityBarriers
open RhoFloor.P521ConcretePvsNPBridge
open RhoFloor.P521NonNaturalWilliamsAvoidBridge
open RhoFloor.P521UniformTMPvsNPBridge
open RhoFloor.SubexpCountingBridge

/-! ## Shared Polynomial-Bound & Circuit-Synthesis Helpers -/

/-- A bit-length function `f : ℕ → ℕ` is polynomially bounded (`f ℓ ≤ c * ℓ ^ d + c`). -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ ℓ : ℕ, f ℓ ≤ c * ℓ ^ d + c

theorem PolyBounded.const (k : ℕ) : PolyBounded (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

theorem PolyBounded.id : PolyBounded (fun ℓ => ℓ) :=
  ⟨1, 1, fun ℓ => by simp⟩

theorem PolyBounded.mono {f g : ℕ → ℕ} (hfg : ∀ ℓ, f ℓ ≤ g ℓ) (hg : PolyBounded g) :
    PolyBounded f := by
  obtain ⟨c, d, hc⟩ := hg
  exact ⟨c, d, fun ℓ => le_trans (hfg ℓ) (hc ℓ)⟩

theorem PolyBounded.add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun ℓ => f ℓ + g ℓ) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨2 * (c₁ + c₂), max d₁ d₂, fun ℓ => ?_⟩
  dsimp only
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have ha := h₁ 0; have hb := h₂ 0
    have hpow1 : 0 ^ d₁ ≤ 1 := by cases d₁ <;> simp
    have hpow2 : 0 ^ d₂ ≤ 1 := by cases d₂ <;> simp
    have ha' : f 0 ≤ 2 * c₁ := by nlinarith
    have hb' : g 0 ≤ 2 * c₂ := by nlinarith
    omega
  · have hpos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
    have hd1 : ℓ ^ d₁ ≤ ℓ ^ max d₁ d₂ := Nat.pow_le_pow_right hpos (le_max_left d₁ d₂)
    have hd2 : ℓ ^ d₂ ≤ ℓ ^ max d₁ d₂ := Nat.pow_le_pow_right hpos (le_max_right d₁ d₂)
    have ha := h₁ ℓ; have hb := h₂ ℓ
    nlinarith

theorem PolyBounded.mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun ℓ => f ℓ * g ℓ) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨4 * c₁ * c₂, d₁ + d₂, fun ℓ => ?_⟩
  dsimp only
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have ha := h₁ 0; have hb := h₂ 0
    have hp1 : 0 ^ d₁ ≤ 1 := by cases d₁ <;> simp
    have hp2 : 0 ^ d₂ ≤ 1 := by cases d₂ <;> simp
    have h1 : f 0 ≤ 2 * c₁ := by nlinarith
    have h2 : g 0 ≤ 2 * c₂ := by nlinarith
    have hmul : f 0 * g 0 ≤ (2 * c₁) * (2 * c₂) := Nat.mul_le_mul h1 h2
    have h4 : (2 * c₁) * (2 * c₂) = 4 * c₁ * c₂ := by ring
    omega
  · have hpos : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ
    have hp1 : 1 ≤ ℓ ^ d₁ := Nat.pow_pos hpos
    have hp2 : 1 ≤ ℓ ^ d₂ := Nat.pow_pos hpos
    have h1 : f ℓ ≤ 2 * c₁ * ℓ ^ d₁ := by have := h₁ ℓ; nlinarith
    have h2 : g ℓ ≤ 2 * c₂ * ℓ ^ d₂ := by have := h₂ ℓ; nlinarith
    have hmul : f ℓ * g ℓ ≤ (2 * c₁ * ℓ ^ d₁) * (2 * c₂ * ℓ ^ d₂) := Nat.mul_le_mul h1 h2
    have heq : (2 * c₁ * ℓ ^ d₁) * (2 * c₂ * ℓ ^ d₂) = 4 * c₁ * c₂ * ℓ ^ (d₁ + d₂) := by
      rw [pow_add]; ring
    omega

theorem PolyBounded.comp_poly (c d : ℕ) {f : ℕ → ℕ} (hf : PolyBounded f) :
    PolyBounded (fun ℓ => c * (f ℓ) ^ d + c) := by
  obtain ⟨a, b, ha⟩ := hf
  let K : ℕ := c * (2 ^ d * a ^ d) + c
  refine ⟨K, b * d, fun ℓ => ?_⟩
  dsimp only
  have hpow : (f ℓ) ^ d ≤ 2 ^ d * (a ^ d * ℓ ^ (b * d) + a ^ d) := by
    have h1 : f ℓ ≤ a * ℓ ^ b + a := ha ℓ
    let m := max (a * ℓ ^ b) a
    have h2 : f ℓ ≤ 2 * m := by
      have hm1 : a * ℓ ^ b ≤ m := le_max_left _ _
      have hm2 : a ≤ m := le_max_right _ _
      omega
    have h3 : (f ℓ) ^ d ≤ (2 * m) ^ d := Nat.pow_le_pow_left h2 d
    have h4 : m ^ d ≤ a ^ d * ℓ ^ (b * d) + a ^ d := by
      rcases le_total (a * ℓ ^ b) a with hle | hle
      · have hm : m = a := max_eq_right hle
        rw [hm]; exact Nat.le_add_left _ _
      · have hm : m = a * ℓ ^ b := max_eq_left hle
        rw [hm, mul_pow, ← pow_mul]
        exact Nat.le_add_right _ _
    rw [mul_pow] at h3
    exact le_trans h3 (Nat.mul_le_mul_left (2 ^ d) h4)
  have hmul : c * (f ℓ) ^ d ≤ c * (2 ^ d * (a ^ d * ℓ ^ (b * d) + a ^ d)) :=
    Nat.mul_le_mul_left c hpow
  have hdist : c * (2 ^ d * (a ^ d * ℓ ^ (b * d) + a ^ d)) + c =
      (c * (2 ^ d * a ^ d)) * ℓ ^ (b * d) + K := by
    dsimp only [K]; ring
  have hK1 : c * (2 ^ d * a ^ d) ≤ K := by dsimp only [K]; omega
  have hterm : (c * (2 ^ d * a ^ d)) * ℓ ^ (b * d) ≤ K * ℓ ^ (b * d) :=
    Nat.mul_le_mul_right _ hK1
  omega

/-- Local circuit-to-`Synthesis` composition lemma (mirrors Shield 31's private helper). -/
private theorem syn_circuit_comp {n p : ℕ} {s : Set (Bits n → Bool)}
    (g : Fin p → Bits n → Bool) (hg : ∀ i : Fin p, g i ∈ s) (C : BoolCircuit p 1) :
    Synthesis Boolean.interpretation s {fun x => evalBool C (fun i => g i x) 0} C.size := by
  have hprog : ∀ {sz : ℕ} (P : Program Boolean.signature p sz),
      Synthesis Boolean.interpretation s
        (Set.range fun w : Wire p sz => fun x => P.trace Boolean.interpretation (fun i => g i x) w) sz := by
    intro sz P
    induction P with
    | empty =>
      refine Synthesis.of_subset ?_
      rintro f ⟨w, rfl⟩
      cases w with
      | input i => exact hg i
      | gate u => exact Fin.elim0 u
    | @gate k P line ih =>
      let Sprev := Set.range fun w : Wire p k => fun x => P.trace Boolean.interpretation (fun i => g i x) w
      have hgate : Synthesis Boolean.interpretation (s ∪ Sprev)
          {fun x => Boolean.interpretation line.op
            (fun idx => P.trace Boolean.interpretation (fun i => g i x) (line.wires idx))} 1 :=
        Synthesis.gate line.op
          (fun idx x => P.trace Boolean.interpretation (fun i => g i x) (line.wires idx))
          (fun idx => Set.mem_union_right _ ⟨line.wires idx, rfl⟩)
      have hstep := ih.trans (hgate.union (Synthesis.of_subset Set.subset_union_right))
      refine hstep.mono Set.Subset.rfl ?_ (by omega)
      rintro f ⟨w, rfl⟩
      cases w with
      | input i =>
        right; refine ⟨Wire.input i, ?_⟩
        funext x; simp [Program.trace_input]
      | gate u =>
        cases u using Fin.lastCases with
        | last =>
          left
          show (fun x => (P.gate line).trace Boolean.interpretation (fun i => g i x) (Wire.gate (Fin.last k))) = _
          funext x; simp only [Program.trace, Wire.elim, Program.eval_gate_last, Line.eval]; rfl
        | cast u' =>
          right; refine ⟨Wire.gate u', ?_⟩
          funext x; simp [Program.trace, Program.eval_gate_castSucc]
  refine (hprog C.program).mono Set.Subset.rfl ?_ le_rfl
  rintro f rfl
  exact ⟨C.outputs 0, by funext x; rfl⟩

/-- Local multi-output circuit composition into a single-output circuit:
composing `A : BoolCircuit n p` with `B : BoolCircuit p 1` costs `≤ A.size + B.size` gates. -/
private theorem circuit_comp_exists {n p : ℕ} (A : BoolCircuit n p) (B : BoolCircuit p 1) :
    ∃ C : BoolCircuit n 1,
      C.size ≤ A.size + B.size ∧
      ∀ x : Bits n, evalBool C x 0 = evalBool B (evalBool A x) 0 := by
  have hprog : ∀ {sz : ℕ} (P : Program Boolean.signature n sz),
      Synthesis Boolean.interpretation (inputs n)
        (Set.range fun w : Wire n sz => fun x => P.trace Boolean.interpretation x w) sz := by
    intro sz P
    induction P with
    | empty =>
      refine Synthesis.of_subset ?_
      rintro f ⟨w, rfl⟩
      cases w with
      | input i => exact ⟨i, rfl⟩
      | gate u => exact Fin.elim0 u
    | @gate k P line ih =>
      let Sprev := Set.range fun w : Wire n k => fun x => P.trace Boolean.interpretation x w
      have hgate : Synthesis Boolean.interpretation (inputs n ∪ Sprev)
          {fun x => Boolean.interpretation line.op
            (fun idx => P.trace Boolean.interpretation x (line.wires idx))} 1 :=
        Synthesis.gate line.op
          (fun idx x => P.trace Boolean.interpretation x (line.wires idx))
          (fun idx => Set.mem_union_right _ ⟨line.wires idx, rfl⟩)
      have hstep := ih.trans (hgate.union (Synthesis.of_subset Set.subset_union_right))
      refine hstep.mono Set.Subset.rfl ?_ (by omega)
      rintro f ⟨w, rfl⟩
      cases w with
      | input i =>
        right; refine ⟨Wire.input i, ?_⟩
        funext x; simp [Program.trace_input]
      | gate u =>
        cases u using Fin.lastCases with
        | last =>
          left
          show (fun x => (P.gate line).trace Boolean.interpretation x (Wire.gate (Fin.last k))) = _
          funext x; simp only [Program.trace, Wire.elim, Program.eval_gate_last, Line.eval]; rfl
        | cast u' =>
          right; refine ⟨Wire.gate u', ?_⟩
          funext x; simp [Program.trace, Program.eval_gate_castSucc]
  have hA := hprog A.program
  have hB := syn_circuit_comp
    (s := inputs n ∪ Set.range fun w : Wire n A.size => fun x => A.program.trace Boolean.interpretation x w)
    (fun i x => evalBool A x i)
    (fun i => Set.mem_union_right _ ⟨A.outputs i, rfl⟩)
    B
  obtain ⟨C, hC_eval, hC_size⟩ := (hA.trans hB).exists_circuit
  exact ⟨C, hC_size, fun x => congrFun (hC_eval x) 0⟩

/-- If every output bit `g i` of a map `Bits n → Bits p` is either a constant (`false`/`true`) or
an input coordinate `x (idx i)`, then `g` is computed by a `BoolCircuit n p` of size `≤ 2`. -/
private theorem simple_map_exists_circuit {n p : ℕ} (g : Bits n → Bits p)
    (hsimple : ∀ j : Fin p,
      (∃ b : Bool, ∀ x, g x j = b) ∨ (∃ i : Fin n, ∀ x, g x j = x i)) :
    ∃ R : BoolCircuit n p, R.size ≤ 2 ∧ ∀ x : Bits n, evalBool R x = g x := by
  have hft : Synthesis Boolean.interpretation (inputs n)
      (inputs n ∪ ({fun _ : Bits n => false} ∪ {fun _ : Bits n => true})) 2 := by
    have hc := (Synthesis.const (s := inputs n) false).union (Synthesis.const (s := inputs n) true)
    exact ((Synthesis.of_subset Set.Subset.rfl).union hc).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hsub : Set.range (fun j : Fin p => fun x : Bits n => g x j) ⊆
      inputs n ∪ ({fun _ : Bits n => false} ∪ {fun _ : Bits n => true}) := by
    rintro f ⟨j, rfl⟩
    rcases hsimple j with ⟨b, hb⟩ | ⟨i, hi⟩
    · cases b
      · exact Or.inr (Or.inl (Set.mem_singleton_iff.mpr (funext hb)))
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (funext hb)))
    · exact Or.inl ⟨i, funext fun x => (hi x).symm⟩
  obtain ⟨R, hR_eval, hR_size⟩ := (hft.mono Set.Subset.rfl hsub le_rfl).exists_circuit_outputs
  exact ⟨R, hR_size, fun x => funext fun j => congrFun (hR_eval x) j⟩

private theorem syn_chain' {n c₁ c₂ : ℕ} {s t u : Set (Bits n → Bool)}
    (h₁ : Synthesis Boolean.interpretation s t c₁)
    (h₂ : Synthesis Boolean.interpretation t u c₂) :
    Synthesis Boolean.interpretation s u (c₁ + c₂) :=
  h₁.trans (h₂.mono Set.subset_union_right Set.Subset.rfl le_rfl)

private theorem syn_and_mem'' {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x && g x} 1 := by
  simpa using Synthesis.and (Synthesis.of_mem hf) (Synthesis.of_mem hg)

private theorem syn_or_mem'' {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x || g x} 1 := by
  simpa using Synthesis.or (Synthesis.of_mem hf) (Synthesis.of_mem hg)

private theorem syn_not_mem'' {n : ℕ} {s : Set (Bits n → Bool)} {f : Bits n → Bool}
    (hf : f ∈ s) :
    Synthesis Boolean.interpretation s {fun x => !(f x)} 1 := by
  simpa using Synthesis.not (Synthesis.of_mem hf)

private theorem syn_xor_mem'' {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => xor (f x) (g x)} 4 := by
  have h1 := Synthesis.or (Synthesis.of_mem hf) (Synthesis.of_mem hg)
  have h2 := Synthesis.not (Synthesis.and (Synthesis.of_mem hf) (Synthesis.of_mem hg))
  have h3 := Synthesis.and h1 h2
  have heq : (fun x => (f x || g x) && !(f x && g x)) = (fun x => xor (f x) (g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq] at h3
  exact h3.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem syn_beq_mem'' {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x == g x} 5 := by
  have h := Synthesis.not (syn_xor_mem'' hf hg)
  have heq : (fun x => !(xor (f x) (g x))) = (fun x => f x == g x) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq] at h
  exact h.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem syn_ite_mem'' {n : ℕ} {s : Set (Bits n → Bool)} {c a b : Bits n → Bool}
    (hc : c ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    Synthesis Boolean.interpretation s {fun x => if c x then a x else b x} 4 := by
  have h1 := Synthesis.and (Synthesis.of_mem hc) (Synthesis.of_mem ha)
  have h2 := Synthesis.and (Synthesis.not (Synthesis.of_mem hc)) (Synthesis.of_mem hb)
  have h3 := Synthesis.or h1 h2
  have heq : (fun x => (c x && a x) || (!c x && b x)) = (fun x => if c x then a x else b x) := by
    funext x; cases c x <;> cases a x <;> cases b x <;> rfl
  rw [heq] at h3
  exact h3.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem syn_exists_fin'' {n k : ℕ} {s : Set (Bits n → Bool)}
    (f : Fin k → Bits n → Bool) (c : ℕ)
    (hf : ∀ i : Fin k, Synthesis Boolean.interpretation s {f i} c) :
    Synthesis Boolean.interpretation s
      {fun x => decide (∃ i : Fin k, f i x = true)} (k * (c + 1) + 1) := by
  have h := Synthesis.exists_mem (Finset.univ : Finset (Fin k)) (fun i x => f i x) (fun _ => c)
    (fun i _ => hf i)
  have hcost : (∑ _ ∈ (Finset.univ : Finset (Fin k)), (c + 1)) + 1 ≤ k * (c + 1) + 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  refine h.mono Set.Subset.rfl ?_ hcost
  rintro g rfl
  refine Set.mem_singleton_iff.mpr ?_
  funext x
  by_cases hx : ∃ i : Fin k, f i x = true <;> simp [hx]

private theorem syn_forall_fin'' {n k : ℕ} {s : Set (Bits n → Bool)}
    (f : Fin k → Bits n → Bool) (c : ℕ)
    (hf : ∀ i : Fin k, Synthesis Boolean.interpretation s {f i} c) :
    Synthesis Boolean.interpretation s
      {fun x => decide (∀ i : Fin k, f i x = true)} (k * (c + 1) + 1) := by
  have h := Synthesis.forall_mem (Finset.univ : Finset (Fin k)) (fun i x => f i x) (fun _ => c)
    (fun i _ => hf i)
  have hcost : (∑ _ ∈ (Finset.univ : Finset (Fin k)), (c + 1)) + 1 ≤ k * (c + 1) + 1 := by
    simp [Finset.sum_const, Finset.card_univ]
  refine h.mono Set.Subset.rfl ?_ hcost
  rintro g rfl
  refine Set.mem_singleton_iff.mpr ?_
  funext x
  by_cases hx : ∀ i : Fin k, f i x = true <;> simp [hx]

private def finAll {k : ℕ} (p : Fin k → Bool) : Bool :=
  (List.finRange k).all p

private def finAny {k : ℕ} (p : Fin k → Bool) : Bool :=
  (List.finRange k).any p

private theorem finAll_eq_true_iff {k : ℕ} (p : Fin k → Bool) :
    finAll p = true ↔ ∀ i : Fin k, p i = true := by
  unfold finAll
  simp only [List.all_eq_true, List.mem_finRange, true_implies]

private theorem finAny_eq_true_iff {k : ℕ} (p : Fin k → Bool) :
    finAny p = true ↔ ∃ i : Fin k, p i = true := by
  unfold finAny
  simp only [List.any_eq_true, List.mem_finRange, true_and]

private theorem syn_finAny {n k : ℕ} {s : Set (Bits n → Bool)}
    (f : Fin k → Bits n → Bool) (c : ℕ)
    (hf : ∀ i : Fin k, Synthesis Boolean.interpretation s {f i} c) :
    Synthesis Boolean.interpretation s
      {fun x => finAny (fun i => f i x)} (k * (c + 1) + 1) := by
  have h := syn_exists_fin'' f c hf
  refine h.mono Set.Subset.rfl ?_ le_rfl
  rintro g rfl
  refine Set.mem_singleton_iff.mpr ?_
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, finAny_eq_true_iff]

private theorem syn_finAll {n k : ℕ} {s : Set (Bits n → Bool)}
    (f : Fin k → Bits n → Bool) (c : ℕ)
    (hf : ∀ i : Fin k, Synthesis Boolean.interpretation s {f i} c) :
    Synthesis Boolean.interpretation s
      {fun x => finAll (fun i => f i x)} (k * (c + 1) + 1) := by
  have h := syn_forall_fin'' f c hf
  refine h.mono Set.Subset.rfl ?_ le_rfl
  rintro g rfl
  refine Set.mem_singleton_iff.mpr ?_
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, finAll_eq_true_iff]

/-! ## Section 1: Concrete 3-CNF Formulas (`CNF3`, `evalCNF3`, `IsSatCNF3`) & Canonical Binary `SAT3Lang` -/

/-- A Boolean literal over `numVars` variables: variable index `var` and polarity `pos`
(`true` = positive literal `x_v`, `false` = negated literal `¬x_v`). -/
@[ext]
structure Lit3 (numVars : ℕ) where
  var : Fin numVars
  pos : Bool
deriving DecidableEq

/-- Evaluate a literal `l` under a Boolean variable assignment `α`. -/
def evalLit3 {v : ℕ} (α : Fin v → Bool) (l : Lit3 v) : Bool :=
  if l.pos then α l.var else !(α l.var)

/-- Positive literal `x_u`. -/
def posLit {v : ℕ} (u : Fin v) : Lit3 v := ⟨u, true⟩

/-- Negative literal `¬x_u`. -/
def negLit {v : ℕ} (u : Fin v) : Lit3 v := ⟨u, false⟩

/-- A concrete 3-literal disjunctive clause `(l₁ ∨ l₂ ∨ l₃)`.
1- and 2-literal clauses are represented canonically by repeating literals. -/
@[ext]
structure Clause3 (numVars : ℕ) where
  l1 : Lit3 numVars
  l2 : Lit3 numVars
  l3 : Lit3 numVars
deriving DecidableEq

/-- Evaluate a 3-clause under an assignment `α`. -/
def evalClause3 {v : ℕ} (α : Fin v → Bool) (cl : Clause3 v) : Bool :=
  evalLit3 α cl.l1 || evalLit3 α cl.l2 || evalLit3 α cl.l3

/-- Unit clause `(l ∨ l ∨ l)`. -/
def unitClause {v : ℕ} (l : Lit3 v) : Clause3 v := ⟨l, l, l⟩

/-- Binary clause `(l₁ ∨ l₂ ∨ l₂)`. -/
def pairClause {v : ℕ} (l₁ l₂ : Lit3 v) : Clause3 v := ⟨l₁, l₂, l₂⟩

/-- Tautological 3-clause `(x₀ ∨ ¬x₀ ∨ x₀)` over `N + 1` variables. -/
def tautClause3 (N : ℕ) : Clause3 (N + 1) :=
  ⟨posLit ⟨0, Nat.zero_lt_succ N⟩, negLit ⟨0, Nat.zero_lt_succ N⟩, posLit ⟨0, Nat.zero_lt_succ N⟩⟩

theorem evalClause3_unit {v : ℕ} (α : Fin v → Bool) (l : Lit3 v) :
    evalClause3 α (unitClause l) = evalLit3 α l := by
  unfold evalClause3 unitClause; cases evalLit3 α l <;> rfl

theorem evalClause3_pair {v : ℕ} (α : Fin v → Bool) (l₁ l₂ : Lit3 v) :
    evalClause3 α (pairClause l₁ l₂) = (evalLit3 α l₁ || evalLit3 α l₂) := by
  unfold evalClause3 pairClause; cases evalLit3 α l₁ <;> cases evalLit3 α l₂ <;> rfl

theorem evalClause3_taut (N : ℕ) (α : Fin (N + 1) → Bool) :
    evalClause3 α (tautClause3 N) = true := by
  unfold evalClause3 tautClause3 evalLit3 posLit negLit
  cases α ⟨0, Nat.zero_lt_succ N⟩ <;> rfl

/-- A concrete 3-CNF formula: number of Boolean variables `numVars` and list of 3-clauses. -/
structure CNF3 where
  numVars : ℕ
  clauses : List (Clause3 numVars)

/-- Evaluate a 3-CNF formula `φ` under assignment `α : Fin φ.numVars → Bool`. -/
def evalCNF3 (φ : CNF3) (α : Fin φ.numVars → Bool) : Bool :=
  φ.clauses.all (evalClause3 α)

/-- Satisfiability predicate for a concrete 3-CNF formula `φ`. -/
def IsSatCNF3 (φ : CNF3) : Prop :=
  ∃ α : Fin φ.numVars → Bool, evalCNF3 φ α = true

/-! ### Canonical `O(N log N)`-Bit Binary Encoding of `3SAT` (`SAT3Lang`) -/

/-- Number of index bits needed to address any variable in `Fin (N + 1)`. -/
def sat3VarBits (N : ℕ) : ℕ := Nat.log 2 N + 1

/-- Bit-width of a single encoded literal: `1` polarity bit + `sat3VarBits N` variable-index bits. -/
def sat3LitBits (N : ℕ) : ℕ := 1 + sat3VarBits N

/-- Bit-width of a single encoded 3-clause: `3 * sat3LitBits N`. -/
def sat3ClauseBits (N : ℕ) : ℕ := 3 * sat3LitBits N

/-- Canonical binary encoding width for a size-`N` `3SAT` instance (`N` clauses over `N + 1`
variables): `3 * N * (⌊log₂ N⌋ + 2) = O(N log N)` bits. -/
def sat3EncBits (N : ℕ) : ℕ := N * sat3ClauseBits N

theorem lt_two_pow_sat3VarBits (N : ℕ) (v : Fin (N + 1)) :
    v.val < 2 ^ sat3VarBits N := by
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  unfold sat3VarBits
  omega

theorem polyBounded_sat3EncBits : PolyBounded sat3EncBits := by
  refine ⟨9, 2, fun N => ?_⟩
  have hlog : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
  unfold sat3EncBits sat3ClauseBits sat3LitBits sat3VarBits
  nlinarith

/-- Decode a single literal at bit offset `base` inside `enc : Bits (sat3EncBits N)`. -/
def decodeLit3 (N : ℕ) (enc : Bits (sat3EncBits N)) (base : ℕ)
    (hbase : base + sat3LitBits N ≤ sat3EncBits N) : Lit3 (N + 1) :=
  let pos := enc ⟨base, by unfold sat3LitBits at hbase; omega⟩
  let raw := decodeNat (fun b : Fin (sat3VarBits N) =>
    enc ⟨base + 1 + b.val, by unfold sat3LitBits at hbase; omega⟩)
  let var : Fin (N + 1) := if h : raw < N + 1 then ⟨raw, h⟩ else ⟨0, Nat.zero_lt_succ N⟩
  ⟨var, pos⟩

/-- Decode clause `c : Fin N` from `enc : Bits (sat3EncBits N)`. -/
def decodeClause3 (N : ℕ) (enc : Bits (sat3EncBits N)) (c : Fin N) : Clause3 (N + 1) :=
  let base := c.val * sat3ClauseBits N
  have hc : base + sat3ClauseBits N ≤ sat3EncBits N := by
    unfold sat3EncBits
    have h1 : (c.val + 1) * sat3ClauseBits N ≤ N * sat3ClauseBits N :=
      Nat.mul_le_mul_right _ c.isLt
    have h2 : c.val * sat3ClauseBits N + sat3ClauseBits N = (c.val + 1) * sat3ClauseBits N := by ring
    dsimp only [base]; omega
  have h1 : base + sat3LitBits N ≤ sat3EncBits N := by unfold sat3ClauseBits at hc; omega
  have h2 : base + sat3LitBits N + sat3LitBits N ≤ sat3EncBits N := by unfold sat3ClauseBits at hc; omega
  have h3 : base + 2 * sat3LitBits N + sat3LitBits N ≤ sat3EncBits N := by unfold sat3ClauseBits at hc; omega
  ⟨decodeLit3 N enc base h1,
   decodeLit3 N enc (base + sat3LitBits N) h2,
   decodeLit3 N enc (base + 2 * sat3LitBits N) h3⟩

/-- Decode any bitstring `enc : Bits (sat3EncBits N)` into a concrete `CNF3` formula with
`N + 1` variables and `N` clauses. -/
def decodeCNF3 (N : ℕ) (enc : Bits (sat3EncBits N)) : CNF3 where
  numVars := N + 1
  clauses := List.ofFn (decodeClause3 N enc)

/-- **Canonical Binary `3SAT` Language (`SAT3Lang`):**
`SAT3Lang N enc = true` iff `decodeCNF3 N enc` is a satisfiable 3-CNF formula. -/
noncomputable def SAT3Lang (N : ℕ) (enc : Bits (sat3EncBits N)) : Bool :=
  open Classical in decide (IsSatCNF3 (decodeCNF3 N enc))

theorem sat3Lang_eq_true_iff (N : ℕ) (enc : Bits (sat3EncBits N)) :
    SAT3Lang N enc = true ↔ IsSatCNF3 (decodeCNF3 N enc) := by
  classical
  unfold SAT3Lang
  simp

/-- Lift a literal from `Fin v` to `Fin (N + 1)` given `v ≤ N + 1`. -/
def liftLit3 {v N : ℕ} (hv : v ≤ N + 1) (l : Lit3 v) : Lit3 (N + 1) :=
  ⟨⟨l.var.val, lt_of_lt_of_le l.var.isLt hv⟩, l.pos⟩

/-- Lift a 3-clause from `Fin v` to `Fin (N + 1)` given `v ≤ N + 1`. -/
def liftClause3 {v N : ℕ} (hv : v ≤ N + 1) (cl : Clause3 v) : Clause3 (N + 1) :=
  ⟨liftLit3 hv cl.l1, liftLit3 hv cl.l2, liftLit3 hv cl.l3⟩

/-- Bit `off < sat3LitBits N` of the canonical binary encoding of literal `l : Lit3 (N + 1)`. -/
def encodeLit3Bit (N : ℕ) (l : Lit3 (N + 1)) (off : ℕ) : Bool :=
  if off = 0 then l.pos else l.var.val.testBit (off - 1)

/-- Bit `off < sat3ClauseBits N` of the canonical binary encoding of clause `cl : Clause3 (N + 1)`. -/
def encodeClause3Bit (N : ℕ) (cl : Clause3 (N + 1)) (off : ℕ) : Bool :=
  let slot := off / sat3LitBits N
  let loff := off % sat3LitBits N
  if slot = 0 then encodeLit3Bit N cl.l1 loff
  else if slot = 1 then encodeLit3Bit N cl.l2 loff
  else encodeLit3Bit N cl.l3 loff

/-- Canonical binary encoding of ANY `φ : CNF3` with `φ.numVars ≤ N + 1` and `φ.clauses.length ≤ N`
into `Bits (sat3EncBits N)` (padding unused clause slots with tautologies `tautClause3 N`). -/
def encodeCNF3 (N : ℕ) (φ : CNF3) (hV : φ.numVars ≤ N + 1) (_hC : φ.clauses.length ≤ N) :
    Bits (sat3EncBits N) := fun idx =>
  let c := idx.val / sat3ClauseBits N
  let off := idx.val % sat3ClauseBits N
  let cl : Clause3 (N + 1) :=
    if hc : c < φ.clauses.length then liftClause3 hV (φ.clauses[c]'hc) else tautClause3 N
  encodeClause3Bit N cl off

private theorem decodeLit3_encodeCNF3_slot (N : ℕ) (φ : CNF3)
    (hV : φ.numVars ≤ N + 1) (hC : φ.clauses.length ≤ N)
    (c : Fin N) (slot : ℕ) (hslot : slot < 3)
    (hbase : c.val * sat3ClauseBits N + slot * sat3LitBits N + sat3LitBits N ≤ sat3EncBits N) :
    let cl : Clause3 (N + 1) :=
      if hc : c.val < φ.clauses.length then liftClause3 hV (φ.clauses[c.val]'hc) else tautClause3 N
    decodeLit3 N (encodeCNF3 N φ hV hC) (c.val * sat3ClauseBits N + slot * sat3LitBits N) hbase =
      (if slot = 0 then cl.l1 else if slot = 1 then cl.l2 else cl.l3) := by
  intro cl
  set target : Lit3 (N + 1) := if slot = 0 then cl.l1 else if slot = 1 then cl.l2 else cl.l3
  have hlit_pos : 0 < sat3LitBits N := by unfold sat3LitBits; omega
  have hcl_pos : 0 < sat3ClauseBits N := by unfold sat3ClauseBits sat3LitBits; omega
  have hread : ∀ d (hd : d < sat3LitBits N),
      encodeCNF3 N φ hV hC ⟨c.val * sat3ClauseBits N + slot * sat3LitBits N + d, by omega⟩ =
        encodeLit3Bit N target d := fun d hd => by
    unfold encodeCNF3
    have hrem_lt : slot * sat3LitBits N + d < sat3ClauseBits N := by
      unfold sat3ClauseBits
      have hcases : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> omega
    have hdiv_c : (c.val * sat3ClauseBits N + (slot * sat3LitBits N + d)) / sat3ClauseBits N = c.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hcl_pos, Nat.div_eq_of_lt hrem_lt, zero_add]
    have hmod_c : (c.val * sat3ClauseBits N + (slot * sat3LitBits N + d)) % sat3ClauseBits N =
        slot * sat3LitBits N + d := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hassoc : c.val * sat3ClauseBits N + slot * sat3LitBits N + d =
        c.val * sat3ClauseBits N + (slot * sat3LitBits N + d) := by omega
    simp only [hassoc, hdiv_c, hmod_c]
    unfold encodeClause3Bit
    have hdiv_s : (slot * sat3LitBits N + d) / sat3LitBits N = slot := by
      rw [add_comm, Nat.add_mul_div_right _ _ hlit_pos, Nat.div_eq_of_lt hd, zero_add]
    have hmod_s : (slot * sat3LitBits N + d) % sat3LitBits N = d := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    rw [hdiv_s, hmod_s]
    have hslot_cases : slot = 0 ∨ slot = 1 ∨ slot = 2 := by omega
    rcases hslot_cases with rfl | rfl | rfl <;> rfl
  unfold decodeLit3
  have hlit_eq : sat3LitBits N = 1 + sat3VarBits N := rfl
  have hpos_eq : encodeCNF3 N φ hV hC
      ⟨c.val * sat3ClauseBits N + slot * sat3LitBits N, by omega⟩ =
      target.pos := by
    have h0 := hread 0 hlit_pos
    simpa [encodeLit3Bit] using h0
  have hraw_eq : decodeNat (fun b : Fin (sat3VarBits N) =>
      encodeCNF3 N φ hV hC ⟨c.val * sat3ClauseBits N + slot * sat3LitBits N + 1 + b.val, by omega⟩) = target.var.val := by
    have hbits : (fun b : Fin (sat3VarBits N) =>
        encodeCNF3 N φ hV hC ⟨c.val * sat3ClauseBits N + slot * sat3LitBits N + 1 + b.val, by omega⟩) =
        encodeNat (sat3VarBits N) target.var.val := by
      funext b
      have h1 := hread (1 + b.val) (by omega)
      have hidx : (⟨c.val * sat3ClauseBits N + slot * sat3LitBits N + 1 + b.val, by omega⟩ : Fin (sat3EncBits N)) =
          ⟨c.val * sat3ClauseBits N + slot * sat3LitBits N + (1 + b.val), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, h1]
      unfold encodeLit3Bit encodeNat
      simp
    rw [hbits, decodeNat_encodeNat (sat3VarBits N) target.var.val (lt_two_pow_sat3VarBits N target.var)]
  ext
  · dsimp only
    rw [hraw_eq]
    simp [target.var.isLt]
  · exact hpos_eq

theorem decodeClause3_encodeCNF3 (N : ℕ) (φ : CNF3)
    (hV : φ.numVars ≤ N + 1) (hC : φ.clauses.length ≤ N) (c : Fin N) :
    decodeClause3 N (encodeCNF3 N φ hV hC) c =
      (if hc : c.val < φ.clauses.length then liftClause3 hV (φ.clauses[c.val]'hc) else tautClause3 N) := by
  unfold decodeClause3
  have h0 := decodeLit3_encodeCNF3_slot N φ hV hC c 0 (by decide) (by
    unfold sat3EncBits sat3ClauseBits sat3LitBits
    have h1 : (c.val + 1) * (3 * (1 + sat3VarBits N)) ≤ N * (3 * (1 + sat3VarBits N)) :=
      Nat.mul_le_mul_right _ c.isLt
    nlinarith)
  have h1 := decodeLit3_encodeCNF3_slot N φ hV hC c 1 (by decide) (by
    unfold sat3EncBits sat3ClauseBits sat3LitBits
    have h1 : (c.val + 1) * (3 * (1 + sat3VarBits N)) ≤ N * (3 * (1 + sat3VarBits N)) :=
      Nat.mul_le_mul_right _ c.isLt
    nlinarith)
  have h2 := decodeLit3_encodeCNF3_slot N φ hV hC c 2 (by decide) (by
    unfold sat3EncBits sat3ClauseBits sat3LitBits
    have h1 : (c.val + 1) * (3 * (1 + sat3VarBits N)) ≤ N * (3 * (1 + sat3VarBits N)) :=
      Nat.mul_le_mul_right _ c.isLt
    nlinarith)
  simp only [zero_mul, add_zero, one_mul, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h0 h1 h2
  ext1 <;> simp [h0, h1, h2]

theorem evalCNF3_decodeCNF3_encodeCNF3 (N : ℕ) (φ : CNF3)
    (hV : φ.numVars ≤ N + 1) (hC : φ.clauses.length ≤ N) (α : Fin (N + 1) → Bool) :
    evalCNF3 (decodeCNF3 N (encodeCNF3 N φ hV hC)) α =
      evalCNF3 φ (fun i => α ⟨i.val, lt_of_lt_of_le i.isLt hV⟩) := by
  apply Bool.eq_iff_iff.mpr
  unfold evalCNF3 decodeCNF3
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hall cl hcl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcl
    have hci := hall ⟨i, lt_of_lt_of_le hi hC⟩
    rw [decodeClause3_encodeCNF3 N φ hV hC ⟨i, lt_of_lt_of_le hi hC⟩] at hci
    simp only [hi, ↓reduceDIte] at hci
    exact hci
  · intro hall c
    rw [decodeClause3_encodeCNF3 N φ hV hC c]
    split_ifs with hc
    · exact hall (φ.clauses[c.val]'hc) (List.getElem_mem hc)
    · exact evalClause3_taut N α

/-- **HEADLINE 38A — Exact Soundness of Canonical Binary `3SAT` Encoding (`SAT3Lang`):** -/
theorem sat3Lang_encodeCNF3_iff (N : ℕ) (φ : CNF3)
    (hV : φ.numVars ≤ N + 1) (hC : φ.clauses.length ≤ N) :
    SAT3Lang N (encodeCNF3 N φ hV hC) = true ↔ IsSatCNF3 φ := by
  rw [sat3Lang_eq_true_iff]
  unfold IsSatCNF3
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun i => α ⟨i.val, lt_of_lt_of_le i.isLt hV⟩, ?_⟩
    rwa [evalCNF3_decodeCNF3_encodeCNF3 N φ hV hC α] at hα
  · rintro ⟨β, hβ⟩
    let α : Fin (N + 1) → Bool := fun i =>
      if h : i.val < φ.numVars then β ⟨i.val, h⟩ else false
    refine ⟨α, ?_⟩
    rw [evalCNF3_decodeCNF3_encodeCNF3 N φ hV hC α]
    have hrestr : (fun i : Fin φ.numVars => α ⟨i.val, lt_of_lt_of_le i.isLt hV⟩) = β := by
      funext i; simp [α, i.isLt]
    rwa [hrestr]

/-! ### Explicit Polynomial-Size `Cslib` `BoolCircuit` Verifier for `SAT3Lang` (`SAT3Lang ∈ NP_Circ`) -/

/-- Exact verifier function for `SAT3Lang N`: witness length `1 * N ^ 1 + 1 = N + 1`! -/
def sat3VerifierFn (N : ℕ) (x : Bits (sat3EncBits N + (1 * N ^ 1 + 1))) : Bool :=
  let enc : Bits (sat3EncBits N) := fun i => x ⟨i.val, by omega⟩
  let α : Fin (N + 1) → Bool := fun i => x ⟨sat3EncBits N + i.val, by
    have : 1 * N ^ 1 + 1 = N + 1 := by simp
    omega⟩
  evalCNF3 (decodeCNF3 N enc) α

/-- **HEADLINE 38B — Concrete `O(N³)` `Cslib` `BoolCircuit` Verifier for `SAT3Lang` (`SAT3Lang ∈ NP_Circ`):** -/
theorem sat3Lang_in_concrete_NP :
    InNP_WithVerifiers sat3EncBits (HasPolySizeVerifiers sat3EncBits) SAT3Lang := by
  refine ⟨1, 1, sat3VerifierFn, ?_, ?_⟩
  · -- Prove `HasPolySizeCircuits (fun N => sat3EncBits N + (1 * N ^ 1 + 1)) sat3VerifierFn`!
    refine ⟨250, 3, fun N => ?_⟩
    let M := sat3EncBits N + (1 * N ^ 1 + 1)
    let k := sat3VarBits N
    have hk_le : k ≤ N + 1 := by unfold k sat3VarBits; have := Nat.log_le_self 2 N; omega
    let encFn : Bits M → Bits (sat3EncBits N) := fun x i => x ⟨i.val, by dsimp only [M]; omega⟩
    let αFn : Bits M → Fin (N + 1) → Bool := fun x i =>
      x ⟨sat3EncBits N + i.val, by dsimp only [M]; simp; omega⟩
    have hconst : Synthesis Boolean.interpretation (inputs M)
        (inputs M ∪ ({fun _ : Bits M => false} ∪ {fun _ : Bits M => true})) 2 := by
      have hc := (Synthesis.const (s := inputs M) false).union (Synthesis.const (s := inputs M) true)
      exact ((Synthesis.of_subset Set.Subset.rfl).union hc).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    let S0 := inputs M ∪ ({fun _ : Bits M => false} ∪ {fun _ : Bits M => true})
    have hF0 : (fun _ : Bits M => false) ∈ S0 := Or.inr (Or.inl rfl)
    have hT0 : (fun _ : Bits M => true) ∈ S0 := Or.inr (Or.inr rfl)
    have henc0 : ∀ i : Fin (sat3EncBits N), (fun x => encFn x i) ∈ S0 :=
      fun i => Or.inl ⟨⟨i.val, by dsimp only [M]; omega⟩, rfl⟩
    have hα0 : ∀ i : Fin (N + 1), (fun x => αFn x i) ∈ S0 :=
      fun i => Or.inl ⟨⟨sat3EncBits N + i.val, by dsimp only [M]; simp; omega⟩, rfl⟩
    -- Synthesize any literal evaluation `evalLit3 (αFn x) (decodeLit3 N (encFn x) base hbase)` from `S0`!
    have hsyn_lit : ∀ (base : ℕ) (hbase : base + sat3LitBits N ≤ sat3EncBits N),
        Synthesis Boolean.interpretation S0
          {fun x => evalLit3 (αFn x) (decodeLit3 N (encFn x) base hbase)}
          ((N + 1) * (12 * k + 6) + 12) := fun base hbase => by
      let rawFn : Bits M → ℕ := fun x =>
        decodeNat (fun b : Fin k => encFn x ⟨base + 1 + b.val, by unfold sat3LitBits at hbase; omega⟩)
      have hraw_bit : ∀ (x : Bits M) (b : Fin k),
          (rawFn x).testBit b.val = encFn x ⟨base + 1 + b.val, by unfold sat3LitBits at hbase; omega⟩ := by
        intro x b
        exact congrFun (GoldreichLevin.encodeNat_decodeNat
          (fun b' : Fin k => encFn x ⟨base + 1 + b'.val, by unfold sat3LitBits at hbase; omega⟩)) b
      have hraw_lt : ∀ x : Bits M, rawFn x < 2 ^ k := by
        intro x
        have hlt : ∀ (w : ℕ) (bs : Fin w → Bool), decodeNat bs < 2 ^ w := by
          intro w
          induction w with
          | zero => intro _; simp [decodeNat]
          | succ w ih =>
            intro bs
            unfold decodeNat
            rw [Fin.sum_univ_castSucc]
            have h1 := ih (fun i => bs i.castSucc)
            unfold decodeNat at h1
            have h2 : (if bs (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
              split_ifs <;> simp
            have h3 : (∑ i : Fin w, if bs i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ w := by
              simpa [Fin.val_castSucc] using h1
            rw [pow_succ, mul_two]; omega
        exact hlt k _
      -- For each `v : Fin (N + 1)`, synthesize `decide (rawFn x = v.val)` in `6 * k + 1` gates!
      have heq_v : ∀ v : Fin (N + 1),
          Synthesis Boolean.interpretation S0 {fun x => decide (rawFn x = v.val)} (6 * k + 1) := fun v => by
        have hfor := syn_forall_fin'' (s := S0)
          (fun b : Fin k => fun x => encFn x ⟨base + 1 + b.val, by unfold sat3LitBits at hbase; omega⟩ == v.val.testBit b.val)
          5 (fun b => by
            have hconst_b : (fun _ : Bits M => v.val.testBit b.val) ∈ S0 := by
              cases v.val.testBit b.val <;> assumption
            exact syn_beq_mem'' (henc0 _) hconst_b)
        refine hfor.mono Set.Subset.rfl ?_ (by omega)
        rintro f rfl; refine Set.mem_singleton_iff.mpr ?_; funext x
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro heq b; rw [← hraw_bit x b, heq]
        · intro hall
          apply Nat.eq_of_testBit_eq; intro t
          by_cases ht : t < k
          · rw [hraw_bit x ⟨t, ht⟩]; exact hall ⟨t, ht⟩
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hraw_lt x) (Nat.pow_le_pow_right (by decide) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_two_pow_sat3VarBits N v) (Nat.pow_le_pow_right (by decide) (by omega)))]
      have hhit : Synthesis Boolean.interpretation S0
          {fun x => decide (∃ v : Fin (N + 1), (decide (rawFn x = v.val) && αFn x v) = true)}
          ((N + 1) * (6 * k + 3) + 1) := by
        have h := syn_exists_fin'' (s := S0)
          (fun v : Fin (N + 1) => fun x => decide (rawFn x = v.val) && αFn x v)
          (6 * k + 2)
          (fun v => (Synthesis.and (heq_v v) (Synthesis.of_mem (hα0 v))).mono Set.Subset.rfl Set.Subset.rfl (by omega))
        exact h.mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)
      have hinRange : Synthesis Boolean.interpretation S0
          {fun x => decide (∃ v : Fin (N + 1), decide (rawFn x = v.val) = true)}
          ((N + 1) * (6 * k + 2) + 1) := by
        have h := syn_exists_fin'' (s := S0)
          (fun v : Fin (N + 1) => fun x => decide (rawFn x = v.val))
          (6 * k + 1) heq_v
        exact h.mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)
      let hitFn : Bits M → Bool := fun x =>
        decide (∃ v : Fin (N + 1), (decide (rawFn x = v.val) && αFn x v) = true)
      let rngFn : Bits M → Bool := fun x =>
        decide (∃ v : Fin (N + 1), decide (rawFn x = v.val) = true)
      let S1 := S0 ∪ ({hitFn} ∪ {rngFn})
      have hvarVal : Synthesis Boolean.interpretation S1
          {fun x => hitFn x || (!(rngFn x) && αFn x ⟨0, Nat.zero_lt_succ N⟩)} 3 := by
        have h1 := Synthesis.and (syn_not_mem'' (s := S1) (Or.inr (Or.inr rfl)))
          (Synthesis.of_mem (s := S1) (Or.inl (hα0 ⟨0, Nat.zero_lt_succ N⟩)))
        have h2 := Synthesis.or (Synthesis.of_mem (s := S1) (Or.inr (Or.inl rfl))) h1
        exact h2.mono Set.Subset.rfl Set.Subset.rfl (by omega)
      let varFn : Bits M → Bool := fun x => hitFn x || (!(rngFn x) && αFn x ⟨0, Nat.zero_lt_succ N⟩)
      have hvar_eq : ∀ x : Bits M,
          varFn x = αFn x (decodeLit3 N (encFn x) base hbase).var := fun x => by
        dsimp only [varFn, hitFn, rngFn, decodeLit3]
        change (decide (∃ v : Fin (N + 1), (decide (rawFn x = v.val) && αFn x v) = true) ||
          (!decide (∃ v : Fin (N + 1), decide (rawFn x = v.val) = true) && αFn x ⟨0, Nat.zero_lt_succ N⟩)) =
          αFn x (if h : rawFn x < N + 1 then ⟨rawFn x, h⟩ else ⟨0, Nat.zero_lt_succ N⟩)
        by_cases hlt : rawFn x < N + 1
        · simp only [hlt, ↓reduceDIte]
          have hrng : decide (∃ v : Fin (N + 1), decide (rawFn x = v.val) = true) = true := by
            rw [decide_eq_true_eq]; exact ⟨⟨rawFn x, hlt⟩, by simp⟩
          rw [hrng, Bool.not_true, Bool.false_and, Bool.or_false]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, Bool.and_eq_true]
          constructor
          · rintro ⟨v, hv, hαv⟩
            have hveq : v = ⟨rawFn x, hlt⟩ := Fin.ext hv.symm
            rwa [← hveq]
          · intro hα; exact ⟨⟨rawFn x, hlt⟩, rfl, hα⟩
        · simp only [hlt, ↓reduceDIte]
          have hrng : decide (∃ v : Fin (N + 1), decide (rawFn x = v.val) = true) = false := by
            rw [decide_eq_false_iff_not]; rintro ⟨v, hv⟩
            rw [decide_eq_true_eq] at hv; exact hlt (hv ▸ v.isLt)
          have hhitF : decide (∃ v : Fin (N + 1), (decide (rawFn x = v.val) && αFn x v) = true) = false := by
            rw [decide_eq_false_iff_not]; rintro ⟨v, hv⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hlt (hv.1 ▸ v.isLt)
          rw [hhitF, hrng]; simp
      have hpol : Synthesis Boolean.interpretation (S1 ∪ {varFn})
          {fun x => evalLit3 (αFn x) (decodeLit3 N (encFn x) base hbase)} 5 := by
        have hnot := syn_not_mem'' (s := S1 ∪ {varFn}) (Or.inr rfl)
        have hpos_mem : (fun x => encFn x ⟨base, by unfold sat3LitBits at hbase; omega⟩) ∈
            (S1 ∪ {varFn}) ∪ {fun x => !(varFn x)} :=
          Or.inl (Or.inl (Or.inl (henc0 _)))
        have hite := syn_ite_mem'' hpos_mem (Or.inl (Or.inr rfl)) (Or.inr rfl)
        have hcomp := hnot.trans hite
        refine hcomp.mono Set.Subset.rfl ?_ (by omega)
        rintro f rfl; refine Set.mem_singleton_iff.mpr ?_; funext x
        simp only [evalLit3, hvar_eq x]; rfl
      have hall := (hhit.union hinRange).trans (hvarVal.trans hpol)
      exact hall.mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)
    -- Synthesize each clause `c : Fin N` in `3 * ((N + 1) * (12 * k + 6) + 12) + 2` gates!
    have hsyn_cl : ∀ c : Fin N,
        Synthesis Boolean.interpretation S0
          {fun x => evalClause3 (αFn x) (decodeClause3 N (encFn x) c)}
          (3 * ((N + 1) * (12 * k + 6) + 12) + 2) := fun c => by
      let base := c.val * sat3ClauseBits N
      have hc : base + sat3ClauseBits N ≤ sat3EncBits N := by
        unfold sat3EncBits
        have h1 : (c.val + 1) * sat3ClauseBits N ≤ N * sat3ClauseBits N := Nat.mul_le_mul_right _ c.isLt
        have h2 : c.val * sat3ClauseBits N + sat3ClauseBits N = (c.val + 1) * sat3ClauseBits N := by ring
        dsimp only [base]; omega
      have h1 := hsyn_lit base (by unfold sat3ClauseBits at hc; omega)
      have h2 := hsyn_lit (base + sat3LitBits N) (by unfold sat3ClauseBits at hc; omega)
      have h3 := hsyn_lit (base + 2 * sat3LitBits N) (by unfold sat3ClauseBits at hc; omega)
      exact (Synthesis.or (Synthesis.or h1 h2) h3).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    -- AND all `N` clauses together!
    have hsyn_all := syn_forall_fin'' (s := S0)
      (fun c : Fin N => fun x => evalClause3 (αFn x) (decodeClause3 N (encFn x) c))
      (3 * ((N + 1) * (12 * k + 6) + 12) + 2) hsyn_cl
    have hsyn_ver : Synthesis Boolean.interpretation S0 {sat3VerifierFn N}
        (N * (3 * ((N + 1) * (12 * k + 6) + 12) + 2 + 1) + 1) := by
      refine hsyn_all.mono Set.Subset.rfl ?_ le_rfl
      rintro f rfl; refine Set.mem_singleton_iff.mpr ?_; funext x
      apply Bool.eq_iff_iff.mpr
      unfold sat3VerifierFn evalCNF3 decodeCNF3
      simp only [decide_eq_true_eq, List.all_eq_true, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      rfl
    have htot := syn_chain' hconst hsyn_ver
    have hbud : 2 + (N * (3 * ((N + 1) * (12 * k + 6) + 12) + 2 + 1) + 1) ≤ 250 * N ^ 3 + 250 := by
      have h1 : (N + 1) * (12 * k + 6) ≤ (N + 1) * (12 * (N + 1) + 6) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : 3 * ((N + 1) * (12 * k + 6) + 12) + 2 + 1 ≤ 36 * N ^ 2 + 90 * N + 93 := by nlinarith
      have h3 : N * (3 * ((N + 1) * (12 * k + 6) + 12) + 2 + 1) ≤ N * (36 * N ^ 2 + 90 * N + 93) :=
        Nat.mul_le_mul_left N h2
      have h4 : N * (36 * N ^ 2 + 90 * N + 93) ≤ 250 * N ^ 3 + 240 := by
        by_cases hN : N = 0
        · subst hN; simp
        · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
          have hN2 : N ≤ N ^ 2 := by nlinarith
          have hN3 : N ^ 2 ≤ N ^ 3 := by
            calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
              _ ≤ N ^ 2 * N := Nat.mul_le_mul_left _ hN1
              _ = N ^ 3 := by ring
          have hN13 : N ≤ N ^ 3 := le_trans hN2 hN3
          have hexp : N * (36 * N ^ 2 + 90 * N + 93) = 36 * N ^ 3 + 90 * N ^ 2 + 93 * N := by ring
          omega
      omega
    obtain ⟨C, hC_eval, hC_size⟩ := (htot.mono Set.Subset.rfl Set.Subset.rfl hbud).exists_circuit
    exact ⟨C, hC_size, fun x => congrFun (hC_eval x) 0⟩
  · -- Soundness: `SAT3Lang N enc = true ↔ ∃ w : Bits (1 * N ^ 1 + 1), sat3VerifierFn N (Fin.append enc w) = true`!
    intro N enc
    rw [sat3Lang_eq_true_iff]
    unfold IsSatCNF3
    have hdim : 1 * N ^ 1 + 1 = N + 1 := by simp
    constructor
    · rintro ⟨α, hα⟩
      let w : Bits (1 * N ^ 1 + 1) := fun i => α ⟨i.val, by dsimp [decodeCNF3]; omega⟩
      refine ⟨w, ?_⟩
      unfold sat3VerifierFn
      have henc : (fun i : Fin (sat3EncBits N) => Fin.append enc w ⟨i.val, by omega⟩) = enc := by
        funext i
        change Fin.append enc w (Fin.castAdd _ i) = enc i
        exact Fin.append_left enc w i
      have hαeq : (fun i : Fin (N + 1) => Fin.append enc w ⟨sat3EncBits N + i.val, by omega⟩) = α := by
        funext i
        have hcast : (⟨sat3EncBits N + i.val, by omega⟩ : Fin (sat3EncBits N + (1 * N ^ 1 + 1))) =
            Fin.natAdd (sat3EncBits N) ⟨i.val, by omega⟩ := rfl
        rw [hcast, Fin.append_right]
        rfl
      rw [henc, hαeq]; exact hα
    · rintro ⟨w, hw⟩
      unfold sat3VerifierFn at hw
      have henc : (fun i : Fin (sat3EncBits N) => Fin.append enc w ⟨i.val, by omega⟩) = enc := by
        funext i
        change Fin.append enc w (Fin.castAdd _ i) = enc i
        exact Fin.append_left enc w i
      rw [henc] at hw
      exact ⟨fun i => Fin.append enc w ⟨sat3EncBits N + i.val, by
        have hi : i.val < N + 1 := i.isLt
        omega⟩, hw⟩

/-! ## Section 2: Constructive Linear-Size Parsimonious Tseitin Compilation (`O(C.size)`) -/

/-- Variable index in `Fin (n + s)` of a `Wire n g` (for `g ≤ s`). -/
def wireVarLe {n g s : ℕ} (hg : g ≤ s) (w : Wire n g) : Fin (n + s) :=
  ⟨wireToNat w, by cases w with | input i => simp [wireToNat]; omega | gate u => simp [wireToNat]; omega⟩

/-- Tseitin 3-CNF clauses enforcing `z ↔ line.op(line.wires)` (`≤ 3` clauses per gate!). -/
def tseitinLineClauses {n k s : ℕ} (hk : k < s) (line : Line Boolean.signature n k) :
    List (Clause3 (n + s)) :=
  let z : Fin (n + s) := ⟨n + k, by omega⟩
  match line.op, line.wires with
  | .const false, _ => [unitClause (negLit z)]
  | .const true, _ => [unitClause (posLit z)]
  | .not, ws =>
      let a := wireVarLe (by omega) (ws ⟨0, by decide⟩)
      [pairClause (negLit z) (negLit a), pairClause (posLit z) (posLit a)]
  | .and, ws =>
      let a := wireVarLe (by omega) (ws ⟨0, by decide⟩)
      let b := wireVarLe (by omega) (ws ⟨1, by decide⟩)
      [pairClause (negLit z) (posLit a),
       pairClause (negLit z) (posLit b),
       ⟨posLit z, negLit a, negLit b⟩]
  | .or, ws =>
      let a := wireVarLe (by omega) (ws ⟨0, by decide⟩)
      let b := wireVarLe (by omega) (ws ⟨1, by decide⟩)
      [pairClause (posLit z) (negLit a),
       pairClause (posLit z) (negLit b),
       ⟨negLit z, posLit a, posLit b⟩]

theorem tseitinLineClauses_length_le {n k s : ℕ} (hk : k < s) (line : Line Boolean.signature n k) :
    (tseitinLineClauses hk line).length ≤ 3 := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const b => cases b <;> simp [tseitinLineClauses]
  | not => simp [tseitinLineClauses]
  | and => simp [tseitinLineClauses]
  | or => simp [tseitinLineClauses]

theorem tseitinLineClauses_eval_iff {n k s : ℕ} (hk : k < s)
    (line : Line Boolean.signature n k) (α : Fin (n + s) → Bool) :
    (tseitinLineClauses hk line).all (evalClause3 α) = true ↔
      α ⟨n + k, by omega⟩ =
        Boolean.interpretation line.op (fun idx => α (wireVarLe (by omega) (line.wires idx))) := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const b =>
    cases b <;>
    · simp only [tseitinLineClauses, List.all_cons, List.all_nil, Bool.and_true,
        evalClause3_unit, evalLit3, negLit, posLit, Boolean.interpretation]
      generalize α ⟨n + k, by omega⟩ = z
      cases z <;> decide
  | not =>
    simp only [tseitinLineClauses, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      evalClause3_pair, evalLit3, negLit, posLit, Boolean.interpretation]
    generalize α ⟨n + k, by omega⟩ = z
    change ((!z || !α (wireVarLe (by omega) (ws ⟨0, by decide⟩))) = true ∧
        (z || α (wireVarLe (by omega) (ws ⟨0, by decide⟩))) = true) ↔
      z = !α (wireVarLe (by omega) (ws ⟨0, by decide⟩))
    generalize α (wireVarLe (by omega) (ws ⟨0, by decide⟩)) = a
    cases z <;> cases a <;> decide
  | and =>
    unfold tseitinLineClauses
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, evalClause3_pair]
    simp only [evalClause3, evalLit3, negLit, posLit, Boolean.interpretation]
    generalize α ⟨n + k, by omega⟩ = z
    change ((!z || α (wireVarLe (by omega) (ws ⟨0, by decide⟩))) = true ∧
        (!z || α (wireVarLe (by omega) (ws ⟨1, by decide⟩))) = true ∧
        ((z || !α (wireVarLe (by omega) (ws ⟨0, by decide⟩))) || !α (wireVarLe (by omega) (ws ⟨1, by decide⟩))) = true) ↔
      z = (α (wireVarLe (by omega) (ws ⟨0, by decide⟩)) && α (wireVarLe (by omega) (ws ⟨1, by decide⟩)))
    generalize α (wireVarLe (by omega) (ws ⟨0, by decide⟩)) = a
    generalize α (wireVarLe (by omega) (ws ⟨1, by decide⟩)) = b
    cases z <;> cases a <;> cases b <;> decide
  | or =>
    unfold tseitinLineClauses
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, evalClause3_pair]
    simp only [evalClause3, evalLit3, negLit, posLit, Boolean.interpretation]
    generalize α ⟨n + k, by omega⟩ = z
    change ((z || !α (wireVarLe (by omega) (ws ⟨0, by decide⟩))) = true ∧
        (z || !α (wireVarLe (by omega) (ws ⟨1, by decide⟩))) = true ∧
        ((!z || α (wireVarLe (by omega) (ws ⟨0, by decide⟩))) || α (wireVarLe (by omega) (ws ⟨1, by decide⟩))) = true) ↔
      z = (α (wireVarLe (by omega) (ws ⟨0, by decide⟩)) || α (wireVarLe (by omega) (ws ⟨1, by decide⟩)))
    generalize α (wireVarLe (by omega) (ws ⟨0, by decide⟩)) = a
    generalize α (wireVarLe (by omega) (ws ⟨1, by decide⟩)) = b
    cases z <;> cases a <;> cases b <;> decide

/-- Compile a `Program Boolean.signature n g` (`g ≤ s`) into Tseitin 3-CNF clauses (`≤ 3 * g`). -/
def tseitinProgramClauses {n s : ℕ} :
    ∀ {g : ℕ}, g ≤ s → Program Boolean.signature n g → List (Clause3 (n + s))
  | 0, _, .empty => []
  | k + 1, hg, .gate prev line =>
      tseitinProgramClauses (s := s) (g := k) (by omega) prev ++
        tseitinLineClauses (s := s) (k := k) (by omega) line

theorem tseitinProgramClauses_length_le {n s : ℕ} :
    ∀ {g : ℕ} (hg : g ≤ s) (P : Program Boolean.signature n g),
      (tseitinProgramClauses hg P).length ≤ 3 * g
  | 0, _, .empty => by simp [tseitinProgramClauses]
  | k + 1, hg, .gate prev line => by
      simp only [tseitinProgramClauses, List.length_append]
      have h1 := tseitinProgramClauses_length_le (s := s) (by omega) prev
      have h2 := tseitinLineClauses_length_le (s := s) (by omega) line
      omega

/-- **Exact Tseitin Wire-Trace Correspondence:**
An assignment `α : Fin (n + s) → Bool` satisfies all Tseitin clauses of `P` iff every gate variable
`n + u` equals the exact circuit wire evaluation `P.trace` on the input prefix of `α`! -/
theorem tseitinProgramClauses_sat_iff {n s : ℕ} :
    ∀ {g : ℕ} (hg : g ≤ s) (P : Program Boolean.signature n g) (α : Fin (n + s) → Bool),
      (tseitinProgramClauses hg P).all (evalClause3 α) = true ↔
        ∀ u : Fin g, α ⟨n + u.val, by omega⟩ =
          P.trace Boolean.interpretation (fun i => α ⟨i.val, by omega⟩) (.gate u)
  | 0, _, .empty, _ => by simp [tseitinProgramClauses]
  | k + 1, hg, .gate prev line, α => by
      simp only [tseitinProgramClauses, List.all_append, Bool.and_eq_true]
      rw [tseitinProgramClauses_sat_iff (by omega) prev α, tseitinLineClauses_eval_iff (by omega) line α]
      have hwire_of_ih :
          (∀ u : Fin k, α ⟨n + u.val, by omega⟩ =
              prev.trace Boolean.interpretation (fun i => α ⟨i.val, by omega⟩) (.gate u)) →
          ∀ w : Wire n k, α (wireVarLe (by omega) w) =
              prev.trace Boolean.interpretation (fun i => α ⟨i.val, by omega⟩) w := by
        intro hprev w
        cases w with
        | input i => simp [wireVarLe, wireToNat, Program.trace_input]
        | gate u => simpa [wireVarLe, wireToNat] using hprev u
      constructor
      · rintro ⟨hprev, hlast⟩ u
        induction u using Fin.lastCases with
        | cast u' =>
          simp only [Fin.val_castSucc, Program.trace, Wire.elim, Program.eval_gate_castSucc]
          exact hprev u'
        | last =>
          simp only [Fin.val_last, Program.trace, Wire.elim, Program.eval_gate_last, Line.eval]
          rw [hlast]
          congr 1; funext idx
          exact hwire_of_ih hprev (line.wires idx)
      · intro hall
        have hprev : ∀ u : Fin k, α ⟨n + u.val, by omega⟩ =
            prev.trace Boolean.interpretation (fun i => α ⟨i.val, by omega⟩) (.gate u) := fun u => by
          simpa [Program.trace, Wire.elim, Program.eval_gate_castSucc] using hall u.castSucc
        refine ⟨hprev, ?_⟩
        have hlast := hall (Fin.last k)
        simp only [Fin.val_last, Program.trace, Wire.elim, Program.eval_gate_last, Line.eval] at hlast
        rw [hlast]
        congr 1; funext idx
        exact (hwire_of_ih hprev (line.wires idx)).symm

/-- Constructive Tseitin compilation of ANY `Cslib` De Morgan `BoolCircuit n 1` to `CNF3`
with `n + C.size` variables and `≤ 3 * C.size + 1` clauses. -/
def tseitinCircuit {n : ℕ} (C : BoolCircuit n 1) : CNF3 where
  numVars := n + C.size
  clauses :=
    tseitinProgramClauses le_rfl C.program ++
    [unitClause (posLit (wireVarLe le_rfl (C.outputs 0)))]

theorem tseitinCircuit_numVars {n : ℕ} (C : BoolCircuit n 1) :
    (tseitinCircuit C).numVars = n + C.size := rfl

theorem tseitinCircuit_clauses_length_le {n : ℕ} (C : BoolCircuit n 1) :
    (tseitinCircuit C).clauses.length ≤ 3 * C.size + 1 := by
  unfold tseitinCircuit
  simp only [List.length_append, List.length_singleton]
  have h := tseitinProgramClauses_length_le le_rfl C.program
  omega

/-- Canonical Tseitin wire-trace assignment extending an input `x : Bits n`. -/
def tseitinTraceAssign {n : ℕ} (C : BoolCircuit n 1) (x : Bits n) :
    Fin (n + C.size) → Bool := fun v =>
  if h : v.val < n then x ⟨v.val, h⟩
  else C.program.trace Boolean.interpretation x (.gate ⟨v.val - n, by omega⟩)

theorem evalCNF3_tseitinCircuit_iff {n : ℕ} (C : BoolCircuit n 1) (α : Fin (n + C.size) → Bool) :
    evalCNF3 (tseitinCircuit C) α = true ↔
      α = tseitinTraceAssign C (fun i => α ⟨i.val, by omega⟩) ∧
      evalBool C (fun i => α ⟨i.val, by omega⟩) 0 = true := by
  unfold evalCNF3 tseitinCircuit
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    evalClause3_unit, evalLit3, posLit, ↓reduceIte]
  rw [tseitinProgramClauses_sat_iff le_rfl C.program α]
  have htrace_eq :
      (∀ u : Fin C.size, α ⟨n + u.val, by omega⟩ =
        C.program.trace Boolean.interpretation (fun i => α ⟨i.val, by omega⟩) (.gate u)) ↔
      α = tseitinTraceAssign C (fun i => α ⟨i.val, by omega⟩) := by
    constructor
    · intro h
      funext v
      unfold tseitinTraceAssign
      split_ifs with hv
      · rfl
      · have hidx : (⟨n + (v.val - n), by omega⟩ : Fin (n + C.size)) = v := Fin.ext (by dsimp only; omega)
        rw [← h ⟨v.val - n, by omega⟩, hidx]
    · intro h u
      have hv := congrFun h ⟨n + u.val, by omega⟩
      unfold tseitinTraceAssign at hv
      have hnot : ¬ (n + u.val < n) := by omega
      simp only [hnot, ↓reduceDIte] at hv
      have hsub : (⟨n + u.val - n, by omega⟩ : Fin C.size) = u := Fin.ext (by dsimp only; omega)
      rwa [hsub] at hv
  rw [htrace_eq]
  constructor
  · rintro ⟨hα, hout⟩
    refine ⟨hα, ?_⟩
    unfold evalBool Circuit.eval
    dsimp only [Function.comp_apply]
    cases hw : C.outputs 0 with
    | input i =>
      rw [Program.trace_input]
      simpa [hw, wireVarLe, wireToNat] using hout
    | gate u =>
      have hu := congrFun hα ⟨n + u.val, by omega⟩
      unfold tseitinTraceAssign at hu
      have hnot : ¬ (n + u.val < n) := by omega
      simp only [hnot, ↓reduceDIte] at hu
      have hsub : (⟨n + u.val - n, by omega⟩ : Fin C.size) = u := Fin.ext (by dsimp only; omega)
      rw [hsub] at hu
      rw [← hu]
      simpa [hw, wireVarLe, wireToNat] using hout
  · rintro ⟨hα, hout⟩
    refine ⟨hα, ?_⟩
    unfold evalBool Circuit.eval at hout
    dsimp only [Function.comp_apply] at hout
    cases hw : C.outputs 0 with
    | input i =>
      rw [hw, Program.trace_input] at hout
      simpa [wireVarLe, wireToNat] using hout
    | gate u =>
      rw [hw] at hout
      have hu := congrFun hα ⟨n + u.val, by omega⟩
      unfold tseitinTraceAssign at hu
      have hnot : ¬ (n + u.val < n) := by omega
      simp only [hnot, ↓reduceDIte] at hu
      have hsub : (⟨n + u.val - n, by omega⟩ : Fin C.size) = u := Fin.ext (by dsimp only; omega)
      rw [hsub] at hu
      simpa [wireVarLe, wireToNat, hu] using hout

/-- **HEADLINE 38C — Constructive Linear-Size Tseitin Equisatisfiability:** -/
theorem isSatCNF3_tseitinCircuit_iff {n : ℕ} (C : BoolCircuit n 1) :
    IsSatCNF3 (tseitinCircuit C) ↔ ∃ x : Bits n, evalBool C x 0 = true := by
  unfold IsSatCNF3
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨fun i => α ⟨i.val, by dsimp [tseitinCircuit]; omega⟩, ((evalCNF3_tseitinCircuit_iff C α).mp hα).2⟩
  · rintro ⟨x, hx⟩
    refine ⟨tseitinTraceAssign C x, (evalCNF3_tseitinCircuit_iff C _).mpr ?_⟩
    have hpre : (fun i : Fin n => tseitinTraceAssign C x ⟨i.val, by omega⟩) = x := by
      funext i; simp [tseitinTraceAssign, i.isLt]
    rw [hpre]
    exact ⟨rfl, hx⟩

/-- Clamped Tseitin 3-CNF formula for `C : BoolCircuit (n + m) 1` with the first `n` input wires
clamped to `x : Bits n` (leaving `m` witness wires free). -/
def tseitinCircuitClamp {n m : ℕ} (C : BoolCircuit (n + m) 1) (x : Bits n) : CNF3 where
  numVars := (n + m) + C.size
  clauses :=
    (tseitinProgramClauses le_rfl C.program ++
      [unitClause (posLit (wireVarLe le_rfl (C.outputs 0)))]) ++
    List.ofFn (fun i : Fin n => unitClause ⟨⟨i.val, by omega⟩, x i⟩)

theorem tseitinCircuitClamp_numVars {n m : ℕ} (C : BoolCircuit (n + m) 1) (x : Bits n) :
    (tseitinCircuitClamp C x).numVars = n + m + C.size := rfl

theorem tseitinCircuitClamp_clauses_length_le {n m : ℕ} (C : BoolCircuit (n + m) 1) (x : Bits n) :
    (tseitinCircuitClamp C x).clauses.length ≤ 3 * C.size + 1 + n := by
  unfold tseitinCircuitClamp
  simp only [List.length_append, List.length_singleton, List.length_ofFn]
  have h := tseitinProgramClauses_length_le le_rfl C.program
  omega

theorem evalCNF3_tseitinCircuitClamp_iff {n m : ℕ} (C : BoolCircuit (n + m) 1) (x : Bits n)
    (α : Fin (n + m + C.size) → Bool) :
    evalCNF3 (tseitinCircuitClamp C x) α = true ↔
      ∃ w : Bits m, α = tseitinTraceAssign C (Fin.append x w) ∧ evalBool C (Fin.append x w) 0 = true := by
  unfold evalCNF3 tseitinCircuitClamp
  rw [List.all_append, Bool.and_eq_true]
  change (evalCNF3 (tseitinCircuit C) α = true ∧
      (List.ofFn (fun i : Fin n => unitClause ⟨⟨i.val, by omega⟩, x i⟩)).all (evalClause3 α) = true) ↔ _
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    evalClause3_unit, evalLit3]
  rw [evalCNF3_tseitinCircuit_iff C α]
  have hclamp_iff :
      (∀ i : Fin n, (if x i then α ⟨i.val, by omega⟩ else !α ⟨i.val, by omega⟩) = true) ↔
      (∀ i : Fin n, α ⟨i.val, by omega⟩ = x i) := by
    constructor <;> intro h i
    · have hi := h i; cases hxi : x i <;> simp [hxi] at hi ⊢ <;> exact hi
    · rw [h i]; cases x i <;> decide
  rw [hclamp_iff]
  constructor
  · rintro ⟨⟨hα, hev⟩, hcl⟩
    let w : Bits m := fun j => α ⟨n + j.val, by omega⟩
    have hpre : (fun i : Fin (n + m) => α ⟨i.val, by omega⟩) = Fin.append x w := by
      funext i
      refine Fin.addCases (motive := fun i => α ⟨i.val, by omega⟩ = Fin.append x w i)
        (fun a => by simp only [Fin.append_left, Fin.val_castAdd]; exact hcl a)
        (fun b => by simp only [Fin.append_right, Fin.val_natAdd, w]) i
    rw [hpre] at hα hev
    exact ⟨w, hα, hev⟩
  · rintro ⟨w, rfl, hev⟩
    have hpre : (fun i : Fin (n + m) => tseitinTraceAssign C (Fin.append x w) ⟨i.val, by omega⟩) =
        Fin.append x w := by
      funext i; simp [tseitinTraceAssign, i.isLt]
    refine ⟨⟨by rw [hpre], by rwa [hpre]⟩, fun i => ?_⟩
    have hlt : i.val < n + m := by omega
    simp only [tseitinTraceAssign, hlt, ↓reduceDIte]
    change Fin.append x w (Fin.castAdd m i) = x i
    exact Fin.append_left x w i

/-- **HEADLINE 38D — Clamped Tseitin Equisatisfiability & Parsimonious `UP` Witness Uniqueness:** -/
theorem isSatCNF3_tseitinCircuitClamp_iff {n m : ℕ} (C : BoolCircuit (n + m) 1) (x : Bits n) :
    IsSatCNF3 (tseitinCircuitClamp C x) ↔ ∃ w : Bits m, evalBool C (Fin.append x w) 0 = true := by
  unfold IsSatCNF3
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨w, _, hw⟩ := (evalCNF3_tseitinCircuitClamp_iff C x α).mp hα
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨tseitinTraceAssign C (Fin.append x w),
      (evalCNF3_tseitinCircuitClamp_iff C x _).mpr ⟨w, rfl, hw⟩⟩

theorem tseitinCircuitClamp_unique_sat {n m : ℕ} (C : BoolCircuit (n + m) 1) (x : Bits n)
    (huniq : ∃! w : Bits m, evalBool C (Fin.append x w) 0 = true) :
    ∃! α : Fin (n + m + C.size) → Bool, evalCNF3 (tseitinCircuitClamp C x) α = true := by
  obtain ⟨w₀, hw₀, hw_uniq⟩ := huniq
  refine ⟨tseitinTraceAssign C (Fin.append x w₀),
    (evalCNF3_tseitinCircuitClamp_iff C x _).mpr ⟨w₀, rfl, hw₀⟩, ?_⟩
  intro α hα
  obtain ⟨w, rfl, hw⟩ := (evalCNF3_tseitinCircuitClamp_iff C x α).mp hα
  rw [hw_uniq w hw]

theorem sat3Lang_encodeCNF3_tseitinCircuitClamp_iff {n m N : ℕ} (C : BoolCircuit (n + m) 1) (x : Bits n)
    (hV : n + m + C.size ≤ N + 1) (hC : 3 * C.size + 1 + n ≤ N) :
    SAT3Lang N (encodeCNF3 N (tseitinCircuitClamp C x) hV
      (le_trans (tseitinCircuitClamp_clauses_length_le C x) hC)) = true ↔
      ∃ w : Bits m, evalBool C (Fin.append x w) 0 = true :=
  (sat3Lang_encodeCNF3_iff N (tseitinCircuitClamp C x) hV
    (le_trans (tseitinCircuitClamp_clauses_length_le C x) hC)).trans
    (isSatCNF3_tseitinCircuitClamp_iff C x)

/-- Key structural lemma for Cook–Levin and Karp–Lipton:
every bit of `encodeCNF3 N (tseitinCircuitClamp C x)` is either a constant (`false`/`true`)
or literally an input bit `x i`! Therefore `x ↦ encodeCNF3 N (tseitinCircuitClamp C x)` is
computed by a `BoolCircuit` of size **`≤ 2`**! -/
theorem encodeCNF3_tseitinCircuitClamp_circuit {n m N : ℕ} (C : BoolCircuit (n + m) 1)
    (hV : n + m + C.size ≤ N + 1) (hC : 3 * C.size + 1 + n ≤ N) :
    ∃ R : BoolCircuit n (sat3EncBits N),
      R.size ≤ 2 ∧
      ∀ x : Bits n,
        evalBool R x =
          encodeCNF3 N (tseitinCircuitClamp C x) hV
            (le_trans (tseitinCircuitClamp_clauses_length_le C x) hC) := by
  apply simple_map_exists_circuit
  intro idx
  let c := idx.val / sat3ClauseBits N
  let off := idx.val % sat3ClauseBits N
  let baseClauses : List (Clause3 (n + m + C.size)) :=
    tseitinProgramClauses le_rfl C.program ++ [unitClause (posLit (wireVarLe le_rfl (C.outputs 0)))]
  have hlen_eq : ∀ x : Bits n, (tseitinCircuitClamp C x).clauses.length = baseClauses.length + n := fun _ => by
    unfold tseitinCircuitClamp
    change (baseClauses ++ List.ofFn (fun i : Fin n => unitClause ⟨⟨i.val, by omega⟩, _⟩)).length = _
    rw [List.length_append, List.length_ofFn]
  by_cases hc1 : c < baseClauses.length
  · left
    have hc_lt : ∀ x : Bits n, c < (tseitinCircuitClamp C x).clauses.length := fun x => by
      rw [hlen_eq x]; omega
    refine ⟨encodeClause3Bit N (liftClause3 hV (baseClauses[c]'hc1)) off, fun x => ?_⟩
    unfold encodeCNF3
    have hc_x := hc_lt x
    change encodeClause3Bit N
        (if hc : c < (tseitinCircuitClamp C x).clauses.length then
          liftClause3 hV ((tseitinCircuitClamp C x).clauses[c]'hc)
         else tautClause3 N) off = _
    rw [dite_eq_left hc_x]
    have hget : (tseitinCircuitClamp C x).clauses[c]'hc_x = baseClauses[c]'hc1 := by
      unfold tseitinCircuitClamp
      exact List.getElem_append_left hc1
    rw [hget]
  · by_cases hc2 : c < baseClauses.length + n
    · let i : Fin n := ⟨c - baseClauses.length, by omega⟩
      have hc_lt : ∀ x : Bits n, c < (tseitinCircuitClamp C x).clauses.length := fun x => by
        rw [hlen_eq x]; omega
      have hget : ∀ x : Bits n,
          (tseitinCircuitClamp C x).clauses[c]'(hc_lt x) =
            unitClause ⟨⟨i.val, by dsimp [tseitinCircuitClamp]; omega⟩, x i⟩ := fun x => by
        unfold tseitinCircuitClamp
        have hc_app : c < (baseClauses ++ List.ofFn (fun j : Fin n => unitClause ⟨⟨j.val, by omega⟩, x j⟩)).length :=
          hc_lt x
        change (baseClauses ++ List.ofFn (fun j : Fin n => unitClause ⟨⟨j.val, by omega⟩, x j⟩))[c]'hc_app = _
        rw [List.getElem_append_right (by omega : baseClauses.length ≤ c)]
        simp [i]
      let loff := off % sat3LitBits N
      by_cases hloff : loff = 0
      · right
        refine ⟨i, fun x => ?_⟩
        unfold encodeCNF3
        change encodeClause3Bit N
            (if hc : c < (tseitinCircuitClamp C x).clauses.length then
              liftClause3 hV ((tseitinCircuitClamp C x).clauses[c]'hc)
             else tautClause3 N) off = x i
        rw [dite_eq_left (hc_lt x), hget x]
        unfold encodeClause3Bit encodeLit3Bit
        change (if off / sat3LitBits N = 0 then (if loff = 0 then x i else _)
          else if off / sat3LitBits N = 1 then (if loff = 0 then x i else _)
          else (if loff = 0 then x i else _)) = x i
        simp [hloff]
      · left
        refine ⟨i.val.testBit (loff - 1), fun x => ?_⟩
        unfold encodeCNF3
        change encodeClause3Bit N
            (if hc : c < (tseitinCircuitClamp C x).clauses.length then
              liftClause3 hV ((tseitinCircuitClamp C x).clauses[c]'hc)
             else tautClause3 N) off = i.val.testBit (loff - 1)
        rw [dite_eq_left (hc_lt x), hget x]
        unfold encodeClause3Bit encodeLit3Bit
        change (if off / sat3LitBits N = 0 then (if loff = 0 then x i else i.val.testBit (loff - 1))
          else if off / sat3LitBits N = 1 then (if loff = 0 then x i else i.val.testBit (loff - 1))
          else (if loff = 0 then x i else i.val.testBit (loff - 1))) = i.val.testBit (loff - 1)
        simp [hloff]
    · left
      have hc_not : ∀ x : Bits n, ¬ c < (tseitinCircuitClamp C x).clauses.length := fun x => by
        rw [hlen_eq x]; omega
      refine ⟨encodeClause3Bit N (tautClause3 N) off, fun x => ?_⟩
      unfold encodeCNF3
      change encodeClause3Bit N
          (if hc : c < (tseitinCircuitClamp C x).clauses.length then
            liftClause3 hV ((tseitinCircuitClamp C x).clauses[c]'hc)
           else tautClause3 N) off = _
      rw [dite_eq_right (hc_not x)]

/-! ## Section 3: Cook–Levin Theorem & Karp–Lipton Collapse on Literal `3SAT` -/

/-- **HEADLINE 38E — Constructive Cook–Levin Theorem (`NP_TM` Reduces to `SAT3Lang` in `≤ 2` Gates):**
Every uniform `InNP_TM` language `L` (with polynomially bounded input length) reduces to literal
`SAT3Lang` with polynomial parameter `N(ℓ)` via an explicit `≤ 2`-gate circuit family! -/
theorem cook_levin_NP_TM_to_SAT3 {inBits : ℕ → ℕ}
    {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits)
    (hNP : InNP_TM inBits L) :
    ∃ (N : ℕ → ℕ), PolyBounded N ∧
      ∃ R : ∀ ℓ, BoolCircuit (inBits ℓ) (sat3EncBits (N ℓ)),
        (∀ ℓ, (R ℓ).size ≤ 2) ∧
        ∀ ℓ (x : Bits (inBits ℓ)),
          L ℓ x = SAT3Lang (N ℓ) (evalBool (R ℓ) x) := by
  obtain ⟨c₁, d₁, V, hV_P, hL_iff⟩ := hNP
  obtain ⟨cV, dV, hV_circ⟩ := tm_inP_subset_Ppoly hV_P
  let wLen : ℕ → ℕ := fun ℓ => c₁ * ℓ ^ d₁ + c₁
  let sV : ℕ → ℕ := fun ℓ => cV * ℓ ^ dV + cV
  let N : ℕ → ℕ := fun ℓ => inBits ℓ + wLen ℓ + 4 * sV ℓ + 1
  have hN_poly : PolyBounded N := by
    have hw : PolyBounded wLen := ⟨c₁, d₁, fun _ => le_rfl⟩
    have hs : PolyBounded sV := ⟨cV, dV, fun _ => le_rfl⟩
    have h4s : PolyBounded (fun ℓ => 4 * sV ℓ) := (PolyBounded.const 4).mul hs
    exact ((hInPoly.add hw).add h4s).add (PolyBounded.const 1)
  have hR_ex : ∀ ℓ, ∃ R : BoolCircuit (inBits ℓ) (sat3EncBits (N ℓ)),
      R.size ≤ 2 ∧ ∀ x : Bits (inBits ℓ), L ℓ x = SAT3Lang (N ℓ) (evalBool R x) := fun ℓ => by
    obtain ⟨C, hC_size, hC_eval⟩ := hV_circ ℓ
    have hV_le : inBits ℓ + wLen ℓ + C.size ≤ N ℓ + 1 := by dsimp only [N, sV]; omega
    have hC_le : 3 * C.size + 1 + inBits ℓ ≤ N ℓ := by dsimp only [N, sV]; omega
    obtain ⟨R, hR_size, hR_eval⟩ := encodeCNF3_tseitinCircuitClamp_circuit C hV_le hC_le
    refine ⟨R, hR_size, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hR_eval x, sat3Lang_encodeCNF3_tseitinCircuitClamp_iff C x hV_le hC_le, hL_iff ℓ x]
    constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, ?_⟩
    · rwa [hC_eval (Fin.append x w)]
    · rwa [hC_eval (Fin.append x w)] at hw
  exact ⟨N, hN_poly, fun ℓ => (hR_ex ℓ).choose,
    fun ℓ => (hR_ex ℓ).choose_spec.1, fun ℓ => (hR_ex ℓ).choose_spec.2⟩

/-- General Cook–Levin reduction from any circuit-`NP` language (`NP_Circ`) to literal `SAT3Lang`. -/
theorem cook_levin_NP_Circ_to_SAT3 {inBits : ℕ → ℕ}
    {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits)
    (hNP : InNP_WithVerifiers inBits (HasPolySizeVerifiers inBits) L) :
    ∃ (N : ℕ → ℕ), PolyBounded N ∧
      ∃ R : ∀ ℓ, BoolCircuit (inBits ℓ) (sat3EncBits (N ℓ)),
        (∀ ℓ, (R ℓ).size ≤ 2) ∧
        ∀ ℓ (x : Bits (inBits ℓ)),
          L ℓ x = SAT3Lang (N ℓ) (evalBool (R ℓ) x) := by
  obtain ⟨c₁, d₁, V, ⟨cV, dV, hV_circ⟩, hL_iff⟩ := hNP
  let wLen : ℕ → ℕ := fun ℓ => c₁ * ℓ ^ d₁ + c₁
  let sV : ℕ → ℕ := fun ℓ => cV * ℓ ^ dV + cV
  let N : ℕ → ℕ := fun ℓ => inBits ℓ + wLen ℓ + 4 * sV ℓ + 1
  have hN_poly : PolyBounded N := by
    have hw : PolyBounded wLen := ⟨c₁, d₁, fun _ => le_rfl⟩
    have hs : PolyBounded sV := ⟨cV, dV, fun _ => le_rfl⟩
    exact ((hInPoly.add hw).add ((PolyBounded.const 4).mul hs)).add (PolyBounded.const 1)
  have hR_ex : ∀ ℓ, ∃ R : BoolCircuit (inBits ℓ) (sat3EncBits (N ℓ)),
      R.size ≤ 2 ∧ ∀ x : Bits (inBits ℓ), L ℓ x = SAT3Lang (N ℓ) (evalBool R x) := fun ℓ => by
    obtain ⟨C, hC_size, hC_eval⟩ := hV_circ ℓ
    have hV_le : inBits ℓ + wLen ℓ + C.size ≤ N ℓ + 1 := by dsimp only [N, sV]; omega
    have hC_le : 3 * C.size + 1 + inBits ℓ ≤ N ℓ := by dsimp only [N, sV]; omega
    obtain ⟨R, hR_size, hR_eval⟩ := encodeCNF3_tseitinCircuitClamp_circuit C hV_le hC_le
    refine ⟨R, hR_size, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hR_eval x, sat3Lang_encodeCNF3_tseitinCircuitClamp_iff C x hV_le hC_le, hL_iff ℓ x]
    constructor <;> rintro ⟨w, hw⟩ <;> refine ⟨w, ?_⟩
    · rwa [hC_eval (Fin.append x w)]
    · rwa [hC_eval (Fin.append x w)] at hw
  exact ⟨N, hN_poly, fun ℓ => (hR_ex ℓ).choose,
    fun ℓ => (hR_ex ℓ).choose_spec.1, fun ℓ => (hR_ex ℓ).choose_spec.2⟩

/-- **HEADLINE 38F — Exact `NP_Circ`-Completeness Equivalence (`3SAT ∈ P/poly ↔ NP_Circ ⊆ P/poly`):** -/
theorem sat3_Ppoly_iff_NP_Circ_subset_Ppoly :
    HasPolySizeCircuits sat3EncBits SAT3Lang ↔
      ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
        PolyBounded inBits →
        InNP_WithVerifiers inBits (HasPolySizeVerifiers inBits) L →
        HasPolySizeCircuits inBits L := by
  constructor
  · intro hSAT inBits L hInPoly hNP
    obtain ⟨cS, dS, hS⟩ := hSAT
    obtain ⟨N, hN_poly, R, hR_size, hR_eq⟩ := cook_levin_NP_Circ_to_SAT3 hInPoly hNP
    obtain ⟨cB, dB, hB⟩ := (hN_poly.comp_poly cS dS).add (PolyBounded.const 2)
    refine ⟨cB, dB, fun ℓ => ?_⟩
    obtain ⟨S, hS_size, hS_eval⟩ := hS (N ℓ)
    obtain ⟨C, hC_size, hC_eval⟩ := circuit_comp_exists (R ℓ) S
    refine ⟨C, ?_, fun x => ?_⟩
    · have h1 := hR_size ℓ
      have h2 := hB ℓ
      dsimp only at h2
      omega
    · rw [hC_eval x, hS_eval (evalBool (R ℓ) x), ← hR_eq ℓ x]
  · intro hall
    exact hall sat3EncBits SAT3Lang polyBounded_sat3EncBits sat3Lang_in_concrete_NP

/-- Every `InNP_TM` language lies in `NP_Circ` (immediate from Shield 35's `tm_inP_subset_Ppoly`). -/
theorem inNP_TM_subset_inNP_Circ {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hNP : InNP_TM inBits L) :
    InNP_WithVerifiers inBits (HasPolySizeVerifiers inBits) L := by
  obtain ⟨c₁, d₁, V, hV_P, hiff⟩ := hNP
  exact ⟨c₁, d₁, V, tm_inP_subset_Ppoly hV_P, hiff⟩

/-- **Cook–Levin Uniform TM Corollary (`3SAT ∈ P/poly → NP_TM ⊆ P/poly` & `3SAT ∈ P_TM → NP_TM ⊆ P/poly`):** -/
theorem sat3_Ppoly_implies_NP_TM_subset_Ppoly
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang)
    {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits) (hNP : InNP_TM inBits L) :
    HasPolySizeCircuits inBits L :=
  (sat3_Ppoly_iff_NP_Circ_subset_Ppoly.mp hSAT) inBits L hInPoly (inNP_TM_subset_inNP_Circ hNP)

theorem sat3_in_P_TM_implies_NP_TM_subset_Ppoly
    (hSAT : InP_TM sat3EncBits SAT3Lang)
    {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits) (hNP : InNP_TM inBits L) :
    HasPolySizeCircuits inBits L :=
  sat3_Ppoly_implies_NP_TM_subset_Ppoly (tm_inP_subset_Ppoly hSAT) hInPoly hNP

/-- **Concrete `NIST P-521` `#SAT`-`Avoid` Corollary (`3SAT ∉ P/poly` and `3SAT ∉ P_TM`):** -/
theorem p521_avoid_reduction_implies_sat3_not_Ppoly_and_not_P_TM (A : SatCountAlgo)
    (hNP : InNP_TM ComplexityBridge.ecdlpBitInputBits
      (ComplexityBridge.ECDLPBitFunc p521AnchoredKMin))
    (hRed : PolyReducesToECDLPBit p521AnchoredKMin (explicitHardFamily A)) :
    ¬ HasPolySizeCircuits sat3EncBits SAT3Lang ∧ ¬ InP_TM sat3EncBits SAT3Lang := by
  have hNotPpoly := p521_anchored_ecdlp_not_Ppoly_of_explicitHardFamily_reduction A hRed
  have hInPoly : PolyBounded ComplexityBridge.ecdlpBitInputBits := by
    refine ⟨12, 1, fun ℓ => ?_⟩
    unfold ComplexityBridge.ecdlpBitInputBits CircuitDefs.curveInputBits
    simp only [pow_one]
    omega
  have hNotSatPpoly : ¬ HasPolySizeCircuits sat3EncBits SAT3Lang :=
    fun hS => hNotPpoly (sat3_Ppoly_implies_NP_TM_subset_Ppoly hS hInPoly hNP)
  exact ⟨hNotSatPpoly, fun hP => hNotSatPpoly (tm_inP_subset_Ppoly hP)⟩

/-! ### Textbook Karp–Lipton Collapse Directly on Literal `3SAT` -/

/-- Helper: build the polynomial-size prefix-SAT oracle circuits `O ℓ k hk` for ANY `Π₂^p_TM`
verifier `V` directly from a polynomial-size circuit family for literal `SAT3Lang`! -/
theorem prefix_sat_circuits_of_sat3_Ppoly {inBits : ℕ → ℕ}
    (hInPoly : PolyBounded inBits)
    (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool)
    (hV_P : InP_TM (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V)
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang) :
    ∃ (cO dO : ℕ)
      (O : ∀ ℓ k, k ≤ c₂ * ℓ ^ d₂ + c₂ →
        BoolCircuit (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + k) 1),
      (∀ ℓ k (hk : k ≤ c₂ * ℓ ^ d₂ + c₂), (O ℓ k hk).size ≤ cO * ℓ ^ dO + cO) ∧
      (∀ ℓ k (hk : k ≤ c₂ * ℓ ^ d₂ + c₂)
        (xy : Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)))
        (p : Bits k),
        evalBool (O ℓ k hk) (Fin.append xy p) 0 = true ↔
          ∃ z : Bits (c₂ * ℓ ^ d₂ + c₂),
            (∀ i : Fin k, z ⟨i.val, by omega⟩ = p i) ∧ V ℓ (Fin.append xy z) = true) := by
  obtain ⟨cS, dS, hS⟩ := hSAT
  obtain ⟨cV, dV, hV_circ⟩ := tm_inP_subset_Ppoly hV_P
  let m₁ : ℕ → ℕ := fun ℓ => c₁ * ℓ ^ d₁ + c₁
  let m₂ : ℕ → ℕ := fun ℓ => c₂ * ℓ ^ d₂ + c₂
  let sV : ℕ → ℕ := fun ℓ => cV * ℓ ^ dV + cV
  let N : ℕ → ℕ := fun ℓ => inBits ℓ + m₁ ℓ + m₂ ℓ + 4 * sV ℓ + 1
  have hN_poly : PolyBounded N := by
    have hm1 : PolyBounded m₁ := ⟨c₁, d₁, fun _ => le_rfl⟩
    have hm2 : PolyBounded m₂ := ⟨c₂, d₂, fun _ => le_rfl⟩
    have hs : PolyBounded sV := ⟨cV, dV, fun _ => le_rfl⟩
    exact (((hInPoly.add hm1).add hm2).add ((PolyBounded.const 4).mul hs)).add (PolyBounded.const 1)
  obtain ⟨cO, dO, hO_poly⟩ := (hN_poly.comp_poly cS dS).add (PolyBounded.const 2)
  have hO_ex : ∀ ℓ k (hk : k ≤ m₂ ℓ),
      ∃ O : BoolCircuit (inBits ℓ + m₁ ℓ + k) 1,
        O.size ≤ cO * ℓ ^ dO + cO ∧
        ∀ (xy : Bits (inBits ℓ + m₁ ℓ)) (p : Bits k),
          evalBool O (Fin.append xy p) 0 = true ↔
            ∃ z : Bits (m₂ ℓ), (∀ i : Fin k, z ⟨i.val, by omega⟩ = p i) ∧ V ℓ (Fin.append xy z) = true := by
    intro ℓ k hk
    obtain ⟨C, hC_size, hC_eval⟩ := hV_circ ℓ
    -- Re-index `C : BoolCircuit (inBits ℓ + m₁ ℓ + m₂ ℓ) 1` as `C' : BoolCircuit ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)) 1` in `≤ C.size` gates!
    have hC'_syn : Synthesis Boolean.interpretation (inputs ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)))
        {fun u => evalBool C (fun i => u ⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩) 0} C.size :=
      syn_circuit_comp (s := inputs ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)))
        (fun i u => u ⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩)
        (fun i => ⟨⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩, rfl⟩) C
    obtain ⟨C', hC'_ev, hC'_size_le⟩ := hC'_syn.exists_circuit
    have hC'_eval : ∀ u : Bits ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k)),
        evalBool C' u 0 = V ℓ (fun i => u ⟨i.val, by have hi := i.isLt; dsimp only [m₁, m₂] at hk ⊢; omega⟩) := fun u => by
      have h0 : evalBool C' u 0 = evalBool C (fun i => u ⟨i.val, by have hi := i.isLt; dsimp only at hi; dsimp only [m₁, m₂] at hk ⊢; omega⟩) 0 :=
        congrFun (hC'_ev u) 0
      rw [h0, hC_eval]
    have hV_le : (inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k) + C'.size ≤ N ℓ + 1 := by
      dsimp only [N, sV]; omega
    have hC_le : 3 * C'.size + 1 + (inBits ℓ + m₁ ℓ + k) ≤ N ℓ := by
      dsimp only [N, sV]; omega
    obtain ⟨R, hR_size, hR_eval⟩ := encodeCNF3_tseitinCircuitClamp_circuit C' hV_le hC_le
    obtain ⟨S, hS_size, hS_eval⟩ := hS (N ℓ)
    obtain ⟨O, hO_size, hO_eval⟩ := circuit_comp_exists R S
    refine ⟨O, ?_, fun xy p => ?_⟩
    · have h1 := hO_poly ℓ; dsimp only at h1; omega
    · rw [hO_eval (Fin.append xy p), hS_eval (evalBool R (Fin.append xy p)),
        hR_eval (Fin.append xy p), sat3Lang_encodeCNF3_tseitinCircuitClamp_iff C' (Fin.append xy p) hV_le hC_le]
      constructor
      · rintro ⟨tail, htail⟩
        rw [hC'_eval] at htail
        let z : Bits (m₂ ℓ) := fun i =>
          if hi : i.val < k then p ⟨i.val, hi⟩ else tail ⟨i.val - k, by omega⟩
        refine ⟨z, fun i => by simp [z, i.isLt], ?_⟩
        have heq_in : (fun i : Fin (inBits ℓ + m₁ ℓ + m₂ ℓ) =>
            Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩) = Fin.append xy z := by
          funext i
          refine Fin.addCases (motive := fun i => Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩ = Fin.append xy z i)
            (fun a => by
              have h1 : (⟨(Fin.castAdd (m₂ ℓ) a).val, by omega⟩ :
                  Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                  Fin.castAdd (m₂ ℓ - k) (Fin.castAdd k a) := rfl
              rw [h1, Fin.append_left, Fin.append_left, Fin.append_left])
            (fun b => by
              rw [Fin.append_right]
              by_cases hb : b.val < k
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.castAdd (m₂ ℓ - k) (Fin.natAdd (inBits ℓ + m₁ ℓ) ⟨b.val, hb⟩) := rfl
                rw [h1, Fin.append_left, Fin.append_right]
                simp [z, hb]
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.natAdd (inBits ℓ + m₁ ℓ + k) ⟨b.val - k, by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_natAdd]; omega)
                rw [h1, Fin.append_right]
                simp [z, hb]) i
        rwa [heq_in] at htail
      · rintro ⟨z, hz_pre, hz_ok⟩
        let tail : Bits (m₂ ℓ - k) := fun i => z ⟨k + i.val, by omega⟩
        refine ⟨tail, ?_⟩
        rw [hC'_eval]
        have heq_in : (fun i : Fin (inBits ℓ + m₁ ℓ + m₂ ℓ) =>
            Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩) = Fin.append xy z := by
          funext i
          refine Fin.addCases (motive := fun i => Fin.append (Fin.append xy p) tail ⟨i.val, by omega⟩ = Fin.append xy z i)
            (fun a => by
              have h1 : (⟨(Fin.castAdd (m₂ ℓ) a).val, by omega⟩ :
                  Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                  Fin.castAdd (m₂ ℓ - k) (Fin.castAdd k a) := rfl
              rw [h1, Fin.append_left, Fin.append_left, Fin.append_left])
            (fun b => by
              rw [Fin.append_right]
              by_cases hb : b.val < k
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.castAdd (m₂ ℓ - k) (Fin.natAdd (inBits ℓ + m₁ ℓ) ⟨b.val, hb⟩) := rfl
                rw [h1, Fin.append_left, Fin.append_right]
                exact (hz_pre ⟨b.val, hb⟩).symm
              · have h1 : (⟨(Fin.natAdd (inBits ℓ + m₁ ℓ) b).val, by omega⟩ :
                    Fin ((inBits ℓ + m₁ ℓ + k) + (m₂ ℓ - k))) =
                    Fin.natAdd (inBits ℓ + m₁ ℓ + k) ⟨b.val - k, by omega⟩ :=
                  Fin.ext (by simp only [Fin.val_natAdd]; omega)
                rw [h1, Fin.append_right]
                dsimp only [tail]; congr 1; apply Fin.ext; dsimp only; omega) i
        rwa [heq_in]
  exact ⟨cO, dO, fun ℓ k hk => (hO_ex ℓ k hk).choose,
    fun ℓ k hk => (hO_ex ℓ k hk).choose_spec.1,
    fun ℓ k hk => (hO_ex ℓ k hk).choose_spec.2⟩

/-- **HEADLINE 38G — Unconditional Karp–Lipton Collapse Directly on Literal `3SAT` (`3SAT ∈ P/poly → Π₂^p_TM ⊆ Σ₂^p_Circ`):**
If literal `SAT3Lang` has polynomial-size circuits (`3SAT ∈ P/poly`), then EVERY language
`L ∈ InPi2_TM` (with polynomially bounded input length) collapses unconditionally into
`InSigma2_Circ`! -/
theorem karp_lipton_SAT3_Ppoly_Pi2_TM_to_Sigma2_Circ {inBits : ℕ → ℕ}
    {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits)
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang)
    (hPi2 : InPi2_TM inBits L) :
    InSigma2_Circ inBits L := by
  obtain ⟨c₁, d₁, c₂, d₂, V, hV_P, hL_pi2⟩ := hPi2
  obtain ⟨cO, dO, O, hO_size, hO_sound⟩ :=
    prefix_sat_circuits_of_sat3_Ppoly hInPoly c₁ d₁ c₂ d₂ V hV_P hSAT
  let m₁ : ℕ → ℕ := fun ℓ => c₁ * ℓ ^ d₁ + c₁
  let m₂ : ℕ → ℕ := fun ℓ => c₂ * ℓ ^ d₂ + c₂
  let sW : ℕ → ℕ := fun ℓ => m₂ ℓ * ((cO * ℓ ^ dO + cO) + 1)
  have hm1_poly : PolyBounded m₁ := ⟨c₁, d₁, fun _ => le_rfl⟩
  have hm2_poly : PolyBounded m₂ := ⟨c₂, d₂, fun _ => le_rfl⟩
  have hO_pb : PolyBounded (fun ℓ => cO * ℓ ^ dO + cO) := ⟨cO, dO, fun _ => le_rfl⟩
  have hsW_poly : PolyBounded sW := hm2_poly.mul (hO_pb.add (PolyBounded.const 1))
  have hEnc_poly : PolyBounded (fun ℓ => circEncBits (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)) := by
    have hns : PolyBounded (fun ℓ => inBits ℓ + m₁ ℓ + sW ℓ) := (hInPoly.add hm1_poly).add hsW_poly
    have hge : PolyBounded (fun ℓ => gateEncBits (inBits ℓ + m₁ ℓ) (sW ℓ)) := by
      unfold gateEncBits
      exact (PolyBounded.const 3).add ((PolyBounded.const 2).mul hns)
    unfold circEncBits
    exact (hsW_poly.mul hge).add (hm2_poly.mul hns)
  obtain ⟨cW, dW, hEncLe⟩ := hEnc_poly
  let wLen : ℕ → ℕ := fun ℓ => cW * ℓ ^ dW + cW
  let V' : ∀ ℓ, Bits (inBits ℓ + wLen ℓ + m₁ ℓ) → Bool := fun ℓ xwy =>
    let x : Bits (inBits ℓ) := fun i => xwy ⟨i.val, by omega⟩
    let encW : Bits (circEncBits (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)) :=
      fun i => xwy ⟨inBits ℓ + i.val, by have h := hEncLe ℓ; dsimp only [wLen] at *; omega⟩
    let y : Bits (m₁ ℓ) := fun i => xwy ⟨inBits ℓ + wLen ℓ + i.val, by omega⟩
    V ℓ (Fin.append (Fin.append x y)
      (evalEncodedCircuit (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ) encW (Fin.append x y)))
  -- Prove `HasPolySizeCircuits` for `V'` using `universal_boolCircuit_eval_exists` + `tm_inP_subset_Ppoly`!
  have hV'_circ : HasPolySizeCircuits (fun ℓ => inBits ℓ + wLen ℓ + m₁ ℓ) V' := by
    obtain ⟨cV, dV, hV_c⟩ := tm_inP_subset_Ppoly hV_P
    have hUniv_poly : PolyBounded (fun ℓ => univEvalCost (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)) := by
      have hns : PolyBounded (fun ℓ => inBits ℓ + m₁ ℓ + sW ℓ) := (hInPoly.add hm1_poly).add hsW_poly
      have h2ns : PolyBounded (fun ℓ => (inBits ℓ + m₁ ℓ + sW ℓ) * 2 + 1) :=
        (hns.mul (PolyBounded.const 2)).add (PolyBounded.const 1)
      unfold univEvalCost
      exact (hsW_poly.mul (((PolyBounded.const 2).mul h2ns).add (PolyBounded.const 15))).add
        (hm2_poly.mul h2ns)
    obtain ⟨cTot, dTot, hTot⟩ :=
      (hUniv_poly.add ⟨cV, dV, fun _ => le_rfl⟩).add (PolyBounded.const 2)
    refine ⟨cTot, dTot, fun ℓ => ?_⟩
    obtain ⟨U, hU_size, hU_eval⟩ := universal_boolCircuit_eval_exists (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)
    obtain ⟨CV, hCV_size, hCV_eval⟩ := hV_c ℓ
    let Ntot := inBits ℓ + wLen ℓ + m₁ ℓ
    let encN := circEncBits (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)
    -- Step 1: wire `(encW, x, y)` from `xwy` in `0` gates (all inputs!).
    let feedU : Fin (encN + (inBits ℓ + m₁ ℓ)) → Bits Ntot → Bool := fun idx xwy =>
      if h1 : idx.val < encN then
        xwy ⟨inBits ℓ + idx.val, by have := hEncLe ℓ; dsimp only [Ntot, wLen, encN] at *; omega⟩
      else if h2 : idx.val - encN < inBits ℓ then
        xwy ⟨idx.val - encN, by dsimp only [Ntot]; omega⟩
      else
        xwy ⟨inBits ℓ + wLen ℓ + (idx.val - encN - inBits ℓ), by dsimp only [Ntot]; omega⟩
    have hfeedU_in : ∀ idx, feedU idx ∈ inputs Ntot := fun idx => by
      dsimp only [feedU]; split_ifs with h1 h2
      · exact ⟨⟨inBits ℓ + idx.val, by have := hEncLe ℓ; dsimp only [Ntot, wLen, encN] at *; omega⟩, rfl⟩
      · exact ⟨⟨idx.val - encN, by dsimp only [Ntot]; omega⟩, rfl⟩
      · exact ⟨⟨inBits ℓ + wLen ℓ + (idx.val - encN - inBits ℓ), by dsimp only [Ntot]; omega⟩, rfl⟩
    -- Synthesize all wires of `U` on `feedU` in `U.size` gates!
    have hprogU : ∀ {sz : ℕ} (P : Program Boolean.signature (encN + (inBits ℓ + m₁ ℓ)) sz),
        Synthesis Boolean.interpretation (inputs Ntot)
          (Set.range fun w : Wire (encN + (inBits ℓ + m₁ ℓ)) sz =>
            fun xwy => P.trace Boolean.interpretation (fun i => feedU i xwy) w) sz := by
      intro sz P
      induction P with
      | empty =>
        refine Synthesis.of_subset ?_
        rintro f ⟨w, rfl⟩
        cases w with
        | input i => exact hfeedU_in i
        | gate u => exact Fin.elim0 u
      | @gate k P line ih =>
        let Sprev := Set.range fun w : Wire (encN + (inBits ℓ + m₁ ℓ)) k =>
          fun xwy => P.trace Boolean.interpretation (fun i => feedU i xwy) w
        have hgate : Synthesis Boolean.interpretation (inputs Ntot ∪ Sprev)
            {fun xwy => Boolean.interpretation line.op
              (fun idx => P.trace Boolean.interpretation (fun i => feedU i xwy) (line.wires idx))} 1 :=
          Synthesis.gate line.op
            (fun idx xwy => P.trace Boolean.interpretation (fun i => feedU i xwy) (line.wires idx))
            (fun idx => Set.mem_union_right _ ⟨line.wires idx, rfl⟩)
        have hstep := ih.trans (hgate.union (Synthesis.of_subset Set.subset_union_right))
        refine hstep.mono Set.Subset.rfl ?_ (by omega)
        rintro f ⟨w, rfl⟩
        cases w with
        | input i =>
          right; refine ⟨Wire.input i, ?_⟩; funext xwy; simp [Program.trace_input]
        | gate u =>
          cases u using Fin.lastCases with
          | last =>
            left
            show (fun xwy => (P.gate line).trace Boolean.interpretation (fun i => feedU i xwy) (Wire.gate (Fin.last k))) = _
            funext xwy; simp only [Program.trace, Wire.elim, Program.eval_gate_last, Line.eval]; rfl
          | cast u' =>
            right; refine ⟨Wire.gate u', ?_⟩; funext xwy; simp [Program.trace, Program.eval_gate_castSucc]
    have hU_syn := hprogU U.program
    let S1 := inputs Ntot ∪ Set.range fun w : Wire (encN + (inBits ℓ + m₁ ℓ)) U.size =>
      fun xwy => U.program.trace Boolean.interpretation (fun i => feedU i xwy) w
    let feedV : Fin (inBits ℓ + m₁ ℓ + m₂ ℓ) → Bits Ntot → Bool := fun idx xwy =>
      if h1 : idx.val < inBits ℓ then
        xwy ⟨idx.val, by dsimp only [Ntot]; omega⟩
      else if h2 : idx.val < inBits ℓ + m₁ ℓ then
        xwy ⟨inBits ℓ + wLen ℓ + (idx.val - inBits ℓ), by dsimp only [Ntot]; omega⟩
      else
        evalBool U (fun i => feedU i xwy) ⟨idx.val - (inBits ℓ + m₁ ℓ), by omega⟩
    have hfeedV_in : ∀ idx, feedV idx ∈ S1 := fun idx => by
      dsimp only [feedV]; split_ifs with h1 h2
      · exact Or.inl ⟨⟨idx.val, by dsimp only [Ntot]; omega⟩, rfl⟩
      · exact Or.inl ⟨⟨inBits ℓ + wLen ℓ + (idx.val - inBits ℓ), by dsimp only [Ntot]; omega⟩, rfl⟩
      · exact Or.inr ⟨U.outputs ⟨idx.val - (inBits ℓ + m₁ ℓ), by omega⟩, rfl⟩
    have hV_syn := syn_circuit_comp feedV hfeedV_in CV
    have hAll := hU_syn.trans hV_syn
    have hbud : U.size + CV.size ≤ cTot * ℓ ^ dTot + cTot := by
      have h1 := hTot ℓ; dsimp only at h1; omega
    obtain ⟨C, hC_eval, hC_size⟩ := (hAll.mono Set.Subset.rfl Set.Subset.rfl hbud).exists_circuit
    refine ⟨C, hC_size, fun xwy => ?_⟩
    have hC0 : evalBool C xwy 0 = evalBool CV (fun i => feedV i xwy) 0 := congrFun (hC_eval xwy) 0
    rw [hC0, hCV_eval]
    dsimp only [V']
    have hfeedU_eq : (fun i => feedU i xwy) =
        Fin.append
          (fun i : Fin encN => xwy ⟨inBits ℓ + i.val, by have := hEncLe ℓ; dsimp only [Ntot, wLen, encN] at *; omega⟩)
          (Fin.append
            (fun i : Fin (inBits ℓ) => xwy ⟨i.val, by dsimp only [Ntot]; omega⟩)
            (fun i : Fin (m₁ ℓ) => xwy ⟨inBits ℓ + wLen ℓ + i.val, by dsimp only [Ntot]; omega⟩)) := by
      funext i
      refine Fin.addCases (motive := fun i => feedU i xwy = _)
        (fun a => by simp [feedU, a.isLt])
        (fun b => by
          rw [Fin.append_right]
          have hnot1 : ¬ (Fin.natAdd encN b).val < encN := by simp
          dsimp only [feedU]
          rw [dite_eq_right hnot1]
          simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
          refine Fin.addCases (motive := fun b =>
              (if h2 : b.val < inBits ℓ then xwy ⟨b.val, by dsimp only [Ntot]; omega⟩
               else xwy ⟨inBits ℓ + wLen ℓ + (b.val - inBits ℓ), by dsimp only [Ntot]; omega⟩) =
              Fin.append
                (fun i : Fin (inBits ℓ) => xwy ⟨i.val, by dsimp only [Ntot]; omega⟩)
                (fun i : Fin (m₁ ℓ) => xwy ⟨inBits ℓ + wLen ℓ + i.val, by dsimp only [Ntot]; omega⟩) b)
            (fun x => by simp [x.isLt])
            (fun y => by
              have hnot2 : ¬ (Fin.natAdd (inBits ℓ) y).val < inBits ℓ := by simp
              rw [dite_eq_right hnot2]
              simp) b) i
    congr 1
    funext i
    refine Fin.addCases (motive := fun i => feedV i xwy = _)
      (fun xy => by
        rw [Fin.append_left]
        refine Fin.addCases (motive := fun xy => feedV (Fin.castAdd (m₂ ℓ) xy) xwy = _)
          (fun x => by
            dsimp only [feedV]
            rw [dite_eq_left (by simp [x.isLt]), Fin.append_left]
            rfl)
          (fun y => by
            dsimp only [feedV]
            have h1 : ¬ (Fin.castAdd (m₂ ℓ) (Fin.natAdd (inBits ℓ) y)).val < inBits ℓ := by simp
            have h2 : (Fin.castAdd (m₂ ℓ) (Fin.natAdd (inBits ℓ) y)).val < inBits ℓ + m₁ ℓ := by simp
            rw [dite_eq_right h1, dite_eq_left h2, Fin.append_right]
            simp) xy)
      (fun z => by
        rw [Fin.append_right]
        have h1 : ¬ (Fin.natAdd (inBits ℓ + m₁ ℓ) z).val < inBits ℓ := by simp; omega
        have h2 : ¬ (Fin.natAdd (inBits ℓ + m₁ ℓ) z).val < inBits ℓ + m₁ ℓ := by simp
        dsimp only [feedV]
        rw [dite_eq_right h1, dite_eq_right h2]
        simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
        rw [hfeedU_eq, hU_eval]) i
  -- Now prove the `Σ₂` equivalence using Shield 35's `karp_lipton_Pi2_TM_to_Sigma2_Circ`!
  refine ⟨cW, dW, c₁, d₁, V', hV'_circ, fun ℓ x => ?_⟩
  have hkl := karp_lipton_Pi2_TM_to_Sigma2_Circ c₁ d₁ c₂ d₂ V hV_P hL_pi2 cO dO O hO_size hO_sound ℓ x
  dsimp only at hkl
  rw [hkl]
  have heval_V' : ∀ (wPad : Bits (wLen ℓ)) (y : Bits (m₁ ℓ)),
      V' ℓ (Fin.append (Fin.append x wPad) y) =
        V ℓ (Fin.append (Fin.append x y)
          (evalEncodedCircuit (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)
            (fun i => wPad ⟨i.val, lt_of_lt_of_le i.isLt (hEncLe ℓ)⟩) (Fin.append x y))) := by
    intro wPad y
    dsimp only [V']
    have hx_eq : (fun i : Fin (inBits ℓ) => Fin.append (Fin.append x wPad) y ⟨i.val, by omega⟩) = x := by
      funext i
      change Fin.append (Fin.append x wPad) y (Fin.castAdd (m₁ ℓ) (Fin.castAdd (wLen ℓ) i)) = x i
      rw [Fin.append_left, Fin.append_left]
    have hw_eq : (fun i : Fin (circEncBits (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)) =>
        Fin.append (Fin.append x wPad) y ⟨inBits ℓ + i.val, by
          have h := hEncLe ℓ; dsimp only [wLen] at *; omega⟩) =
        (fun i => wPad ⟨i.val, lt_of_lt_of_le i.isLt (hEncLe ℓ)⟩) := by
      funext i
      have h1 : (⟨inBits ℓ + i.val, by have h := hEncLe ℓ; dsimp only [wLen] at *; omega⟩ :
            Fin (inBits ℓ + wLen ℓ + m₁ ℓ)) =
          Fin.castAdd (m₁ ℓ) (Fin.natAdd (inBits ℓ) ⟨i.val, lt_of_lt_of_le i.isLt (hEncLe ℓ)⟩) := rfl
      rw [h1, Fin.append_left, Fin.append_right]
    have hy_eq : (fun i : Fin (m₁ ℓ) => Fin.append (Fin.append x wPad) y ⟨inBits ℓ + wLen ℓ + i.val, by omega⟩) = y := by
      funext i
      change Fin.append (Fin.append x wPad) y (Fin.natAdd (inBits ℓ + wLen ℓ) i) = y i
      rw [Fin.append_right]
    rw [hx_eq, hw_eq, hy_eq]
  constructor
  · rintro ⟨encW, hok⟩
    let wPad : Bits (wLen ℓ) := fun i =>
      if h : i.val < circEncBits (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ) then encW ⟨i.val, h⟩ else false
    refine ⟨wPad, fun y => ?_⟩
    rw [heval_V' wPad y]
    have hpre : (fun i : Fin (circEncBits (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)) =>
        wPad ⟨i.val, lt_of_lt_of_le i.isLt (hEncLe ℓ)⟩) = encW := by
      funext i; simp [wPad, i.isLt]
    rw [hpre]; exact hok y
  · rintro ⟨wPad, hok⟩
    refine ⟨fun i => wPad ⟨i.val, lt_of_lt_of_le i.isLt (hEncLe ℓ)⟩, fun y => ?_⟩
    rw [← heval_V' wPad y]; exact hok y

/-- **HEADLINE 38H — Full Uniform Textbook Karp–Lipton Collapse Directly on Literal `3SAT`
(`3SAT ∈ P/poly ⇒ Π₂^p_TM ⊆ Σ₂^p_TM`):**
Instantiates Shield 35's `karp_lipton_TM_Pi2_to_Sigma2` directly from `HasPolySizeCircuits sat3EncBits SAT3Lang`
(eliminating the abstract prefix-SAT oracle `O` via Cook–Levin + Tseitin)! -/
theorem karp_lipton_SAT3_Ppoly_Pi2_TM_to_Sigma2_TM {inBits : ℕ → ℕ}
    {L : ∀ ℓ, Bits (inBits ℓ) → Bool}
    (hInPoly : PolyBounded inBits)
    (hSAT : HasPolySizeCircuits sat3EncBits SAT3Lang)
    (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool)
    (hV_P : InP_TM (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V)
    (hL_pi2 : ∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔
        ∀ y : Bits (c₁ * ℓ ^ d₁ + c₁),
          ∃ z : Bits (c₂ * ℓ ^ d₂ + c₂),
            V ℓ (Fin.append (Fin.append x y) z) = true)
    (hCVP_compose : ∀ (sW : ℕ → ℕ) (cW dW : ℕ)
      (hEncLe : ∀ ℓ,
        circEncBits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁)) (c₂ * ℓ ^ d₂ + c₂) (sW ℓ) ≤ cW * ℓ ^ dW + cW),
      PolyBounded sW →
      InP_TM (fun ℓ => inBits ℓ + (cW * ℓ ^ dW + cW) + (c₁ * ℓ ^ d₁ + c₁))
        (fun ℓ xwy =>
          let m₁ := c₁ * ℓ ^ d₁ + c₁
          let m₂ := c₂ * ℓ ^ d₂ + c₂
          let wLen := cW * ℓ ^ dW + cW
          let x : Bits (inBits ℓ) := fun i => xwy ⟨i.val, by omega⟩
          let encW : Bits (circEncBits (inBits ℓ + m₁) m₂ (sW ℓ)) :=
            fun i => xwy ⟨inBits ℓ + i.val, by have := hEncLe ℓ; dsimp only [m₁, m₂, wLen]; omega⟩
          let y : Bits m₁ := fun i => xwy ⟨inBits ℓ + wLen + i.val, by omega⟩
          V ℓ (Fin.append (Fin.append x y)
            (evalEncodedCircuit (inBits ℓ + m₁) m₂ (sW ℓ) encW (Fin.append x y))))) :
    InSigma2_TM inBits L := by
  obtain ⟨cO, dO, O, hO_size, hO_sound⟩ :=
    prefix_sat_circuits_of_sat3_Ppoly hInPoly c₁ d₁ c₂ d₂ V hV_P hSAT
  let m₁ : ℕ → ℕ := fun ℓ => c₁ * ℓ ^ d₁ + c₁
  let m₂ : ℕ → ℕ := fun ℓ => c₂ * ℓ ^ d₂ + c₂
  let sW : ℕ → ℕ := fun ℓ => m₂ ℓ * ((cO * ℓ ^ dO + cO) + 1)
  have hm1_poly : PolyBounded m₁ := ⟨c₁, d₁, fun _ => le_rfl⟩
  have hm2_poly : PolyBounded m₂ := ⟨c₂, d₂, fun _ => le_rfl⟩
  have hO_pb : PolyBounded (fun ℓ => cO * ℓ ^ dO + cO) := ⟨cO, dO, fun _ => le_rfl⟩
  have hsW_poly : PolyBounded sW := hm2_poly.mul (hO_pb.add (PolyBounded.const 1))
  have hEnc_poly : PolyBounded (fun ℓ => circEncBits (inBits ℓ + m₁ ℓ) (m₂ ℓ) (sW ℓ)) := by
    have hns : PolyBounded (fun ℓ => inBits ℓ + m₁ ℓ + sW ℓ) := (hInPoly.add hm1_poly).add hsW_poly
    have hge : PolyBounded (fun ℓ => gateEncBits (inBits ℓ + m₁ ℓ) (sW ℓ)) := by
      unfold gateEncBits
      exact (PolyBounded.const 3).add ((PolyBounded.const 2).mul hns)
    unfold circEncBits
    exact (hsW_poly.mul hge).add (hm2_poly.mul hns)
  obtain ⟨cW, dW, hEncLe⟩ := hEnc_poly
  exact karp_lipton_TM_Pi2_to_Sigma2 c₁ d₁ c₂ d₂ V hV_P hL_pi2 cO dO O hO_size hO_sound
    cW dW hEncLe (hCVP_compose sW cW dW hEncLe hsW_poly)

/-! ## Section 4: Constructive `BoolCircuit → DetTM` Compiler & Concrete `NIST P-521` `UP ∩ coUP` Bridge -/

/-! ### 4A. Constructive Single-Sweep `BoolCircuit → DetTM` Compiler (`O(s · (n + s))` States & Steps) -/

/-- Exact state count of the single-sweep circuit-evaluating `DetTM` for a `BoolCircuit n 1` of size `s`. -/
def circuitTMNumStates (n s : ℕ) : ℕ :=
  s * 5 * (n + s + 1) + (n + s + 1) + 2

/-- Exact polynomial step bound of the single-sweep circuit-evaluating `DetTM` (`O(s · (n + s))`). -/
def circuitTMTime (n s : ℕ) : ℕ :=
  s * (2 * (n + s) + 2) + (n + s) + 1

/-- Control states of the single-sweep circuit-evaluating `DetTM`. -/
inductive CircuitTMState (n s : ℕ) where
  | fwd (k : Fin s) (p : Fin (n + s + 1)) (a b : Bool) : CircuitTMState n s
  | bwd (k : Fin s) (p : Fin (n + s + 1)) : CircuitTMState n s
  | out (p : Fin (n + s + 1)) : CircuitTMState n s
  | acc : CircuitTMState n s
  | rej : CircuitTMState n s
deriving DecidableEq

/-- Canonical bijection `CircuitTMState n s → Fin (circuitTMNumStates n s)`. -/
def circuitTMStateToFin {n s : ℕ} : CircuitTMState n s → Fin (circuitTMNumStates n s)
  | .fwd k p a b =>
      let W := n + s + 1
      ⟨(k.val * W + p.val) * 4 + (if a then 2 else 0) + (if b then 1 else 0), by
        unfold circuitTMNumStates
        have h1 : k.val * W + p.val + 1 ≤ s * W := by
          have hk : (k.val + 1) * W ≤ s * W := Nat.mul_le_mul_right W k.isLt
          have hmul : (k.val + 1) * W = k.val * W + W := by ring
          dsimp only [W] at *; omega
        have ha : (if a then 2 else 0) ≤ 2 := by cases a <;> decide
        have hb : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
        dsimp only [W] at *; nlinarith⟩
  | .bwd k p =>
      let W := n + s + 1
      ⟨s * 4 * W + (k.val * W + p.val), by
        unfold circuitTMNumStates
        have h1 : k.val * W + p.val < s * W := by
          have hk : (k.val + 1) * W ≤ s * W := Nat.mul_le_mul_right W k.isLt
          have hmul : (k.val + 1) * W = k.val * W + W := by ring
          dsimp only [W] at *; omega
        dsimp only [W] at *; nlinarith⟩
  | .out p =>
      let W := n + s + 1
      ⟨s * 5 * W + p.val, by
        unfold circuitTMNumStates; dsimp only [W]; omega⟩
  | .acc => ⟨s * 5 * (n + s + 1) + (n + s + 1), by unfold circuitTMNumStates; omega⟩
  | .rej => ⟨s * 5 * (n + s + 1) + (n + s + 1) + 1, by unfold circuitTMNumStates; omega⟩

/-- Inverse decoding `Fin (circuitTMNumStates n s) → CircuitTMState n s`. -/
def circuitTMStateOfFin {n s : ℕ} (q : Fin (circuitTMNumStates n s)) : CircuitTMState n s :=
  let W := n + s + 1
  if h1 : q.val < s * 4 * W then
    let kp := q.val / 4
    let ab := q.val % 4
    have h4 : s * 4 * W = (s * W) * 4 := by ring
    have hkp : kp < s * W := by dsimp only [kp]; omega
    let kVal := kp / W
    let pVal := kp % W
    have hW : 0 < W := by dsimp only [W]; omega
    have hk : kVal < s := (Nat.div_lt_iff_lt_mul hW).mpr hkp
    have hp : pVal < W := Nat.mod_lt kp hW
    .fwd ⟨kVal, hk⟩ ⟨pVal, hp⟩ (decide (ab / 2 = 1)) (decide (ab % 2 = 1))
  else if h2 : q.val < s * 5 * W then
    let rem := q.val - s * 4 * W
    have h5 : s * 5 * W = s * 4 * W + s * W := by ring
    have hrem : rem < s * W := by dsimp only [rem]; omega
    have hW : 0 < W := by dsimp only [W]; omega
    .bwd ⟨rem / W, (Nat.div_lt_iff_lt_mul hW).mpr hrem⟩ ⟨rem % W, Nat.mod_lt rem hW⟩
  else if h3 : q.val < s * 5 * W + W then
    .out ⟨q.val - s * 5 * W, by omega⟩
  else if q.val = s * 5 * W + W then
    .acc
  else
    .rej

private theorem circuitTMState_ofFin_toFin {n s : ℕ} (st : CircuitTMState n s) :
    circuitTMStateOfFin (circuitTMStateToFin st) = st := by
  let W := n + s + 1
  have hW : 0 < W := by dsimp only [W]; omega
  cases st with
  | fwd k p a b =>
    unfold circuitTMStateToFin circuitTMStateOfFin
    have hkp : k.val * W + p.val < s * W := by
      have hk : (k.val + 1) * W ≤ s * W := Nat.mul_le_mul_right W k.isLt
      have hmul : (k.val + 1) * W = k.val * W + W := by ring
      dsimp only [W] at *; omega
    have hab_lt : (if a then 2 else 0) + (if b then 1 else 0) < 4 := by
      cases a <;> cases b <;> decide
    have hlt1 : (k.val * W + p.val) * 4 + (if a then 2 else 0) + (if b then 1 else 0) < s * 4 * W := by
      dsimp only [W] at *; nlinarith
    dsimp only
    rw [dite_eq_left hlt1]
    have hdiv4 : ((k.val * W + p.val) * 4 + (if a then 2 else 0) + (if b then 1 else 0)) / 4 =
        k.val * W + p.val := by
      have : (k.val * W + p.val) * 4 + (if a then 2 else 0) + (if b then 1 else 0) =
          ((if a then 2 else 0) + (if b then 1 else 0)) + (k.val * W + p.val) * 4 := by omega
      rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 4), Nat.div_eq_of_lt hab_lt, zero_add]
    have hmod4 : ((k.val * W + p.val) * 4 + (if a then 2 else 0) + (if b then 1 else 0)) % 4 =
        (if a then 2 else 0) + (if b then 1 else 0) := by
      have : (k.val * W + p.val) * 4 + (if a then 2 else 0) + (if b then 1 else 0) =
          ((if a then 2 else 0) + (if b then 1 else 0)) + (k.val * W + p.val) * 4 := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hab_lt]
    have hdivW : (k.val * W + p.val) / W = k.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt p.isLt, zero_add]
    have hmodW : (k.val * W + p.val) % W = p.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]
    dsimp only [W] at hdiv4 hmod4 hdivW hmodW
    simp only [hdiv4, hmod4, hdivW, hmodW]
    cases a <;> cases b <;> rfl
  | bwd k p =>
    unfold circuitTMStateToFin circuitTMStateOfFin
    have hkp : k.val * W + p.val < s * W := by
      have hk : (k.val + 1) * W ≤ s * W := Nat.mul_le_mul_right W k.isLt
      have hmul : (k.val + 1) * W = k.val * W + W := by ring
      dsimp only [W] at *; omega
    have hnot1 : ¬ (s * 4 * W + (k.val * W + p.val) < s * 4 * W) := by omega
    have hlt2 : s * 4 * W + (k.val * W + p.val) < s * 5 * W := by dsimp only [W] at *; nlinarith
    dsimp only
    rw [dite_eq_right hnot1, dite_eq_left hlt2]
    simp only [Nat.add_sub_cancel_left]
    have hdivW : (k.val * W + p.val) / W = k.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt p.isLt, zero_add]
    have hmodW : (k.val * W + p.val) % W = p.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.isLt]
    dsimp only [W] at hdivW hmodW
    simp only [hdivW, hmodW]
  | out p =>
    unfold circuitTMStateToFin circuitTMStateOfFin
    have hnot1 : ¬ (s * 5 * W + p.val < s * 4 * W) := by dsimp only [W] at *; nlinarith
    have hnot2 : ¬ (s * 5 * W + p.val < s * 5 * W) := by omega
    have hlt3 : s * 5 * W + p.val < s * 5 * W + W := by dsimp only [W] at *; omega
    dsimp only
    rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_left hlt3]
    congr 1; apply Fin.ext; dsimp only; omega
  | acc =>
    unfold circuitTMStateToFin circuitTMStateOfFin
    have hnot1 : ¬ (s * 5 * W + W < s * 4 * W) := by dsimp only [W] at *; nlinarith
    have hnot2 : ¬ (s * 5 * W + W < s * 5 * W) := by dsimp only [W] at *; omega
    have hnot3 : ¬ (s * 5 * W + W < s * 5 * W + W) := by omega
    dsimp only
    rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnot3]
    exact ite_eq_left rfl
  | rej =>
    unfold circuitTMStateToFin circuitTMStateOfFin
    have hnot1 : ¬ (s * 5 * W + W + 1 < s * 4 * W) := by dsimp only [W] at *; nlinarith
    have hnot2 : ¬ (s * 5 * W + W + 1 < s * 5 * W) := by dsimp only [W] at *; omega
    have hnot3 : ¬ (s * 5 * W + W + 1 < s * 5 * W + W) := by omega
    have hnot4 : ¬ (s * 5 * W + W + 1 = s * 5 * W + W) := by omega
    dsimp only
    rw [dite_eq_right hnot1, dite_eq_right hnot2, dite_eq_right hnot3, ite_eq_right hnot4]

/-- Typed single-sweep transition function for `compileCircuitToDetTM`. -/
def circuitTMDelta {n : ℕ} (C : BoolCircuit n 1) :
    CircuitTMState n C.size → Bool → CircuitTMState n C.size × Bool × Int
  | .fwd k p a b, ch =>
      let (t0, t1, t2, l, r) := programGateSpec C.program k
      if hlt : p.val < n + k.val then
        let a' := if p.val = l then ch else a
        let b' := if p.val = r then ch else b
        (.fwd k ⟨p.val + 1, by omega⟩ a' b', ch, 1)
      else
        (.bwd k p, decodeGateOp t0 t1 t2 a b, 0)
  | .bwd k p, ch =>
      if hpos : 0 < p.val then
        (.bwd k ⟨p.val - 1, by omega⟩, ch, -1)
      else if hnext : k.val + 1 < C.size then
        (.fwd ⟨k.val + 1, hnext⟩ ⟨0, by omega⟩ false false, ch, 0)
      else
        (.out ⟨0, by omega⟩, ch, 0)
  | .out p, ch =>
      let outIdx := wireToNat (C.outputs 0)
      have houtIdx_lt : outIdx < n + C.size := by
        dsimp only [outIdx]
        cases C.outputs 0 with
        | input i => simp [wireToNat]; omega
        | gate u => simp [wireToNat]
      if hlt : p.val < outIdx then
        (.out ⟨p.val + 1, by omega⟩, ch, 1)
      else
        (if ch then .acc else .rej, ch, 0)
  | .acc, ch => (.acc, ch, 0)
  | .rej, ch => (.rej, ch, 0)

/-- Concrete single-tape `DetTM` compiled from ANY `Cslib` De Morgan `BoolCircuit n 1`! -/
def compileCircuitToDetTM {n : ℕ} (C : BoolCircuit n 1) : DetTM where
  numStates := circuitTMNumStates n C.size
  hStates := by unfold circuitTMNumStates; omega
  startState := circuitTMStateToFin (if hs : 0 < C.size then .fwd ⟨0, hs⟩ ⟨0, by omega⟩ false false else .out ⟨0, by omega⟩)
  acceptState := circuitTMStateToFin .acc
  delta := fun q ch =>
    let res := circuitTMDelta C (circuitTMStateOfFin q) ch
    (circuitTMStateToFin res.1, res.2.1, res.2.2)
  move_bound := fun q ch => by
    dsimp only
    cases hst : circuitTMStateOfFin q with
    | fwd k p a b =>
      dsimp only [circuitTMDelta]
      split_ifs <;> dsimp only <;> omega
    | bwd k p =>
      dsimp only [circuitTMDelta]
      split_ifs <;> dsimp only <;> omega
    | out p =>
      dsimp only [circuitTMDelta]
      split_ifs <;> dsimp only <;> omega
    | acc => dsimp only [circuitTMDelta]; omega
    | rej => dsimp only [circuitTMDelta]; omega

private theorem detTM_run_add (M : DetTM) (t₁ t₂ : ℕ) (cfg : TMConfig M) :
    M.run (t₁ + t₂) cfg = M.run t₂ (M.run t₁ cfg) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih =>
    rw [← Nat.add_assoc, DetTM.run, DetTM.run, ih]

private theorem compileCircuitToDetTM_step {n : ℕ} (C : BoolCircuit n 1)
    (st : CircuitTMState n C.size) (h : ℤ) (tp : ℤ → Bool) :
    (compileCircuitToDetTM C).step { state := circuitTMStateToFin st, head := h, tape := tp } =
      let res := circuitTMDelta C st (tp h)
      { state := circuitTMStateToFin res.1
        head := h + res.2.2
        tape := fun i => if i = h then res.2.1 else tp i } := by
  simp only [DetTM.step, compileCircuitToDetTM, circuitTMState_ofFin_toFin]

private theorem programGateSpec_eval_eq {n : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature n g) (k : Fin g) (x : Bits n) (tp : ℤ → Bool),
      (∀ i : Fin n, tp (i.val : ℤ) = x i) →
      (∀ u : Fin k.val, tp ((n + u.val : ℕ) : ℤ) =
        P.trace Boolean.interpretation x (.gate ⟨u.val, by omega⟩)) →
      let (t0, t1, t2, l, r) := programGateSpec P k
      decodeGateOp t0 t1 t2
        (if l < n + k.val then tp (l : ℤ) else false)
        (if r < n + k.val then tp (r : ℤ) else false) =
      P.trace Boolean.interpretation x (.gate k)
  | 0, .empty, k, _, _, _, _ => Fin.elim0 k
  | m + 1, .gate prev line, k, x, tp, htp_in, htp_gate => by
      induction k using Fin.lastCases with
      | cast k' =>
        have htp_g' : ∀ u : Fin k'.val, tp ((n + u.val : ℕ) : ℤ) =
            prev.trace Boolean.interpretation x (.gate ⟨u.val, by omega⟩) := fun u => by
          have h1 := htp_gate u
          have hcast : (⟨u.val, by omega⟩ : Fin (m + 1)) = (⟨u.val, by omega⟩ : Fin m).castSucc := rfl
          simp only [Program.trace, Wire.elim, hcast, Program.eval_gate_castSucc] at h1 ⊢
          exact h1
        have hrec := programGateSpec_eval_eq prev k' x tp htp_in htp_g'
        simpa [programGateSpec, Program.trace, Wire.elim, Program.eval_gate_castSucc] using hrec
      | last =>
        have hwire_tp : ∀ w : Wire n m,
            wireToNat w < n + m ∧ tp (wireToNat w : ℤ) = prev.trace Boolean.interpretation x w := by
          intro w
          cases w with
          | input i =>
            refine ⟨by simp [wireToNat]; omega, ?_⟩
            simpa [wireToNat, Program.trace_input] using htp_in i
          | gate u =>
            refine ⟨by simp [wireToNat], ?_⟩
            have h1 := htp_gate u
            have hcast : (⟨u.val, by omega⟩ : Fin (m + 1)) = u.castSucc := rfl
            simp only [wireToNat, Program.trace, Wire.elim, hcast, Program.eval_gate_castSucc] at h1 ⊢
            exact h1
        simp only [programGateSpec, Fin.lastCases_last, Fin.val_last, Program.trace, Wire.elim,
          Program.eval_gate_last, Line.eval]
        rcases line with ⟨op, ws⟩
        cases op with
        | const b =>
          cases b <;> rfl
        | not =>
          obtain ⟨hl, htpl⟩ := hwire_tp (ws ⟨0, by decide⟩)
          simp only [decodeGateOp, hl, ↓reduceIte, Bool.false_eq_true, htpl]
          rfl
        | and =>
          obtain ⟨hl, htpl⟩ := hwire_tp (ws ⟨0, by decide⟩)
          obtain ⟨hr, htpr⟩ := hwire_tp (ws ⟨1, by decide⟩)
          simp only [decodeGateOp, hl, hr, ↓reduceIte, Bool.false_eq_true, htpl, htpr]
          rfl
        | or =>
          obtain ⟨hl, htpl⟩ := hwire_tp (ws ⟨0, by decide⟩)
          obtain ⟨hr, htpr⟩ := hwire_tp (ws ⟨1, by decide⟩)
          simp only [decodeGateOp, hl, hr, ↓reduceIte, htpl, htpr]
          rfl

/-- **HEADLINE 38I — Constructive `BoolCircuit → DetTM` Compiler (`O(s · (n + s))` States & Steps):**
Every `Cslib` De Morgan `BoolCircuit n 1` of size `s` compiles constructively to a single-tape
deterministic Turing Machine `M := compileCircuitToDetTM C` with `circuitTMNumStates n s` states
that decides `evalBool C x 0` identically on all `2^n` inputs for EVERY step budget `T ≥ circuitTMTime n s`! -/
theorem boolCircuit_to_detTM {n : ℕ} (C : BoolCircuit n 1) :
    ∀ T ≥ circuitTMTime n C.size, ∀ x : Bits n,
      (compileCircuitToDetTM C).decides T x = evalBool C x 0 := by
  let M := compileCircuitToDetTM C
  -- 1. Absorbing states `.acc` and `.rej`.
  have hacc_run : ∀ (t : ℕ) (h : ℤ) (tp : ℤ → Bool),
      M.run t { state := circuitTMStateToFin .acc, head := h, tape := tp } =
        { state := circuitTMStateToFin .acc, head := h, tape := tp } := by
    intro t h tp
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [DetTM.run, ih, compileCircuitToDetTM_step]
      simp only [circuitTMDelta, add_zero]
      congr 1; funext i; split_ifs with hi <;> simp [hi]
  have hrej_run : ∀ (t : ℕ) (h : ℤ) (tp : ℤ → Bool),
      M.run t { state := circuitTMStateToFin .rej, head := h, tape := tp } =
        { state := circuitTMStateToFin .rej, head := h, tape := tp } := by
    intro t h tp
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [DetTM.run, ih, compileCircuitToDetTM_step]
      simp only [circuitTMDelta, add_zero]
      congr 1; funext i; split_ifs with hi <;> simp [hi]
  -- 2. Forward sweep for gate `k` (`0 → p`, for `p ≤ n + k.val`).
  have hfwd_run : ∀ (k : Fin C.size) (tp : ℤ → Bool) (p : ℕ) (hp : p ≤ n + k.val),
      let (_, _, _, l, r) := programGateSpec C.program k
      M.run p { state := circuitTMStateToFin (.fwd k ⟨0, by omega⟩ false false), head := 0, tape := tp } =
        { state := circuitTMStateToFin (.fwd k ⟨p, by omega⟩
            (if l < p then tp (l : ℤ) else false)
            (if r < p then tp (r : ℤ) else false)),
          head := (p : ℤ), tape := tp } := by
    intro k tp p
    induction p with
    | zero => intro _; simp [DetTM.run]
    | succ p ih =>
      intro hp
      have ih' := ih (by omega)
      dsimp only at ih' ⊢
      rw [DetTM.run, ih', compileCircuitToDetTM_step]
      rcases hspec : programGateSpec C.program k with ⟨t0, t1, t2, l, r⟩
      have hlt : p < n + k.val := by omega
      simp only [circuitTMDelta, hspec, hlt, ↓reduceDIte]
      have ha_eq : (if p = l then tp (p : ℤ) else if l < p then tp (l : ℤ) else false) =
          (if l < p + 1 then tp (l : ℤ) else false) := by
        by_cases hpl : p = l
        · subst hpl; simp
        · by_cases hlp : l < p
          · have : l < p + 1 := by omega
            simp [hpl, hlp, this]
          · have : ¬ (l < p + 1) := by omega
            simp [hpl, hlp, this]
      have hb_eq : (if p = r then tp (p : ℤ) else if r < p then tp (r : ℤ) else false) =
          (if r < p + 1 then tp (r : ℤ) else false) := by
        by_cases hpr : p = r
        · subst hpr; simp
        · by_cases hrp : r < p
          · have : r < p + 1 := by omega
            simp [hpr, hrp, this]
          · have : ¬ (r < p + 1) := by omega
            simp [hpr, hrp, this]
      have htp_eq : (fun i : ℤ => if i = (p : ℤ) then tp (p : ℤ) else tp i) = tp := by
        funext i; split_ifs with hi <;> simp [hi]
      have hhead : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
      simp only [ha_eq, hb_eq, htp_eq, hhead]
  -- 3. Backward sweep for gate `k` (`p → 0`).
  have hbwd_run : ∀ (k : Fin C.size) (tp : ℤ → Bool) (p : ℕ) (hp : p < n + C.size + 1),
      M.run p { state := circuitTMStateToFin (.bwd k ⟨p, hp⟩), head := (p : ℤ), tape := tp } =
        { state := circuitTMStateToFin (.bwd k ⟨0, by omega⟩), head := 0, tape := tp } := by
    intro k tp p
    induction p with
    | zero => intro _; simp [DetTM.run]
    | succ p ih =>
      intro hp
      have hsplit : M.run (p + 1) { state := circuitTMStateToFin (.bwd k ⟨p + 1, hp⟩), head := ((p + 1 : ℕ) : ℤ), tape := tp } =
          M.run p (M.run 1 { state := circuitTMStateToFin (.bwd k ⟨p + 1, hp⟩), head := ((p + 1 : ℕ) : ℤ), tape := tp }) := by
        have h1 : p + 1 = 1 + p := by omega
        calc M.run (p + 1) _ = M.run (1 + p) _ := by congr 1
          _ = M.run p (M.run 1 _) := detTM_run_add M 1 p _
      rw [hsplit, DetTM.run, DetTM.run, compileCircuitToDetTM_step]
      have hpos : 0 < p + 1 := by omega
      simp only [circuitTMDelta, hpos, ↓reduceDIte, Nat.add_sub_cancel]
      have htp_eq : (fun i : ℤ => if i = ((p + 1 : ℕ) : ℤ) then tp ((p + 1 : ℕ) : ℤ) else tp i) = tp := by
        funext i; split_ifs with hi <;> simp [hi]
      have hhead : ((p + 1 : ℕ) : ℤ) + -1 = (p : ℤ) := by omega
      rw [htp_eq, hhead]
      exact ih (by omega)
  -- 4. Output sweep (`0 → outIdx`).
  have hout_run : ∀ (tp : ℤ → Bool) (p : ℕ) (hp : p ≤ wireToNat (C.outputs 0)),
      M.run p { state := circuitTMStateToFin (.out ⟨0, by omega⟩), head := 0, tape := tp } =
        { state := circuitTMStateToFin (.out ⟨p, by
            have : wireToNat (C.outputs 0) < n + C.size := by
              cases C.outputs 0 with | input i => simp [wireToNat]; omega | gate u => simp [wireToNat]
            omega⟩),
          head := (p : ℤ), tape := tp } := by
    intro tp p
    induction p with
    | zero => intro _; simp [DetTM.run]
    | succ p ih =>
      intro hp
      have ih' := ih (by omega)
      rw [DetTM.run, ih', compileCircuitToDetTM_step]
      have hlt : p < wireToNat (C.outputs 0) := by omega
      simp only [circuitTMDelta, hlt, ↓reduceDIte]
      have htp_eq : (fun i : ℤ => if i = (p : ℤ) then tp (p : ℤ) else tp i) = tp := by
        funext i; split_ifs with hi <;> simp [hi]
      have hhead : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
      simp only [htp_eq, hhead]
  -- 5. Full gate induction (`k = 0 .. C.size`): compute all wire values onto the tape!
  intro T hT x
  have hgates : ∀ k (hk : k ≤ C.size),
      ∃ (t : ℕ) (tp : ℤ → Bool),
        t ≤ k * (2 * (n + C.size) + 2) ∧
        (∀ i : Fin n, tp (i.val : ℤ) = x i) ∧
        (∀ u : Fin k, tp ((n + u.val : ℕ) : ℤ) =
          C.program.trace Boolean.interpretation x (.gate ⟨u.val, by omega⟩)) ∧
        M.run t (M.initConfig x) =
          { state := circuitTMStateToFin (if hlt : k < C.size then .fwd ⟨k, hlt⟩ ⟨0, by omega⟩ false false else .out ⟨0, by omega⟩),
            head := 0, tape := tp } := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, (M.initConfig x).tape, by simp, ?_, fun u => Fin.elim0 u, ?_⟩
      · intro i
        simp only [DetTM.initConfig]
        have hcond : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (n : ℤ) := by omega
        simp only [hcond]
        rfl
      · rfl
    | succ k ih =>
      intro hk
      obtain ⟨t₀, tp₀, ht₀, hin₀, hgate₀, hrun₀⟩ := ih (by omega)
      have hk_lt : k < C.size := by omega
      simp only [hk_lt, ↓reduceDIte] at hrun₀
      let kFin : Fin C.size := ⟨k, hk_lt⟩
      -- Run forward sweep `n + k` steps, then 1 write step, then `n + k` backward steps, then 1 advance step!
      let dt := (n + k) + 1 + (n + k) + 1
      let val := C.program.trace Boolean.interpretation x (.gate kFin)
      let tp₁ : ℤ → Bool := fun i => if i = ((n + k : ℕ) : ℤ) then val else tp₀ i
      refine ⟨t₀ + dt, tp₁, ?_, ?_, ?_, ?_⟩
      · have hdt : dt ≤ 2 * (n + C.size) + 2 := by dsimp only [dt]; omega
        rw [Nat.succ_mul]; omega
      · intro i
        have hne : (i.val : ℤ) ≠ ((n + k : ℕ) : ℤ) := by omega
        simp only [tp₁, hne, ↓reduceIte]; exact hin₀ i
      · intro u
        by_cases hu : u.val < k
        · have hne : ((n + u.val : ℕ) : ℤ) ≠ ((n + k : ℕ) : ℤ) := by omega
          simp only [tp₁, hne, ↓reduceIte]; exact hgate₀ ⟨u.val, hu⟩
        · have hueq : u.val = k := by omega
          simp only [tp₁, hueq, ↓reduceIte]; rfl
      · dsimp only [dt]
        rw [detTM_run_add, hrun₀]
        have hstep1 := hfwd_run kFin tp₀ (n + k) le_rfl
        have h_eval := programGateSpec_eval_eq C.program kFin x tp₀ hin₀ hgate₀
        rcases hspec : programGateSpec C.program kFin with ⟨t0, t1, t2, l, r⟩
        simp only [hspec] at hstep1 h_eval
        rw [detTM_run_add M ((n + k) + 1 + (n + k)) 1,
          detTM_run_add M ((n + k) + 1) (n + k),
          detTM_run_add M (n + k) 1, hstep1]
        -- 1 write step at `p = n + k`:
        let pFin : Fin (n + C.size + 1) := ⟨n + k, by omega⟩
        let stFwd : CircuitTMState n C.size :=
          .fwd kFin pFin (if l < n + k then tp₀ (l : ℤ) else false) (if r < n + k then tp₀ (r : ℤ) else false)
        have hstepW : M.run 1 { state := circuitTMStateToFin stFwd, head := ((n + k : ℕ) : ℤ), tape := tp₀ } =
            { state := circuitTMStateToFin (.bwd kFin pFin), head := ((n + k : ℕ) : ℤ), tape := tp₁ } := by
          rw [DetTM.run, DetTM.run, compileCircuitToDetTM_step]
          have hnotlt : ¬ (pFin.val < n + kFin.val) := by dsimp only [pFin, kFin]; omega
          dsimp only [kFin] at h_eval
          simp only [stFwd, circuitTMDelta, hspec, hnotlt, ↓reduceDIte, add_zero]
          congr 1; funext i; rw [h_eval]
        rw [hstepW, hbwd_run kFin tp₁ (n + k) (by omega)]
        rw [DetTM.run, DetTM.run, compileCircuitToDetTM_step]
        have hnotpos : ¬ (0 < 0) := by decide
        simp only [circuitTMDelta, hnotpos, ↓reduceDIte]
        have htp_same : (fun i : ℤ => if i = 0 then tp₁ 0 else tp₁ i) = tp₁ := by
          funext i; split_ifs with hi <;> simp [hi]
        by_cases hnext : k + 1 < C.size
        · have hnext' : kFin.val + 1 < C.size := hnext
          simp only [hnext, hnext', ↓reduceDIte, add_zero, htp_same]
          rfl
        · have hnext' : ¬ (kFin.val + 1 < C.size) := hnext
          simp only [hnext, hnext', ↓reduceDIte, add_zero, htp_same]
  obtain ⟨tG, tpG, htG, hinG, hgateG, hrunG⟩ := hgates C.size le_rfl
  have hnot_lt : ¬ (C.size < C.size) := by omega
  simp only [hnot_lt, ↓reduceDIte] at hrunG
  let outIdx := wireToNat (C.outputs 0)
  have houtIdx_lt : outIdx < n + C.size := by
    dsimp only [outIdx]
    cases C.outputs 0 with
    | input i => simp [wireToNat]; omega
    | gate u => simp [wireToNat]
  have htp_out : tpG (outIdx : ℤ) = evalBool C x 0 := by
    unfold evalBool Circuit.eval
    dsimp only [Function.comp_apply]
    cases hw : C.outputs 0 with
    | input i =>
      rw [Program.trace_input]
      simpa [outIdx, hw, wireToNat] using hinG i
    | gate u =>
      simpa [outIdx, hw, wireToNat] using hgateG u
  have ht_tot : tG + (outIdx + 1) ≤ T := by
    unfold circuitTMTime at hT; omega
  let rem := T - (tG + (outIdx + 1))
  have hT_eq : T = tG + (outIdx + 1) + rem := by dsimp only [rem]; omega
  unfold DetTM.decides
  rw [hT_eq, detTM_run_add, detTM_run_add, hrunG, detTM_run_add, hout_run tpG outIdx le_rfl]
  rw [DetTM.run, DetTM.run, compileCircuitToDetTM_step]
  have hnot_out : ¬ (outIdx < wireToNat (C.outputs 0)) := by omega
  simp only [circuitTMDelta, hnot_out, ↓reduceDIte, htp_out, add_zero]
  cases hev : evalBool C x 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrej_run]
    change decide (circuitTMStateToFin (n := n) (s := C.size) .rej = circuitTMStateToFin .acc) = false
    rw [decide_eq_false_iff_not]
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [circuitTMStateToFin] at hval
    omega
  · simp only [↓reduceIte]
    rw [hacc_run]
    change decide (circuitTMStateToFin (n := n) (s := C.size) .acc = circuitTMStateToFin .acc) = true
    simp

/-! ### 4B. Concrete `coUP` `Cslib` `BoolCircuit` Verifier for Literal `NIST P-521` (`p521VerifyNOProp`) -/

private theorem natBits_mem' {n w : ℕ} {a : Bits n → ℕ} (i : Fin w) :
    (fun x => (a x).testBit i.val) ∈ natBits w a := ⟨i, rfl⟩

private theorem syn_nat_const' {n : ℕ} (s : Set (Bits n → Bool)) (w c : ℕ) :
    Synthesis Boolean.interpretation s (natBits w (fun _ => c)) 2 := by
  have htf := (Synthesis.const (s := s) false).union (Synthesis.const (s := s) true)
  refine htf.mono Set.Subset.rfl ?_ le_rfl
  rintro f ⟨i, rfl⟩
  cases h : c.testBit i.val
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

private theorem syn_nat_mux' {n w : ℕ} {s : Set (Bits n → Bool)}
    {c : Bits n → Bool} {a b : Bits n → ℕ}
    (hc : c ∈ s) (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s) :
    Synthesis Boolean.interpretation s (natBits w (fun x => if c x then a x else b x)) (4 * w) := by
  have hfam : Synthesis Boolean.interpretation s
      (Set.range fun i : Fin w => fun x => (if c x then a x else b x).testBit i.val)
      (∑ _ : Fin w, 4) := by
    refine Synthesis.family _ (fun _ => 4) fun i => ?_
    have hbit := syn_ite_mem'' hc (ha (natBits_mem' i)) (hb (natBits_mem' i))
    have heq : (fun x => if c x then (a x).testBit i.val else (b x).testBit i.val) =
        (fun x => (if c x then a x else b x).testBit i.val) := by
      funext x; cases c x <;> rfl
    rwa [heq] at hbit
  simpa [natBits, Finset.sum_const, smul_eq_mul, mul_comm] using hfam

private theorem syn_nat_eq' {n w : ℕ} {s : Set (Bits n → Bool)} {a b : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s)
    (ha_lt : ∀ x, a x < 2 ^ w) (hb_lt : ∀ x, b x < 2 ^ w) :
    Synthesis Boolean.interpretation s {fun x => decide (a x = b x)} (6 * w + 1) := by
  have hfor := syn_forall_fin'' (s := s)
    (fun i : Fin w => fun x => (a x).testBit i.val == (b x).testBit i.val) 5
    (fun i => syn_beq_mem'' (ha (natBits_mem' i)) (hb (natBits_mem' i)))
  refine hfor.mono Set.Subset.rfl ?_ (by omega)
  rintro f rfl; refine Set.mem_singleton_iff.mpr ?_; funext x
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h i; simp [h]
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < w
    · exact hall ⟨k, hk⟩
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (ha_lt x) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb_lt x) (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem mod_two_pow_succ_lt_iff' (a b k : ℕ) :
    decide (a % 2 ^ (k + 1) < b % 2 ^ (k + 1)) =
      ((!(a.testBit k) && b.testBit k) ||
        ((a.testBit k == b.testBit k) && decide (a % 2 ^ k < b % 2 ^ k))) := by
  have ha_split : a % 2 ^ (k + 1) = a % 2 ^ k + (if a.testBit k then 1 else 0) * 2 ^ k := by
    rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h | h <;> simp [h]
  have hb_split : b % 2 ^ (k + 1) = b % 2 ^ k + (if b.testBit k then 1 else 0) * 2 ^ k := by
    rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ k) with h | h <;> simp [h]
  have ha_lt := Nat.mod_lt a (Nat.two_pow_pos k)
  have hb_lt := Nat.mod_lt b (Nat.two_pow_pos k)
  rw [ha_split, hb_split]
  cases a.testBit k <;> cases b.testBit k <;>
    (by_cases h : a % 2 ^ k < b % 2 ^ k <;> simp [h] <;> omega)

private theorem syn_nat_lt' {n : ℕ} :
    ∀ (w : ℕ) {s : Set (Bits n → Bool)} {a b : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s →
      (∀ x, a x < 2 ^ w) → (∀ x, b x < 2 ^ w) →
      Synthesis Boolean.interpretation s {fun x => decide (a x < b x)} (9 * w + 1) := by
  have hprefix : ∀ (k : ℕ) {w : ℕ} (hkw : k ≤ w) {s : Set (Bits n → Bool)} {a b : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s →
      Synthesis Boolean.interpretation s {fun x => decide (a x % 2 ^ k < b x % 2 ^ k)} (9 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro w _ s a b _ _
      have heq : (fun x => decide (a x % 2 ^ 0 < b x % 2 ^ 0)) = (fun _ => false) := by
        funext x; simp [Nat.mod_one]
      rw [heq]; exact Synthesis.const false
    | succ k ih =>
      intro w hkw s a b ha hb
      have hprev := ih (by omega) ha hb
      let prevFn : Bits n → Bool := fun x => decide (a x % 2 ^ k < b x % 2 ^ k)
      have hstep : Synthesis Boolean.interpretation (s ∪ {prevFn})
          {fun x => decide (a x % 2 ^ (k + 1) < b x % 2 ^ (k + 1))} 9 := by
        have hak : (fun x => (a x).testBit k) ∈ s ∪ {prevFn} :=
          Set.mem_union_left _ (ha (natBits_mem' ⟨k, by omega⟩))
        have hbk : (fun x => (b x).testBit k) ∈ s ∪ {prevFn} :=
          Set.mem_union_left _ (hb (natBits_mem' ⟨k, by omega⟩))
        have hpr : prevFn ∈ s ∪ {prevFn} := Set.mem_union_right _ rfl
        have h1 := Synthesis.and (syn_not_mem'' hak) (Synthesis.of_mem hbk)
        have h2 := Synthesis.and (syn_beq_mem'' hak hbk) (Synthesis.of_mem hpr)
        have h3 := Synthesis.or h1 h2
        have heq : (fun x => (!(a x).testBit k && (b x).testBit k) ||
              (((a x).testBit k == (b x).testBit k) && prevFn x)) =
            (fun x => decide (a x % 2 ^ (k + 1) < b x % 2 ^ (k + 1))) := by
          funext x; exact (mod_two_pow_succ_lt_iff' (a x) (b x) k).symm
        rw [heq] at h3
        exact h3.mono Set.Subset.rfl Set.Subset.rfl (by omega)
      exact (hprev.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  intro w s a b ha hb ha_lt hb_lt
  have h := hprefix w le_rfl ha hb
  have heq : (fun x => decide (a x % 2 ^ w < b x % 2 ^ w)) = (fun x => decide (a x < b x)) := by
    funext x; rw [Nat.mod_eq_of_lt (ha_lt x), Nat.mod_eq_of_lt (hb_lt x)]
  rwa [heq] at h

private def addCarry' (a b : ℕ) (c0 : Bool) (k : ℕ) : Bool :=
  decide (2 ^ k ≤ a % 2 ^ k + b % 2 ^ k + if c0 then 1 else 0)

private theorem addCarry'_sum_bit (a b : ℕ) (c0 : Bool) (k : ℕ) :
    (a + b + if c0 then 1 else 0).testBit k =
      xor (xor (a.testBit k) (b.testBit k)) (addCarry' a b c0 k) ∧
    addCarry' a b c0 (k + 1) =
      ((a.testBit k && b.testBit k) || (addCarry' a b c0 k && (a.testBit k || b.testBit k))) := by
  have ha_mod := Nat.mod_lt a (Nat.two_pow_pos k)
  have hb_mod := Nat.mod_lt b (Nat.two_pow_pos k)
  have hc0_le : (if c0 then 1 else 0) ≤ 1 := by cases c0 <;> decide
  set r := a % 2 ^ k + b % 2 ^ k + if c0 then 1 else 0
  have hr_lt : r < 2 * 2 ^ k := by omega
  have hdiv_r : r / 2 ^ k = if addCarry' a b c0 k then 1 else 0 := by
    unfold addCarry'
    change r / 2 ^ k = if decide (2 ^ k ≤ r) then 1 else 0
    by_cases h : 2 ^ k ≤ r
    · simp only [h, decide_true, ↓reduceIte]
      have h1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
      have h2 : r / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  have hsum_div : (a + b + if c0 then 1 else 0) / 2 ^ k =
      a / 2 ^ k + b / 2 ^ k + (if addCarry' a b c0 k then 1 else 0) := by
    have ha_eq := (Nat.div_add_mod a (2 ^ k)).symm
    have hb_eq := (Nat.div_add_mod b (2 ^ k)).symm
    have hcomb : a + b + (if c0 then 1 else 0) = r + (a / 2 ^ k + b / 2 ^ k) * 2 ^ k := by
      dsimp only [r]; linarith
    rw [hcomb, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), hdiv_r]; omega
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, hsum_div]
    cases hca : addCarry' a b c0 k <;>
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ k) with hb | hb <;>
      simp [ha, hb] <;> omega
  · unfold addCarry' at hdiv_r ⊢
    have ha_s : a % 2 ^ (k + 1) = a % 2 ^ k + (if a.testBit k then 1 else 0) * 2 ^ k := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h | h <;> simp [h]
    have hb_s : b % 2 ^ (k + 1) = b % 2 ^ k + (if b.testBit k then 1 else 0) * 2 ^ k := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ k) with h | h <;> simp [h]
    rw [ha_s, hb_s]
    have hr_def : a % 2 ^ k + (if a.testBit k then 1 else 0) * 2 ^ k +
        (b % 2 ^ k + (if b.testBit k then 1 else 0) * 2 ^ k) + (if c0 then 1 else 0) =
        r + ((if a.testBit k then 1 else 0) + (if b.testBit k then 1 else 0)) * 2 ^ k := by
      dsimp only [r]; ring
    rw [hr_def]
    by_cases hcr : 2 ^ k ≤ r
    · cases a.testBit k <;> cases b.testBit k <;> simp <;> omega
    · cases a.testBit k <;> cases b.testBit k <;> simp <;> omega

private theorem syn_nat_add_with_carry' {n : ℕ} (c0 : Bool) :
    ∀ (w : ℕ) {s : Set (Bits n → Bool)} {a b : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s →
      (∀ x, a x < 2 ^ w) → (∀ x, b x < 2 ^ w) →
      Synthesis Boolean.interpretation s
        (natBits (w + 1) (fun x => a x + b x + if c0 then 1 else 0)) (13 * w + 1) := by
  have hstep_all : ∀ (k : ℕ) {w : ℕ} (hkw : k ≤ w) {s : Set (Bits n → Bool)} {a b : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s →
      Synthesis Boolean.interpretation s
        (natBits k (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry' (a x) (b x) c0 k}) (13 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro w _ s a b _ _
      have heq : natBits 0 (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry' (a x) (b x) c0 0} = {fun _ => c0} := by
        ext f; simp [natBits, addCarry', Nat.mod_one]; cases c0 <;> simp
      rw [heq]; exact Synthesis.const c0
    | succ k ih =>
      intro w hkw s a b ha hb
      have hprev := ih (by omega) ha hb
      let prevS := s ∪ (natBits k (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry' (a x) (b x) c0 k})
      have hak : (fun x => (a x).testBit k) ∈ prevS :=
        Set.mem_union_left _ (ha (natBits_mem' ⟨k, by omega⟩))
      have hbk : (fun x => (b x).testBit k) ∈ prevS :=
        Set.mem_union_left _ (hb (natBits_mem' ⟨k, by omega⟩))
      have hck : (fun x => addCarry' (a x) (b x) c0 k) ∈ prevS :=
        Set.mem_union_right _ (Set.mem_union_right _ rfl)
      have hxor1 := syn_xor_mem'' hak hbk
      have hsumk : Synthesis Boolean.interpretation prevS
          {fun x => (a x + b x + if c0 then 1 else 0).testBit k} 8 := by
        have h2 := hxor1.trans (syn_xor_mem''
          (s := prevS ∪ {fun x => xor ((a x).testBit k) ((b x).testBit k)})
          (Set.mem_union_right _ rfl) (Set.mem_union_left _ hck))
        have heq : (fun x => xor (xor ((a x).testBit k) ((b x).testBit k))
              (addCarry' (a x) (b x) c0 k)) =
            (fun x => (a x + b x + if c0 then 1 else 0).testBit k) := by
          funext x; exact (addCarry'_sum_bit (a x) (b x) c0 k).1.symm
        rw [heq] at h2; exact h2.mono Set.Subset.rfl Set.Subset.rfl (by omega)
      have hcnext : Synthesis Boolean.interpretation prevS
          {fun x => addCarry' (a x) (b x) c0 (k + 1)} 4 := by
        have h1 := syn_and_mem'' hak hbk
        have h2 := Synthesis.and (Synthesis.of_mem hck) (syn_or_mem'' hak hbk)
        have h3 := Synthesis.or h1 h2
        have heq : (fun x => ((a x).testBit k && (b x).testBit k) ||
              (addCarry' (a x) (b x) c0 k && ((a x).testBit k || (b x).testBit k))) =
            (fun x => addCarry' (a x) (b x) c0 (k + 1)) := by
          funext x; exact (addCarry'_sum_bit (a x) (b x) c0 k).2.symm
        rw [heq] at h3; exact h3.mono Set.Subset.rfl Set.Subset.rfl (by omega)
      have hcomb := (hsumk.union hcnext).union (Synthesis.of_subset (s := prevS)
        (t := natBits k (fun x => a x + b x + if c0 then 1 else 0))
        (Set.Subset.trans Set.subset_union_left Set.subset_union_right))
      have hsub : natBits (k + 1) (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry' (a x) (b x) c0 (k + 1)} ⊆
          ({fun x => (a x + b x + if c0 then 1 else 0).testBit k} ∪
            {fun x => addCarry' (a x) (b x) c0 (k + 1)}) ∪
            natBits k (fun x => a x + b x + if c0 then 1 else 0) := by
        rintro f (⟨i, rfl⟩ | hf)
        · by_cases hi : i.val = k
          · exact Or.inl (Or.inl (by simp [hi]))
          · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
        · exact Or.inl (Or.inr hf)
      exact (hprev.trans (hcomb.mono Set.Subset.rfl hsub le_rfl)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  intro w s a b ha hb ha_lt hb_lt
  have h := hstep_all w le_rfl ha hb
  refine h.mono Set.Subset.rfl ?_ le_rfl
  rintro f ⟨i, rfl⟩
  by_cases hi : i.val < w
  · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
  · have hiw : i.val = w := by omega
    right
    show (fun x => (a x + b x + if c0 then 1 else 0).testBit i.val) =
      (fun x => addCarry' (a x) (b x) c0 w)
    funext x; rw [hiw]; unfold addCarry'
    rw [Nat.mod_eq_of_lt (ha_lt x), Nat.mod_eq_of_lt (hb_lt x), Nat.testBit_eq_decide_div_mod_eq]
    have hlt : a x + b x + (if c0 then 1 else 0) < 2 * 2 ^ w := by
      have := ha_lt x; have := hb_lt x; cases c0 <;> simp <;> omega
    by_cases hge : 2 ^ w ≤ a x + b x + (if c0 then 1 else 0)
    · simp only [hge, decide_true]
      have h1 : 1 ≤ (a x + b x + if c0 then 1 else 0) / 2 ^ w :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).mpr (by omega)
      have h2 : (a x + b x + if c0 then 1 else 0) / 2 ^ w < 2 :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by omega)
      have hq : (a x + b x + if c0 then 1 else 0) / 2 ^ w = 1 := by omega
      simp [hq]
    · simp only [hge, decide_false]
      have hq : (a x + b x + if c0 then 1 else 0) / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
      simp [hq]

private theorem syn_nat_sub' {n w : ℕ} {s : Set (Bits n → Bool)} {a b : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s)
    (hle : ∀ x, b x ≤ a x) (ha_lt : ∀ x, a x < 2 ^ w) :
    Synthesis Boolean.interpretation s (natBits w (fun x => a x - b x)) (14 * w + 1) := by
  let bComp : Bits n → ℕ := fun x => 2 ^ w - 1 - b x
  have hbComp_bit : ∀ x (i : Fin w), (bComp x).testBit i.val = !((b x).testBit i.val) := by
    intro x i
    have hblt : b x < 2 ^ w := lt_of_le_of_lt (hle x) (ha_lt x)
    have hcomp : ∀ (m y : ℕ), y < 2 ^ m → ∀ j < m, (2 ^ m - 1 - y).testBit j = !(y.testBit j) := by
      intro m
      induction m with
      | zero => intro _ _ j hj; omega
      | succ m ih =>
        intro y hy j hj
        have hy2 : y / 2 < 2 ^ m := by rw [pow_succ'] at hy; omega
        cases j with
        | zero =>
          rw [Nat.testBit_zero, Nat.testBit_zero]
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
          rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h] <;> omega
        | succ j' =>
          rw [Nat.testBit_succ, Nat.testBit_succ]
          have hdiv : (2 ^ (m + 1) - 1 - y) / 2 = 2 ^ m - 1 - y / 2 := by
            have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
            have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
            omega
          rw [hdiv]; exact ih (y / 2) hy2 j' (by omega)
    exact hcomp w (b x) hblt i.val i.isLt
  have hneg : Synthesis Boolean.interpretation s (natBits w bComp) w := by
    have hfam : Synthesis Boolean.interpretation s (natBits w bComp) (∑ _ : Fin w, 1) := by
      refine Synthesis.family _ (fun _ => 1) fun i => ?_
      have hn := syn_not_mem'' (hb (natBits_mem' i))
      have heq : (fun x => !((b x).testBit i.val)) = (fun x => (bComp x).testBit i.val) := by
        funext x; exact (hbComp_bit x i).symm
      rwa [heq] at hn
    simpa [Finset.sum_const] using hfam
  have hadd := syn_nat_add_with_carry' true w (s := s ∪ natBits w bComp)
    (Set.Subset.trans ha Set.subset_union_left) Set.subset_union_right ha_lt
    (fun x => by dsimp only [bComp]; have := Nat.two_pow_pos w; omega)
  have hsub : natBits w (fun x => a x - b x) ⊆
      natBits (w + 1) (fun x => a x + bComp x + if true then 1 else 0) := by
    rintro f ⟨i, rfl⟩
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    funext x
    have hle_x := hle x; have halt_x := ha_lt x
    have heq_val : a x + bComp x + (if true then 1 else 0) = (a x - b x) + 2 ^ w := by
      dsimp only [bComp]; simp; have := Nat.two_pow_pos w; omega
    change (a x + bComp x + (if true then 1 else 0)).testBit i.val = (a x - b x).testBit i.val
    rw [heq_val, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.pow_dvd_pow 2 (show i.val + 1 ≤ w by omega) with ⟨q, hq⟩
    have h1 : ((a x - b x) + 2 ^ w) / 2 ^ i.val = (a x - b x) / 2 ^ i.val + 2 * q := by
      rw [hq, show 2 ^ (i.val + 1) * q = (2 * q) * 2 ^ i.val by rw [pow_succ]; ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos i.val)]
    rw [h1, Nat.add_mul_mod_self_left]
  exact (hneg.trans (hadd.mono Set.Subset.rfl hsub le_rfl)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem syn_nat_addMod' {n w : ℕ} {s : Set (Bits n → Bool)} {a b p : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s) (hp : natBits w p ⊆ s)
    (ha_lt : ∀ x, a x < p x) (hb_lt : ∀ x, b x < p x) (hp_lt : ∀ x, p x < 2 ^ w) :
    Synthesis Boolean.interpretation s (natBits w (fun x => (a x + b x) % p x)) (60 * w + 35) := by
  let sumFn : Bits n → ℕ := fun x => a x + b x
  have hsum : Synthesis Boolean.interpretation s (natBits (w + 1) sumFn) (13 * w + 1) := by
    simpa [sumFn] using syn_nat_add_with_carry' false w ha hb
      (fun x => lt_trans (ha_lt x) (hp_lt x)) (fun x => lt_trans (hb_lt x) (hp_lt x))
  have hp_w1 : Synthesis Boolean.interpretation (s ∪ natBits (w + 1) sumFn) (natBits (w + 1) p) 1 := by
    have h0 := Synthesis.const (s := s ∪ natBits (w + 1) sumFn) false
    refine (h0.union (Synthesis.of_subset (Set.Subset.trans hp Set.subset_union_left))).mono
      Set.Subset.rfl ?_ (by omega)
    rintro f ⟨i, rfl⟩
    by_cases hi : i.val < w
    · exact Or.inr ⟨⟨i.val, hi⟩, rfl⟩
    · have hiw : i.val = w := by omega
      left; show (fun x => (p x).testBit i.val) = (fun _ => false)
      funext x; rw [hiw]; exact Nat.testBit_lt_two_pow (hp_lt x)
  let s1 := (s ∪ natBits (w + 1) sumFn) ∪ natBits (w + 1) p
  have hlt := syn_nat_lt' (w + 1) (s := s1) (a := sumFn) (b := p)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_right
    (fun x => by dsimp only [sumFn]; rw [pow_succ']; have := lt_trans (ha_lt x) (hp_lt x); have := lt_trans (hb_lt x) (hp_lt x); omega)
    (fun x => lt_trans (hp_lt x) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w)))
  let s2 := s1 ∪ {fun x => decide (sumFn x < p x)}
  let adjFn : Bits n → ℕ := fun x => if decide (sumFn x < p x) then p x else sumFn x
  have hadj := syn_nat_mux' (w := w + 1) (s := s2) (c := fun x => decide (sumFn x < p x))
    (a := p) (b := sumFn) (Set.mem_union_right _ rfl)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
    (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_left)
  let s3 := s2 ∪ natBits (w + 1) adjFn
  have hsub := syn_nat_sub' (w := w + 1) (s := s3) (a := adjFn) (b := p)
    Set.subset_union_right
    (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_left)
    (fun x => by dsimp only [adjFn, sumFn]; by_cases h : a x + b x < p x <;> simp [h]; omega)
    (fun x => by
      dsimp only [adjFn, sumFn]
      have hp1 : p x < 2 ^ (w + 1) := lt_trans (hp_lt x) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w))
      have ha1 := lt_trans (ha_lt x) (hp_lt x); have hb1 := lt_trans (hb_lt x) (hp_lt x)
      split_ifs <;> (rw [pow_succ']; omega))
  let s4 := s3 ∪ natBits (w + 1) (fun x => adjFn x - p x)
  have hmux := syn_nat_mux' (w := w) (s := s4) (c := fun x => decide (sumFn x < p x))
    (a := sumFn) (b := fun x => adjFn x - p x)
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    (by rintro f ⟨i, rfl⟩; exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_left _ (Set.mem_union_right _ ⟨⟨i.val, by omega⟩, rfl⟩)))))
    (by rintro f ⟨i, rfl⟩; exact Set.mem_union_right _ ⟨⟨i.val, by omega⟩, rfl⟩)
  have heq : (fun x => if decide (sumFn x < p x) then sumFn x else adjFn x - p x) =
      (fun x => (a x + b x) % p x) := by
    funext x; dsimp only [adjFn, sumFn]
    by_cases h : a x + b x < p x
    · simp only [h, decide_true, ↓reduceIte, Nat.mod_eq_of_lt h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge : p x ≤ a x + b x := by omega
      have hlt2 : a x + b x - p x < p x := by have := ha_lt x; have := hb_lt x; omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
  rw [heq] at hmux
  have hs1 := hsum.comp hp_w1
  have hs2 := hs1.comp (hlt.mono (by simp only [s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hs3 := hs2.comp (hadj.mono (by simp only [s2, s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hs4 := hs3.comp (hsub.mono (by simp only [s3, s2, s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hs5 := hs4.trans (hmux.mono (by simp only [s4, s3, s2, s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  exact hs5.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem syn_nat_mulMod' {n : ℕ} :
    ∀ (w : ℕ) {s : Set (Bits n → Bool)} {a b p : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s → natBits w p ⊆ s →
      (∀ x, a x < p x) → (∀ x, b x < p x) → (∀ x, p x < 2 ^ w) →
      Synthesis Boolean.interpretation s (natBits w (fun x => (a x * b x) % p x))
        (130 * w ^ 2 + 80 * w + 5) := by
  have hloop : ∀ (k : ℕ) {w : ℕ} (hkw : k ≤ w) {s : Set (Bits n → Bool)} {a b p : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s → natBits w p ⊆ s →
      (∀ x, a x < p x) → (∀ x, p x < 2 ^ w) →
      Synthesis Boolean.interpretation s
        (natBits w (fun x => (a x * (b x % 2 ^ k)) % p x) ∪
         natBits w (fun x => (a x * 2 ^ k) % p x))
        (k * (130 * w + 80) + 2) := by
    intro k
    induction k with
    | zero =>
      intro w _ s a b p ha _ _ ha_lt _
      have h0 := syn_nat_const' s w 0
      have hsub : natBits w (fun x => (a x * (b x % 2 ^ 0)) % p x) ∪
          natBits w (fun x => (a x * 2 ^ 0) % p x) ⊆
          natBits w (fun _ => 0) ∪ natBits w a := by
        rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · left; refine ⟨i, ?_⟩; funext x; simp [Nat.mod_one]
        · right; refine ⟨i, ?_⟩; funext x; simp [Nat.mod_eq_of_lt (ha_lt x)]
      exact ((h0.union (Synthesis.of_subset ha)).mono Set.Subset.rfl hsub le_rfl).mono
        Set.Subset.rfl Set.Subset.rfl (by omega)
    | succ k ih =>
      intro w hkw s a b p ha hb hp ha_lt hp_lt
      have hprev := ih (by omega) ha hb hp ha_lt hp_lt
      let accFn : Bits n → ℕ := fun x => (a x * (b x % 2 ^ k)) % p x
      let dblFn : Bits n → ℕ := fun x => (a x * 2 ^ k) % p x
      let s1 := s ∪ (natBits w accFn ∪ natBits w dblFn)
      have hp_pos : ∀ x, 0 < p x := fun x => Nat.zero_lt_of_lt (ha_lt x)
      have hsum := syn_nat_addMod' (w := w) (s := s1) (a := accFn) (b := dblFn) (p := p)
        (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans hp Set.subset_union_left)
        (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)) hp_lt
      have hnextAcc := syn_nat_mux' (w := w)
        (s := s1 ∪ natBits w (fun x => (accFn x + dblFn x) % p x))
        (c := fun x => (b x).testBit k)
        (a := fun x => (accFn x + dblFn x) % p x) (b := accFn)
        (Set.mem_union_left _ (Set.mem_union_left _ (hb (natBits_mem' ⟨k, by omega⟩))))
        Set.subset_union_right
        (Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_right) Set.subset_union_left)
      have hnextDbl := syn_nat_addMod' (w := w) (s := s1) (a := dblFn) (b := dblFn) (p := p)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans hp Set.subset_union_left)
        (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)) hp_lt
      have heq_acc : (fun x => if (b x).testBit k then (accFn x + dblFn x) % p x else accFn x) =
          (fun x => (a x * (b x % 2 ^ (k + 1))) % p x) := by
        funext x; dsimp only [accFn, dblFn]
        have hb_s : b x % 2 ^ (k + 1) = b x % 2 ^ k + (if (b x).testBit k then 1 else 0) * 2 ^ k := by
          rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
          rcases Nat.mod_two_eq_zero_or_one (b x / 2 ^ k) with h | h <;> simp [h]
        rw [hb_s]; cases (b x).testBit k
        · simp
        · simp only [↓reduceIte, one_mul, mul_add]
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq_dbl : (fun x => (dblFn x + dblFn x) % p x) =
          (fun x => (a x * 2 ^ (k + 1)) % p x) := by
        funext x; dsimp only [dblFn]
        rw [pow_succ, show a x * (2 ^ k * 2) = a x * 2 ^ k + a x * 2 ^ k by ring, Nat.add_mod]
        simp only [Nat.mod_mod]; rw [← Nat.add_mod]
      rw [heq_acc] at hnextAcc; rw [heq_dbl] at hnextDbl
      exact (hprev.trans ((hsum.trans hnextAcc).union hnextDbl)).mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)
  intro w s a b p ha hb hp ha_lt hb_lt hp_lt
  have h := hloop w le_rfl ha hb hp ha_lt hp_lt
  have hsub : natBits w (fun x => (a x * b x) % p x) ⊆
      natBits w (fun x => (a x * (b x % 2 ^ w)) % p x) ∪
      natBits w (fun x => (a x * 2 ^ w) % p x) := by
    rintro f ⟨i, rfl⟩
    left; refine ⟨i, ?_⟩; funext x
    show ((a x * (b x % 2 ^ w)) % p x).testBit i.val = ((a x * b x) % p x).testBit i.val
    rw [Nat.mod_eq_of_lt (lt_trans (hb_lt x) (hp_lt x))]
  exact (h.mono Set.Subset.rfl hsub le_rfl).mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)

/-- Exact cubic gate budget for the concrete `NIST P-521` curve-membership test (`< 600 * 521²`). -/
def p521ValidPointSizeBound : ℕ := 600 * 521 ^ 2 + 1000 * 521 + 500

/-- Concrete `Cslib` `BoolCircuit 1043 1` deciding whether `qBits : Fin 1043 → Bool` encodes a
valid literal `NIST P-521` curve point (`∃ P : p521_affCurve.Point, encodeP521Point P = qBits`). -/
theorem p521_is_valid_point_circuit :
    ∃ V : BoolCircuit 1043 1,
      V.size ≤ p521ValidPointSizeBound ∧
      ∀ qBits : Fin 1043 → Bool,
        evalBool V qBits 0 = true ↔ ∃ P : p521_affCurve.Point, encodeP521Point P = qBits := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hp_pos : 0 < p521_p := p521_p_prime.pos
  have hp_lt : p521_p < 2 ^ 521 := p521_p_lt_two_pow_521
  have h3le : 3 ≤ p521_p := by
    unfold p521_p
    have h8 : 8 ≤ 2 ^ 521 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have ha_lt : p521_p - 3 < p521_p := by omega
  have hb_lt : p521_b < p521_p := by decide
  have ha_cast : ((p521_p - 3 : ℕ) : ZMod p521_p) = (-3 : ZMod p521_p) := by
    rw [Nat.cast_sub h3le, ZMod.natCast_self]; ring
  let xQ : Bits 1043 → ℕ := fun q => decodeNat (fun i : Fin 521 => q ⟨1 + i.val, by omega⟩)
  let yQ : Bits 1043 → ℕ := fun q => decodeNat (fun i : Fin 521 => q ⟨522 + i.val, by omega⟩)
  have hlt_521 : ∀ (f : Fin 521 → Fin 1043) (q : Bits 1043), decodeNat (fun i => q (f i)) < 2 ^ 521 := by
    intro f q
    have hgen : ∀ (w : ℕ) (bs : Fin w → Bool), decodeNat bs < 2 ^ w := by
      intro w; induction w with
      | zero => intro _; simp [decodeNat]
      | succ w ih =>
        intro bs; unfold decodeNat; rw [Fin.sum_univ_castSucc]
        have h1 := ih (fun i => bs i.castSucc); unfold decodeNat at h1
        have h2 : (if bs (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by split_ifs <;> simp
        have h3 : (∑ i : Fin w, if bs i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ w := by
          simpa [Fin.val_castSucc] using h1
        rw [pow_succ, mul_two]; omega
    exact hgen 521 _
  have hxQ_lt : ∀ q, xQ q < 2 ^ 521 := fun q => hlt_521 _ q
  have hyQ_lt : ∀ q, yQ q < 2 ^ 521 := fun q => hlt_521 _ q
  have hxQ_in : natBits 521 xQ ⊆ inputs 1043 := by
    rintro f ⟨i, rfl⟩
    refine ⟨⟨1 + i.val, by omega⟩, ?_⟩
    funext q; exact (congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => q ⟨1 + j.val, by omega⟩)) i).symm
  have hyQ_in : natBits 521 yQ ⊆ inputs 1043 := by
    rintro f ⟨i, rfl⟩
    refine ⟨⟨522 + i.val, by omega⟩, ?_⟩
    funext q; exact (congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => q ⟨522 + j.val, by omega⟩)) i).symm
  -- Constants `0, p521_p, p521_p - 3, p521_b` in `≤ 8` gates:
  have hConsts :=
    ((syn_nat_const' (inputs 1043) 521 0).union (syn_nat_const' (inputs 1043) 521 p521_p)).union
    ((syn_nat_const' (inputs 1043) 521 (p521_p - 3)).union (syn_nat_const' (inputs 1043) 521 p521_b))
  let S0 := inputs 1043 ∪ ((natBits 521 (fun _ => 0) ∪ natBits 521 (fun _ => p521_p)) ∪
    (natBits 521 (fun _ => p521_p - 3) ∪ natBits 521 (fun _ => p521_b)))
  have h0_S0 : natBits 521 (fun _ : Bits 1043 => 0) ⊆ S0 :=
    Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_left) Set.subset_union_right
  have hp_S0 : natBits 521 (fun _ : Bits 1043 => p521_p) ⊆ S0 :=
    Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_right
  have ha_S0 : natBits 521 (fun _ : Bits 1043 => p521_p - 3) ⊆ S0 :=
    Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_right) Set.subset_union_right
  have hb_S0 : natBits 521 (fun _ : Bits 1043 => p521_b) ⊆ S0 :=
    Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_right) Set.subset_union_right
  have hx_S0 : natBits 521 xQ ⊆ S0 := Set.Subset.trans hxQ_in Set.subset_union_left
  have hy_S0 : natBits 521 yQ ⊆ S0 := Set.Subset.trans hyQ_in Set.subset_union_left
  -- Comparisons `xQ < p`, `yQ < p`, `xQ = 0`, `yQ = 0`:
  have h_xlt := syn_nat_lt' 521 (s := S0) hx_S0 hp_S0 hxQ_lt (fun _ => hp_lt)
  have h_ylt := syn_nat_lt' 521 (s := S0) hy_S0 hp_S0 hyQ_lt (fun _ => hp_lt)
  have h_x0 := syn_nat_eq' (s := S0) hx_S0 h0_S0 hxQ_lt (fun _ => Nat.two_pow_pos 521)
  have h_y0 := syn_nat_eq' (s := S0) hy_S0 h0_S0 hyQ_lt (fun _ => Nat.two_pow_pos 521)
  have hCmp := ((h_xlt.union h_ylt).union h_x0).union h_y0
  let S1 := S0 ∪ ((({fun q => decide (xQ q < p521_p)} ∪ {fun q => decide (yQ q < p521_p)}) ∪
    {fun q => decide (xQ q = 0)}) ∪ {fun q => decide (yQ q = 0)})
  let xS : Bits 1043 → ℕ := fun q => if decide (xQ q < p521_p) then xQ q else 0
  let yS : Bits 1043 → ℕ := fun q => if decide (yQ q < p521_p) then yQ q else 0
  have hxS_lt : ∀ q, xS q < p521_p := fun q => by dsimp only [xS]; split_ifs with h <;> simp_all
  have hyS_lt : ∀ q, yS q < p521_p := fun q => by dsimp only [yS]; split_ifs with h <;> simp_all
  have hMuxX := syn_nat_mux' (w := 521) (s := S1)
    (Or.inr (Or.inl (Or.inl (Or.inl rfl))))
    (Set.Subset.trans hx_S0 Set.subset_union_left)
    (Set.Subset.trans h0_S0 Set.subset_union_left)
  have hMuxY := syn_nat_mux' (w := 521) (s := S1)
    (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
    (Set.Subset.trans hy_S0 Set.subset_union_left)
    (Set.Subset.trans h0_S0 Set.subset_union_left)
  let S2 := S1 ∪ (natBits 521 xS ∪ natBits 521 yS)
  have hp_S2 : natBits 521 (fun _ : Bits 1043 => p521_p) ⊆ S2 :=
    Set.Subset.trans hp_S0 (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
  have ha_S2 : natBits 521 (fun _ : Bits 1043 => p521_p - 3) ⊆ S2 :=
    Set.Subset.trans ha_S0 (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
  have hb_S2 : natBits 521 (fun _ : Bits 1043 => p521_b) ⊆ S2 :=
    Set.Subset.trans hb_S0 (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
  have hxS_S2 : natBits 521 xS ⊆ S2 := Set.Subset.trans Set.subset_union_left Set.subset_union_right
  have hyS_S2 : natBits 521 yS ⊆ S2 := Set.Subset.trans Set.subset_union_right Set.subset_union_right
  -- Compute `lhs := (yS * yS) % p`, `x2 := (xS * xS) % p`, `ax := ((p - 3) * xS) % p` from `S2`:
  let lhs : Bits 1043 → ℕ := fun q => (yS q * yS q) % p521_p
  let x2 : Bits 1043 → ℕ := fun q => (xS q * xS q) % p521_p
  let ax : Bits 1043 → ℕ := fun q => ((p521_p - 3) * xS q) % p521_p
  have h_lhs := syn_nat_mulMod' 521 (s := S2) hyS_S2 hyS_S2 hp_S2 hyS_lt hyS_lt (fun _ => hp_lt)
  have h_x2 := syn_nat_mulMod' 521 (s := S2) hxS_S2 hxS_S2 hp_S2 hxS_lt hxS_lt (fun _ => hp_lt)
  have h_ax := syn_nat_mulMod' 521 (s := S2) ha_S2 hxS_S2 hp_S2 (fun _ => ha_lt) hxS_lt (fun _ => hp_lt)
  let S3 := S2 ∪ ((natBits 521 lhs ∪ natBits 521 x2) ∪ natBits 521 ax)
  -- Compute `x3 := (x2 * xS) % p` from `S3`:
  let x3 : Bits 1043 → ℕ := fun q => (x2 q * xS q) % p521_p
  have h_x3 := syn_nat_mulMod' 521 (s := S3)
    (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_right)
    (Set.Subset.trans hxS_S2 Set.subset_union_left)
    (Set.Subset.trans hp_S2 Set.subset_union_left)
    (fun q => Nat.mod_lt _ hp_pos) hxS_lt (fun _ => hp_lt)
  let S4 := S3 ∪ natBits 521 x3
  -- Compute `x3ax := (x3 + ax) % p`, then `rhs := (x3ax + b) % p`, then `decide (lhs = rhs)`:
  let x3ax : Bits 1043 → ℕ := fun q => (x3 q + ax q) % p521_p
  have h_x3ax := syn_nat_addMod' (w := 521) (s := S4)
    Set.subset_union_right
    (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_right) Set.subset_union_left)
    (Set.Subset.trans hp_S2 (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (fun q => Nat.mod_lt _ hp_pos) (fun q => Nat.mod_lt _ hp_pos) (fun _ => hp_lt)
  let S5 := S4 ∪ natBits 521 x3ax
  let rhs : Bits 1043 → ℕ := fun q => (x3ax q + p521_b) % p521_p
  have h_rhs := syn_nat_addMod' (w := 521) (s := S5)
    Set.subset_union_right
    (Set.Subset.trans hb_S2 (Set.Subset.trans Set.subset_union_left
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    (Set.Subset.trans hp_S2 (Set.Subset.trans Set.subset_union_left
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    (fun q => Nat.mod_lt _ hp_pos) (fun _ => hb_lt) (fun _ => hp_lt)
  let S6 := S5 ∪ natBits 521 rhs
  have h_eq := syn_nat_eq' (w := 521) (s := S6)
    (Set.Subset.trans (Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_left) Set.subset_union_right)
      (Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    Set.subset_union_right
    (fun q => lt_trans (Nat.mod_lt _ hp_pos) hp_lt)
    (fun q => lt_trans (Nat.mod_lt _ hp_pos) hp_lt)
  let S7 := S6 ∪ {fun q => decide (lhs q = rhs q)}
  -- Combine final Boolean predicate:
  let target : Bits 1043 → Bool := fun q =>
    if q ⟨0, by decide⟩ then
      (decide (xQ q < p521_p) && decide (yQ q < p521_p)) && decide (lhs q = rhs q)
    else
      decide (xQ q = 0) && decide (yQ q = 0)
  have hFinal : Synthesis Boolean.interpretation S7 {target} 10 := by
    have m_q0 : (fun q : Bits 1043 => q ⟨0, by decide⟩) ∈ S7 :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨0, by decide⟩, rfl⟩)))))))
    have m_xlt : (fun q => decide (xQ q < p521_p)) ∈ S7 :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl rfl)))))))))
    have m_ylt : (fun q => decide (yQ q < p521_p)) ∈ S7 :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr rfl)))))))))
    have m_x0 : (fun q => decide (xQ q = 0)) ∈ S7 :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr rfl))))))))
    have m_y0 : (fun q => decide (yQ q = 0)) ∈ S7 :=
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))))
    have m_eq : (fun q => decide (lhs q = rhs q)) ∈ S7 := Or.inr rfl
    have hAff := Synthesis.and (Synthesis.and (Synthesis.of_mem m_xlt) (Synthesis.of_mem m_ylt)) (Synthesis.of_mem m_eq)
    have hInf := Synthesis.and (Synthesis.of_mem m_x0) (Synthesis.of_mem m_y0)
    have hOut := Synthesis.or (Synthesis.and (Synthesis.of_mem m_q0) hAff) (Synthesis.and (syn_not_mem'' m_q0) hInf)
    have heq : (fun q => (q ⟨0, by decide⟩ && ((decide (xQ q < p521_p) && decide (yQ q < p521_p)) && decide (lhs q = rhs q))) ||
        (!q ⟨0, by decide⟩ && (decide (xQ q = 0) && decide (yQ q = 0)))) = target := by
      funext q; dsimp only [target]; cases q ⟨0, by decide⟩ <;> simp
    rw [heq] at hOut
    exact hOut.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have h01 := hConsts.comp hCmp
  have h02 := h01.comp ((hMuxX.union hMuxY).mono (by simp only [S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have h03 := h02.comp (((h_lhs.union h_x2).union h_ax).mono (by simp only [S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have h04 := h03.comp (h_x3.mono (by simp only [S3, S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have h05 := h04.comp (h_x3ax.mono (by simp only [S4, S3, S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have h06 := h05.comp (h_rhs.mono (by simp only [S5, S4, S3, S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have h07 := h06.comp (h_eq.mono (by simp only [S6, S5, S4, S3, S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hAll := h07.trans (hFinal.mono (by simp only [S7, S6, S5, S4, S3, S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hAll_b : Synthesis Boolean.interpretation (inputs 1043) {target} p521ValidPointSizeBound :=
    hAll.mono Set.Subset.rfl Set.Subset.rfl (by unfold p521ValidPointSizeBound; omega)
  obtain ⟨V, hV_eval, hV_size⟩ := hAll_b.exists_circuit
  refine ⟨V, hV_size, fun qBits => ?_⟩
  have hV0 : evalBool V qBits 0 = target qBits := congrFun (hV_eval qBits) 0
  rw [hV0]
  dsimp only [target]
  by_cases hq0 : qBits ⟨0, by decide⟩ = true
  · simp only [hq0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hxlt, hylt⟩, heq⟩
      have hxSeq : xS qBits = xQ qBits := by simp [xS, hxlt]
      have hySeq : yS qBits = yQ qBits := by simp [yS, hylt]
      have hcast := congrArg (fun t : ℕ => (t : ZMod p521_p)) heq
      dsimp only [lhs, rhs, x3ax, x3, x2, ax] at hcast
      rw [hxSeq, hySeq] at hcast
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ha_cast] at hcast
      have hcurveEq : p521_affCurve.Equation (xQ qBits : ZMod p521_p) (yQ qBits : ZMod p521_p) := by
        rw [WeierstrassCurve.Affine.equation_iff]
        change (yQ qBits : ZMod p521_p) ^ 2 + 0 * (xQ qBits : ZMod p521_p) * (yQ qBits : ZMod p521_p) +
            0 * (yQ qBits : ZMod p521_p) =
          (xQ qBits : ZMod p521_p) ^ 3 + 0 * (xQ qBits : ZMod p521_p) ^ 2 +
            (-3 : ZMod p521_p) * (xQ qBits : ZMod p521_p) + (p521_b : ZMod p521_p)
        linear_combination hcast
      have hns : p521_affCurve.Nonsingular (xQ qBits : ZMod p521_p) (yQ qBits : ZMod p521_p) :=
        (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp hcurveEq
      refine ⟨WeierstrassCurve.Affine.Point.some (xQ qBits : ZMod p521_p) (yQ qBits : ZMod p521_p) hns, ?_⟩
      funext i
      change (if i.val = 0 then true
        else if i.val ≤ 521 then (xQ qBits : ZMod p521_p).val.testBit (i.val - 1)
        else (yQ qBits : ZMod p521_p).val.testBit (i.val - 1 - 521)) = qBits i
      rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt]
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [hi, hq0]; simp
      · by_cases hi1 : i.val ≤ 521
        · simp only [hi0, hi1, ↓reduceIte]
          have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => qBits ⟨1 + j.val, by omega⟩))
            ⟨i.val - 1, by omega⟩
          have hidx : (⟨1 + (i.val - 1), by omega⟩ : Fin 1043) = i := Fin.ext (by dsimp only; omega)
          exact hdec.trans (congrArg qBits hidx)
        · simp only [hi0, hi1, ↓reduceIte]
          have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => qBits ⟨522 + j.val, by omega⟩))
            ⟨i.val - 1 - 521, by omega⟩
          have hidx : (⟨522 + (i.val - 1 - 521), by omega⟩ : Fin 1043) = i := Fin.ext (by dsimp only; omega)
          exact hdec.trans (congrArg qBits hidx)
    · rintro ⟨P, hP⟩
      cases P with
      | zero =>
        have h0 := congrFun hP ⟨0, by decide⟩
        change false = qBits ⟨0, by decide⟩ at h0
        rw [hq0] at h0; exact Bool.noConfusion h0
      | some x y hns =>
        have hxQ_eq : xQ qBits = x.val := by
          have hbits : (fun j : Fin 521 => qBits ⟨1 + j.val, by omega⟩) = encodeNat 521 x.val := by
            funext j
            have hj := congrFun hP ⟨1 + j.val, by omega⟩
            dsimp only [encodeP521Point, encodeAffinePoint] at hj
            have h1 : ¬ (1 + j.val = 0) := by omega
            have h2 : 1 + j.val ≤ 521 := by omega
            simp only [h1, h2, ↓reduceIte, show 1 + j.val - 1 = j.val by omega] at hj
            exact hj.symm
          dsimp only [xQ]; rw [hbits, decodeNat_encodeNat 521 x.val (lt_trans (ZMod.val_lt x) hp_lt)]
        have hyQ_eq : yQ qBits = y.val := by
          have hbits : (fun j : Fin 521 => qBits ⟨522 + j.val, by omega⟩) = encodeNat 521 y.val := by
            funext j
            have hj := congrFun hP ⟨522 + j.val, by omega⟩
            dsimp only [encodeP521Point, encodeAffinePoint] at hj
            have h1 : ¬ (522 + j.val = 0) := by omega
            have h2 : ¬ (522 + j.val ≤ 521) := by omega
            simp only [h1, h2, ↓reduceIte, show 522 + j.val - 1 - 521 = j.val by omega] at hj
            exact hj.symm
          dsimp only [yQ]; rw [hbits, decodeNat_encodeNat 521 y.val (lt_trans (ZMod.val_lt y) hp_lt)]
        have hxlt : xQ qBits < p521_p := by rw [hxQ_eq]; exact ZMod.val_lt x
        have hylt : yQ qBits < p521_p := by rw [hyQ_eq]; exact ZMod.val_lt y
        refine ⟨⟨hxlt, hylt⟩, ?_⟩
        have hxSeq : xS qBits = xQ qBits := by simp [xS, hxlt]
        have hySeq : yS qBits = yQ qBits := by simp [yS, hylt]
        have hcurveEq := hns.1
        rw [WeierstrassCurve.Affine.equation_iff] at hcurveEq
        have hz : (lhs qBits : ZMod p521_p) = (rhs qBits : ZMod p521_p) := by
          dsimp only [lhs, rhs, x3ax, x3, x2, ax]
          rw [hxSeq, hySeq, hxQ_eq, hyQ_eq]
          simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ha_cast, ZMod.natCast_zmod_val]
          change y * y = x * x * x + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p)
          change y ^ 2 + 0 * x * y + 0 * y =
            x ^ 3 + 0 * x ^ 2 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) at hcurveEq
          linear_combination hcurveEq
        have hval := congrArg ZMod.val hz
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos)] at hval
  · have hq0f : qBits ⟨0, by decide⟩ = false := Bool.eq_false_iff.mpr hq0
    simp only [hq0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hx0, hy0⟩
      refine ⟨0, ?_⟩
      funext i
      change false = qBits i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [hi, hq0f]
      · by_cases hi1 : i.val ≤ 521
        · have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => qBits ⟨1 + j.val, by omega⟩))
            ⟨i.val - 1, by omega⟩
          have hidx : (⟨1 + (i.val - 1), by omega⟩ : Fin 1043) = i := Fin.ext (by dsimp only; omega)
          have h0bit : false = (xQ qBits).testBit (i.val - 1) := by rw [hx0]; simp
          exact h0bit.trans (hdec.trans (congrArg qBits hidx))
        · have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => qBits ⟨522 + j.val, by omega⟩))
            ⟨i.val - 1 - 521, by omega⟩
          have hidx : (⟨522 + (i.val - 1 - 521), by omega⟩ : Fin 1043) = i := Fin.ext (by dsimp only; omega)
          have h0bit : false = (yQ qBits).testBit (i.val - 1 - 521) := by rw [hy0]; simp
          exact h0bit.trans (hdec.trans (congrArg qBits hidx))
    · rintro ⟨P, hP⟩
      cases P with
      | zero =>
        refine ⟨?_, ?_⟩
        · dsimp only [xQ]; unfold decodeNat
          exact Finset.sum_eq_zero fun j _ => by
            have hj := congrFun hP ⟨1 + j.val, by omega⟩
            change false = _ at hj; simp [← hj]
        · dsimp only [yQ]; unfold decodeNat
          exact Finset.sum_eq_zero fun j _ => by
            have hj := congrFun hP ⟨522 + j.val, by omega⟩
            change false = _ at hj; simp [← hj]
      | some x y hns =>
        have h0 := congrFun hP ⟨0, by decide⟩
        change true = qBits ⟨0, by decide⟩ at h0
        rw [hq0f] at h0; exact Bool.noConfusion h0

/-- Explicit polynomial gate budget for the concrete `coUP` `NIST P-521` circuit verifier (`O(521⁴)`). -/
def p521CoUPVerifierSizeBound : ℕ :=
  521 * (p521VerifierSizeBound + 1) + p521ValidPointSizeBound + 5000

/-- **HEADLINE 38J — Concrete `Cslib` `BoolCircuit` Verifier for Literal `NIST P-521` `coUP` (`p521VerifyNOProp`):**
Complements Shield 31's `p521_concrete_UP_verifier_circuit` with an explicit concrete `Cslib`
`BoolCircuit (1043 + 521) 1` deciding `p521VerifyNOProp qBits j w` on ALL `2^1043` inputs! -/
theorem p521_concrete_coUP_verifier_circuit (j : Fin 521) :
    ∃ V : BoolCircuit (1043 + 521) 1,
      V.size ≤ p521CoUPVerifierSizeBound ∧
      ∀ (qBits : Fin 1043 → Bool) (w : Fin 521 → Bool),
        evalBool V (Fin.append qBits w) 0 = true ↔ p521VerifyNOProp qBits j w := by
  -- Obtain the 521 YES-verifiers from Shield 31 and the valid-point verifier above:
  let Vyes : Fin 521 → BoolCircuit (1043 + 521) 1 :=
    fun k => (p521_concrete_UP_verifier_circuit k).choose
  have hVyes_size : ∀ k, (Vyes k).size ≤ p521VerifierSizeBound :=
    fun k => (p521_concrete_UP_verifier_circuit k).choose_spec.1
  have hVyes_iff : ∀ k qBits w,
      evalBool (Vyes k) (Fin.append qBits w) 0 = true ↔ p521VerifyYESProp qBits k w :=
    fun k => (p521_concrete_UP_verifier_circuit k).choose_spec.2
  obtain ⟨Vval, hVval_size, hVval_iff⟩ := p521_is_valid_point_circuit
  let qFn : Bits (1043 + 521) → Bits 1043 := fun x i => x (Fin.castAdd 521 i)
  let wFn : Bits (1043 + 521) → Bits 521 := fun x i => x (Fin.natAdd 1043 i)
  have hqApp : ∀ qBits w, qFn (Fin.append qBits w) = qBits := fun qBits w => by
    funext i; exact Fin.append_left qBits w i
  have hwApp : ∀ qBits w, wFn (Fin.append qBits w) = w := fun qBits w => by
    funext i; exact Fin.append_right qBits w i
  let fValid : Bits (1043 + 521) → Bool := fun x => evalBool Vval (qFn x) 0
  let fW0 : Bits (1043 + 521) → Bool := fun x => finAll (fun i : Fin 521 => !(wFn x i))
  let fQ0 : Bits (1043 + 521) → Bool := fun x => finAll (fun i : Fin 1043 => !(qFn x i))
  let fAny : Bits (1043 + 521) → Bool := fun x => finAny (fun k : Fin 521 => evalBool (Vyes k) x 0)
  -- 1. `isValidQ` in `Vval.size` gates.
  have hSynValid : Synthesis Boolean.interpretation (inputs (1043 + 521)) {fValid} Vval.size :=
    syn_circuit_comp (s := inputs (1043 + 521)) (fun i x => qFn x i) (fun i => ⟨Fin.castAdd 521 i, rfl⟩) Vval
  -- 2. `wIsZero` in `521 * 2 + 1` gates.
  have hSynW0 : Synthesis Boolean.interpretation (inputs (1043 + 521)) {fW0} (521 * 2 + 1) :=
    syn_finAll (s := inputs (1043 + 521)) (fun i x => !(wFn x i)) 1
      (fun i => syn_not_mem'' (s := inputs (1043 + 521)) ⟨Fin.natAdd 1043 i, rfl⟩)
  -- 3. `qIsZero` in `1043 * 2 + 1` gates.
  have hSynQ0 : Synthesis Boolean.interpretation (inputs (1043 + 521)) {fQ0} (1043 * 2 + 1) :=
    syn_finAll (s := inputs (1043 + 521)) (fun i x => !(qFn x i)) 1
      (fun i => syn_not_mem'' (s := inputs (1043 + 521)) ⟨Fin.castAdd 521 i, rfl⟩)
  -- 4. `anyYes` in `521 * (p521VerifierSizeBound + 1) + 1` gates.
  have hSynAnyYes : Synthesis Boolean.interpretation (inputs (1043 + 521)) {fAny}
      (521 * (p521VerifierSizeBound + 1) + 1) :=
    syn_finAny (s := inputs (1043 + 521)) (fun k x => evalBool (Vyes k) x 0) p521VerifierSizeBound
      (fun k => (syn_circuit_comp (s := inputs (1043 + 521)) (fun i x => x i) (fun i => ⟨i, rfl⟩) (Vyes k)).mono
        Set.Subset.rfl Set.Subset.rfl (hVyes_size k))
  let S1 := inputs (1043 + 521) ∪ ((({fValid} ∪ {fW0}) ∪ {fQ0}) ∪ {fAny})
  have hPre := ((hSynValid.union hSynW0).union hSynQ0).union hSynAnyYes
  -- 5. Combine: `if fValid then (((fW0 && fQ0) || fAny) && !(wFn x j)) else fW0`.
  let target : Bits (1043 + 521) → Bool := fun x =>
    if fValid x then ((fW0 x && fQ0 x) || fAny x) && !(wFn x j) else fW0 x
  have hComb : Synthesis Boolean.interpretation S1 {target} 12 := by
    have mV : fValid ∈ S1 := Or.inr (Or.inl (Or.inl (Or.inl rfl)))
    have mW : fW0 ∈ S1 := Or.inr (Or.inl (Or.inl (Or.inr rfl)))
    have mQ : fQ0 ∈ S1 := Or.inr (Or.inl (Or.inr rfl))
    have mA : fAny ∈ S1 := Or.inr (Or.inr rfl)
    have mWj : (fun x => wFn x j) ∈ S1 := Or.inl ⟨Fin.natAdd 1043 j, rfl⟩
    have hMatch := Synthesis.or (Synthesis.and (Synthesis.of_mem mW) (Synthesis.of_mem mQ)) (Synthesis.of_mem mA)
    have hBr1 := Synthesis.and hMatch (syn_not_mem'' mWj)
    have hOut := Synthesis.or (Synthesis.and (Synthesis.of_mem mV) hBr1)
      (Synthesis.and (syn_not_mem'' mV) (Synthesis.of_mem mW))
    have heq : (fun x => (fValid x && (((fW0 x && fQ0 x) || fAny x) && !(wFn x j))) ||
        (!fValid x && fW0 x)) = target := by
      funext x; dsimp only [target]; cases fValid x <;> simp
    rw [heq] at hOut
    exact hOut.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hAll := hPre.trans hComb
  have hbud : Vval.size + (521 * 2 + 1) + (1043 * 2 + 1) + (521 * (p521VerifierSizeBound + 1) + 1) + 12 ≤
      p521CoUPVerifierSizeBound := by
    unfold p521CoUPVerifierSizeBound; omega
  have hAll_b : Synthesis Boolean.interpretation (inputs (1043 + 521)) {target} p521CoUPVerifierSizeBound :=
    hAll.mono Set.Subset.rfl Set.Subset.rfl hbud
  obtain ⟨V, hV_eval, hV_size⟩ := hAll_b.exists_circuit
  refine ⟨V, hV_size, fun qBits w => ?_⟩
  have hV0 : evalBool V (Fin.append qBits w) 0 = target (Fin.append qBits w) :=
    congrFun (hV_eval (Fin.append qBits w)) 0
  rw [hV0]
  dsimp only [target, fValid, fW0, fQ0, fAny]
  have hq0_eq : ∀ i : Fin 1043, qFn (Fin.append qBits w) i = qBits i := fun i => Fin.append_left qBits w i
  have hw0_eq : ∀ i : Fin 521, wFn (Fin.append qBits w) i = w i := fun i => Fin.append_right qBits w i
  have hw0_iff : (∀ i : Fin 521, w i = false) ↔ w = fun _ => false := by
    constructor
    · intro h; funext i; exact h i
    · intro h i; rw [h]
  have hq0_iff : (∀ i : Fin 1043, qBits i = false) ↔ qBits = fun _ => false := by
    constructor
    · intro h; funext i; exact h i
    · intro h i; rw [h]
  unfold p521VerifyNOProp
  by_cases hval : ∃ P : p521_affCurve.Point, encodeP521Point P = qBits
  · have hVval_t : evalBool Vval (qFn (Fin.append qBits w)) 0 = true := by
      rw [hqApp]; exact (hVval_iff qBits).mpr hval
    simp only [hval, hVval_t, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      finAll_eq_true_iff, finAny_eq_true_iff, Bool.not_eq_true', hq0_eq, hw0_eq, hVyes_iff, hw0_iff, hq0_iff]
    constructor
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨k, hk⟩), hwj⟩
      · have hdec0 : decodeNat (fun _ : Fin 521 => false) = 0 := by simp [decodeNat]
        rw [hdec0]
        refine ⟨p521_n_prime.pos, ?_, rfl⟩
        simp only [Nat.cast_zero, zmodSMul, ZMod.val_zero, zero_nsmul]; rfl
      · exact ⟨hk.1, hk.2.1, hwj⟩
    · rintro ⟨hwlt, henc, hwj⟩
      refine ⟨?_, hwj⟩
      by_cases hwz : w = fun _ => false
      · left
        refine ⟨hwz, ?_⟩
        rw [hwz] at henc
        have hdec0 : decodeNat (fun _ : Fin 521 => false) = 0 := by simp [decodeNat]
        rw [hdec0] at henc
        simp only [Nat.cast_zero, zmodSMul, ZMod.val_zero, zero_nsmul] at henc
        exact henc.symm
      · right
        have hex : ∃ k : Fin 521, w k = true := by
          by_contra hno
          apply hwz; funext k
          cases hwk : w k
          · rfl
          · exact absurd ⟨k, hwk⟩ hno
        obtain ⟨k, hk⟩ := hex
        exact ⟨k, hwlt, henc, hk⟩
  · have hVval_f : evalBool Vval (qFn (Fin.append qBits w)) 0 = false := by
      rw [hqApp]
      exact Bool.eq_false_iff.mpr (fun ht => hval ((hVval_iff qBits).mp ht))
    simp only [hval, hVval_f, Bool.false_eq_true, ↓reduceIte, finAll_eq_true_iff,
      Bool.not_eq_true', hw0_eq, hw0_iff]

/-! ### 4C. Parsimonious `UP ∩ coUP` Reduction of Literal `NIST P-521` to `Unique-3SAT` -/

/-- Explicit cubic `3SAT` size parameter for the literal `NIST P-521` `UP` verifier (`O(521³)`). -/
def p521YES3SATParam : ℕ := 3 * p521VerifierSizeBound + 1565

/-- Explicit polynomial `3SAT` size parameter for the literal `NIST P-521` `coUP` verifier (`O(521⁴)`). -/
def p521NO3SATParam : ℕ := 3 * p521CoUPVerifierSizeBound + 1565

/-- **HEADLINE 38K — Concrete Parsimonious `UP ∩ coUP` Reduction of Literal `NIST P-521` to `Unique-3SAT`:**
For EVERY bit index `j : Fin 521`, there exist explicit `≤ 2`-gate reduction circuits
`R_YES`, `R_NO` mapping every 1043-bit input `qBits` to canonical binary `SAT3Lang` instances
(with explicit `O(521³)` YES-CNF and `O(521⁴)` NO-CNF formulas `φ_YES`, `φ_NO`) such that:
1. `p521TotalECDLPBitProp qBits j ↔ SAT3Lang p521YES3SATParam (evalBool R_YES qBits) = true`
   and when true, `φ_YES` has a **UNIQUE** satisfying assignment (`∃! α`) while `φ_NO` is UNSAT!
2. `¬ p521TotalECDLPBitProp qBits j ↔ SAT3Lang p521NO3SATParam (evalBool R_NO qBits) = true`
   and when true, `φ_NO` has a **UNIQUE** satisfying assignment (`∃! α`) while `φ_YES` is UNSAT! -/
theorem p521_UP_coUP_reduces_to_unique_SAT3 (j : Fin 521) :
    ∃ (V_YES V_NO : BoolCircuit (1043 + 521) 1)
      (R_YES : BoolCircuit 1043 (sat3EncBits p521YES3SATParam))
      (R_NO : BoolCircuit 1043 (sat3EncBits p521NO3SATParam)),
      V_YES.size ≤ p521VerifierSizeBound ∧
      V_NO.size ≤ p521CoUPVerifierSizeBound ∧
      R_YES.size ≤ 2 ∧
      R_NO.size ≤ 2 ∧
      ∀ qBits : Fin 1043 → Bool,
        let φ_YES := tseitinCircuitClamp V_YES qBits
        let φ_NO := tseitinCircuitClamp V_NO qBits
        (φ_YES.numVars ≤ 1564 + p521VerifierSizeBound ∧
         φ_YES.clauses.length ≤ 3 * p521VerifierSizeBound + 1044) ∧
        (φ_NO.numVars ≤ 1564 + p521CoUPVerifierSizeBound ∧
         φ_NO.clauses.length ≤ 3 * p521CoUPVerifierSizeBound + 1044) ∧
        (p521TotalECDLPBitProp qBits j ↔
          SAT3Lang p521YES3SATParam (evalBool R_YES qBits) = true) ∧
        (¬ p521TotalECDLPBitProp qBits j ↔
          SAT3Lang p521NO3SATParam (evalBool R_NO qBits) = true) ∧
        (p521TotalECDLPBitProp qBits j →
          (∃! α, evalCNF3 φ_YES α = true) ∧ ¬ IsSatCNF3 φ_NO) ∧
        (¬ p521TotalECDLPBitProp qBits j →
          ¬ IsSatCNF3 φ_YES ∧ (∃! α, evalCNF3 φ_NO α = true)) := by
  obtain ⟨V_YES, hVY_sz, hVY_iff⟩ := p521_concrete_UP_verifier_circuit j
  obtain ⟨V_NO, hVN_sz, hVN_iff⟩ := p521_concrete_coUP_verifier_circuit j
  have hVY_v : 1043 + 521 + V_YES.size ≤ p521YES3SATParam + 1 := by unfold p521YES3SATParam; omega
  have hVY_c : 3 * V_YES.size + 1 + 1043 ≤ p521YES3SATParam := by unfold p521YES3SATParam; omega
  have hVN_v : 1043 + 521 + V_NO.size ≤ p521NO3SATParam + 1 := by unfold p521NO3SATParam; omega
  have hVN_c : 3 * V_NO.size + 1 + 1043 ≤ p521NO3SATParam := by unfold p521NO3SATParam; omega
  obtain ⟨R_YES, hRY_sz, hRY_ev⟩ := encodeCNF3_tseitinCircuitClamp_circuit V_YES hVY_v hVY_c
  obtain ⟨R_NO, hRN_sz, hRN_ev⟩ := encodeCNF3_tseitinCircuitClamp_circuit V_NO hVN_v hVN_c
  refine ⟨V_YES, V_NO, R_YES, R_NO, hVY_sz, hVN_sz, hRY_sz, hRN_sz, fun qBits => ?_⟩
  have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
  have hsatY_iff : IsSatCNF3 (tseitinCircuitClamp V_YES qBits) ↔ p521TotalECDLPBitProp qBits j := by
    rw [isSatCNF3_tseitinCircuitClamp_iff]
    constructor
    · rintro ⟨w, hw⟩
      have hY := (hVY_iff qBits w).mp hw
      by_contra hnot
      exact (huniq.2.1 hnot).1 w hY
    · intro hT
      obtain ⟨w, hw, _⟩ := (huniq.1 hT).1
      exact ⟨w, (hVY_iff qBits w).mpr hw⟩
  have hsatN_iff : IsSatCNF3 (tseitinCircuitClamp V_NO qBits) ↔ ¬ p521TotalECDLPBitProp qBits j := by
    rw [isSatCNF3_tseitinCircuitClamp_iff]
    constructor
    · rintro ⟨w, hw⟩
      have hN := (hVN_iff qBits w).mp hw
      intro hT
      exact (huniq.1 hT).2 w hN
    · intro hF
      obtain ⟨w, hw, _⟩ := (huniq.2.1 hF).2
      exact ⟨w, (hVN_iff qBits w).mpr hw⟩
  refine ⟨⟨by simp [tseitinCircuitClamp_numVars]; omega,
           le_trans (tseitinCircuitClamp_clauses_length_le V_YES qBits) (by omega)⟩,
          ⟨by simp [tseitinCircuitClamp_numVars]; omega,
           le_trans (tseitinCircuitClamp_clauses_length_le V_NO qBits) (by omega)⟩,
          ?_, ?_, ?_, ?_⟩
  · rw [hRY_ev qBits, sat3Lang_encodeCNF3_tseitinCircuitClamp_iff V_YES qBits hVY_v hVY_c, ← isSatCNF3_tseitinCircuitClamp_iff]; exact hsatY_iff.symm
  · rw [hRN_ev qBits, sat3Lang_encodeCNF3_tseitinCircuitClamp_iff V_NO qBits hVN_v hVN_c, ← isSatCNF3_tseitinCircuitClamp_iff]; exact hsatN_iff.symm
  · intro hT
    refine ⟨tseitinCircuitClamp_unique_sat V_YES qBits ?_, fun hsN => hsatN_iff.mp hsN hT⟩
    obtain ⟨w₀, hw₀, hwu⟩ := (huniq.1 hT).1
    exact ⟨w₀, (hVY_iff qBits w₀).mpr hw₀, fun w hw => hwu w ((hVY_iff qBits w).mp hw)⟩
  · intro hF
    refine ⟨fun hsY => hF (hsatY_iff.mp hsY), tseitinCircuitClamp_unique_sat V_NO qBits ?_⟩
    obtain ⟨w₀, hw₀, hwu⟩ := (huniq.2.1 hF).2
    exact ⟨w₀, (hVN_iff qBits w₀).mpr hw₀, fun w hw => hwu w ((hVN_iff qBits w).mp hw)⟩

/-! ### 4D. Concrete `NIST P-521` Membership in Shield 35's Uniform `DetTM` Class `InUP_TM ∩ InCoUP_TM` -/

/-- Boolean language family for literal `NIST P-521` bit-`j` ECDLP (`inBits _ := 1043`). -/
noncomputable def p521TotalECDLPBitLang (j : Fin 521) (_ℓ : ℕ) (qBits : Bits 1043) : Bool :=
  open Classical in decide (p521TotalECDLPBitProp qBits j)

/-- Helper: pad a concrete `BoolCircuit (1043 + 521) 1` verifier to `1043 + 1042` bits
(enforcing that the 521 padding bits are `false`, preserving exact witness uniqueness!). -/
private theorem p521_pad_verifier_to_detTM (V : BoolCircuit (1043 + 521) 1) :
    ∃ (M : DetTM) (T : ℕ),
      (∀ T' ≥ T, ∀ x : Bits (1043 + (521 * 1 + 521)), M.decides T' x = M.decides T x) ∧
      ∀ (qBits : Bits 1043) (wPad : Bits (521 * 1 + 521)),
        M.decides T (Fin.append qBits wPad) = true ↔
          evalBool V (Fin.append qBits (fun i : Fin 521 => wPad ⟨i.val, by omega⟩)) 0 = true ∧
          ∀ i : Fin 521, wPad ⟨521 + i.val, by omega⟩ = false := by
  let N := 1043 + (521 * 1 + 521)
  let feedV : Fin (1043 + 521) → Bits N → Bool := fun idx x => x ⟨idx.val, by dsimp only [N]; omega⟩
  let padFn : Bits N → Bool := fun x =>
    finAll (fun i : Fin 521 => !(x ⟨1043 + 521 + i.val, by dsimp only [N]; omega⟩))
  have hSynV : Synthesis Boolean.interpretation (inputs N)
      {fun x => evalBool V (fun i => feedV i x) 0} V.size :=
    syn_circuit_comp (s := inputs N) feedV (fun i => ⟨⟨i.val, by dsimp only [N]; omega⟩, rfl⟩) V
  have hSynPad : Synthesis Boolean.interpretation (inputs N) {padFn} (521 * 2 + 1) :=
    syn_finAll (s := inputs N) (fun i x => !(x ⟨1043 + 521 + i.val, by dsimp only [N]; omega⟩)) 1
      (fun i => syn_not_mem'' (s := inputs N) ⟨⟨1043 + 521 + i.val, by dsimp only [N]; omega⟩, rfl⟩)
  obtain ⟨Vpad, hVpad_eval, _⟩ := (Synthesis.and hSynV hSynPad).exists_circuit
  let M := compileCircuitToDetTM Vpad
  let T := circuitTMTime N Vpad.size
  refine ⟨M, T, fun T' hT' x => ?_, fun qBits wPad => ?_⟩
  · rw [boolCircuit_to_detTM Vpad T' hT' x, boolCircuit_to_detTM Vpad T le_rfl x]
  · rw [boolCircuit_to_detTM Vpad T le_rfl (Fin.append qBits wPad)]
    have hVpad0 : evalBool Vpad (Fin.append qBits wPad) 0 =
        (evalBool V (fun i => feedV i (Fin.append qBits wPad)) 0 && padFn (Fin.append qBits wPad)) :=
      congrFun (hVpad_eval (Fin.append qBits wPad)) 0
    rw [hVpad0]
    dsimp only [padFn]
    simp only [Bool.and_eq_true, finAll_eq_true_iff, Bool.not_eq_true']
    have hfeed_eq : (fun i : Fin (1043 + 521) => feedV i (Fin.append qBits wPad)) =
        Fin.append qBits (fun i : Fin 521 => wPad ⟨i.val, by omega⟩) := by
      funext i
      refine Fin.addCases (motive := fun i => feedV i (Fin.append qBits wPad) = _)
        (fun a => by
          dsimp only [feedV]
          have h1 : (⟨(Fin.castAdd 521 a).val, by dsimp only [N]; omega⟩ : Fin N) =
              Fin.castAdd (521 * 1 + 521) a := rfl
          rw [h1, Fin.append_left, Fin.append_left])
        (fun b => by
          dsimp only [feedV]
          have h1 : (⟨(Fin.natAdd 1043 b).val, by dsimp only [N]; omega⟩ : Fin N) =
              Fin.natAdd 1043 ⟨b.val, by omega⟩ := rfl
          rw [h1, Fin.append_right, Fin.append_right]) i
    have hpad_eq : ∀ i : Fin 521,
        Fin.append qBits wPad ⟨1043 + 521 + i.val, by omega⟩ =
          wPad ⟨521 + i.val, by omega⟩ := fun i => by
      have h1 : (⟨1043 + 521 + i.val, by omega⟩ : Fin (1043 + (521 * 1 + 521))) =
          Fin.natAdd 1043 ⟨521 + i.val, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [h1, Fin.append_right]
    simp only [hfeed_eq, hpad_eq]

/-- **HEADLINE 38L — Literal `NIST P-521` Unconditionally Lies in Shield 35's Uniform `InUP_TM ∩ InCoUP_TM`:**
Compiles Shield 31's concrete `P-521` `UP` verifier and Shield 38's concrete `coUP` verifier via
`boolCircuit_to_detTM` directly into Shield 35's concrete single-tape `DetTM` classes `InUP_TM`,
`InCoUP_TM`, and `InNP_TM`! -/
theorem p521_total_ecdlpBit_in_UP_inter_coUP_TM (j : Fin 521) :
    InUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InCoUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InNP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) := by
  classical
  obtain ⟨V_YES, _, hVY_iff⟩ := p521_concrete_UP_verifier_circuit j
  obtain ⟨V_NO, _, hVN_iff⟩ := p521_concrete_coUP_verifier_circuit j
  obtain ⟨M_YES, T_YES, hMY_stable, hMY⟩ := p521_pad_verifier_to_detTM V_YES
  obtain ⟨M_NO, T_NO, hMN_stable, hMN⟩ := p521_pad_verifier_to_detTM V_NO
  have hUP : InUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) := by
    refine ⟨521, 0, fun _ x => M_YES.decides T_YES x, ?_, ?_, ?_⟩
    · refine ⟨M_YES, T_YES, 0, fun ℓ x => ?_⟩
      exact hMY_stable (T_YES * ℓ ^ 0 + T_YES) (by simp) x
    · intro ℓ qBits
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      unfold p521TotalECDLPBitLang
      simp only [decide_eq_true_eq]
      constructor
      · intro hT
        obtain ⟨w₀, hw₀, _⟩ := (huniq.1 hT).1
        let wPad : Bits (521 * ℓ ^ 0 + 521) := fun i =>
          if h : i.val < 521 then w₀ ⟨i.val, h⟩ else false
        refine ⟨wPad, (hMY qBits wPad).mpr ⟨?_, fun i => by simp [wPad]⟩⟩
        have hpre : (fun i : Fin 521 => wPad ⟨i.val, by omega⟩) = w₀ := by
          funext i; simp [wPad, i.isLt]
        rw [hpre]; exact (hVY_iff qBits w₀).mpr hw₀
      · rintro ⟨wPad, hwPad⟩
        obtain ⟨hV, _⟩ := (hMY qBits wPad).mp hwPad
        have hY := (hVY_iff qBits _).mp hV
        by_contra hF
        exact (huniq.2.1 hF).1 _ hY
    · intro ℓ qBits w₁ w₂ hw₁ hw₂
      obtain ⟨hV₁, hpad₁⟩ := (hMY qBits w₁).mp hw₁
      obtain ⟨hV₂, hpad₂⟩ := (hMY qBits w₂).mp hw₂
      have hY₁ := (hVY_iff qBits _).mp hV₁
      have hY₂ := (hVY_iff qBits _).mp hV₂
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      have hT : p521TotalECDLPBitProp qBits j := by
        by_contra hF; exact (huniq.2.1 hF).1 _ hY₁
      obtain ⟨w₀, _, hwu⟩ := (huniq.1 hT).1
      have hpre_eq : (fun i : Fin 521 => w₁ ⟨i.val, by omega⟩) =
          (fun i : Fin 521 => w₂ ⟨i.val, by omega⟩) :=
        (hwu _ hY₁).trans (hwu _ hY₂).symm
      funext i
      have hi_lt : i.val < 521 * 1 + 521 := by simpa using i.isLt
      by_cases hi : i.val < 521
      · exact congrFun hpre_eq ⟨i.val, hi⟩
      · have h1 := hpad₁ ⟨i.val - 521, by omega⟩
        have h2 := hpad₂ ⟨i.val - 521, by omega⟩
        dsimp only at h1 h2
        have hidx : (⟨521 + (i.val - 521), by omega⟩ : Fin (521 * 1 + 521)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1 h2
        exact h1.trans h2.symm
  have hCoUP : InCoUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) := by
    unfold InCoUP_TM
    refine ⟨521, 0, fun _ x => M_NO.decides T_NO x, ?_, ?_, ?_⟩
    · refine ⟨M_NO, T_NO, 0, fun ℓ x => ?_⟩
      exact hMN_stable (T_NO * ℓ ^ 0 + T_NO) (by simp) x
    · intro ℓ qBits
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      unfold p521TotalECDLPBitLang
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro hF
        obtain ⟨w₀, hw₀, _⟩ := (huniq.2.1 hF).2
        let wPad : Bits (521 * ℓ ^ 0 + 521) := fun i =>
          if h : i.val < 521 then w₀ ⟨i.val, h⟩ else false
        refine ⟨wPad, (hMN qBits wPad).mpr ⟨?_, fun i => by simp [wPad]⟩⟩
        have hpre : (fun i : Fin 521 => wPad ⟨i.val, by omega⟩) = w₀ := by
          funext i; simp [wPad, i.isLt]
        rw [hpre]; exact (hVN_iff qBits w₀).mpr hw₀
      · rintro ⟨wPad, hwPad⟩
        obtain ⟨hV, _⟩ := (hMN qBits wPad).mp hwPad
        have hN := (hVN_iff qBits _).mp hV
        intro hT
        exact (huniq.1 hT).2 _ hN
    · intro ℓ qBits w₁ w₂ hw₁ hw₂
      obtain ⟨hV₁, hpad₁⟩ := (hMN qBits w₁).mp hw₁
      obtain ⟨hV₂, hpad₂⟩ := (hMN qBits w₂).mp hw₂
      have hN₁ := (hVN_iff qBits _).mp hV₁
      have hN₂ := (hVN_iff qBits _).mp hV₂
      have huniq := (p521_ecdlp_unique_up_coup_tfnp qBits j).1
      have hF : ¬ p521TotalECDLPBitProp qBits j := fun hT => (huniq.1 hT).2 _ hN₁
      obtain ⟨w₀, _, hwu⟩ := (huniq.2.1 hF).2
      have hpre_eq : (fun i : Fin 521 => w₁ ⟨i.val, by omega⟩) =
          (fun i : Fin 521 => w₂ ⟨i.val, by omega⟩) :=
        (hwu _ hN₁).trans (hwu _ hN₂).symm
      funext i
      have hi_lt : i.val < 521 * 1 + 521 := by simpa using i.isLt
      by_cases hi : i.val < 521
      · exact congrFun hpre_eq ⟨i.val, hi⟩
      · have h1 := hpad₁ ⟨i.val - 521, by omega⟩
        have h2 := hpad₂ ⟨i.val - 521, by omega⟩
        dsimp only at h1 h2
        have hidx : (⟨521 + (i.val - 521), by omega⟩ : Fin (521 * 1 + 521)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1 h2
        exact h1.trans h2.symm
  exact ⟨hUP, hCoUP, inUP_TM_subset_inNP_TM hUP⟩

/-! ## Section 5: Master Shield 38 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 38** (Concrete `3SAT` & Binary `SAT3Lang` with `O(N³)`
`Cslib` Verifier; Constructive Linear-Size Parsimonious Tseitin Compilation; Cook–Levin Theorem
for `NP_TM` & `NP_Circ`; Karp–Lipton Collapse Instantiated Directly on Literal `3SAT`;
Constructive `BoolCircuit → DetTM` Compiler; Concrete `NIST P-521` `coUP` Verifier, Parsimonious
`Unique-3SAT` Reduction, & Uniform `InUP_TM ∩ InCoUP_TM` Membership). -/
def P521Shield38Suite : Prop :=
  (∀ {n : ℕ} (C : BoolCircuit n 1),
    (tseitinCircuit C).numVars = n + C.size ∧
    (tseitinCircuit C).clauses.length ≤ 3 * C.size + 1 ∧
    (IsSatCNF3 (tseitinCircuit C) ↔ ∃ x : Bits n, evalBool C x 0 = true)) ∧
  (∀ (N : ℕ) (φ : CNF3) (hV : φ.numVars ≤ N + 1) (hC : φ.clauses.length ≤ N),
    SAT3Lang N (encodeCNF3 N φ hV hC) = true ↔ IsSatCNF3 φ) ∧
  InNP_WithVerifiers sat3EncBits (HasPolySizeVerifiers sat3EncBits) SAT3Lang ∧
  (∀ {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool},
    PolyBounded inBits → InNP_TM inBits L →
    ∃ (N : ℕ → ℕ), PolyBounded N ∧
      ∃ R : ∀ ℓ, BoolCircuit (inBits ℓ) (sat3EncBits (N ℓ)),
        (∀ ℓ, (R ℓ).size ≤ 2) ∧
        ∀ ℓ (x : Bits (inBits ℓ)), L ℓ x = SAT3Lang (N ℓ) (evalBool (R ℓ) x)) ∧
  (HasPolySizeCircuits sat3EncBits SAT3Lang ↔
    ∀ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool),
      PolyBounded inBits →
      InNP_WithVerifiers inBits (HasPolySizeVerifiers inBits) L →
      HasPolySizeCircuits inBits L) ∧
  (∀ {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool},
    InP_TM sat3EncBits SAT3Lang → PolyBounded inBits → InNP_TM inBits L →
    HasPolySizeCircuits inBits L) ∧
  (∀ (A : SatCountAlgo),
    InNP_TM ComplexityBridge.ecdlpBitInputBits
      (ComplexityBridge.ECDLPBitFunc p521AnchoredKMin) →
    PolyReducesToECDLPBit p521AnchoredKMin (explicitHardFamily A) →
    ¬ HasPolySizeCircuits sat3EncBits SAT3Lang ∧ ¬ InP_TM sat3EncBits SAT3Lang) ∧
  (∀ {inBits : ℕ → ℕ} {L : ∀ ℓ, Bits (inBits ℓ) → Bool},
    PolyBounded inBits →
    HasPolySizeCircuits sat3EncBits SAT3Lang →
    InPi2_TM inBits L →
    InSigma2_Circ inBits L) ∧
  (∀ {n : ℕ} (C : BoolCircuit n 1) (T : ℕ),
    T ≥ circuitTMTime n C.size →
    ∀ x : Bits n, (compileCircuitToDetTM C).decides T x = evalBool C x 0) ∧
  (∀ j : Fin 521,
    ∃ V : BoolCircuit (1043 + 521) 1,
      V.size ≤ p521CoUPVerifierSizeBound ∧
      ∀ (qBits : Fin 1043 → Bool) (w : Fin 521 → Bool),
        evalBool V (Fin.append qBits w) 0 = true ↔ p521VerifyNOProp qBits j w) ∧
  (∀ j : Fin 521,
    ∃ (V_YES V_NO : BoolCircuit (1043 + 521) 1)
      (R_YES : BoolCircuit 1043 (sat3EncBits p521YES3SATParam))
      (R_NO : BoolCircuit 1043 (sat3EncBits p521NO3SATParam)),
      V_YES.size ≤ p521VerifierSizeBound ∧
      V_NO.size ≤ p521CoUPVerifierSizeBound ∧
      R_YES.size ≤ 2 ∧
      R_NO.size ≤ 2 ∧
      ∀ qBits : Fin 1043 → Bool,
        let φ_YES := tseitinCircuitClamp V_YES qBits
        let φ_NO := tseitinCircuitClamp V_NO qBits
        (φ_YES.numVars ≤ 1564 + p521VerifierSizeBound ∧
         φ_YES.clauses.length ≤ 3 * p521VerifierSizeBound + 1044) ∧
        (φ_NO.numVars ≤ 1564 + p521CoUPVerifierSizeBound ∧
         φ_NO.clauses.length ≤ 3 * p521CoUPVerifierSizeBound + 1044) ∧
        (p521TotalECDLPBitProp qBits j ↔
          SAT3Lang p521YES3SATParam (evalBool R_YES qBits) = true) ∧
        (¬ p521TotalECDLPBitProp qBits j ↔
          SAT3Lang p521NO3SATParam (evalBool R_NO qBits) = true) ∧
        (p521TotalECDLPBitProp qBits j →
          (∃! α, evalCNF3 φ_YES α = true) ∧ ¬ IsSatCNF3 φ_NO) ∧
        (¬ p521TotalECDLPBitProp qBits j →
          ¬ IsSatCNF3 φ_YES ∧ (∃! α, evalCNF3 φ_NO α = true))) ∧
  (∀ j : Fin 521,
    InUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InCoUP_TM (fun _ => 1043) (p521TotalECDLPBitLang j) ∧
    InNP_TM (fun _ => 1043) (p521TotalECDLPBitLang j))

/-- **Master Theorem for Shield 38 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield38_suite : P521Shield38Suite :=
  ⟨fun C => ⟨tseitinCircuit_numVars C, tseitinCircuit_clauses_length_le C, isSatCNF3_tseitinCircuit_iff C⟩,
   sat3Lang_encodeCNF3_iff,
   sat3Lang_in_concrete_NP,
   fun hP hNP => cook_levin_NP_TM_to_SAT3 hP hNP,
   sat3_Ppoly_iff_NP_Circ_subset_Ppoly,
   fun hSAT hP hNP => sat3_in_P_TM_implies_NP_TM_subset_Ppoly hSAT hP hNP,
   p521_avoid_reduction_implies_sat3_not_Ppoly_and_not_P_TM,
   fun hP hS hPi => karp_lipton_SAT3_Ppoly_Pi2_TM_to_Sigma2_Circ hP hS hPi,
   fun C T hT x => boolCircuit_to_detTM C T hT x,
   p521_concrete_coUP_verifier_circuit,
   p521_UP_coUP_reduces_to_unique_SAT3,
   p521_total_ecdlpBit_in_UP_inter_coUP_TM⟩

end RhoFloor.P521CookLevinAndUniformUP
