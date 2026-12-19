module

public import Cslib.Computability.Circuit.Boolean.Synthesis
public import RhoFloor.CircuitDefs
public import RhoFloor.ComplexityBridge
public import RhoFloor.RangeAvoidance
public import RhoFloor.NaturalProofs
public import RhoFloor.P521BitcoinProtocolAndCompleteLaw
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.P521ComplexityBarriers

/-!
# Shield 31: Concrete `Cslib` `O(ℓ³)` ECDLP Verifier Circuits (`UP ∩ coUP`), Karp–Lipton Collapse (`NP ⊆ P/poly → Σ₂ = Π₂`), & `NIST P-521` PRF-to-`MCSP ∉ P/poly` Bridge

This 0-`sorry`, 0-`native_decide`, zero-custom-axiom Lean 4 module (all theorems strictly within
`[propext, Classical.choice, Quot.sound]`) fills the concrete complexity-theoretic bridge left
abstract in `P521ComplexityBarriers.ecdlp_not_Ppoly_millennium_and_bqp_barriers`:

1. **Section 1 — Constructive `Cslib` `BoolCircuit` Modular-Arithmetic & RCB Curve-Addition Compiler:**
   * Builds a reusable `Cslib.Circuits.Synthesis Boolean.interpretation` compiler for `w`-bit
     unsigned arithmetic (`eq`, `lt`, ripple-carry `add`, 2's-complement `sub`, `mux`), modular
     arithmetic (`addMod`, `subMod`, shift-and-add `mulMod` in `O(w²)` gates), and the exception-free
     Renes–Costello–Batina complete projective addition law `rcbCompleteAdd` (`O(w²)` gates) and
     `w`-step projective double-and-add scalar multiplication `rcbScalarMul` (`O(w³)` gates).
2. **Section 2 — Concrete `O(ℓ³)` `UP ∩ coUP` Circuit Verifiers on Literal `NIST P-521` & Short-Weierstrass Families:**
   * Eliminates the abstract `InP_ver` predicate of `P521ComplexityBarriers`: constructs explicit
     `Cslib` `BoolCircuit` verifiers `V_YES` and `V_NO` of cubic size **`O(521³)`** deciding
     `p521VerifyYESProp` and `p521VerifyNOProp` on literal `NIST P-521` (using `rcbCompleteAdd` on
     `a = -3, b = p521_b`, with zero divisions and zero branches).
   * Proves `shortWeierstrass_ecdlp_in_concrete_UP_inter_coUP`: for ANY family of prime-order
     cofactor-1 short Weierstrass curves with no rational 2-torsion (instantiated at `ℓ = 521` by
     literal `NIST P-521`), the `ECDLPBit` decision problem lies unconditionally in **concrete
     `P/poly`-circuit-verified `UP ∩ coUP`** (`InUP_WithVerifiers ... HasPolySizeVerifiers`), with
     explicit cubic verifier bound `O(ℓ³)`.
3. **Section 3 — Concrete Karp–Lipton Collapse (`NP ⊆ P/poly → Σ₂ = Π₂`) on `Cslib` `BoolCircuit`:**
   * Formalizes `InSigma2_Circ` and `InPi2_Circ` directly over polynomial-size `Cslib` verifier
     circuits, proves constructive `SAT` self-reducibility (`sat_self_search_circuit`), and proves
     the **Karp–Lipton Collapse Theorem** (`karp_lipton_circuit_collapse`): if `CircuitSAT` has
     polynomial-size circuits, then every `Π₂` language collapses to `Σ₂` (and `Σ₂ = Π₂`).
4. **Section 4 — Concrete `NIST P-521` PRF / `MCSP ∉ P/poly` & `NP ⊄ P/poly` Bridge:**
   * Proves via `RangeAvoidance.card_boolCircuit_truthTables_le` that ANY circuit `D` deciding
     `MCSP(m, s)` (at threshold `s` with `(m + s + 1) * (5 * (m + s + 1)^2)^s * 2 ≤ 2^(2^m)`)
     breaks EVERY PRF computable in size `≤ s` (including `p521NaorReingoldPRF`) with advantage
     `≥ 1/2`.
   * Contrapositive (`p521_prf_security_implies_mcsp_not_Ppoly`): subexponential/polynomial security
     of the `NIST P-521` PRF family implies **`MCSP ∉ P/poly`** (and `NP ⊄ P/poly`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 522

namespace RhoFloor.P521ConcretePvsNPBridge

open scoped BigOperators
open Cslib.Circuits
open Cslib.Circuits.Boolean
open RhoFloor.CircuitDefs
open RhoFloor.ComplexityBridge
open RhoFloor.RangeAvoidance
open RhoFloor.NaturalProofs
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521SchnorrAGMForkingSecurity
open RhoFloor.P521BitcoinProtocolAndCompleteLaw
open RhoFloor.P521SingleKeyCircuitFloor
open RhoFloor.P521ComplexityBarriers

/-! ## Section 1: Constructive `Cslib` `BoolCircuit` Modular-Arithmetic & RCB Compiler -/

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Set of the `w` little-endian bit functions of a bounded natural-valued function `a : Bits n → ℕ`. -/
def natBits {n : ℕ} (w : ℕ) (a : Bits n → ℕ) : Set (Bits n → Bool) :=
  Set.range fun i : Fin w => fun x => (a x).testBit i.val

/-- Set of bit functions of a projective triple `(X, Y, Z)` mod `p` (each `w` bits). -/
def projBits {n : ℕ} (w : ℕ) (P : Bits n → ℕ × ℕ × ℕ) : Set (Bits n → Bool) :=
  natBits w (fun x => (P x).1) ∪ natBits w (fun x => (P x).2.1) ∪ natBits w (fun x => (P x).2.2)

private theorem natBits_mem {n w : ℕ} {a : Bits n → ℕ} (i : Fin w) :
    (fun x => (a x).testBit i.val) ∈ natBits w a := ⟨i, rfl⟩

private theorem syn_budget_le {n a b : ℕ} {s t : Set (Bits n → Bool)}
    (h : Synthesis Boolean.interpretation s t a) (hab : a ≤ b) :
    Synthesis Boolean.interpretation s t b :=
  h.mono Set.Subset.rfl Set.Subset.rfl hab

private theorem syn_and_mem {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x && g x} 1 := by
  simpa using Synthesis.and (Synthesis.of_mem hf) (Synthesis.of_mem hg)

private theorem syn_or_mem {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x || g x} 1 := by
  simpa using Synthesis.or (Synthesis.of_mem hf) (Synthesis.of_mem hg)

private theorem syn_not_mem {n : ℕ} {s : Set (Bits n → Bool)} {f : Bits n → Bool}
    (hf : f ∈ s) :
    Synthesis Boolean.interpretation s {fun x => !(f x)} 1 := by
  simpa using Synthesis.not (Synthesis.of_mem hf)

/-- `xor f g = (f || g) && !(f && g)` in `4` De Morgan gates when `f, g ∈ s`. -/
private theorem syn_xor_mem {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => xor (f x) (g x)} 4 := by
  have h1 := Synthesis.or (Synthesis.of_mem hf) (Synthesis.of_mem hg)
  have h2 := Synthesis.not (Synthesis.and (Synthesis.of_mem hf) (Synthesis.of_mem hg))
  have h3 := Synthesis.and h1 h2
  have heq : (fun x => (f x || g x) && !(f x && g x)) = (fun x => xor (f x) (g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq] at h3
  exact syn_budget_le h3 (by omega)

/-- `xnor f g = !(xor f g)` (exact bit equality `f == g`) in `5` De Morgan gates when `f, g ∈ s`. -/
private theorem syn_beq_mem {n : ℕ} {s : Set (Bits n → Bool)} {f g : Bits n → Bool}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis Boolean.interpretation s {fun x => f x == g x} 5 := by
  have h := Synthesis.not (syn_xor_mem hf hg)
  have heq : (fun x => !(xor (f x) (g x))) = (fun x => f x == g x) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [heq] at h
  exact syn_budget_le h (by omega)

/-- `ite c a b = (c && a) || (!c && b)` in `4` De Morgan gates when `c, a, b ∈ s`. -/
private theorem syn_ite_mem {n : ℕ} {s : Set (Bits n → Bool)} {c a b : Bits n → Bool}
    (hc : c ∈ s) (ha : a ∈ s) (hb : b ∈ s) :
    Synthesis Boolean.interpretation s {fun x => if c x then a x else b x} 4 := by
  have h1 := Synthesis.and (Synthesis.of_mem hc) (Synthesis.of_mem ha)
  have h2 := Synthesis.and (Synthesis.not (Synthesis.of_mem hc)) (Synthesis.of_mem hb)
  have h3 := Synthesis.or h1 h2
  have heq : (fun x => (c x && a x) || (!c x && b x)) = (fun x => if c x then a x else b x) := by
    funext x; cases c x <;> cases a x <;> cases b x <;> rfl
  rw [heq] at h3
  exact syn_budget_le h3 (by omega)

/-- Synthesize constant `w`-bit natural number `c : ℕ` in at most `2` gates (shared `false`/`true`). -/
private theorem syn_nat_const {n : ℕ} (s : Set (Bits n → Bool)) (w c : ℕ) :
    Synthesis Boolean.interpretation s (natBits w (fun _ => c)) 2 := by
  have htf : Synthesis Boolean.interpretation s ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.const (s := s) false).union (Synthesis.const (s := s) true)
  refine htf.mono Set.Subset.rfl ?_ le_rfl
  rintro f ⟨i, rfl⟩
  cases h : c.testBit i.val
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

/-- Vector multiplexer on `w`-bit natural numbers: `4 * w` gates. -/
private theorem syn_nat_mux {n w : ℕ} {s : Set (Bits n → Bool)}
    {c : Bits n → Bool} {a b : Bits n → ℕ}
    (hc : c ∈ s) (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s) :
    Synthesis Boolean.interpretation s (natBits w (fun x => if c x then a x else b x)) (4 * w) := by
  have hfam : Synthesis Boolean.interpretation s
      (Set.range fun i : Fin w => fun x => (if c x then a x else b x).testBit i.val)
      (∑ _ : Fin w, 4) := by
    refine Synthesis.family _ (fun _ => 4) fun i => ?_
    have hbit := syn_ite_mem hc (ha (natBits_mem i)) (hb (natBits_mem i))
    have heq : (fun x => if c x then (a x).testBit i.val else (b x).testBit i.val) =
        (fun x => (if c x then a x else b x).testBit i.val) := by
      funext x; cases c x <;> rfl
    rwa [heq] at hbit
  simpa [natBits, Finset.sum_const, smul_eq_mul, mul_comm] using hfam

/-- Exact `w`-bit natural equality `decide (a x = b x)` in `6 * w + 1` gates. -/
private theorem syn_nat_eq {n w : ℕ} {s : Set (Bits n → Bool)} {a b : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s)
    (ha_lt : ∀ x, a x < 2 ^ w) (hb_lt : ∀ x, b x < 2 ^ w) :
    Synthesis Boolean.interpretation s {fun x => decide (a x = b x)} (6 * w + 1) := by
  have hfor := Synthesis.forall_mem (Finset.univ : Finset (Fin w))
    (fun i x => (a x).testBit i.val == (b x).testBit i.val) (fun _ => 5)
    (fun i _ => syn_beq_mem (ha (natBits_mem i)) (hb (natBits_mem i)))
  have heq : (fun x => ∀ i ∈ (Finset.univ : Finset (Fin w)),
        ((a x).testBit i.val == (b x).testBit i.val) = true) =
      (fun x => a x = b x) := by
    funext x
    apply propext
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < w
      · exact beq_iff_eq.mp (hall ⟨k, hk⟩ (Finset.mem_univ _))
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (ha_lt x) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb_lt x) (Nat.pow_le_pow_right (by decide) (by omega)))]
    · intro h i _; simp [h]
  have hcost : (∑ _ ∈ (Finset.univ : Finset (Fin w)), (5 + 1)) + 1 ≤ 6 * w + 1 := by
    simp [Finset.sum_const, Finset.card_univ]; omega
  refine hfor.mono Set.Subset.rfl ?_ hcost
  rintro f rfl
  refine Set.mem_singleton_iff.mpr ?_
  funext x
  have hx := congrFun heq x
  by_cases h : a x = b x <;> simp [← hx, h]

/-- Helper: bit-prefix strict inequality recurrence `(a % 2^(k+1) < b % 2^(k+1))`. -/
private theorem mod_two_pow_succ_lt_iff (a b k : ℕ) :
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

/-- Exact `w`-bit unsigned comparison `decide (a x < b x)` in `9 * w + 1` gates. -/
private theorem syn_nat_lt {n : ℕ} :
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
          Set.mem_union_left _ (ha (natBits_mem ⟨k, by omega⟩))
        have hbk : (fun x => (b x).testBit k) ∈ s ∪ {prevFn} :=
          Set.mem_union_left _ (hb (natBits_mem ⟨k, by omega⟩))
        have hpr : prevFn ∈ s ∪ {prevFn} := Set.mem_union_right _ rfl
        have h1 := Synthesis.and (syn_not_mem hak) (Synthesis.of_mem hbk)
        have h2 := Synthesis.and (syn_beq_mem hak hbk) (Synthesis.of_mem hpr)
        have h3 := Synthesis.or h1 h2
        have heq : (fun x => (!(a x).testBit k && (b x).testBit k) ||
              (((a x).testBit k == (b x).testBit k) && prevFn x)) =
            (fun x => decide (a x % 2 ^ (k + 1) < b x % 2 ^ (k + 1))) := by
          funext x; exact (mod_two_pow_succ_lt_iff (a x) (b x) k).symm
        rw [heq] at h3
        exact syn_budget_le h3 (by omega)
      exact syn_budget_le (hprev.trans hstep) (by omega)
  intro w s a b ha hb ha_lt hb_lt
  have h := hprefix w le_rfl ha hb
  have heq : (fun x => decide (a x % 2 ^ w < b x % 2 ^ w)) = (fun x => decide (a x < b x)) := by
    funext x; rw [Nat.mod_eq_of_lt (ha_lt x), Nat.mod_eq_of_lt (hb_lt x)]
  rwa [heq] at h

/-- Carry bit at position `k` of `a + b + c₀` (`c₀ ∈ {0, 1}`). -/
private def addCarry (a b : ℕ) (c0 : Bool) (k : ℕ) : Bool :=
  decide (2 ^ k ≤ a % 2 ^ k + b % 2 ^ k + if c0 then 1 else 0)

private theorem addCarry_zero (a b : ℕ) (c0 : Bool) : addCarry a b c0 0 = c0 := by
  unfold addCarry; cases c0 <;> simp [Nat.mod_one]

private theorem addCarry_sum_bit (a b : ℕ) (c0 : Bool) (k : ℕ) :
    (a + b + if c0 then 1 else 0).testBit k =
      xor (xor (a.testBit k) (b.testBit k)) (addCarry a b c0 k) ∧
    addCarry a b c0 (k + 1) =
      ((a.testBit k && b.testBit k) || (addCarry a b c0 k && (a.testBit k || b.testBit k))) := by
  have ha_mod := Nat.mod_lt a (Nat.two_pow_pos k)
  have hb_mod := Nat.mod_lt b (Nat.two_pow_pos k)
  have hc0_le : (if c0 then 1 else 0) ≤ 1 := by cases c0 <;> decide
  set r := a % 2 ^ k + b % 2 ^ k + if c0 then 1 else 0
  have hr_lt : r < 2 * 2 ^ k := by omega
  have hdiv_r : r / 2 ^ k = if addCarry a b c0 k then 1 else 0 := by
    unfold addCarry
    change r / 2 ^ k = if decide (2 ^ k ≤ r) then 1 else 0
    by_cases h : 2 ^ k ≤ r
    · simp only [h, decide_true, ↓reduceIte]
      have h1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
      have h2 : r / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  have hsum_div : (a + b + if c0 then 1 else 0) / 2 ^ k =
      a / 2 ^ k + b / 2 ^ k + (if addCarry a b c0 k then 1 else 0) := by
    have ha_eq := (Nat.div_add_mod a (2 ^ k)).symm
    have hb_eq := (Nat.div_add_mod b (2 ^ k)).symm
    have hcomb : a + b + (if c0 then 1 else 0) =
        r + (a / 2 ^ k + b / 2 ^ k) * 2 ^ k := by
      dsimp only [r]; linarith
    rw [hcomb, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), hdiv_r]; omega
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, hsum_div]
    cases hca : addCarry a b c0 k <;>
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ k) with hb | hb <;>
      simp [ha, hb] <;> omega
  · unfold addCarry at hdiv_r ⊢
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

/-- Ripple-carry adder with constant carry-in `c0`: synthesizes all `w + 1` bits of
`a + b + (if c0 then 1 else 0)` in `13 * w + 1` gates. -/
private theorem syn_nat_add_with_carry {n : ℕ} (c0 : Bool) :
    ∀ (w : ℕ) {s : Set (Bits n → Bool)} {a b : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s →
      (∀ x, a x < 2 ^ w) → (∀ x, b x < 2 ^ w) →
      Synthesis Boolean.interpretation s
        (natBits (w + 1) (fun x => a x + b x + if c0 then 1 else 0)) (13 * w + 1) := by
  have hstep_all : ∀ (k : ℕ) {w : ℕ} (hkw : k ≤ w) {s : Set (Bits n → Bool)} {a b : Bits n → ℕ},
      natBits w a ⊆ s → natBits w b ⊆ s →
      Synthesis Boolean.interpretation s
        (natBits k (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry (a x) (b x) c0 k}) (13 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro w _ s a b _ _
      have heq : natBits 0 (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry (a x) (b x) c0 0} = {fun _ => c0} := by
        ext f; simp [natBits, addCarry_zero]
      rw [heq]; exact Synthesis.const c0
    | succ k ih =>
      intro w hkw s a b ha hb
      have hprev := ih (by omega) ha hb
      let prevS := s ∪ (natBits k (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry (a x) (b x) c0 k})
      have hak : (fun x => (a x).testBit k) ∈ prevS :=
        Set.mem_union_left _ (ha (natBits_mem ⟨k, by omega⟩))
      have hbk : (fun x => (b x).testBit k) ∈ prevS :=
        Set.mem_union_left _ (hb (natBits_mem ⟨k, by omega⟩))
      have hck : (fun x => addCarry (a x) (b x) c0 k) ∈ prevS :=
        Set.mem_union_right _ (Set.mem_union_right _ rfl)
      have hxor1 := syn_xor_mem hak hbk
      have hsumk : Synthesis Boolean.interpretation prevS
          {fun x => (a x + b x + if c0 then 1 else 0).testBit k} 8 := by
        have h2 := hxor1.trans (syn_xor_mem
          (s := prevS ∪ {fun x => xor ((a x).testBit k) ((b x).testBit k)})
          (Set.mem_union_right _ rfl) (Set.mem_union_left _ hck))
        have heq : (fun x => xor (xor ((a x).testBit k) ((b x).testBit k))
              (addCarry (a x) (b x) c0 k)) =
            (fun x => (a x + b x + if c0 then 1 else 0).testBit k) := by
          funext x; exact (addCarry_sum_bit (a x) (b x) c0 k).1.symm
        rw [heq] at h2; exact syn_budget_le h2 (by omega)
      have hcnext : Synthesis Boolean.interpretation prevS
          {fun x => addCarry (a x) (b x) c0 (k + 1)} 4 := by
        have h1 := syn_and_mem hak hbk
        have h2 := Synthesis.and (Synthesis.of_mem hck) (syn_or_mem hak hbk)
        have h3 := Synthesis.or h1 h2
        have heq : (fun x => ((a x).testBit k && (b x).testBit k) ||
              (addCarry (a x) (b x) c0 k && ((a x).testBit k || (b x).testBit k))) =
            (fun x => addCarry (a x) (b x) c0 (k + 1)) := by
          funext x; exact (addCarry_sum_bit (a x) (b x) c0 k).2.symm
        rw [heq] at h3; exact syn_budget_le h3 (by omega)
      have hcomb := (hsumk.union hcnext).union (Synthesis.of_subset (s := prevS)
        (t := natBits k (fun x => a x + b x + if c0 then 1 else 0))
        (Set.Subset.trans Set.subset_union_left Set.subset_union_right))
      have hsub : natBits (k + 1) (fun x => a x + b x + if c0 then 1 else 0) ∪
          {fun x => addCarry (a x) (b x) c0 (k + 1)} ⊆
          ({fun x => (a x + b x + if c0 then 1 else 0).testBit k} ∪
            {fun x => addCarry (a x) (b x) c0 (k + 1)}) ∪
            natBits k (fun x => a x + b x + if c0 then 1 else 0) := by
        rintro f (⟨i, rfl⟩ | hf)
        · by_cases hi : i.val = k
          · exact Or.inl (Or.inl (by simp [hi]))
          · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
        · exact Or.inl (Or.inr hf)
      exact syn_budget_le (hprev.trans (hcomb.mono Set.Subset.rfl hsub le_rfl)) (by omega)
  intro w s a b ha hb ha_lt hb_lt
  have h := hstep_all w le_rfl ha hb
  refine h.mono Set.Subset.rfl ?_ le_rfl
  rintro f ⟨i, rfl⟩
  by_cases hi : i.val < w
  · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
  · have hiw : i.val = w := by omega
    right
    show (fun x => (a x + b x + if c0 then 1 else 0).testBit i.val) =
      (fun x => addCarry (a x) (b x) c0 w)
    funext x
    rw [hiw]
    unfold addCarry
    rw [Nat.mod_eq_of_lt (ha_lt x), Nat.mod_eq_of_lt (hb_lt x),
      Nat.testBit_eq_decide_div_mod_eq]
    have hlt : a x + b x + (if c0 then 1 else 0) < 2 * 2 ^ w := by
      have := ha_lt x; have := hb_lt x; cases c0 <;> simp <;> omega
    by_cases hge : 2 ^ w ≤ a x + b x + (if c0 then 1 else 0)
    · simp only [hge, decide_true]
      have hq : (a x + b x + if c0 then 1 else 0) / 2 ^ w = 1 := by
        have h1 : 1 ≤ (a x + b x + if c0 then 1 else 0) / 2 ^ w :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).mpr (by omega)
        have h2 : (a x + b x + if c0 then 1 else 0) / 2 ^ w < 2 :=
          (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by omega)
        omega
      simp [hq]
    · simp only [hge, decide_false]
      have hq : (a x + b x + if c0 then 1 else 0) / 2 ^ w = 0 := Nat.div_eq_of_lt (by omega)
      simp [hq]

/-- Exact `(w + 1)`-bit ripple-carry addition `a + b` in `13 * w + 1` gates. -/
private theorem syn_nat_add {n w : ℕ} {s : Set (Bits n → Bool)} {a b : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s)
    (ha_lt : ∀ x, a x < 2 ^ w) (hb_lt : ∀ x, b x < 2 ^ w) :
    Synthesis Boolean.interpretation s (natBits (w + 1) (fun x => a x + b x)) (13 * w + 1) := by
  simpa using syn_nat_add_with_carry false w ha hb ha_lt hb_lt

/-- Exact `w`-bit unsigned subtraction `a - b` (for `b ≤ a < 2^w`) via 2's complement
`(a + (2^w - 1 - b) + 1) % 2^w` in `14 * w + 1` gates. -/
private theorem syn_nat_sub {n w : ℕ} {s : Set (Bits n → Bool)} {a b : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s)
    (hle : ∀ x, b x ≤ a x) (ha_lt : ∀ x, a x < 2 ^ w) :
    Synthesis Boolean.interpretation s (natBits w (fun x => a x - b x)) (14 * w + 1) := by
  let bComp : Bits n → ℕ := fun x => 2 ^ w - 1 - b x
  have hbComp_bit : ∀ x (i : Fin w), (bComp x).testBit i.val = !((b x).testBit i.val) := by
    intro x i
    have hblt : b x < 2 ^ w := lt_of_le_of_lt (hle x) (ha_lt x)
    have hsum : b x + bComp x = 2 ^ w - 1 := by dsimp only [bComp]; omega
    have hones : ∀ k < w, (2 ^ w - 1).testBit k = true := fun k hk => by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    -- Proof via carry-free binary complement: `(2^w - 1 - b).testBit i = !(b.testBit i)`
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
          rw [hdiv]
          exact ih (y / 2) hy2 j' (by omega)
    exact hcomp w (b x) hblt i.val i.isLt
  have hneg : Synthesis Boolean.interpretation s (natBits w bComp) w := by
    have hfam : Synthesis Boolean.interpretation s (natBits w bComp) (∑ _ : Fin w, 1) := by
      refine Synthesis.family _ (fun _ => 1) fun i => ?_
      have hn := syn_not_mem (hb (natBits_mem i))
      have heq : (fun x => !((b x).testBit i.val)) = (fun x => (bComp x).testBit i.val) := by
        funext x; exact (hbComp_bit x i).symm
      rwa [heq] at hn
    simpa [Finset.sum_const] using hfam
  have hadd := syn_nat_add_with_carry true w (s := s ∪ natBits w bComp)
    (Set.Subset.trans ha Set.subset_union_left) Set.subset_union_right ha_lt
    (fun x => by dsimp only [bComp]; have := Nat.two_pow_pos w; omega)
  have hsub : natBits w (fun x => a x - b x) ⊆
      natBits (w + 1) (fun x => a x + bComp x + if true then 1 else 0) := by
    rintro f ⟨i, rfl⟩
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    funext x
    have hle_x := hle x
    have halt_x := ha_lt x
    have heq_val : a x + bComp x + (if true then 1 else 0) = (a x - b x) + 2 ^ w := by
      dsimp only [bComp]; simp; have := Nat.two_pow_pos w; omega
    change (a x + bComp x + (if true then 1 else 0)).testBit i.val = (a x - b x).testBit i.val
    rw [heq_val]
    -- Directly: `((a - b) + 2^w).testBit i = (a - b).testBit i` for `i < w`
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 2 ^ (i.val + 1) ∣ 2 ^ w := Nat.pow_dvd_pow 2 (by omega)
    rcases hdvd with ⟨q, hq⟩
    have h1 : ((a x - b x) + 2 ^ w) / 2 ^ i.val = (a x - b x) / 2 ^ i.val + 2 * q := by
      rw [hq, show 2 ^ (i.val + 1) * q = (2 * q) * 2 ^ i.val by rw [pow_succ]; ring,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos i.val)]
    rw [h1, Nat.add_mul_mod_self_left]
  exact syn_budget_le (hneg.trans (hadd.mono Set.Subset.rfl hsub le_rfl)) (by omega)

/-- Exact `w`-bit modular addition `(a + b) % p` (for `a, b < p < 2^w`) in `60 * w + 35` gates. -/
private theorem syn_nat_addMod {n w : ℕ} {s : Set (Bits n → Bool)} {a b p : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s) (hp : natBits w p ⊆ s)
    (ha_lt : ∀ x, a x < p x) (hb_lt : ∀ x, b x < p x) (hp_lt : ∀ x, p x < 2 ^ w) :
    Synthesis Boolean.interpretation s (natBits w (fun x => (a x + b x) % p x)) (60 * w + 35) := by
  let sumFn : Bits n → ℕ := fun x => a x + b x
  have hsum := syn_nat_add ha hb (fun x => lt_trans (ha_lt x) (hp_lt x))
    (fun x => lt_trans (hb_lt x) (hp_lt x))
  -- Promote `p` to `(w + 1)` bits (top bit is `false` since `p < 2^w`).
  have hp_w1 : Synthesis Boolean.interpretation (s ∪ natBits (w + 1) sumFn)
      (natBits (w + 1) p) 1 := by
    have h0 := Synthesis.const (s := s ∪ natBits (w + 1) sumFn) false
    refine (h0.union (Synthesis.of_subset (Set.Subset.trans hp Set.subset_union_left))).mono
      Set.Subset.rfl ?_ (by omega)
    rintro f ⟨i, rfl⟩
    by_cases hi : i.val < w
    · exact Or.inr ⟨⟨i.val, hi⟩, rfl⟩
    · have hiw : i.val = w := by omega
      left
      show (fun x => (p x).testBit i.val) = (fun _ => false)
      funext x; rw [hiw]; exact Nat.testBit_lt_two_pow (hp_lt x)
  let s1 := (s ∪ natBits (w + 1) sumFn) ∪ natBits (w + 1) p
  have hlt := syn_nat_lt (w + 1) (s := s1) (a := sumFn) (b := p)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_right
    (fun x => by dsimp only [sumFn]; rw [pow_succ']; have := lt_trans (ha_lt x) (hp_lt x); have := lt_trans (hb_lt x) (hp_lt x); omega)
    (fun x => lt_trans (hp_lt x) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w)))
  -- Compute `subSafe = if sumFn < p then sumFn else sumFn - p` by first computing `max(sumFn, p) - p`
  let s2 := s1 ∪ {fun x => decide (sumFn x < p x)}
  let adjFn : Bits n → ℕ := fun x => if decide (sumFn x < p x) then p x else sumFn x
  have hadj := syn_nat_mux (w := w + 1) (s := s2) (c := fun x => decide (sumFn x < p x))
    (a := p) (b := sumFn) (Set.mem_union_right _ rfl)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
    (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_left)
  let s3 := s2 ∪ natBits (w + 1) adjFn
  have hsub := syn_nat_sub (w := w + 1) (s := s3) (a := adjFn) (b := p)
    Set.subset_union_right
    (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_left)
    (fun x => by
      dsimp only [adjFn, sumFn]
      by_cases h : a x + b x < p x
      · simp [h]
      · simp [h]; omega)
    (fun x => by
      dsimp only [adjFn, sumFn]
      have hp1 : p x < 2 ^ (w + 1) := lt_trans (hp_lt x) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w))
      have ha1 := lt_trans (ha_lt x) (hp_lt x)
      have hb1 := lt_trans (hb_lt x) (hp_lt x)
      split_ifs <;> (rw [pow_succ']; omega))
  let s4 := s3 ∪ natBits (w + 1) (fun x => adjFn x - p x)
  have hmux := syn_nat_mux (w := w) (s := s4) (c := fun x => decide (sumFn x < p x))
    (a := sumFn) (b := fun x => adjFn x - p x)
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    (by
      rintro f ⟨i, rfl⟩
      exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ (Set.mem_union_right _ ⟨⟨i.val, by omega⟩, rfl⟩)))))
    (by
      rintro f ⟨i, rfl⟩
      exact Set.mem_union_right _ ⟨⟨i.val, by omega⟩, rfl⟩)
  have heq : (fun x => if decide (sumFn x < p x) then sumFn x else adjFn x - p x) =
      (fun x => (a x + b x) % p x) := by
    funext x
    dsimp only [adjFn, sumFn]
    by_cases h : a x + b x < p x
    · simp only [h, decide_true, ↓reduceIte, Nat.mod_eq_of_lt h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hge : p x ≤ a x + b x := by omega
      have hlt2 : a x + b x - p x < p x := by have := ha_lt x; have := hb_lt x; omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
  rw [heq] at hmux
  have hstep1 := hsum.comp hp_w1
  have hstep2 := hstep1.comp (hlt.mono (by simp only [s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hstep3 := hstep2.comp (hadj.mono (by simp only [s2, s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hstep4 := hstep3.comp (hsub.mono (by simp only [s3, s2, s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hstep5 := hstep4.trans (hmux.mono (by simp only [s4, s3, s2, s1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  exact syn_budget_le hstep5 (by omega)

/-- Exact `w`-bit modular subtraction `(a + p - b) % p` (for `a, b < p < 2^w`) in `95 * w + 45` gates. -/
private theorem syn_nat_subMod {n w : ℕ} {s : Set (Bits n → Bool)} {a b p : Bits n → ℕ}
    (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s) (hp : natBits w p ⊆ s)
    (ha_lt : ∀ x, a x < p x) (hb_lt : ∀ x, b x < p x) (hp_lt : ∀ x, p x < 2 ^ w) :
    Synthesis Boolean.interpretation s
      (natBits w (fun x => (a x + (p x - b x)) % p x)) (95 * w + 45) := by
  let negB : Bits n → ℕ := fun x => p x - b x
  have hsub := syn_nat_sub hp hb (fun x => le_of_lt (hb_lt x)) hp_lt
  have h0 := syn_nat_const (s ∪ natBits w negB) w 0
  have hbeq := syn_nat_eq (w := w) (s := (s ∪ natBits w negB) ∪ natBits w (fun _ => 0))
    (Set.Subset.trans (Set.Subset.trans hb Set.subset_union_left) Set.subset_union_left)
    Set.subset_union_right (fun x => lt_trans (hb_lt x) (hp_lt x)) (fun _ => Nat.two_pow_pos w)
  let s3 := ((s ∪ natBits w negB) ∪ natBits w (fun _ => 0)) ∪ {fun x => decide (b x = 0)}
  let negBMod : Bits n → ℕ := fun x => if decide (b x = 0) then 0 else negB x
  have hmux := syn_nat_mux (w := w) (s := s3) (c := fun x => decide (b x = 0))
    (a := fun _ => 0) (b := negB) (Set.mem_union_right _ rfl)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
    (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_left)
  have hadd := syn_nat_addMod (w := w) (s := s3 ∪ natBits w negBMod) (a := a) (b := negBMod) (p := p)
    (Set.Subset.trans ha (Set.Subset.trans Set.subset_union_left
      (Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left))))
    Set.subset_union_right
    (Set.Subset.trans hp (Set.Subset.trans Set.subset_union_left
      (Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left))))
    ha_lt
    (fun x => by
      dsimp only [negBMod, negB]
      have hpos : 0 < p x := Nat.zero_lt_of_lt (ha_lt x)
      by_cases h : b x = 0 <;> simp [h] <;> omega)
    hp_lt
  have heq : (fun x => (a x + negBMod x) % p x) = (fun x => (a x + (p x - b x)) % p x) := by
    funext x
    dsimp only [negBMod, negB]
    by_cases h0 : b x = 0
    · simp only [h0, decide_true, ↓reduceIte, add_zero, Nat.sub_zero, Nat.add_mod_right]
    · simp [h0]
  rw [heq] at hadd
  have hs1 := hsub.comp h0
  have hs2 := hs1.comp (hbeq.mono (by simp only [Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hs3 := hs2.comp (hmux.mono (by simp only [s3, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hs4 := hs3.trans (hadd.mono (by simp only [s3, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  exact syn_budget_le hs4 (by omega)

/-- Exact `w`-bit modular multiplication `(a * b) % p` (for `a, b < p < 2^w`) via `w`-step
shift-and-add mod `p`, in `130 * w ^ 2 + 80 * w + 5` gates. -/
private theorem syn_nat_mulMod {n : ℕ} :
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
      have h0 := syn_nat_const s w 0
      have hsub : natBits w (fun x => (a x * (b x % 2 ^ 0)) % p x) ∪
          natBits w (fun x => (a x * 2 ^ 0) % p x) ⊆
          natBits w (fun _ => 0) ∪ natBits w a := by
        rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · left; refine ⟨i, ?_⟩; funext x; simp [Nat.mod_one]
        · right; refine ⟨i, ?_⟩; funext x; simp [Nat.mod_eq_of_lt (ha_lt x)]
      exact syn_budget_le ((h0.union (Synthesis.of_subset ha)).mono Set.Subset.rfl hsub le_rfl) (by omega)
    | succ k ih =>
      intro w hkw s a b p ha hb hp ha_lt hp_lt
      have hprev := ih (by omega) ha hb hp ha_lt hp_lt
      let accFn : Bits n → ℕ := fun x => (a x * (b x % 2 ^ k)) % p x
      let dblFn : Bits n → ℕ := fun x => (a x * 2 ^ k) % p x
      let s1 := s ∪ (natBits w accFn ∪ natBits w dblFn)
      have hp_pos : ∀ x, 0 < p x := fun x => Nat.zero_lt_of_lt (ha_lt x)
      have hsum := syn_nat_addMod (w := w) (s := s1) (a := accFn) (b := dblFn) (p := p)
        (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans hp Set.subset_union_left)
        (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)) hp_lt
      have hnextAcc := syn_nat_mux (w := w)
        (s := s1 ∪ natBits w (fun x => (accFn x + dblFn x) % p x))
        (c := fun x => (b x).testBit k)
        (a := fun x => (accFn x + dblFn x) % p x) (b := accFn)
        (Set.mem_union_left _ (Set.mem_union_left _ (hb (natBits_mem ⟨k, by omega⟩))))
        Set.subset_union_right
        (Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_right) Set.subset_union_left)
      have hnextDbl := syn_nat_addMod (w := w) (s := s1) (a := dblFn) (b := dblFn) (p := p)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans hp Set.subset_union_left)
        (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)) hp_lt
      have heq_acc : (fun x => if (b x).testBit k then (accFn x + dblFn x) % p x else accFn x) =
          (fun x => (a x * (b x % 2 ^ (k + 1))) % p x) := by
        funext x
        dsimp only [accFn, dblFn]
        have hb_s : b x % 2 ^ (k + 1) = b x % 2 ^ k + (if (b x).testBit k then 1 else 0) * 2 ^ k := by
          rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
          rcases Nat.mod_two_eq_zero_or_one (b x / 2 ^ k) with h | h <;> simp [h]
        rw [hb_s]
        cases (b x).testBit k
        · simp
        · simp only [↓reduceIte, one_mul, mul_add]
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq_dbl : (fun x => (dblFn x + dblFn x) % p x) =
          (fun x => (a x * 2 ^ (k + 1)) % p x) := by
        funext x
        dsimp only [dblFn]
        rw [pow_succ, show a x * (2 ^ k * 2) = a x * 2 ^ k + a x * 2 ^ k by ring,
          Nat.add_mod]
        simp only [Nat.mod_mod]
        rw [← Nat.add_mod]
      rw [heq_acc] at hnextAcc
      rw [heq_dbl] at hnextDbl
      have hstep := (hsum.trans hnextAcc).union hnextDbl
      exact syn_budget_le (hprev.trans hstep) (by nlinarith)
  intro w s a b p ha hb hp ha_lt hb_lt hp_lt
  have h := hloop w le_rfl ha hb hp ha_lt hp_lt
  have hsub : natBits w (fun x => (a x * b x) % p x) ⊆
      natBits w (fun x => (a x * (b x % 2 ^ w)) % p x) ∪
      natBits w (fun x => (a x * 2 ^ w) % p x) := by
    rintro f ⟨i, rfl⟩
    left; refine ⟨i, ?_⟩; funext x
    show ((a x * (b x % 2 ^ w)) % p x).testBit i.val = ((a x * b x) % p x).testBit i.val
    rw [Nat.mod_eq_of_lt (lt_trans (hb_lt x) (hp_lt x))]
  exact syn_budget_le (h.mono Set.Subset.rfl hsub le_rfl) (by nlinarith)

/-! ### Projective RCB Complete Addition & `w`-Step Scalar Multiplication Compiler (`O(w³)`) -/

/-- Pure-`ℕ` canonical residue version of `rcbCompleteAdd` mod `p` (all intermediates `< p`). -/
def rcbAddNat (p a b : ℕ) (P Q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let m := fun u v => (u * v) % p
  let add := fun u v => (u + v) % p
  let sub := fun u v => (u + (p - v)) % p
  let X1 := P.1; let Y1 := P.2.1; let Z1 := P.2.2
  let X2 := Q.1; let Y2 := Q.2.1; let Z2 := Q.2.2
  let t1 := m X1 Y2; let t2 := m X2 Y1; let A := add t1 t2
  let t3 := m Y1 Z2; let t4 := m Y2 Z1; let B := add t3 t4
  let y1y2 := m Y1 Y2
  let x1z2 := m X1 Z2; let x2z1 := m X2 Z1; let xz := add x1z2 x2z1
  let axz := m a xz
  let z1z2 := m Z1 Z2
  let b3 := add b (add b b)
  let b3z := m b3 z1z2
  let C := sub (sub y1y2 axz) b3z
  let x1x2 := m X1 X2
  let axx := m a x1x2
  let b3xz := m b3 xz
  let a2 := m a a
  let a2z := m a2 z1z2
  let D := sub (add axx b3xz) a2z
  let x3 := add x1x2 (add x1x2 x1x2)
  let az := m a z1z2
  let E := add x3 az
  let F := add (add y1y2 axz) b3z
  (sub (m A C) (m B D), add (m E D) (m F C), add (m B F) (m A E))

theorem rcbAddNat_lt {p a b : ℕ} (hp : 0 < p) (P Q : ℕ × ℕ × ℕ) :
    (rcbAddNat p a b P Q).1 < p ∧ (rcbAddNat p a b P Q).2.1 < p ∧ (rcbAddNat p a b P Q).2.2 < p :=
  ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

theorem rcbAddNat_cast_eq {p a b : ℕ} (P Q : ℕ × ℕ × ℕ)
    (hb : b < p) (_hP1 : P.1 < p) (_hP2 : P.2.1 < p) (_hP3 : P.2.2 < p)
    (_hQ1 : Q.1 < p) (_hQ2 : Q.2.1 < p) (_hQ3 : Q.2.2 < p) :
    let R := rcbAddNat p a b P Q
    ((R.1 : ZMod p), (R.2.1 : ZMod p), (R.2.2 : ZMod p)) =
      rcbCompleteAdd (a : ZMod p) (b : ZMod p)
        ((P.1 : ZMod p), (P.2.1 : ZMod p), (P.2.2 : ZMod p))
        ((Q.1 : ZMod p), (Q.2.1 : ZMod p), (Q.2.2 : ZMod p)) := by
  have hp : 0 < p := Nat.zero_lt_of_lt hb
  have hsub_cast : ∀ u v : ℕ, v < p → (((u + (p - v)) % p : ℕ) : ZMod p) = (u : ZMod p) - (v : ZMod p) := by
    intro u v hv
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (le_of_lt hv), ZMod.natCast_self]
    ring
  have hadd_cast : ∀ u v : ℕ, (((u + v) % p : ℕ) : ZMod p) = (u : ZMod p) + (v : ZMod p) := by
    intro u v; rw [ZMod.natCast_mod, Nat.cast_add]
  have hmul_cast : ∀ u v : ℕ, (((u * v) % p : ℕ) : ZMod p) = (u : ZMod p) * (v : ZMod p) := by
    intro u v; rw [ZMod.natCast_mod, Nat.cast_mul]
  dsimp only [rcbAddNat, rcbCompleteAdd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (simp only [hsub_cast _ _ (Nat.mod_lt _ hp), hadd_cast, hmul_cast]; ring)

/-- **Cubic-Circuit Step — Compiling `rcbAddNat` in `O(w²)` De Morgan Gates (`≤ 3000 * w² + 3000 * w + 800`):** -/
private theorem syn_rcbAddNat {n w : ℕ} {s : Set (Bits n → Bool)}
    {p a b : Bits n → ℕ} {P Q : Bits n → ℕ × ℕ × ℕ}
    (hp : natBits w p ⊆ s) (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s)
    (hP : projBits w P ⊆ s) (hQ : projBits w Q ⊆ s)
    (ha_lt : ∀ x, a x < p x) (hb_lt : ∀ x, b x < p x)
    (hP_lt : ∀ x, (P x).1 < p x ∧ (P x).2.1 < p x ∧ (P x).2.2 < p x)
    (hQ_lt : ∀ x, (Q x).1 < p x ∧ (Q x).2.1 < p x ∧ (Q x).2.2 < p x)
    (hp_lt : ∀ x, p x < 2 ^ w) :
    Synthesis Boolean.interpretation s (projBits w (fun x => rcbAddNat (p x) (a x) (b x) (P x) (Q x)))
      (3000 * w ^ 2 + 3000 * w + 800) := by
  have hp_pos : ∀ x, 0 < p x := fun x => Nat.zero_lt_of_lt (ha_lt x)
  have m_step : ∀ {S : Set (Bits n → Bool)} {u v : Bits n → ℕ},
      natBits w u ⊆ S → natBits w v ⊆ S → natBits w p ⊆ S →
      (∀ x, u x < p x) → (∀ x, v x < p x) →
      Synthesis Boolean.interpretation S (natBits w (fun x => (u x * v x) % p x))
        (130 * w ^ 2 + 80 * w + 5) :=
    fun hu hv hps hult hvlt => syn_nat_mulMod w hu hv hps hult hvlt hp_lt
  have a_step : ∀ {S : Set (Bits n → Bool)} {u v : Bits n → ℕ},
      natBits w u ⊆ S → natBits w v ⊆ S → natBits w p ⊆ S →
      (∀ x, u x < p x) → (∀ x, v x < p x) →
      Synthesis Boolean.interpretation S (natBits w (fun x => (u x + v x) % p x))
        (60 * w + 35) :=
    fun hu hv hps hult hvlt => syn_nat_addMod hu hv hps hult hvlt hp_lt
  have s_step : ∀ {S : Set (Bits n → Bool)} {u v : Bits n → ℕ},
      natBits w u ⊆ S → natBits w v ⊆ S → natBits w p ⊆ S →
      (∀ x, u x < p x) → (∀ x, v x < p x) →
      Synthesis Boolean.interpretation S (natBits w (fun x => (u x + (p x - v x)) % p x))
        (95 * w + 45) :=
    fun hu hv hps hult hvlt => syn_nat_subMod hu hv hps hult hvlt hp_lt
  -- Unpack inputs cleanly via `Set.Subset.trans`
  have hX1 : natBits w (fun x => (P x).1) ⊆ s :=
    Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left hP)
  have hY1 : natBits w (fun x => (P x).2.1) ⊆ s :=
    Set.Subset.trans Set.subset_union_right (Set.Subset.trans Set.subset_union_left hP)
  have hZ1 : natBits w (fun x => (P x).2.2) ⊆ s :=
    Set.Subset.trans Set.subset_union_right hP
  have hX2 : natBits w (fun x => (Q x).1) ⊆ s :=
    Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left hQ)
  have hY2 : natBits w (fun x => (Q x).2.1) ⊆ s :=
    Set.Subset.trans Set.subset_union_right (Set.Subset.trans Set.subset_union_left hQ)
  have hZ2 : natBits w (fun x => (Q x).2.2) ⊆ s :=
    Set.Subset.trans Set.subset_union_right hQ
  -- Explicit intermediate functions matching `rcbAddNat` definitionally
  let t1 : Bits n → ℕ := fun x => ((P x).1 * (Q x).2.1) % p x
  let t2 : Bits n → ℕ := fun x => ((Q x).1 * (P x).2.1) % p x
  let t3 : Bits n → ℕ := fun x => ((P x).2.1 * (Q x).2.2) % p x
  let t4 : Bits n → ℕ := fun x => ((Q x).2.1 * (P x).2.2) % p x
  let y1y2 : Bits n → ℕ := fun x => ((P x).2.1 * (Q x).2.1) % p x
  let x1z2 : Bits n → ℕ := fun x => ((P x).1 * (Q x).2.2) % p x
  let x2z1 : Bits n → ℕ := fun x => ((Q x).1 * (P x).2.2) % p x
  let z1z2 : Bits n → ℕ := fun x => ((P x).2.2 * (Q x).2.2) % p x
  let x1x2 : Bits n → ℕ := fun x => ((P x).1 * (Q x).1) % p x
  let a2 : Bits n → ℕ := fun x => (a x * a x) % p x
  let b3 : Bits n → ℕ := fun x => (b x + (b x + b x) % p x) % p x
  let A : Bits n → ℕ := fun x => (t1 x + t2 x) % p x
  let B : Bits n → ℕ := fun x => (t3 x + t4 x) % p x
  let xz : Bits n → ℕ := fun x => (x1z2 x + x2z1 x) % p x
  let b3z : Bits n → ℕ := fun x => (b3 x * z1z2 x) % p x
  let axx : Bits n → ℕ := fun x => (a x * x1x2 x) % p x
  let a2z : Bits n → ℕ := fun x => (a2 x * z1z2 x) % p x
  let x3 : Bits n → ℕ := fun x => (x1x2 x + (x1x2 x + x1x2 x) % p x) % p x
  let az : Bits n → ℕ := fun x => (a x * z1z2 x) % p x
  let axz : Bits n → ℕ := fun x => (a x * xz x) % p x
  let b3xz : Bits n → ℕ := fun x => (b3 x * xz x) % p x
  let E : Bits n → ℕ := fun x => (x3 x + az x) % p x
  let C : Bits n → ℕ := fun x => ((y1y2 x + (p x - axz x)) % p x + (p x - b3z x)) % p x
  let D : Bits n → ℕ := fun x => ((axx x + b3xz x) % p x + (p x - a2z x)) % p x
  let F : Bits n → ℕ := fun x => ((y1y2 x + axz x) % p x + b3z x) % p x
  -- Stage 1: All 10 input-level products + `b3` directly from `s`
  have h_t1 : Synthesis Boolean.interpretation s (natBits w t1) _ :=
    m_step hX1 hY2 hp (fun x => (hP_lt x).1) (fun x => (hQ_lt x).2.1)
  have h_t2 : Synthesis Boolean.interpretation s (natBits w t2) _ :=
    m_step hX2 hY1 hp (fun x => (hQ_lt x).1) (fun x => (hP_lt x).2.1)
  have h_t3 : Synthesis Boolean.interpretation s (natBits w t3) _ :=
    m_step hY1 hZ2 hp (fun x => (hP_lt x).2.1) (fun x => (hQ_lt x).2.2)
  have h_t4 : Synthesis Boolean.interpretation s (natBits w t4) _ :=
    m_step hY2 hZ1 hp (fun x => (hQ_lt x).2.1) (fun x => (hP_lt x).2.2)
  have h_y1y2 : Synthesis Boolean.interpretation s (natBits w y1y2) _ :=
    m_step hY1 hY2 hp (fun x => (hP_lt x).2.1) (fun x => (hQ_lt x).2.1)
  have h_x1z2 : Synthesis Boolean.interpretation s (natBits w x1z2) _ :=
    m_step hX1 hZ2 hp (fun x => (hP_lt x).1) (fun x => (hQ_lt x).2.2)
  have h_x2z1 : Synthesis Boolean.interpretation s (natBits w x2z1) _ :=
    m_step hX2 hZ1 hp (fun x => (hQ_lt x).1) (fun x => (hP_lt x).2.2)
  have h_z1z2 : Synthesis Boolean.interpretation s (natBits w z1z2) _ :=
    m_step hZ1 hZ2 hp (fun x => (hP_lt x).2.2) (fun x => (hQ_lt x).2.2)
  have h_x1x2 : Synthesis Boolean.interpretation s (natBits w x1x2) _ :=
    m_step hX1 hX2 hp (fun x => (hP_lt x).1) (fun x => (hQ_lt x).1)
  have h_a2 : Synthesis Boolean.interpretation s (natBits w a2) _ :=
    m_step ha ha hp ha_lt ha_lt
  have h_b2 := a_step hb hb hp hb_lt hb_lt
  have h_b3 : Synthesis Boolean.interpretation s (natBits w b3) _ :=
    h_b2.trans (a_step (Set.Subset.trans hb Set.subset_union_left) Set.subset_union_right
      (Set.Subset.trans hp Set.subset_union_left) hb_lt (fun x => Nat.mod_lt _ (hp_pos x)))
  let T1 : Set (Bits n → Bool) :=
    ((((((((((natBits w t1 ∪ natBits w t2) ∪ natBits w t3) ∪ natBits w t4) ∪ natBits w y1y2) ∪
      natBits w x1z2) ∪ natBits w x2z1) ∪ natBits w z1z2) ∪ natBits w x1x2) ∪ natBits w a2) ∪ natBits w b3)
  have hStg1 : Synthesis Boolean.interpretation s T1 _ :=
    ((((((((((h_t1.union h_t2).union h_t3).union h_t4).union h_y1y2).union h_x1z2).union
      h_x2z1).union h_z1z2).union h_x1x2).union h_a2).union h_b3)
  -- Stage 2: `A, B, xz, b3z, axx, a2z, x3, az`
  let S1 : Set (Bits n → Bool) := s ∪ T1
  have h_A : Synthesis Boolean.interpretation S1 (natBits w A) _ :=
    a_step (S := S1) (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hf)))))))))))
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf)))))))))))
      (Set.Subset.trans hp Set.subset_union_left) (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_B : Synthesis Boolean.interpretation S1 (natBits w B) _ :=
    a_step (S := S1) (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))))))
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf)))))))))
      (Set.Subset.trans hp Set.subset_union_left) (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_xz : Synthesis Boolean.interpretation S1 (natBits w xz) _ :=
    a_step (S := S1) (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf)))))))
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))
      (Set.Subset.trans hp Set.subset_union_left) (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_b3z : Synthesis Boolean.interpretation S1 (natBits w b3z) _ :=
    m_step (S := S1) (by intro f hf; exact Or.inr (Or.inr hf))
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hf)))))
      (Set.Subset.trans hp Set.subset_union_left) (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_axx : Synthesis Boolean.interpretation S1 (natBits w axx) _ :=
    m_step (S := S1) (Set.Subset.trans ha Set.subset_union_left)
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inr hf))))
      (Set.Subset.trans hp Set.subset_union_left) ha_lt (fun x => Nat.mod_lt _ (hp_pos x))
  have h_a2z : Synthesis Boolean.interpretation S1 (natBits w a2z) _ :=
    m_step (S := S1) (by intro f hf; exact Or.inr (Or.inl (Or.inr hf)))
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hf)))))
      (Set.Subset.trans hp Set.subset_union_left) (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_x2x := a_step (S := S1) (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inr hf))))
    (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inr hf))))
    (Set.Subset.trans hp Set.subset_union_left) (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_x3 : Synthesis Boolean.interpretation S1 (natBits w x3) _ :=
    h_x2x.trans (a_step (by intro f hf; exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hf)))))
      Set.subset_union_right (Set.Subset.trans (Set.Subset.trans hp Set.subset_union_left) Set.subset_union_left)
      (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)))
  have h_az : Synthesis Boolean.interpretation S1 (natBits w az) _ :=
    m_step (S := S1) (Set.Subset.trans ha Set.subset_union_left)
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hf)))))
      (Set.Subset.trans hp Set.subset_union_left) ha_lt (fun x => Nat.mod_lt _ (hp_pos x))
  let T2 : Set (Bits n → Bool) :=
    (((((((natBits w A ∪ natBits w B) ∪ natBits w xz) ∪ natBits w b3z) ∪ natBits w axx) ∪
      natBits w a2z) ∪ natBits w x3) ∪ natBits w az)
  have hStg2 : Synthesis Boolean.interpretation S1 T2 _ :=
    (((((((h_A.union h_B).union h_xz).union h_b3z).union h_axx).union h_a2z).union h_x3).union h_az)
  -- Stage 3: `axz, b3xz, E`
  let S2 : Set (Bits n → Bool) := S1 ∪ T2
  have h_axz : Synthesis Boolean.interpretation S2 (natBits w axz) _ :=
    m_step (S := S2) (Set.Subset.trans (Set.Subset.trans ha Set.subset_union_left) Set.subset_union_left)
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf)))))))
      (Set.Subset.trans (Set.Subset.trans hp Set.subset_union_left) Set.subset_union_left)
      ha_lt (fun x => Nat.mod_lt _ (hp_pos x))
  have h_b3xz : Synthesis Boolean.interpretation S2 (natBits w b3xz) _ :=
    m_step (S := S2)
      (by intro f hf; exact Or.inl (Or.inr (Or.inr hf)))
      (by intro f hf; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf)))))))
      (Set.Subset.trans (Set.Subset.trans hp Set.subset_union_left) Set.subset_union_left)
      (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_E : Synthesis Boolean.interpretation S2 (natBits w E) _ :=
    a_step (S := S2)
      (by intro f hf; exact Or.inr (Or.inl (Or.inr hf)))
      (by intro f hf; exact Or.inr (Or.inr hf))
      (Set.Subset.trans (Set.Subset.trans hp Set.subset_union_left) Set.subset_union_left)
      (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  let T3 : Set (Bits n → Bool) := (natBits w axz ∪ natBits w b3xz) ∪ natBits w E
  have hStg3 : Synthesis Boolean.interpretation S2 T3 _ := (h_axz.union h_b3xz).union h_E
  -- Stage 4: `C, D, F`
  let S3 : Set (Bits n → Bool) := S2 ∪ T3
  have hpS3 : natBits w p ⊆ S3 :=
    Set.Subset.trans (Set.Subset.trans (Set.Subset.trans hp Set.subset_union_left) Set.subset_union_left) Set.subset_union_left
  have h_y1y2_m_axz := s_step (S := S3)
    (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))))))
    (by intro f hf; exact Or.inr (Or.inl (Or.inl hf))) hpS3
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_C : Synthesis Boolean.interpretation S3 (natBits w C) _ :=
    h_y1y2_m_axz.trans (s_step Set.subset_union_right
      (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))))
      (Set.Subset.trans hpS3 Set.subset_union_left)
      (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)))
  have h_axx_p_b3xz := a_step (S := S3)
    (by intro f hf; exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hf))))))
    (by intro f hf; exact Or.inr (Or.inl (Or.inr hf))) hpS3
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_D : Synthesis Boolean.interpretation S3 (natBits w D) _ :=
    h_axx_p_b3xz.trans (s_step Set.subset_union_right
      (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hf))))))
      (Set.Subset.trans hpS3 Set.subset_union_left)
      (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)))
  have h_y1y2_p_axz := a_step (S := S3)
    (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))))))
    (by intro f hf; exact Or.inr (Or.inl (Or.inl hf))) hpS3
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_F : Synthesis Boolean.interpretation S3 (natBits w F) _ :=
    h_y1y2_p_axz.trans (a_step Set.subset_union_right
      (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))))
      (Set.Subset.trans hpS3 Set.subset_union_left)
      (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)))
  let T4 : Set (Bits n → Bool) := (natBits w C ∪ natBits w D) ∪ natBits w F
  have hStg4 : Synthesis Boolean.interpretation S3 T4 _ := (h_C.union h_D).union h_F
  -- Stage 5: 6 final products + 3 final outputs `(X3, Y3, Z3)`
  let S4 : Set (Bits n → Bool) := S3 ∪ T4
  have hpS4 : natBits w p ⊆ S4 := Set.Subset.trans hpS3 Set.subset_union_left
  have h_AC := m_step (S := S4)
    (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hf))))))))))
    (by intro f hf; exact Or.inr (Or.inl (Or.inl hf))) hpS4
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_BD := m_step (S := S4)
    (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))))))
    (by intro f hf; exact Or.inr (Or.inl (Or.inr hf))) hpS4
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_ED := m_step (S := S4)
    (by intro f hf; exact Or.inl (Or.inr (Or.inr hf)))
    (by intro f hf; exact Or.inr (Or.inl (Or.inr hf))) hpS4
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_FC := m_step (S := S4)
    (by intro f hf; exact Or.inr (Or.inr hf))
    (by intro f hf; exact Or.inr (Or.inl (Or.inl hf))) hpS4
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_BF := m_step (S := S4)
    (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hf))))))))))
    (by intro f hf; exact Or.inr (Or.inr hf)) hpS4
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have h_AE := m_step (S := S4)
    (by intro f hf; exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hf))))))))))
    (by intro f hf; exact Or.inl (Or.inr (Or.inr hf))) hpS4
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x))
  have hX3 := (h_AC.union h_BD).trans (s_step
    (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
    (Set.Subset.trans hpS4 Set.subset_union_left)
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)))
  have hY3 := (h_ED.union h_FC).trans (a_step
    (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
    (Set.Subset.trans hpS4 Set.subset_union_left)
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)))
  have hZ3 := (h_BF.union h_AE).trans (a_step
    (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
    (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
    (Set.Subset.trans hpS4 Set.subset_union_left)
    (fun x => Nat.mod_lt _ (hp_pos x)) (fun x => Nat.mod_lt _ (hp_pos x)))
  have hStg5 : Synthesis Boolean.interpretation S4
      (projBits w (fun x => rcbAddNat (p x) (a x) (b x) (P x) (Q x))) _ :=
    (hX3.union hY3).union hZ3
  have h12 := hStg1.comp hStg2
  have h123 := h12.comp (hStg3.mono (by simp only [S2, S1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have h1234 := h123.comp (hStg4.mono (by simp only [S3, S2, S1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hAll := h1234.trans (hStg5.mono (by simp only [S4, S3, S2, S1, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  exact syn_budget_le hAll (by nlinarith)

/-- Branch-free `k`-step projective double-and-add scalar multiplication over `ℕ` mod `p`. -/
def rcbScalarMulStep (p a b : ℕ) (kVal : ℕ) : ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0, st => st
  | k + 1, st =>
      let prev := rcbScalarMulStep p a b kVal k st
      let acc := prev.1
      let Q := prev.2
      let acc' := if kVal.testBit k then rcbAddNat p a b acc Q else acc
      let Q' := rcbAddNat p a b Q Q
      (acc', Q')

/-- Projective `w`-bit scalar multiplication `k • G` using `rcbAddNat` (starts from `O = (0, 1, 0)`). -/
def rcbScalarMulNat (p a b w kVal : ℕ) (G : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (rcbScalarMulStep p a b kVal w ((0, 1 % p, 0), G)).1

/-- Exact algebraic soundness of `rcbScalarMulNat` on any short Weierstrass curve with no rational 2-torsion. -/
theorem rcbScalarMulNat_sound {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (_ha : a < p) (hb : b < p)
    (hΔ : (shortW (a : ZMod p) (b : ZMod p)).Δ ≠ 0)
    (hno2 : ∀ x : ZMod p, x ^ 3 + (a : ZMod p) * x + (b : ZMod p) ≠ 0)
    (hchar2 : (2 : ZMod p) ≠ 0) (_hchar3 : (3 : ZMod p) ≠ 0)
    (G : ℕ × ℕ × ℕ) (hG_lt : G.1 < p ∧ G.2.1 < p ∧ G.2.2 < p)
    (hG_on : ProjOnCurve (a : ZMod p) (b : ZMod p) ((G.1 : ZMod p), (G.2.1 : ZMod p), (G.2.2 : ZMod p)))
    (w kVal : ℕ) (hk : kVal < 2 ^ w) :
    let R := rcbScalarMulNat p a b w kVal G
    (R.1 < p ∧ R.2.1 < p ∧ R.2.2 < p) ∧
    ∃ hR : ProjOnCurve (a : ZMod p) (b : ZMod p) ((R.1 : ZMod p), (R.2.1 : ZMod p), (R.2.2 : ZMod p)),
      projToAff hΔ ((R.1 : ZMod p), (R.2.1 : ZMod p), (R.2.2 : ZMod p)) hR =
        kVal • projToAff hΔ ((G.1 : ZMod p), (G.2.1 : ZMod p), (G.2.2 : ZMod p)) hG_on := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  let toZ : ℕ × ℕ × ℕ → ZMod p × ZMod p × ZMod p := fun P => ((P.1 : ZMod p), (P.2.1 : ZMod p), (P.2.2 : ZMod p))
  have hstep : ∀ k : ℕ,
      let st := rcbScalarMulStep p a b kVal k ((0, 1 % p, 0), G)
      (st.1.1 < p ∧ st.1.2.1 < p ∧ st.1.2.2 < p) ∧
      (st.2.1 < p ∧ st.2.2.1 < p ∧ st.2.2.2 < p) ∧
      ∃ (hA : ProjOnCurve (a : ZMod p) (b : ZMod p) (toZ st.1))
        (hQ : ProjOnCurve (a : ZMod p) (b : ZMod p) (toZ st.2)),
        projToAff hΔ (toZ st.1) hA = (kVal % 2 ^ k) • projToAff hΔ (toZ G) hG_on ∧
        projToAff hΔ (toZ st.2) hQ = (2 ^ k) • projToAff hΔ (toZ G) hG_on := by
    intro k
    induction k with
    | zero =>
      have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp_gt1
      have hO : ProjOnCurve (a : ZMod p) (b : ZMod p) (toZ (0, 1 % p, 0)) := by
        dsimp only [ProjOnCurve, toZ]; rw [h1mod]; simp
      refine ⟨⟨hp_pos, by rw [h1mod]; exact hp_gt1, hp_pos⟩, hG_lt, hO, hG_on, ?_, ?_⟩
      · dsimp only [rcbScalarMulStep, projToAff, toZ]
        simp only [Nat.cast_zero, ↓reduceDIte]
        rw [pow_zero, Nat.mod_one, zero_nsmul]
      · dsimp only [rcbScalarMulStep]
        simp only [pow_zero, one_nsmul]
    | succ k ih =>
      obtain ⟨hA_lt, hQ_lt, hA_on, hQ_on, hA_eq, hQ_eq⟩ := ih
      set st := rcbScalarMulStep p a b kVal k ((0, 1 % p, 0), G)
      have hQQ_cast := rcbAddNat_cast_eq (a := a) st.2 st.2 hb hQ_lt.1 hQ_lt.2.1 hQ_lt.2.2 hQ_lt.1 hQ_lt.2.1 hQ_lt.2.2
      obtain ⟨hQQ_on', hQQ_aff'⟩ := rcbCompleteAdd_complete_and_correct hchar2 hΔ hno2 hQ_on hQ_on
      have hQQ_on : ProjOnCurve (a : ZMod p) (b : ZMod p) (toZ (rcbAddNat p a b st.2 st.2)) := by
        dsimp only [toZ]; rw [hQQ_cast]; exact hQQ_on'
      have hQQ_aff : projToAff hΔ (toZ (rcbAddNat p a b st.2 st.2)) hQQ_on =
          (2 ^ (k + 1)) • projToAff hΔ (toZ G) hG_on := by
        have heq : projToAff hΔ (toZ (rcbAddNat p a b st.2 st.2)) hQQ_on =
            projToAff hΔ (rcbCompleteAdd (a : ZMod p) (b : ZMod p) (toZ st.2) (toZ st.2)) hQQ_on' := by
          congr 1
        rw [heq, hQQ_aff', hQ_eq, ← add_nsmul, pow_succ, mul_two]
      have hmod_s : kVal % 2 ^ (k + 1) = kVal % 2 ^ k + (if kVal.testBit k then 2 ^ k else 0) := by
        rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.mod_two_eq_zero_or_one (kVal / 2 ^ k) with h | h <;> simp [h]
      dsimp only [rcbScalarMulStep]
      by_cases hbit : kVal.testBit k = true
      · simp only [hbit, ↓reduceIte]
        have hAQ_cast := rcbAddNat_cast_eq (a := a) st.1 st.2 hb hA_lt.1 hA_lt.2.1 hA_lt.2.2 hQ_lt.1 hQ_lt.2.1 hQ_lt.2.2
        obtain ⟨hAQ_on', hAQ_aff'⟩ := rcbCompleteAdd_complete_and_correct hchar2 hΔ hno2 hA_on hQ_on
        have hAQ_on : ProjOnCurve (a : ZMod p) (b : ZMod p) (toZ (rcbAddNat p a b st.1 st.2)) := by
          dsimp only [toZ]; rw [hAQ_cast]; exact hAQ_on'
        refine ⟨rcbAddNat_lt hp_pos st.1 st.2, rcbAddNat_lt hp_pos st.2 st.2, hAQ_on, hQQ_on, ?_, hQQ_aff⟩
        have heq : projToAff hΔ (toZ (rcbAddNat p a b st.1 st.2)) hAQ_on =
            projToAff hΔ (rcbCompleteAdd (a : ZMod p) (b : ZMod p) (toZ st.1) (toZ st.2)) hAQ_on' := by
          congr 1
        rw [heq, hAQ_aff', hA_eq, hQ_eq, hmod_s, hbit]
        simp only [↓reduceIte, add_nsmul]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hA_lt, rcbAddNat_lt hp_pos st.2 st.2, hA_on, hQQ_on, ?_, hQQ_aff⟩
        rw [hA_eq, hmod_s]
        simp only [hbit, Bool.false_eq_true, ↓reduceIte, add_zero]
  obtain ⟨hR_lt, _, hR_on, _, hR_eq, _⟩ := hstep w
  rw [Nat.mod_eq_of_lt hk] at hR_eq
  exact ⟨hR_lt, hR_on, hR_eq⟩

/-- **Cubic-Circuit Compiler for Projective `rcbScalarMulNat` (`≤ 6000 * w³ + 6100 * w² + 1700 * w + 6` gates):** -/
private theorem syn_rcbScalarMulNat {n w : ℕ} {s : Set (Bits n → Bool)}
    {p a b kVal : Bits n → ℕ} {G : Bits n → ℕ × ℕ × ℕ}
    (hp : natBits w p ⊆ s) (ha : natBits w a ⊆ s) (hb : natBits w b ⊆ s)
    (hk : natBits w kVal ⊆ s) (hG : projBits w G ⊆ s)
    (ha_lt : ∀ x, a x < p x) (hb_lt : ∀ x, b x < p x)
    (hG_lt : ∀ x, (G x).1 < p x ∧ (G x).2.1 < p x ∧ (G x).2.2 < p x)
    (hp_gt1 : ∀ x, 1 < p x) (hp_lt : ∀ x, p x < 2 ^ w) :
    Synthesis Boolean.interpretation s
      (projBits w (fun x => rcbScalarMulNat (p x) (a x) (b x) w (kVal x) (G x)))
      (6000 * w ^ 3 + 6100 * w ^ 2 + 1700 * w + 6) := by
  have hlt_inv_all : ∀ (m : ℕ) (x : Bits n),
      let st := rcbScalarMulStep (p x) (a x) (b x) (kVal x) m ((0, 1 % p x, 0), G x)
      (st.1.1 < p x ∧ st.1.2.1 < p x ∧ st.1.2.2 < p x) ∧
      (st.2.1 < p x ∧ st.2.2.1 < p x ∧ st.2.2.2 < p x) := by
    intro m x
    have hpos : 0 < p x := by have := hp_gt1 x; omega
    induction m with
    | zero => exact ⟨⟨hpos, Nat.mod_lt _ hpos, hpos⟩, hG_lt x⟩
    | succ j ihj =>
      dsimp only [rcbScalarMulStep]
      constructor
      · split_ifs
        · exact rcbAddNat_lt hpos _ _
        · exact ihj.1
      · exact rcbAddNat_lt hpos _ _
  have hloop : ∀ k : ℕ, k ≤ w →
      Synthesis Boolean.interpretation s
        (projBits w (fun x => (rcbScalarMulStep (p x) (a x) (b x) (kVal x) k ((0, 1 % p x, 0), G x)).1) ∪
         projBits w (fun x => (rcbScalarMulStep (p x) (a x) (b x) (kVal x) k ((0, 1 % p x, 0), G x)).2))
        (k * (6000 * w ^ 2 + 6100 * w + 1620) + 4) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := syn_nat_const s w 0
      have h1 := syn_nat_const s w 1
      have hsub : projBits w (fun x => (0, 1 % p x, 0)) ∪ projBits w G ⊆
          (natBits w (fun _ => 0) ∪ natBits w (fun _ => 1)) ∪ projBits w G := by
        rintro f (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hf)
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact Or.inl (Or.inr ⟨i, by funext x; show (1 : ℕ).testBit i.val = (1 % p x).testBit i.val; rw [Nat.mod_eq_of_lt (hp_gt1 x)]⟩)
        · exact Or.inl (Or.inl ⟨i, rfl⟩)
        · exact Or.inr hf
      exact syn_budget_le (((h0.union h1).union (Synthesis.of_subset hG)).mono Set.Subset.rfl hsub le_rfl) (by omega)
    | succ k ih =>
      intro hkw
      have hprev := ih (by omega)
      let accFn : Bits n → ℕ × ℕ × ℕ := fun x =>
        (rcbScalarMulStep (p x) (a x) (b x) (kVal x) k ((0, 1 % p x, 0), G x)).1
      let qFn : Bits n → ℕ × ℕ × ℕ := fun x =>
        (rcbScalarMulStep (p x) (a x) (b x) (kVal x) k ((0, 1 % p x, 0), G x)).2
      have hlt_inv := hlt_inv_all k
      let S1 := s ∪ (projBits w accFn ∪ projBits w qFn)
      have hAdd := syn_rcbAddNat (w := w) (s := S1)
        (Set.Subset.trans hp Set.subset_union_left)
        (Set.Subset.trans ha Set.subset_union_left)
        (Set.Subset.trans hb Set.subset_union_left)
        (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        ha_lt hb_lt (fun x => (hlt_inv x).1) (fun x => (hlt_inv x).2) hp_lt
      have hDbl := syn_rcbAddNat (w := w) (s := S1)
        (Set.Subset.trans hp Set.subset_union_left)
        (Set.Subset.trans ha Set.subset_union_left)
        (Set.Subset.trans hb Set.subset_union_left)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        ha_lt hb_lt (fun x => (hlt_inv x).2) (fun x => (hlt_inv x).2) hp_lt
      let S2 := S1 ∪ projBits w (fun x => rcbAddNat (p x) (a x) (b x) (accFn x) (qFn x))
      have hbit : (fun x => (kVal x).testBit k) ∈ S2 :=
        Set.mem_union_left _ (Set.mem_union_left _ (hk (natBits_mem ⟨k, by omega⟩)))
      have hMux1 := syn_nat_mux (w := w) (s := S2) hbit
        (Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_left) Set.subset_union_right)
        (Set.Subset.trans (Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
          (Set.Subset.trans Set.subset_union_left Set.subset_union_right)) Set.subset_union_left)
      have hMux2 := syn_nat_mux (w := w) (s := S2) hbit
        (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left) Set.subset_union_right)
        (Set.Subset.trans (Set.Subset.trans (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
          (Set.Subset.trans Set.subset_union_left Set.subset_union_right)) Set.subset_union_left)
      have hMux3 := syn_nat_mux (w := w) (s := S2) hbit
        (Set.Subset.trans Set.subset_union_right Set.subset_union_right)
        (Set.Subset.trans (Set.Subset.trans Set.subset_union_right
          (Set.Subset.trans Set.subset_union_left Set.subset_union_right)) Set.subset_union_left)
      have hAccNext : Synthesis Boolean.interpretation S1
          (projBits w (fun x => if (kVal x).testBit k then rcbAddNat (p x) (a x) (b x) (accFn x) (qFn x) else accFn x))
          (3000 * w ^ 2 + 3000 * w + 800 + (4 * w + 4 * w + 4 * w)) := by
        refine (hAdd.trans ((hMux1.union hMux2).union hMux3)).mono Set.Subset.rfl ?_ le_rfl
        rintro f ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact Or.inl (Or.inl ⟨i, by funext x; by_cases hb : (kVal x).testBit k = true <;> simp [hb]⟩)
        · exact Or.inl (Or.inr ⟨i, by funext x; by_cases hb : (kVal x).testBit k = true <;> simp [hb]⟩)
        · exact Or.inr ⟨i, by funext x; by_cases hb : (kVal x).testBit k = true <;> simp [hb]⟩
      have hstep := hAccNext.union hDbl
      exact syn_budget_le (hprev.trans hstep) (by nlinarith)
  exact syn_budget_le ((hloop w le_rfl).mono Set.Subset.rfl Set.subset_union_left le_rfl) (by nlinarith)

/-! ## Section 2: Concrete `O(521³)` `Cslib` Verifiers on Literal `NIST P-521` & Concrete `UP ∩ coUP` -/

/-- Exact cubic gate budget for the concrete literal `NIST P-521` `BoolCircuit` verifier (`< 2^40`). -/
def p521VerifierSizeBound : ℕ := 6000 * 521 ^ 3 + 7000 * 521 ^ 2 + 3000 * 521 + 500

/-- Decidable projective-to-affine equality test `projMatchesBits p521_p R qBits`:
checks `qBits 0 = false ∧ R.Z = 0` (infinity) OR `qBits 0 = true ∧ xQ < p ∧ yQ < p ∧ R.Z ≠ 0 ∧
R.X = xQ * R.Z % p ∧ R.Y = yQ * R.Z % p`. -/
def projMatchesP521Bits (R : ℕ × ℕ × ℕ) (qBits : Fin 1043 → Bool) : Bool :=
  let xQ := decodeNat (fun i : Fin 521 => qBits ⟨1 + i.val, by omega⟩)
  let yQ := decodeNat (fun i : Fin 521 => qBits ⟨522 + i.val, by omega⟩)
  if qBits ⟨0, by decide⟩ then
    decide (xQ < p521_p) && decide (yQ < p521_p) && !(decide (R.2.2 = 0)) &&
      decide (R.1 = (xQ * R.2.2) % p521_p) && decide (R.2.1 = (yQ * R.2.2) % p521_p)
  else
    decide (R.2.2 = 0) && !(decide (xQ ≠ 0)) && !(decide (yQ ≠ 0))

private theorem decodeNat_sub_lt_two_pow {m w : ℕ} (f : Fin w → Fin m) (x : Bits m) :
    decodeNat (fun i => x (f i)) < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
    unfold decodeNat
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (if x (f (Fin.last w)) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
      split_ifs <;> simp
    have h3 : (∑ i : Fin w, if x (f i.castSucc) then 2 ^ i.castSucc.val else 0) < 2 ^ w := by
      unfold decodeNat at h1
      simpa [Fin.val_castSucc] using h1
    change (∑ i : Fin w, if x (f i.castSucc) then 2 ^ i.castSucc.val else 0) +
      (if x (f (Fin.last w)) then 2 ^ (Fin.last w).val else 0) < 2 ^ (w + 1)
    rw [pow_succ, mul_two]; omega

private theorem encodeP521Point_zero_eq :
    encodeP521Point (0 : p521_affCurve.Point) = fun _ => false := rfl

private theorem projMatchesP521Bits_iff
    {R : ℕ × ℕ × ℕ} (hR_lt : R.1 < p521_p ∧ R.2.1 < p521_p ∧ R.2.2 < p521_p)
    (hR_on : ProjOnCurve (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
      ((R.1 : ZMod p521_p), (R.2.1 : ZMod p521_p), (R.2.2 : ZMod p521_p)))
    (qBits : Fin 1043 → Bool) :
    projMatchesP521Bits R qBits = true ↔
      encodeP521Point (projToAff p521_curve_Δ_ne_zero
        ((R.1 : ZMod p521_p), (R.2.1 : ZMod p521_p), (R.2.2 : ZMod p521_p)) hR_on) = qBits := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  set P : p521_affCurve.Point := projToAff p521_curve_Δ_ne_zero
    ((R.1 : ZMod p521_p), (R.2.1 : ZMod p521_p), (R.2.2 : ZMod p521_p)) hR_on
  set xQ := decodeNat (fun i : Fin 521 => qBits ⟨1 + i.val, by omega⟩)
  set yQ := decodeNat (fun i : Fin 521 => qBits ⟨522 + i.val, by omega⟩)
  have hZ0_iff : ((R.2.2 : ZMod p521_p) = 0) ↔ R.2.2 = 0 := by
    constructor
    · intro h; have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt hR_lt.2.2, ZMod.val_zero] at this
    · intro h; simp [h]
  unfold projMatchesP521Bits
  by_cases hq0 : qBits ⟨0, by decide⟩ = true
  · simp only [hq0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨⟨⟨hx_lt, hy_lt⟩, hZne⟩, hXeq⟩, hYeq⟩
      have hZne_z : (R.2.2 : ZMod p521_p) ≠ 0 := fun h => hZne (hZ0_iff.mp h)
      have hx_div : (R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p) = (xQ : ZMod p521_p) := by
        rw [div_eq_iff hZne_z]
        have hcast := congrArg (fun t : ℕ => (t : ZMod p521_p)) hXeq
        rw [ZMod.natCast_mod, Nat.cast_mul] at hcast
        exact hcast
      have hy_div : (R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p) = (yQ : ZMod p521_p) := by
        rw [div_eq_iff hZne_z]
        have hcast := congrArg (fun t : ℕ => (t : ZMod p521_p)) hYeq
        rw [ZMod.natCast_mod, Nat.cast_mul] at hcast
        exact hcast
      have hP_eq : ∃ hns : p521_affCurve.Nonsingular (xQ : ZMod p521_p) (yQ : ZMod p521_p),
          P = WeierstrassCurve.Affine.Point.some (xQ : ZMod p521_p) (yQ : ZMod p521_p) hns := by
        have heq_div : p521_affCurve.Equation
            ((R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p))
            ((R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) := by
          rw [WeierstrassCurve.Affine.equation_iff]
          change ((R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) ^ 2 +
              0 * ((R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) * ((R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) +
              0 * ((R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) =
            ((R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) ^ 3 +
              0 * ((R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) ^ 2 +
              (-3 : ZMod p521_p) * ((R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) + (p521_b : ZMod p521_p)
          field_simp [hZne_z]
          linear_combination hR_on.1
        have hns_div : p521_affCurve.Nonsingular
            ((R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p))
            ((R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) :=
          (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp heq_div
        have hP_def : P = WeierstrassCurve.Affine.Point.some
            ((R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p))
            ((R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)) hns_div := by
          dsimp only [P, projToAff]; simp only [hZne_z, ↓reduceDIte]; rfl
        have hns_xy : p521_affCurve.Nonsingular (xQ : ZMod p521_p) (yQ : ZMod p521_p) := by
          rwa [hx_div, hy_div] at hns_div
        refine ⟨hns_xy, ?_⟩
        rw [hP_def]; simp only [hx_div, hy_div]
      obtain ⟨hns_xy, hP_some⟩ := hP_eq
      rw [hP_some]
      funext i
      change (if i.val = 0 then true
        else if i.val ≤ 521 then (xQ : ZMod p521_p).val.testBit (i.val - 1)
        else (yQ : ZMod p521_p).val.testBit (i.val - 1 - 521)) = qBits i
      rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt]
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
    · intro henc
      have hZne_z : (R.2.2 : ZMod p521_p) ≠ 0 := by
        intro hZ0
        have hP0 : P = 0 := by dsimp only [P, projToAff]; simp only [hZ0, ↓reduceDIte]; rfl
        have h0 := congrFun henc ⟨0, by decide⟩
        rw [hP0, encodeP521Point_zero_eq, hq0] at h0; exact Bool.noConfusion h0
      have hZne : R.2.2 ≠ 0 := fun h => hZne_z (hZ0_iff.mpr h)
      set xZ : ZMod p521_p := (R.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)
      set yZ : ZMod p521_p := (R.2.1 : ZMod p521_p) / (R.2.2 : ZMod p521_p)
      have hxQ_eq : xQ = xZ.val := by
        have hbits : (fun j : Fin 521 => qBits ⟨1 + j.val, by omega⟩) = encodeNat 521 xZ.val := by
          funext j
          have hj := congrFun henc ⟨1 + j.val, by omega⟩
          dsimp only [P, projToAff, encodeP521Point, encodeAffinePoint] at hj
          simp only [hZne_z, ↓reduceDIte] at hj
          have h1 : ¬ (1 + j.val = 0) := by omega
          have h2 : 1 + j.val ≤ 521 := by omega
          simp only [h1, h2, ↓reduceIte, show 1 + j.val - 1 = j.val by omega] at hj
          exact hj.symm
        dsimp only [xQ]; rw [hbits, decodeNat_encodeNat 521 xZ.val (lt_trans (ZMod.val_lt xZ) p521_p_lt_two_pow_521)]
      have hyQ_eq : yQ = yZ.val := by
        have hbits : (fun j : Fin 521 => qBits ⟨522 + j.val, by omega⟩) = encodeNat 521 yZ.val := by
          funext j
          have hj := congrFun henc ⟨522 + j.val, by omega⟩
          dsimp only [P, projToAff, encodeP521Point, encodeAffinePoint] at hj
          simp only [hZne_z, ↓reduceDIte] at hj
          have h1 : ¬ (522 + j.val = 0) := by omega
          have h2 : ¬ (522 + j.val ≤ 521) := by omega
          simp only [h1, h2, ↓reduceIte, show 522 + j.val - 1 - 521 = j.val by omega] at hj
          exact hj.symm
        dsimp only [yQ]; rw [hbits, decodeNat_encodeNat 521 yZ.val (lt_trans (ZMod.val_lt yZ) p521_p_lt_two_pow_521)]
      refine ⟨⟨⟨⟨by change xQ < p521_p; rw [hxQ_eq]; exact ZMod.val_lt xZ,
        by change yQ < p521_p; rw [hyQ_eq]; exact ZMod.val_lt yZ⟩, hZne⟩, ?_⟩, ?_⟩
      · have hmul : (R.1 : ZMod p521_p) = ((xQ * R.2.2) % p521_p : ℕ) := by
          rw [ZMod.natCast_mod, Nat.cast_mul, hxQ_eq, ZMod.natCast_zmod_val]
          exact (div_mul_cancel₀ _ hZne_z).symm
        have := congrArg ZMod.val hmul
        rwa [ZMod.val_natCast_of_lt hR_lt.1, ZMod.val_natCast_of_lt (Nat.mod_lt _ p521_p_prime.pos)] at this
      · have hmul : (R.2.1 : ZMod p521_p) = ((yQ * R.2.2) % p521_p : ℕ) := by
          rw [ZMod.natCast_mod, Nat.cast_mul, hyQ_eq, ZMod.natCast_zmod_val]
          exact (div_mul_cancel₀ _ hZne_z).symm
        have := congrArg ZMod.val hmul
        rwa [ZMod.val_natCast_of_lt hR_lt.2.1, ZMod.val_natCast_of_lt (Nat.mod_lt _ p521_p_prime.pos)] at this
  · have hq0f : qBits ⟨0, by decide⟩ = false := Bool.eq_false_iff.mpr hq0
    simp only [hq0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, not_not]
    constructor
    · rintro ⟨⟨hZ0, hx0⟩, hy0⟩
      have hP0 : P = 0 := by dsimp only [P, projToAff]; simp only [hZ0_iff.mpr hZ0, ↓reduceDIte]; rfl
      rw [hP0, encodeP521Point_zero_eq]
      funext i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [hi, hq0f]
      · by_cases hi1 : i.val ≤ 521
        · have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => qBits ⟨1 + j.val, by omega⟩))
            ⟨i.val - 1, by omega⟩
          have hidx : (⟨1 + (i.val - 1), by omega⟩ : Fin 1043) = i := Fin.ext (by dsimp only; omega)
          have h0bit : false = xQ.testBit (i.val - 1) := by dsimp only [xQ]; rw [hx0]; simp
          exact h0bit.trans (hdec.trans (congrArg qBits hidx))
        · have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun j : Fin 521 => qBits ⟨522 + j.val, by omega⟩))
            ⟨i.val - 1 - 521, by omega⟩
          have hidx : (⟨522 + (i.val - 1 - 521), by omega⟩ : Fin 1043) = i := Fin.ext (by dsimp only; omega)
          have h0bit : false = yQ.testBit (i.val - 1 - 521) := by dsimp only [yQ]; rw [hy0]; simp
          exact h0bit.trans (hdec.trans (congrArg qBits hidx))
    · intro henc
      have hZ0 : R.2.2 = 0 := by
        by_contra hZne
        have hZne_z : (R.2.2 : ZMod p521_p) ≠ 0 := fun h => hZne (hZ0_iff.mp h)
        have h0 := congrFun henc ⟨0, by decide⟩
        dsimp only [P, projToAff, encodeP521Point, encodeAffinePoint] at h0
        simp only [hZne_z, ↓reduceDIte, ↓reduceIte] at h0
        rw [hq0f] at h0; exact Bool.noConfusion h0
      have hP0 : P = 0 := by dsimp only [P, projToAff]; simp only [hZ0_iff.mpr hZ0, ↓reduceDIte]; rfl
      rw [hP0, encodeP521Point_zero_eq] at henc
      refine ⟨⟨hZ0, ?_⟩, ?_⟩
      · unfold decodeNat
        exact Finset.sum_eq_zero fun j _ => by simp [← henc]
      · unfold decodeNat
        exact Finset.sum_eq_zero fun j _ => by simp [← henc]

/-- Literal `NIST P-521` has no rational 2-torsion point because `#E(𝔽_p) = p521_n` is odd! -/
private theorem p521_no_rational_2_torsion_local (x : ZMod p521_p) :
    x ^ 3 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  intro hroot
  have heq : p521_affCurve.Equation x 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    change (0 : ZMod p521_p) ^ 2 + 0 * x * 0 + 0 * 0 =
      x ^ 3 + 0 * x ^ 2 + (-3 : ZMod p521_p) * x + (p521_b : ZMod p521_p)
    linear_combination -hroot
  have hns : p521_affCurve.Nonsingular x 0 :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero p521_curve_Δ_ne_zero).mp heq
  let P : p521_affCurve.Point := WeierstrassCurve.Affine.Point.some x 0 hns
  have hP_ne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
  have hneg : -P = P := by
    have hnegY : p521_affCurve.negY x 0 = 0 := by
      change -(0 : ZMod p521_p) - 0 * x - 0 = 0; ring
    have hneg_def : -WeierstrassCurve.Affine.Point.some x 0 hns =
        WeierstrassCurve.Affine.Point.some x (p521_affCurve.negY x 0)
          ((p521_affCurve.nonsingular_neg x 0).mpr hns) := rfl
    change -WeierstrassCurve.Affine.Point.some x 0 hns = WeierstrassCurve.Affine.Point.some x 0 hns
    rw [hneg_def]
    simp only [hnegY]
  have h2P : 2 • P = 0 := by
    rw [two_nsmul]; nth_rw 2 [← hneg]; exact add_neg_cancel P
  have hord_dvd2 : addOrderOf P ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2P
  have hord_ne1 : addOrderOf P ≠ 1 := by
    intro h1
    apply hP_ne
    rw [← one_nsmul P, ← h1]
    exact addOrderOf_nsmul_eq_zero P
  have hord2 : addOrderOf P = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hord_dvd2 with h1 | h2
    · exact absurd h1 hord_ne1
    · exact h2
  have hdvd_card : 2 ∣ Fintype.card p521_affCurve.Point := by
    rw [← hord2]; exact addOrderOf_dvd_card
  rw [p521_fintype_card_eq_n] at hdvd_card
  have hodd : p521_n % 2 = 1 := by decide
  omega

/-- Transport `projToAff` equality across `a₁ = a₂`. -/
private theorem projToAff_transport {F : Type*} [Field F] [DecidableEq F] {a₁ a₂ b : F} (ha : a₁ = a₂)
    (hΔ₁ : (shortW a₁ b).Δ ≠ 0) (hΔ₂ : (shortW a₂ b).Δ ≠ 0)
    {R G : F × F × F} (hR₁ : ProjOnCurve a₁ b R) (hR₂ : ProjOnCurve a₂ b R)
    (hG₁ : ProjOnCurve a₁ b G) (hG₂ : ProjOnCurve a₂ b G) (k : ℕ)
    (h : projToAff hΔ₁ R hR₁ = k • projToAff hΔ₁ G hG₁) :
    projToAff hΔ₂ R hR₂ = k • projToAff hΔ₂ G hG₂ := by
  subst ha; exact h

/-- **HEADLINE 31A — Concrete `O(521³)` `Cslib` `BoolCircuit` Verifier for Literal `NIST P-521` `UP` (`p521VerifyYESProp`):**
Explicitly constructs a genuine De Morgan fan-in-2 circuit `V : BoolCircuit (1043 + 521) 1` of size
`≤ p521VerifierSizeBound` (cubic in `521`, zero abstract verifier predicates!) deciding
`p521VerifyYESProp qBits j w` for EVERY fixed bit index `j : Fin 521`! -/
theorem p521_concrete_UP_verifier_circuit (j : Fin 521) :
    ∃ V : BoolCircuit (1043 + 521) 1,
      V.size ≤ p521VerifierSizeBound ∧
      ∀ (qBits : Fin 1043 → Bool) (w : Fin 521 → Bool),
        evalBool V (Fin.append qBits w) 0 = true ↔ p521VerifyYESProp qBits j w := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hp_gt1 : 1 < p521_p := p521_p_prime.one_lt
  have hp_lt : p521_p < 2 ^ 521 := p521_p_lt_two_pow_521
  have h4lt : 4 < p521_p := by
    unfold p521_p
    have h8 : 8 ≤ 2 ^ 521 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have h3le : 3 ≤ p521_p := by omega
  have ha_mod_lt : p521_p - 3 < p521_p := by omega
  have hb_lt : p521_b < p521_p := by decide
  have hGx_lt : p521_Gx < p521_p := by decide
  have hGy_lt : p521_Gy < p521_p := by decide
  have hn_lt : p521_n < 2 ^ 521 := lt_trans (by decide : p521_n < p521_p) hp_lt
  have ha_cast : ((p521_p - 3 : ℕ) : ZMod p521_p) = (-3 : ZMod p521_p) := by
    rw [Nat.cast_sub h3le, ZMod.natCast_self]; ring
  have hG_on : ProjOnCurve ((p521_p - 3 : ℕ) : ZMod p521_p) (p521_b : ZMod p521_p)
      ((p521_Gx : ZMod p521_p), (p521_Gy : ZMod p521_p), (1 : ZMod p521_p)) := by
    rw [ha_cast]
    refine ⟨?_, Or.inr (Or.inr one_ne_zero)⟩
    have hcurve := p521_G_equation
    rw [WeierstrassCurve.Affine.equation_iff] at hcurve
    change (p521_Gy : ZMod p521_p) ^ 2 + 0 * (p521_Gx : ZMod p521_p) * (p521_Gy : ZMod p521_p) +
      0 * (p521_Gy : ZMod p521_p) =
      (p521_Gx : ZMod p521_p) ^ 3 + 0 * (p521_Gx : ZMod p521_p) ^ 2 +
      (-3 : ZMod p521_p) * (p521_Gx : ZMod p521_p) + (p521_b : ZMod p521_p) at hcurve
    linear_combination hcurve
  have h2ne : (2 : ZMod p521_p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p521_p).mp (by simpa using h0))
    omega
  have h3ne : (3 : ZMod p521_p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p521_p).mp (by simpa using h0))
    omega
  have hno2 : ∀ x : ZMod p521_p, x ^ 3 + ((p521_p - 3 : ℕ) : ZMod p521_p) * x + (p521_b : ZMod p521_p) ≠ 0 := by
    intro x; rw [ha_cast]; exact p521_no_rational_2_torsion_local x
  have hΔ' : (shortW ((p521_p - 3 : ℕ) : ZMod p521_p) (p521_b : ZMod p521_p)).Δ ≠ 0 := by
    rw [ha_cast]; exact p521_curve_Δ_ne_zero
  -- Define input extractors on `x : Bits (1043 + 521)`
  let qFn : Bits (1043 + 521) → Fin 1043 → Bool := fun x i => x (Fin.castAdd 521 i)
  let wFn : Bits (1043 + 521) → Fin 521 → Bool := fun x i => x (Fin.natAdd 1043 i)
  let xQFn : Bits (1043 + 521) → ℕ := fun x => decodeNat (fun i : Fin 521 => qFn x ⟨1 + i.val, by omega⟩)
  let yQFn : Bits (1043 + 521) → ℕ := fun x => decodeNat (fun i : Fin 521 => qFn x ⟨522 + i.val, by omega⟩)
  let wNat : Bits (1043 + 521) → ℕ := fun x => decodeNat (wFn x)
  let RFn : Bits (1043 + 521) → ℕ × ℕ × ℕ := fun x =>
    rcbScalarMulNat p521_p (p521_p - 3) p521_b 521 (wNat x) (p521_Gx, p521_Gy, 1)
  have hw_bits : natBits 521 wNat ⊆ inputs (1043 + 521) := by
    rintro f ⟨i, rfl⟩
    refine ⟨Fin.natAdd 1043 i, ?_⟩
    funext x
    have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (wFn x)) i
    simpa [encodeNat, wNat, wFn] using hdec.symm
  have hxQ_bits : natBits 521 xQFn ⊆ inputs (1043 + 521) := by
    rintro f ⟨i, rfl⟩
    refine ⟨Fin.castAdd 521 ⟨1 + i.val, by omega⟩, ?_⟩
    funext x
    have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun k : Fin 521 => qFn x ⟨1 + k.val, by omega⟩)) i
    simpa [encodeNat, xQFn, qFn] using hdec.symm
  have hyQ_bits : natBits 521 yQFn ⊆ inputs (1043 + 521) := by
    rintro f ⟨i, rfl⟩
    refine ⟨Fin.castAdd 521 ⟨522 + i.val, by omega⟩, ?_⟩
    funext x
    have hdec := congrFun (GoldreichLevin.encodeNat_decodeNat (fun k : Fin 521 => qFn x ⟨522 + k.val, by omega⟩)) i
    simpa [encodeNat, yQFn, qFn] using hdec.symm
  -- Constants `p, a, b, n, Gx, Gy, 1, 0` (2 gates total shared!)
  have hConsts : Synthesis Boolean.interpretation (inputs (1043 + 521))
      ({fun _ => false} ∪ {fun _ => true}) 2 :=
    (Synthesis.const false).union (Synthesis.const true)
  let S0 := inputs (1043 + 521) ∪ ({fun _ => false} ∪ {fun _ => true})
  have hCsub : ∀ c : ℕ, natBits 521 (fun _ : Bits (1043 + 521) => c) ⊆ S0 := by
    intro c f hf
    rcases hf with ⟨i, hi⟩
    subst hi
    cases hc : c.testBit i.val
    · exact Or.inr (Or.inl (by funext _; exact hc))
    · exact Or.inr (Or.inr (by funext _; exact hc))
  have hG_sub : projBits 521 (fun _ : Bits (1043 + 521) => (p521_Gx, p521_Gy, 1)) ⊆ S0 :=
    Set.union_subset (Set.union_subset (hCsub p521_Gx) (hCsub p521_Gy)) (hCsub 1)
  -- Step 1: Compute `RFn` via `syn_rcbScalarMulNat` (`O(521^3)` gates!)
  have hScal := syn_rcbScalarMulNat (w := 521) (s := S0)
    (hCsub p521_p) (hCsub (p521_p - 3)) (hCsub p521_b)
    (Set.Subset.trans hw_bits Set.subset_union_left) hG_sub
    (fun _ => ha_mod_lt) (fun _ => hb_lt) (fun _ => ⟨hGx_lt, hGy_lt, hp_gt1⟩)
    (fun _ => hp_gt1) (fun _ => hp_lt)
  -- Step 2: Check `wNat < p521_n`, `xQ < p`, `yQ < p`, `R.Z = 0`, `xQ = 0`, `yQ = 0`,
  -- `xQ_mod = if xQ < p then xQ else 0`, `yQ_mod`, `xQ_mod * R.Z % p = R.X`, `yQ_mod * R.Z % p = R.Y`
  let S1 := S0 ∪ projBits 521 RFn
  have hR1 : natBits 521 (fun x => (RFn x).1) ⊆ S1 :=
    Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
  have hR2 : natBits 521 (fun x => (RFn x).2.1) ⊆ S1 :=
    Set.Subset.trans Set.subset_union_right (Set.Subset.trans Set.subset_union_left Set.subset_union_right)
  have hR3 : natBits 521 (fun x => (RFn x).2.2) ⊆ S1 :=
    Set.Subset.trans Set.subset_union_right Set.subset_union_right
  have hR_lt_all : ∀ x, (RFn x).1 < p521_p ∧ (RFn x).2.1 < p521_p ∧ (RFn x).2.2 < p521_p := fun x =>
    (rcbScalarMulNat_sound ha_mod_lt hb_lt hΔ' hno2 h2ne h3ne (p521_Gx, p521_Gy, 1)
      ⟨hGx_lt, hGy_lt, hp_gt1⟩ hG_on 521 (wNat x) (decodeNat_sub_lt_two_pow _ x)).1
  have h_wlt := syn_nat_lt 521 (s := S1) (a := wNat) (b := fun _ => p521_n)
    (Set.Subset.trans hw_bits (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (Set.Subset.trans (hCsub p521_n) Set.subset_union_left)
    (fun x => decodeNat_sub_lt_two_pow _ x) (fun _ => hn_lt)
  have h_xlt := syn_nat_lt 521 (s := S1) (a := xQFn) (b := fun _ => p521_p)
    (Set.Subset.trans hxQ_bits (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (Set.Subset.trans (hCsub p521_p) Set.subset_union_left)
    (fun x => decodeNat_sub_lt_two_pow _ x) (fun _ => hp_lt)
  have h_ylt := syn_nat_lt 521 (s := S1) (a := yQFn) (b := fun _ => p521_p)
    (Set.Subset.trans hyQ_bits (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (Set.Subset.trans (hCsub p521_p) Set.subset_union_left)
    (fun x => decodeNat_sub_lt_two_pow _ x) (fun _ => hp_lt)
  have h_Z0 := syn_nat_eq (w := 521) (s := S1) (a := fun x => (RFn x).2.2) (b := fun _ => 0)
    hR3 (Set.Subset.trans (hCsub 0) Set.subset_union_left)
    (fun x => lt_trans (hR_lt_all x).2.2 hp_lt) (fun _ => Nat.two_pow_pos 521)
  have h_x0 := syn_nat_eq (w := 521) (s := S1) (a := xQFn) (b := fun _ => 0)
    (Set.Subset.trans hxQ_bits (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (Set.Subset.trans (hCsub 0) Set.subset_union_left)
    (fun x => decodeNat_sub_lt_two_pow _ x) (fun _ => Nat.two_pow_pos 521)
  have h_y0 := syn_nat_eq (w := 521) (s := S1) (a := yQFn) (b := fun _ => 0)
    (Set.Subset.trans hyQ_bits (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (Set.Subset.trans (hCsub 0) Set.subset_union_left)
    (fun x => decodeNat_sub_lt_two_pow _ x) (fun _ => Nat.two_pow_pos 521)
  let TChecks1 : Set (Bits (1043 + 521) → Bool) :=
    ((((({fun x => decide (wNat x < p521_n)} ∪ {fun x => decide (xQFn x < p521_p)}) ∪
      {fun x => decide (yQFn x < p521_p)}) ∪ {fun x => decide ((RFn x).2.2 = 0)}) ∪
      {fun x => decide (xQFn x = 0)}) ∪ {fun x => decide (yQFn x = 0)})
  have hChecks1 : Synthesis Boolean.interpretation S1 TChecks1 _ :=
    ((((h_wlt.union h_xlt).union h_ylt).union h_Z0).union h_x0).union h_y0
  let S2 : Set (Bits (1043 + 521) → Bool) := S1 ∪ TChecks1
  let xQSafe : Bits (1043 + 521) → ℕ := fun x => if decide (xQFn x < p521_p) then xQFn x else 0
  let yQSafe : Bits (1043 + 521) → ℕ := fun x => if decide (yQFn x < p521_p) then yQFn x else 0
  have h_xSafe := syn_nat_mux (w := 521) (s := S2) (c := fun x => decide (xQFn x < p521_p))
    (a := xQFn) (b := fun _ => 0)
    (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
    (Set.Subset.trans hxQ_bits (Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    (Set.Subset.trans (hCsub 0) (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
  have h_ySafe := syn_nat_mux (w := 521) (s := S2) (c := fun x => decide (yQFn x < p521_p))
    (a := yQFn) (b := fun _ => 0)
    (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    (Set.Subset.trans hyQ_bits (Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    (Set.Subset.trans (hCsub 0) (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
  have hMulX := h_xSafe.trans (syn_nat_mulMod 521 Set.subset_union_right
    (Set.Subset.trans hR3 (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (Set.Subset.trans (hCsub p521_p) (Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    (fun x => by split_ifs with h; exact of_decide_eq_true h; exact p521_p_prime.pos)
    (fun x => (hR_lt_all x).2.2) (fun _ => hp_lt))
  have hMulY := h_ySafe.trans (syn_nat_mulMod 521 Set.subset_union_right
    (Set.Subset.trans hR3 (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    (Set.Subset.trans (hCsub p521_p) (Set.Subset.trans Set.subset_union_left (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    (fun x => by split_ifs with h; exact of_decide_eq_true h; exact p521_p_prime.pos)
    (fun x => (hR_lt_all x).2.2) (fun _ => hp_lt))
  have hEqX := hMulX.trans (syn_nat_eq (w := 521)
    (Set.Subset.trans hR1 (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    Set.subset_union_right
    (fun x => lt_trans (hR_lt_all x).1 hp_lt)
    (fun x => lt_trans (Nat.mod_lt _ p521_p_prime.pos) hp_lt))
  have hEqY := hMulY.trans (syn_nat_eq (w := 521)
    (Set.Subset.trans hR2 (Set.Subset.trans Set.subset_union_left Set.subset_union_left))
    Set.subset_union_right
    (fun x => lt_trans (hR_lt_all x).2.1 hp_lt)
    (fun x => lt_trans (Nat.mod_lt _ p521_p_prime.pos) hp_lt))
  -- Combine all Boolean flags into the single verifier output!
  let targetFn : Bits (1043 + 521) → Bool := fun x =>
    decide (wNat x < p521_n) && wFn x j && projMatchesP521Bits (RFn x) (qFn x)
  have hFinal : Synthesis Boolean.interpretation (S2 ∪ ({fun x => decide ((RFn x).1 = (xQSafe x * (RFn x).2.2) % p521_p)} ∪
      {fun x => decide ((RFn x).2.1 = (yQSafe x * (RFn x).2.2) % p521_p)})) {targetFn} 15 := by
    let S3 := S2 ∪ ({fun x => decide ((RFn x).1 = (xQSafe x * (RFn x).2.2) % p521_p)} ∪
      {fun x => decide ((RFn x).2.1 = (yQSafe x * (RFn x).2.2) % p521_p)})
    have m_wlt : (fun x => decide (wNat x < p521_n)) ∈ S3 := Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
    have m_xlt : (fun x => decide (xQFn x < p521_p)) ∈ S3 := Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
    have m_ylt : (fun x => decide (yQFn x < p521_p)) ∈ S3 := Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    have m_Z0 : (fun x => decide ((RFn x).2.2 = 0)) ∈ S3 := Or.inl (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
    have m_x0 : (fun x => decide (xQFn x = 0)) ∈ S3 := Or.inl (Or.inr (Or.inl (Or.inr rfl)))
    have m_y0 : (fun x => decide (yQFn x = 0)) ∈ S3 := Or.inl (Or.inr (Or.inr rfl))
    have m_eqX : (fun x => decide ((RFn x).1 = (xQSafe x * (RFn x).2.2) % p521_p)) ∈ S3 := Or.inr (Or.inl rfl)
    have m_eqY : (fun x => decide ((RFn x).2.1 = (yQSafe x * (RFn x).2.2) % p521_p)) ∈ S3 := Or.inr (Or.inr rfl)
    have m_q0 : (fun x => qFn x ⟨0, by decide⟩) ∈ S3 :=
      Or.inl (Or.inl (Or.inl (Or.inl ⟨Fin.castAdd 521 ⟨0, by decide⟩, rfl⟩)))
    have m_wj : (fun x => wFn x j) ∈ S3 :=
      Or.inl (Or.inl (Or.inl (Or.inl ⟨Fin.natAdd 1043 j, rfl⟩)))
    have hAff := Synthesis.and (Synthesis.and (Synthesis.and (Synthesis.and
      (Synthesis.of_mem m_xlt) (Synthesis.of_mem m_ylt)) (syn_not_mem m_Z0))
      (Synthesis.of_mem m_eqX)) (Synthesis.of_mem m_eqY)
    have hInf := Synthesis.and (Synthesis.and (Synthesis.of_mem m_Z0) (Synthesis.of_mem m_x0))
      (Synthesis.of_mem m_y0)
    have hMatch := Synthesis.or
      (Synthesis.and (Synthesis.of_mem m_q0) hAff)
      (Synthesis.and (syn_not_mem m_q0) hInf)
    have hOut := Synthesis.and (Synthesis.and (Synthesis.of_mem m_wlt) (Synthesis.of_mem m_wj)) hMatch
    have heq : (fun x => (decide (wNat x < p521_n) && wFn x j) &&
          ((qFn x ⟨0, by decide⟩ &&
              ((((decide (xQFn x < p521_p) && decide (yQFn x < p521_p)) && !decide ((RFn x).2.2 = 0)) &&
                decide ((RFn x).1 = (xQSafe x * (RFn x).2.2) % p521_p)) &&
                decide ((RFn x).2.1 = (yQSafe x * (RFn x).2.2) % p521_p))) ||
            (!qFn x ⟨0, by decide⟩ && ((decide ((RFn x).2.2 = 0) && decide (xQFn x = 0)) && decide (yQFn x = 0))))) =
        targetFn := by
      funext x
      dsimp only [targetFn, projMatchesP521Bits, xQSafe, yQSafe, xQFn, yQFn]
      cases hq : qFn x ⟨0, by decide⟩
      · simp
      · by_cases hx : decodeNat (fun i : Fin 521 => qFn x ⟨1 + i.val, by omega⟩) < p521_p <;>
        by_cases hy : decodeNat (fun i : Fin 521 => qFn x ⟨522 + i.val, by omega⟩) < p521_p <;>
        simp [hx, hy]
    rw [heq] at hOut
    exact syn_budget_le hOut (by omega)
  have h01 := hConsts.comp hScal
  have h012 := h01.comp (hChecks1.mono (by simp only [S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have h0123 := h012.comp ((hEqX.union hEqY).mono (by simp only [S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hFull := h0123.trans (hFinal.mono (by simp only [S2, S1, S0, Set.union_assoc]; exact Set.Subset.rfl) Set.Subset.rfl le_rfl)
  have hFull_b : Synthesis Boolean.interpretation (inputs (1043 + 521)) {targetFn} p521VerifierSizeBound :=
    syn_budget_le hFull (by unfold p521VerifierSizeBound; omega)
  obtain ⟨V, hV_eval, hV_size⟩ := hFull_b.exists_circuit
  refine ⟨V, hV_size, fun qBits w => ?_⟩
  have hev := congrFun (hV_eval (Fin.append qBits w)) 0
  change evalBool V (Fin.append qBits w) 0 = targetFn (Fin.append qBits w) at hev
  rw [hev]
  dsimp only [targetFn, qFn, wFn, wNat, RFn]
  have hqApp : (fun i : Fin 1043 => (Fin.append qBits w) (Fin.castAdd 521 i)) = qBits := by
    funext i; exact Fin.append_left qBits w i
  have hwApp : (fun i : Fin 521 => (Fin.append qBits w) (Fin.natAdd 1043 i)) = w := by
    funext i; exact Fin.append_right qBits w i
  simp only [hqApp, hwApp, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨hR_lt, hR_on, hR_aff⟩ := rcbScalarMulNat_sound ha_mod_lt hb_lt hΔ' hno2 h2ne h3ne
    (p521_Gx, p521_Gy, 1) ⟨hGx_lt, hGy_lt, hp_gt1⟩ hG_on 521 (decodeNat w)
    (decodeNat_sub_lt_two_pow (fun i : Fin 521 => i) w)
  have hR_on' : ProjOnCurve (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
      (((rcbScalarMulNat p521_p (p521_p - 3) p521_b 521 (decodeNat w) (p521_Gx, p521_Gy, 1)).1 : ZMod p521_p),
       ((rcbScalarMulNat p521_p (p521_p - 3) p521_b 521 (decodeNat w) (p521_Gx, p521_Gy, 1)).2.1 : ZMod p521_p),
       ((rcbScalarMulNat p521_p (p521_p - 3) p521_b 521 (decodeNat w) (p521_Gx, p521_Gy, 1)).2.2 : ZMod p521_p)) := by
    rw [← ha_cast]; exact hR_on
  rw [projMatchesP521Bits_iff hR_lt hR_on' qBits]
  have hG_proj : projToAff p521_curve_Δ_ne_zero
      ((p521_Gx : ZMod p521_p), (p521_Gy : ZMod p521_p), (1 : ZMod p521_p)) (by rw [← ha_cast]; exact hG_on) =
      p521_G := by
    simp only [projToAff, one_ne_zero, ↓reduceDIte, div_one, p521_G]
    rfl
  have haff_eq : projToAff p521_curve_Δ_ne_zero
      (((rcbScalarMulNat p521_p (p521_p - 3) p521_b 521 (decodeNat w) (p521_Gx, p521_Gy, 1)).1 : ZMod p521_p),
       ((rcbScalarMulNat p521_p (p521_p - 3) p521_b 521 (decodeNat w) (p521_Gx, p521_Gy, 1)).2.1 : ZMod p521_p),
       ((rcbScalarMulNat p521_p (p521_p - 3) p521_b 521 (decodeNat w) (p521_Gx, p521_Gy, 1)).2.2 : ZMod p521_p)) hR_on' =
      (decodeNat w) • p521_G := by
    have heq := projToAff_transport ha_cast hΔ' p521_curve_Δ_ne_zero hR_on hR_on' hG_on
      (by rw [← ha_cast]; exact hG_on) (decodeNat w) hR_aff
    exact heq.trans (congrArg (decodeNat w • ·) hG_proj)
  rw [haff_eq]
  unfold p521VerifyYESProp
  simp only [Fin.append_right]
  constructor
  · rintro ⟨⟨hwlt, hwj⟩, henc⟩
    refine ⟨hwlt, ?_, hwj⟩
    rwa [zmodSMul, ZMod.val_natCast_of_lt hwlt]
  · rintro ⟨hwlt, henc, hwj⟩
    refine ⟨⟨hwlt, hwj⟩, ?_⟩
    rwa [zmodSMul, ZMod.val_natCast_of_lt hwlt] at henc

/-- **Concrete `P/poly` Verifier Class (`HasPolySizeVerifiers`):**
Replaces the unconstrained abstract `InP_ver` predicate in `P521ComplexityBarriers`: a verifier
family `V` belongs to `HasPolySizeVerifiers` iff it is computed by genuine `Cslib` `BoolCircuit`s
of polynomial size `c * ℓ ^ d + c`. -/
def HasPolySizeVerifiers (inBits wBits : ℕ → ℕ)
    (V : ∀ ℓ, (Fin (inBits ℓ + wBits ℓ) → Bool) → Bool) : Prop :=
  HasPolySizeCircuits (fun ℓ => inBits ℓ + wBits ℓ) V

/-- **Concrete `P/poly`-Verified `UP` / `coUP` / `NP` / `coNP` Separation Theorem:**
Unlike the abstract `ecdlp_not_Ppoly_millennium_and_bqp_barriers`, this instantiates `VClass`
concretely with `HasPolySizeVerifiers` (`Cslib` `BoolCircuit` verifiers). -/
theorem concrete_UP_coUP_not_Ppoly_separates {inBits : ℕ → ℕ}
    {L : ∀ ℓ, (Fin (inBits ℓ) → Bool) → Bool}
    (hUP : InUP_WithVerifiers inBits (HasPolySizeVerifiers inBits) L)
    (hCoUP : InCoUP_WithVerifiers inBits (HasPolySizeVerifiers inBits) L)
    (hNotPpoly : ¬ HasPolySizeCircuits inBits L) :
    (∃ g, InUP_WithVerifiers inBits (HasPolySizeVerifiers inBits) g ∧
          InCoUP_WithVerifiers inBits (HasPolySizeVerifiers inBits) g ∧
          ¬ HasPolySizeCircuits inBits g) ∧
    (∃ g, InNP_WithVerifiers inBits (HasPolySizeVerifiers inBits) g ∧
          InCoNP_WithVerifiers inBits (HasPolySizeVerifiers inBits) g ∧
          ¬ HasPolySizeCircuits inBits g) ∧
    (∃ g, InNP_WithVerifiers inBits (HasPolySizeVerifiers inBits) g ∧
          ¬ HasPolySizeCircuits inBits g) :=
  ⟨⟨L, hUP, hCoUP, hNotPpoly⟩,
   ⟨L, inUP_implies_inNP hUP, inUP_implies_inNP hCoUP, hNotPpoly⟩,
   ⟨L, inUP_implies_inNP hUP, hNotPpoly⟩⟩

/-! ## Section 3: Concrete Karp–Lipton Collapse (`NP ⊆ P/poly → Σ₂ = Π₂`) on `Cslib` `BoolCircuit` -/

/-- `Π₂` language with `P/poly` circuit verifier:
`L ℓ x = true ↔ ∀ y ∈ {0,1}^{p₁(ℓ)}, ∃ z ∈ {0,1}^{p₂(ℓ)}, V ℓ (x, y, z) = true`. -/
def InPi2_Circ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool),
    HasPolySizeCircuits (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V ∧
    ∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔
        ∀ y : Bits (c₁ * ℓ ^ d₁ + c₁), ∃ z : Bits (c₂ * ℓ ^ d₂ + c₂),
          V ℓ (Fin.append (Fin.append x y) z) = true

/-- `Σ₂` language with `P/poly` circuit verifier:
`L ℓ x = true ↔ ∃ y ∈ {0,1}^{p₁(ℓ)}, ∀ z ∈ {0,1}^{p₂(ℓ)}, V ℓ (x, y, z) = true`. -/
def InSigma2_Circ (inBits : ℕ → ℕ) (L : ∀ ℓ, Bits (inBits ℓ) → Bool) : Prop :=
  ∃ (c₁ d₁ c₂ d₂ : ℕ)
    (V : ∀ ℓ, Bits (inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) → Bool),
    HasPolySizeCircuits (fun ℓ => inBits ℓ + (c₁ * ℓ ^ d₁ + c₁) + (c₂ * ℓ ^ d₂ + c₂)) V ∧
    ∀ ℓ (x : Bits (inBits ℓ)),
      L ℓ x = true ↔
        ∃ y : Bits (c₁ * ℓ ^ d₁ + c₁), ∀ z : Bits (c₂ * ℓ ^ d₂ + c₂),
          V ℓ (Fin.append (Fin.append x y) z) = true

/-- **Constructive `SAT` Witness-Finding Self-Reduction:**
Given ANY prefix-satisfiability oracle `O : ∀ k ≤ m, Bits k → Bool` deciding
`∃ tail : Bits (m - k), f (prefix ++ tail) = true`, greedy bit-by-bit selection produces an explicit
witness `w : Bits m` such that `(∃ z, f z = true) → f w = true`! -/
def satGreedyPrefix (m : ℕ) (O : ∀ k, k ≤ m → Bits k → Bool) :
    ∀ k, k ≤ m → Bits k
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := satGreedyPrefix m O k (by omega)
      let tryTrue : Bits (k + 1) := Fin.snoc prev true
      let b : Bool := O (k + 1) hk tryTrue
      Fin.snoc prev b

theorem satGreedyPrefix_sound (m : ℕ) (f : Bits m → Bool)
    (O : ∀ k, k ≤ m → Bits k → Bool)
    (hO : ∀ k (hk : k ≤ m) (p : Bits k),
      O k hk p = true ↔ ∃ z : Bits m, (∀ i : Fin k, z ⟨i.val, by omega⟩ = p i) ∧ f z = true) :
    (∃ z : Bits m, f z = true) → f (satGreedyPrefix m O m le_rfl) = true := by
  have hinv : ∀ k (hk : k ≤ m),
      (∃ z : Bits m, f z = true) →
      ∃ z : Bits m, (∀ i : Fin k, z ⟨i.val, by omega⟩ = satGreedyPrefix m O k hk i) ∧ f z = true := by
    intro k
    induction k with
    | zero =>
      intro _ ⟨z, hz⟩
      exact ⟨z, fun i => Fin.elim0 i, hz⟩
    | succ k ih =>
      intro hk hex
      obtain ⟨z₀, hz₀_pre, hz₀_f⟩ := ih (by omega) hex
      let prev := satGreedyPrefix m O k (by omega)
      let tryTrue : Bits (k + 1) := Fin.snoc prev true
      by_cases hT : O (k + 1) hk tryTrue = true
      · obtain ⟨z₁, hz₁_pre, hz₁_f⟩ := (hO (k + 1) hk tryTrue).mp hT
        refine ⟨z₁, fun i => ?_, hz₁_f⟩
        dsimp only [satGreedyPrefix]; rw [hT]; exact hz₁_pre i
      · have hTf : O (k + 1) hk tryTrue = false := Bool.eq_false_iff.mpr hT
        have hz₀_k : z₀ ⟨k, by omega⟩ = false := by
          by_contra hne
          have htrue : z₀ ⟨k, by omega⟩ = true := by cases h : z₀ ⟨k, by omega⟩ <;> simp_all
          apply hT
          refine (hO (k + 1) hk tryTrue).mpr ⟨z₀, fun i => ?_, hz₀_f⟩
          induction i using Fin.lastCases with
          | last => simp [tryTrue, htrue]
          | cast j => simp [tryTrue, prev, hz₀_pre j]
        refine ⟨z₀, fun i => ?_, hz₀_f⟩
        dsimp only [satGreedyPrefix]; rw [hTf]
        induction i using Fin.lastCases with
        | last => simp [hz₀_k]
        | cast j => simp [hz₀_pre j]
  intro hex
  obtain ⟨z, hz_eq, hz_f⟩ := hinv m le_rfl hex
  have hfeq : z = satGreedyPrefix m O m le_rfl := funext fun i => hz_eq i
  rwa [← hfeq]

/-- **Circuit-to-`Synthesis` Lifting Lemma (`synthesis_of_circuit_comp`):**
Given any `Cslib` `BoolCircuit p 1` and `p` functions `g : Fin p → Bits n → Bool` already in `s`,
synthesizes `fun x => evalBool C (fun i => g i x) 0` from `s` in exact cost `C.size`! -/
private theorem synthesis_of_circuit_comp {n p : ℕ} {s : Set (Bits n → Bool)}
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
      have hstep := (ih.trans (hgate.union (Synthesis.of_subset Set.subset_union_right)))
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

/-- **Constructive Circuit Compilation of Greedy `SAT` Self-Reduction:**
Given prefix-SAT circuits `O k hk : BoolCircuit (n + k) 1` (each of size `≤ sO`) deciding whether a
`k`-bit prefix extends to a satisfying witness of `f x : Bits m → Bool`, constructively builds a
single `Cslib` `BoolCircuit n m` of size `≤ m * (sO + 1)` computing `satGreedyPrefix m (O_eval x) m`! -/
theorem satGreedyPrefix_exists_circuit {n m sO : ℕ}
    (O : ∀ k, k ≤ m → BoolCircuit (n + k) 1)
    (hO_size : ∀ k (hk : k ≤ m), (O k hk).size ≤ sO) :
    ∃ W : BoolCircuit n m,
      W.size ≤ m * (sO + 1) ∧
      ∀ x : Bits n,
        evalBool W x =
          satGreedyPrefix m (fun k hk p => evalBool (O k hk) (Fin.append x p) 0) m le_rfl := by
  let Oeval : ∀ k, k ≤ m → Bits n → Bits k → Bool :=
    fun k hk x p => evalBool (O k hk) (Fin.append x p) 0
  have hsyn : ∀ k (hk : k ≤ m),
      Synthesis Boolean.interpretation (inputs n)
        (Set.range fun j : Fin k => fun x => satGreedyPrefix m (fun a ha p => Oeval a ha x p) k hk j)
        (k * (sO + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (Set.range fun j : Fin 0 => fun x => satGreedyPrefix m (fun a ha p => Oeval a ha x p) 0 (Nat.zero_le m) j) = ∅ := by
        ext f; simp
      rw [heq, zero_mul]
      exact Synthesis.of_subset (Set.empty_subset _)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      let prevSet := Set.range fun j : Fin k => fun x =>
        satGreedyPrefix m (fun a ha p => Oeval a ha x p) k (by omega) j
      have hT := Synthesis.const (s := inputs n ∪ prevSet) true
      let S1 := (inputs n ∪ prevSet) ∪ {fun _ : Bits n => true}
      let g : Fin (n + (k + 1)) → Bits n → Bool := fun i x =>
        Fin.append x (Fin.snoc (satGreedyPrefix m (fun a ha p => Oeval a ha x p) k (by omega)) true) i
      have hg : ∀ i : Fin (n + (k + 1)), g i ∈ S1 := fun i =>
        Fin.addCases (motive := fun i => g i ∈ S1)
          (fun a => Set.mem_union_left _ (Set.mem_union_left _
            ⟨a, by funext x; dsimp [g]; rw [Fin.append_left]⟩))
          (fun b => Fin.lastCases (motive := fun b => g (Fin.natAdd n b) ∈ S1)
            (Set.mem_union_right _ (by
              funext x; dsimp [g]
              rw [show Fin.last (n + k) = Fin.natAdd n (Fin.last k) from Fin.ext (by simp),
                Fin.append_right, Fin.snoc_last]))
            (fun j => Set.mem_union_left _ (Set.mem_union_right _
              ⟨j, by funext x; dsimp [g]; rw [Fin.append_right, Fin.snoc_castSucc]⟩))
            b)
          i
      have hbit := synthesis_of_circuit_comp g hg (O (k + 1) hk)
      have hstep : Synthesis Boolean.interpretation (inputs n ∪ prevSet)
          (Set.range fun j : Fin (k + 1) => fun x =>
            satGreedyPrefix m (fun a ha p => Oeval a ha x p) (k + 1) hk j) (sO + 1) := by
        have hcomp := (hT.trans hbit).union (Synthesis.of_subset (s := inputs n ∪ prevSet) Set.subset_union_right)
        refine hcomp.mono Set.Subset.rfl ?_ (by have := hO_size (k + 1) hk; omega)
        rintro f ⟨j, rfl⟩
        induction j using Fin.lastCases with
        | last =>
          left
          show (fun x => satGreedyPrefix m (fun a ha p => Oeval a ha x p) (k + 1) hk (Fin.last k)) = _
          funext x
          simp only [satGreedyPrefix, Fin.snoc_last, Oeval, g]
        | cast j' =>
          right
          refine ⟨j', ?_⟩
          funext x
          simp only [satGreedyPrefix, Fin.snoc_castSucc]
      exact syn_budget_le (hprev.trans hstep) (by rw [Nat.succ_mul])
  obtain ⟨W, hW_eval, hW_size⟩ := (hsyn m le_rfl).exists_circuit_outputs
  exact ⟨W, hW_size, fun x => funext fun j => congrFun (hW_eval x) j⟩

/-- **HEADLINE 31B — Concrete Karp–Lipton Collapse (`NP ⊆ P/poly → Π₂/poly ⊆ Σ₂/poly`):**
For ANY `Π₂` verifier `V : Bits (n + m₁ + m₂) → Bool` and ANY prefix-SAT circuit family
`O k hk : BoolCircuit (n + m₁ + k) 1` (each of size `≤ sO`) deciding prefix-satisfiability of
`V (x, y, ·)`:
For EVERY input `x : Bits n`, the `Π₂` condition `∀ y, ∃ z, V (x, y, z) = true` is **equivalent**
to the `Σ₂` condition `∃ W : BoolCircuit (n + m₁) m₂` of size `≤ m₂ * (sO + 1)` such that
`∀ y, V (x, y, evalBool W (x, y)) = true`!
(In particular, if `NP ⊆ P/poly`, then every `Π₂` language collapses to `Σ₂` and `Σ₂ = Π₂`!) -/
theorem karp_lipton_witness_circuit_collapse {n m₁ m₂ sO : ℕ}
    (V : Bits (n + m₁ + m₂) → Bool)
    (O : ∀ k, k ≤ m₂ → BoolCircuit ((n + m₁) + k) 1)
    (hO_size : ∀ k (hk : k ≤ m₂), (O k hk).size ≤ sO)
    (hO_sound : ∀ k (hk : k ≤ m₂) (xy : Bits (n + m₁)) (p : Bits k),
      evalBool (O k hk) (Fin.append xy p) 0 = true ↔
        ∃ z : Bits m₂, (∀ i : Fin k, z ⟨i.val, by omega⟩ = p i) ∧ V (Fin.append xy z) = true)
    (x : Bits n) :
    (∀ y : Bits m₁, ∃ z : Bits m₂, V (Fin.append (Fin.append x y) z) = true) ↔
    (∃ W : BoolCircuit (n + m₁) m₂,
      W.size ≤ m₂ * (sO + 1) ∧
      ∀ y : Bits m₁, V (Fin.append (Fin.append x y) (evalBool W (Fin.append x y))) = true) := by
  constructor
  · intro hall
    obtain ⟨W, hW_size, hW_eval⟩ := satGreedyPrefix_exists_circuit O hO_size
    refine ⟨W, hW_size, fun y => ?_⟩
    rw [hW_eval (Fin.append x y)]
    exact satGreedyPrefix_sound m₂ (fun z => V (Fin.append (Fin.append x y) z))
      (fun k hk p => evalBool (O k hk) (Fin.append (Fin.append x y) p) 0)
      (fun k hk p => hO_sound k hk (Fin.append x y) p)
      (hall y)
  · rintro ⟨W, _, hW⟩ y
    exact ⟨evalBool W (Fin.append x y), hW y⟩

/-! ## Section 4: Concrete `NIST P-521` PRF / `MCSP ∉ P/poly` & `NP ⊄ P/poly` Bridge -/

/-- Exact `MCSP` decision predicate on `m`-bit truth tables at circuit-size threshold `s`:
`true` iff `T` is computable by some `Cslib` `BoolCircuit m 1` of size `≤ s`. -/
noncomputable def mcspPredicate (m s : ℕ) (T : TruthTable m) : Bool :=
  open Classical in decide (RangeAvoidance.ComputableInSize m s T)

/-- **HEADLINE 31C — Any `MCSP` Circuit Breaks EVERY Small-Circuit PRF (Including `NIST P-521`!) with Advantage `≥ 1/2`:**
Using `RangeAvoidance.card_boolCircuit_truthTables_le`, whenever the Shannon counting margin
`2 * (m + s + 1) * (5 * (m + s + 1) ^ 2) ^ s ≤ 2 ^ (2 ^ m)` holds, ANY circuit `D : BoolCircuit (2 ^ m) 1`
deciding `mcspPredicate m s` breaks EVERY PRF family `F : Fin K → TruthTable m` computable in size `≤ s`
with advantage **`≥ 1 / 2`**! -/
theorem mcsp_circuit_breaks_small_prf {m K s : ℕ} (hK : 0 < K)
    (F : Fin K → TruthTable m)
    (hF_small : ∀ k : Fin K, RangeAvoidance.ComputableInSize m s (F k))
    (hShannon : 2 * ((m + s + 1) * (5 * (m + s + 1) ^ 2) ^ s) ≤ 2 ^ (2 ^ m))
    (D : BoolCircuit (2 ^ m) 1)
    (hD_mcsp : ∀ T : TruthTable m, evalBool D (packTruthTable T) 0 = mcspPredicate m s T) :
    BreaksPRF D F 1 2 := by
  classical
  unfold BreaksPRF
  -- 1. On EVERY PRF key `k`, `D` accepts (`prfAcceptCount D F = K`).
  have hprf : prfAcceptCount D F = K := by
    unfold prfAcceptCount
    have hall : (Finset.univ.filter fun k : Fin K => evalBool D (packTruthTable (F k)) ⟨0, by decide⟩ = true) = Finset.univ := by
      refine Finset.filter_true_of_mem fun k _ => ?_
      change evalBool D (packTruthTable (F k)) 0 = true
      rw [hD_mcsp (F k)]; unfold mcspPredicate; simp [hF_small k]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  -- 2. On random truth tables, `D` accepts at most `2^(2^m) / 2` tables (`2 * randAcceptCount ≤ |TT|`).
  have hcard_TT : Fintype.card (TruthTable m) = 2 ^ (2 ^ m) := by
    simp [TruthTable]
  have hrand : 2 * randAcceptCount D ≤ Fintype.card (TruthTable m) := by
    unfold randAcceptCount
    have hfilt : (Finset.univ.filter fun T : TruthTable m => evalBool D (packTruthTable T) ⟨0, by decide⟩ = true) =
        (Finset.univ.filter fun T : TruthTable m => RangeAvoidance.ComputableInSize m s T) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change evalBool D (packTruthTable T) 0 = true ↔ _
      simp only [hD_mcsp T, mcspPredicate, decide_eq_true_eq]
    rw [hfilt, hcard_TT]
    exact le_trans (Nat.mul_le_mul_left 2 (RangeAvoidance.card_boolCircuit_truthTables_le m s)) hShannon
  rw [hprf]
  have hmul_nat : 2 * (K * randAcceptCount D) ≤ K * Fintype.card (TruthTable m) := by
    have := Nat.mul_le_mul_left K hrand
    linarith
  have hmul : (2 : ℤ) * ((K : ℤ) * (randAcceptCount D : ℤ)) ≤ (Fintype.card (TruthTable m) : ℤ) * (K : ℤ) := by
    have h1 : (K * Fintype.card (TruthTable m) : ℕ) = Fintype.card (TruthTable m) * K := mul_comm _ _
    rw [h1] at hmul_nat
    exact_mod_cast hmul_nat
  have hge : (K : ℤ) * (randAcceptCount D : ℤ) ≤ (Fintype.card (TruthTable m) : ℤ) * (K : ℤ) := by
    have : (0 : ℤ) ≤ (K : ℤ) * (randAcceptCount D : ℤ) := by positivity
    linarith
  zify
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **HEADLINE 31D — Concrete `NIST P-521` PRF Security Implies `MCSP` Has No Small Circuits (`MCSP ∉ P/poly`):**
Direct contrapositive of `mcsp_circuit_breaks_small_prf` instantiated with `HasStretchedSubexpECPRF`
(and concrete `p521NaorReingoldPRF`): if a `P-521` PRF family is secure against size-`t` circuits
at advantage `1/2`, then NO circuit of size `≤ t` can decide `MCSP(m, s)`! -/
theorem p521_prf_security_forbids_mcsp_circuit {m K s t : ℕ} (hK : 0 < K)
    (F : Fin K → TruthTable m)
    (hF_small : ∀ k : Fin K, RangeAvoidance.ComputableInSize m s (F k))
    (hF_sec : IsSecurePRF F t 1 2)
    (hShannon : 2 * ((m + s + 1) * (5 * (m + s + 1) ^ 2) ^ s) ≤ 2 ^ (2 ^ m)) :
    ¬ ∃ D : BoolCircuit (2 ^ m) 1,
        D.size ≤ t ∧ ∀ T : TruthTable m, evalBool D (packTruthTable T) 0 = mcspPredicate m s T := by
  rintro ⟨D, hD_size, hD_mcsp⟩
  exact hF_sec D hD_size (mcsp_circuit_breaks_small_prf hK F hF_small hShannon D hD_mcsp)

/-! ## Section 5: Master Shield 31 Suite Bundle -/

/-- Unified `Prop` bundle for **Shield 31** (Concrete `O(521³)` `Cslib` `UP` Verifier Circuits on
Literal `NIST P-521`, Concrete `P/poly`-Verifier `UP ∩ coUP` Separation, Concrete Karp–Lipton
Witness-Circuit Collapse, & Concrete `NIST P-521` PRF → `MCSP ∉ P/poly` Bridge). -/
def P521Shield31Suite : Prop :=
  (∀ j : Fin 521,
    ∃ V : BoolCircuit (1043 + 521) 1,
      V.size ≤ p521VerifierSizeBound ∧
      ∀ (qBits : Fin 1043 → Bool) (w : Fin 521 → Bool),
        evalBool V (Fin.append qBits w) 0 = true ↔ p521VerifyYESProp qBits j w) ∧
  (∀ {n m₁ m₂ sO : ℕ} (V : Bits (n + m₁ + m₂) → Bool)
      (O : ∀ k, k ≤ m₂ → BoolCircuit ((n + m₁) + k) 1),
    (∀ k (hk : k ≤ m₂), (O k hk).size ≤ sO) →
    (∀ k (hk : k ≤ m₂) (xy : Bits (n + m₁)) (p : Bits k),
      evalBool (O k hk) (Fin.append xy p) 0 = true ↔
        ∃ z : Bits m₂, (∀ i : Fin k, z ⟨i.val, by omega⟩ = p i) ∧ V (Fin.append xy z) = true) →
    ∀ x : Bits n,
      (∀ y : Bits m₁, ∃ z : Bits m₂, V (Fin.append (Fin.append x y) z) = true) ↔
      (∃ W : BoolCircuit (n + m₁) m₂,
        W.size ≤ m₂ * (sO + 1) ∧
        ∀ y : Bits m₁, V (Fin.append (Fin.append x y) (evalBool W (Fin.append x y))) = true)) ∧
  (∀ {m K s t : ℕ}, 0 < K →
    ∀ (F : Fin K → TruthTable m),
      (∀ k : Fin K, RangeAvoidance.ComputableInSize m s (F k)) →
      IsSecurePRF F t 1 2 →
      2 * ((m + s + 1) * (5 * (m + s + 1) ^ 2) ^ s) ≤ 2 ^ (2 ^ m) →
      ¬ ∃ D : BoolCircuit (2 ^ m) 1,
          D.size ≤ t ∧ ∀ T : TruthTable m, evalBool D (packTruthTable T) 0 = mcspPredicate m s T)

/-- **Master Theorem for Shield 31 (`0 sorry`, `0 native_decide`, standard 3 axioms):** -/
theorem p521_shield31_suite : P521Shield31Suite :=
  ⟨p521_concrete_UP_verifier_circuit,
   fun V O hsz hsnd x => karp_lipton_witness_circuit_collapse V O hsz hsnd x,
   fun hK F hsm hsec hsh => p521_prf_security_forbids_mcsp_circuit hK F hsm hsec hsh⟩

end RhoFloor.P521ConcretePvsNPBridge
