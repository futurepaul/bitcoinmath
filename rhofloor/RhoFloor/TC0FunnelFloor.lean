module

public import RhoFloor.LayerSliceMCFloor
public import RhoFloor.ConcreteCircuitPush8

/-!
# Even-Residue Depth-2 `TC⁰` Single-Clock vs. Curve Separation, Gauge-Invariant "Funnel vs. Balloon" `GF(2)`-Rank Bottlenecks, and `XOR`-Budgeted `B_2` Interpolation

This module formalizes the two structural circuit laws uncovered by the Colab A100 microscope
(`sketches/colab-attack-results.md`, Sketches 08 & 09), composing directly with
`RhoFloor.ForsterSignRankFloor`, `RhoFloor.ShadowDimensionFloor`, `RhoFloor.LayerSliceMCFloor`,
`RhoFloor.FullBasisGateElimFloor`, and `RhoFloor.ConcreteCircuitPush8`:

1. **Section 1 — Sketch 08: The Even-Residue Parallel-Hyperplane Theorem (`evenResidue`,
   `modLinearLSB_tc0Circuit`, `modLinearLSB_evalLTF_maj`, `modAffineLSB_in_depth2_TC0`,
   `bipartiteModAffineLSB_majOfLTF`):**
   * For ANY odd modulus `p`, ANY input bitwidth `n`, ANY coefficients `coeff : Fin n → ℕ`, and ANY
     offset `c : ℕ`, choosing the even representative `evenResidue p r ∈ (-p, p)` (`2 ∣ evenResidue p r`,
     `evenResidue p r ≡ r [ZMOD p]`) produces an always-even integer linear form
     `S_even(x) = evenResidue p c + ∑ i, if x i then evenResidue p (coeff i) else 0` whose Euclidean
     quotient `q(x) = S_even(x) / p` satisfies **`((c + ∑ x_i coeff_i) % p) % 2 = 1 ↔ q(x) % 2 = 1`**
     and ranges over at most `n + 1` consecutive integers `[qMin, qMin + n]`.
   * Consequently, EVERY scrambled single-clock modular-affine LSB function
     `modAffineLSB p a c y := decide (((a * decodeNat y + c) % p) % 2 = 1)` lies in exact
     depth-2 `TC⁰`:
     - a `TC0Circuit b 2` of exact size **`b + 1`** (`b` parallel Layer-1 `LTF` gates with weights
       `< p`, plus `1` top threshold gate with alternating `±1` weights);
     - a unit-weight `MAJ_b ∘ LTF` (`b` concrete `PTFFloor.evalLTF` gates with `+1` top weights!).
   * Equally, EVERY bipartite modular-affine sum `bipartiteModAffineLSB p a c u v` on
     `Cube bA × Cube bB` is computed exactly by a `ForsterSignRankFloor.MajOfLTF (bA + bB)`
     (and `ThrOfLTF`) with exact width `bA + bB` (`weightSum = bA + bB`).

2. **Section 2 — Unconditional Exponential Depth-2 `TC⁰` Separation on `secp256k1` & `secp384k1`
   (`singleClock_vs_secp256k1_depth2_TC0_separation`,
   `singleClock_vs_secp384k1_depth2_TC0_separation`):**
   * On Bitcoin's `Secp256k1.p` (and `Secp256k1.n`): EVERY unary scrambled single-clock map takes
     `256` Layer-1 `LTF` gates (`TC0Circuit 256 2` of size `257`), and EVERY bipartite single-clock
     sum `(a * (u + v) + c) mod p` on `Cube 255 × Cube 255` (`Cube 256 × Cube 256`) takes `510`
     (`512`) `MajOfLTF` gates — separated unconditionally by **`> 2^{110}×`** (`510 * 2^110 < 2^119 < s`)
     from `ForsterSignRankFloor`'s verified **`2^119 < s`** floor on `secp256k1` split-key inner
     products inside the EXACT SAME `MajOfLTF` / `ThrOfLTF` model!
   * Across all five audited `allSecp384k1Candidates`: unary `384` / bipartite `766` (`768`) `MajOfLTF`
     gates vs. **`2^182 < s`** (`> 2^{172}×` bipartite separation!).
   * **Honest Scope Note:** The `2^119` and `2^182` lower bounds are proved on bipartite split-key
     inner products, which is why we prove BOTH the unary single-clock upper bound (`256` / `384`
     bottom `LTF`s) AND the 100% apples-to-apples bipartite single-clock upper bound (`510` / `766`
     bottom `LTF`s in `MajOfLTF`). Depth-2 `TC⁰` lower bounds also apply equally to anomalous/smooth
     curves and `isValidSecpX` (matching `sketches/colab-attack-results.md` Compass-Test honesty).

3. **Section 3 — Sketch 09 (Part A): `GL(W, 𝔽₂)`-Affine Wire-Scrambling Gauge Invariance &
   Mandatory "Funnel vs. Balloon" Bottlenecks:**
   * Formalizes invertible `GF(2)`-affine wire-scrambling gauge transformations `GF2AffineGauge W`
     (`h ↦ A · h + v`, `A ∈ GL(W, ZMod 2)`) and the exact `GF(2)`-affine layer rank
     `f2LayerRank h := finrank (span ({1} ∪ range h)) - 1`.
   * Proves exact invariance of `f2AffineSpan`, `f2LayerRank`, and downstream bipartite complexity
     under EVERY `GF2AffineGauge W`, plus exact subset-wire compression
     (`exists_wire_basis_of_f2LayerRank`): any `W`-wire layer of rank `r = f2LayerRank h` factors
     through `r` actual basis wires of `h` via `MCAffine r` reconstruction!
   * Proves BOTH mandatory-ballooning theorems (gauge-invariant for arbitrarily large physical width `W`):
     - **Pure Information Funnel (`Alice → Funnel(r) → Bob`):** `nonnegRank ≤ 2^r`, `signRank ≤ 2^r`,
       `realRank ≤ 2^r`, forcing **`255 ≤ f2LayerRank hA`** on `secp256k1` and **`383 ≤ f2LayerRank hA`**
       on all five `secp384k1` candidates.
     - **Shared-Input Bottom-`MC`/`B_2` Funnel (`m_bot` bottom `AND` gates feeding a `W`-wire layer
       of rank `r` into ANY arbitrary unbounded top circuit):** composing with
       `LayerSliceMCFloor.sliced_pure_mc_hasNonnegFact` / `sliced_pure_mc_hasRealFact` yields
       `nonnegRank ≤ 4^m_bot * 2^r` and `realRank ≤ 4^m_bot * 2^r`, forcing
       **`255 ≤ 2 * m_bot + f2LayerRank h`** on `secp256k1` and **`383 ≤ 2 * m_bot + f2LayerRank h`**
       on all five `secp384k1` candidates (plus skip-edge and per-wire rank extensions)!

4. **Section 4 — Sketch 09 (Part B): Smooth `XOR`-Budgeted `B_2 ↔ U_2` Interpolation & Mandatory
   `XOR` Recruitment on Exact Bitcoin `secp256k1` ECDLP:**
   * Proves the exact binary-gate identity for `FullBasisGateElimFloor.b2Circuit_to_boolCircuit`:
     **`binaryGateCount (b2Circuit_to_boolCircuit C) = C.nonlinearGateCount + 3 * C.linearGateCount`**
     (and sharp total `U_2` size `≤ C.size + C.nonlinearGateCount + 3 * C.linearGateCount ≤ 2 * C.size + 2 * C.linearGateCount`).
   * Wires directly into `ConcreteCircuitPush8.secp256k1_exact_u2_binaryGateCount_ge_783` to prove:
     - **`secp256k1_exact_b2_xor_budget_tradeoff`:** EVERY `B2Circuit 513 256` solving exact
       `secp256k1` ECDLP satisfies **`783 ≤ C.nonlinearGateCount + 3 * C.linearGateCount`** and
       **`783 ≤ C.size + 2 * C.linearGateCount`**.
     - **`secp256k1_small_b2_must_recruit_xor`:** EVERY exact `secp256k1` `B_2` circuit satisfies
       **`(783 - C.size + 1) / 2 ≤ C.linearGateCount`** — so any exact `secp256k1` `B_2` circuit
       matching Push #8's `516`-gate size floor MUST recruit **at least `134` `XOR`/`XNOR` gates**
       (`> 25.9%` of the entire circuit)!
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.TC0FunnelFloor

open scoped BigOperators Matrix
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.FormulaHittingFloor
open RhoFloor.RangeAvoidance
open RhoFloor.PTFFloor
open RhoFloor.GoldreichLevin
open RhoFloor.CommunicationFloor
open RhoFloor.ForsterSignRankFloor
open RhoFloor.ShadowDimensionFloor
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.ConcreteCircuitPush8

/-! ## Section 1: Sketch 08 — The Even-Residue Parallel-Hyperplane Theorem (`Depth-2 TC⁰`) -/

/-! ### 1.1 The 3-Line Even-Residue Primitive -/

/-- Canonical even residue of `r` modulo an odd modulus `p`: lies in `(-p, p)`, is always even,
and satisfies `evenResidue p r ≡ r [ZMOD p]`. -/
def evenResidue (p r : ℕ) : ℤ :=
  if (r % p) % 2 = 0 then (r % p : ℤ) else (r % p : ℤ) - (p : ℤ)

theorem evenResidue_even {p : ℕ} (hp : Odd p) (r : ℕ) : 2 ∣ evenResidue p r := by
  rcases hp with ⟨k, rfl⟩
  refine ⟨evenResidue (2 * k + 1) r / 2, ?_⟩
  unfold evenResidue
  split_ifs <;> omega

theorem evenResidue_modEq (p r : ℕ) : evenResidue p r ≡ (r : ℤ) [ZMOD (p : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hdiv : p * (r / p) + r % p = r := Nat.div_add_mod r p
  have hdivZ : (p : ℤ) * (r / p : ℕ) + ((r % p : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast hdiv
  unfold evenResidue
  split_ifs
  · refine ⟨(r / p : ℕ), ?_⟩
    rw [← Int.natCast_emod]
    linarith
  · refine ⟨(r / p : ℕ) + 1, ?_⟩
    rw [← Int.natCast_emod]
    linarith

theorem evenResidue_bounds {p : ℕ} (hp : Odd p) (r : ℕ) :
    -(p : ℤ) < evenResidue p r ∧ evenResidue p r < (p : ℤ) := by
  have hp_pos : 0 < p := by rcases hp with ⟨k, rfl⟩; omega
  have hlt : r % p < p := Nat.mod_lt r hp_pos
  unfold evenResidue
  split_ifs with h
  · constructor <;> omega
  · constructor <;> omega

theorem evenResidue_natAbs_lt {p : ℕ} (hp : Odd p) (r : ℕ) :
    (evenResidue p r).natAbs < p := by
  have hb := evenResidue_bounds hp r
  omega

/-! ### 1.2 General Even-Residue Linear Form, Exact Quotient Parity, & Sharp Quotient Window -/

/-- Even-residue integer weight vector associated with natural linear coefficients `coeff`. -/
def evenResidueWeights (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) : Fin n → ℤ :=
  fun i => evenResidue p (coeff i)

/-- Always-even integer linear form `evenResidue p c + ∑ i, if x i then evenResidue p (coeff i) else 0`. -/
def evenResidueSum (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) : ℤ :=
  evenResidue p c + ∑ i : Fin n, if x i then evenResidue p (coeff i) else 0

/-- General `n`-bit modular linear-form LSB predicate:
`((c + ∑ i, if x i then coeff i else 0) % p) % 2 = 1`. -/
def modLinearLSB (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) : Bool :=
  decide (((c + ∑ i : Fin n, if x i then coeff i else 0) % p) % 2 = 1)

/-- Scrambled single-clock modular-affine LSB on `b`-bit inputs `y : Cube b`:
`((a * decodeNat y + c) % p) % 2 = 1`. -/
def modAffineLSB (p a c : ℕ) {b : ℕ} (y : Cube b) : Bool :=
  decide (((a * decodeNat y + c) % p) % 2 = 1)

/-- Bipartite scrambled single-clock modular-affine sum LSB on `(u, v) : Cube bA × Cube bB`:
`((a * (decodeNat u + decodeNat v) + c) % p) % 2 = 1`. -/
def bipartiteModAffineLSB (p a c : ℕ) {bA bB : ℕ} (u : Cube bA) (v : Cube bB) : Bool :=
  decide (((a * (decodeNat u + decodeNat v) + c) % p) % 2 = 1)

/-- Whenever `y = encodeNat b ((u * k + d) % p)` is a scrambled single-clock encoding of `k < p`
with modular inverse `a * u ≡ 1 [MOD p]` and offset cancellation `a * d + c ≡ 0 [MOD p]`,
`modAffineLSB p a c y` recovers the exact LSB `k % 2 = 1`. -/
theorem modAffineLSB_inverts_scrambled_clock {p a c u d b k : ℕ}
    (hp : 1 < p) (hk : k < p) (hb : p ≤ 2 ^ b)
    (hinv : (a * u) % p = 1) (hoff : (a * d + c) % p = 0) :
    modAffineLSB p a c (encodeNat b ((u * k + d) % p)) = decide (k % 2 = 1) := by
  have hp_pos : 0 < p := by omega
  have hlt : (u * k + d) % p < 2 ^ b := lt_of_lt_of_le (Nat.mod_lt _ hp_pos) hb
  unfold modAffineLSB
  rw [decodeNat_encodeNat b ((u * k + d) % p) hlt]
  have hmod : (a * ((u * k + d) % p) + c) % p = k := by
    calc (a * ((u * k + d) % p) + c) % p
        = (a * (u * k + d) + c) % p := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      _ = ((a * u) * k + (a * d + c)) % p := by congr 1; ring
      _ = (((a * u) % p * (k % p)) % p + (a * d + c) % p) % p := by
            rw [Nat.add_mod, Nat.mul_mod]
      _ = k % p := by
            rw [hinv, hoff, one_mul, add_zero, Nat.mod_mod, Nat.mod_mod]
      _ = k := Nat.mod_eq_of_lt hk
  rw [hmod]

theorem modAffineLSB_eq_modLinearLSB (p a c : ℕ) {b : ℕ} (y : Cube b) :
    modAffineLSB p a c y = modLinearLSB p (fun i : Fin b => a * 2 ^ i.val) c y := by
  unfold modAffineLSB modLinearLSB decodeNat
  have hsum : a * (∑ i : Fin b, if y i then 2 ^ i.val else 0) + c =
      c + ∑ i : Fin b, if y i then a * 2 ^ i.val else 0 := by
    rw [Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases y i <;> simp
  rw [hsum]

theorem bipartiteModAffineLSB_eq_modLinearLSB (p a c : ℕ) {bA bB : ℕ}
    (u : Cube bA) (v : Cube bB) :
    bipartiteModAffineLSB p a c u v =
      modLinearLSB p
        (Fin.addCases (fun i : Fin bA => a * 2 ^ i.val) (fun j : Fin bB => a * 2 ^ j.val))
        c (Fin.append u v) := by
  unfold bipartiteModAffineLSB modLinearLSB decodeNat
  have hsum : a * ((∑ i : Fin bA, if u i then 2 ^ i.val else 0) +
        (∑ j : Fin bB, if v j then 2 ^ j.val else 0)) + c =
      c + ∑ k : Fin (bA + bB),
        if Fin.append u v k then
          Fin.addCases (fun i : Fin bA => a * 2 ^ i.val) (fun j : Fin bB => a * 2 ^ j.val) k
        else 0 := by
    rw [Fin.sum_univ_add]
    have hA : (∑ i : Fin bA,
        if Fin.append u v (Fin.castAdd bB i) then
          Fin.addCases (fun i : Fin bA => a * 2 ^ i.val) (fun j : Fin bB => a * 2 ^ j.val)
            (Fin.castAdd bB i)
        else 0) = a * ∑ i : Fin bA, if u i then 2 ^ i.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.append_left, Fin.addCases_left]
      cases u i <;> simp
    have hB : (∑ j : Fin bB,
        if Fin.append u v (Fin.natAdd bA j) then
          Fin.addCases (fun i : Fin bA => a * 2 ^ i.val) (fun j : Fin bB => a * 2 ^ j.val)
            (Fin.natAdd bA j)
        else 0) = a * ∑ j : Fin bB, if v j then 2 ^ j.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.append_right, Fin.addCases_right]
      cases v j <;> simp
    rw [hA, hB]
    ring
  rw [hsum]

theorem evenResidueSum_even {p n : ℕ} (hp : Odd p) (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) :
    2 ∣ evenResidueSum p coeff c x := by
  unfold evenResidueSum
  refine dvd_add (evenResidue_even hp c) ?_
  refine Finset.dvd_sum fun i _ => ?_
  cases x i
  · simp
  · simpa using evenResidue_even hp (coeff i)

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) {m : ℤ} (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a t)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem evenResidueSum_modEq {p n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) :
    evenResidueSum p coeff c x ≡
      ((c + ∑ i : Fin n, if x i then coeff i else 0 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
  unfold evenResidueSum
  push_cast
  refine Int.ModEq.add (evenResidue_modEq p c) ?_
  refine int_modEq_sum Finset.univ _ _ fun i _ => ?_
  cases x i
  · simp [Int.ModEq.refl]
  · simpa using evenResidue_modEq p (coeff i)

theorem evenResidueSum_emod_eq {p n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) :
    evenResidueSum p coeff c x % (p : ℤ) =
      (((c + ∑ i : Fin n, if x i then coeff i else 0) % p : ℕ) : ℤ) := by
  have hm := evenResidueSum_modEq (p := p) coeff c x
  unfold Int.ModEq at hm
  rw [hm, Int.natCast_emod]

/-- **Even-Residue Quotient Parity Identity:**
For every odd modulus `p`, the LSB of `(c + ∑ x_i · coeff_i) % p` equals the parity of the exact
Euclidean quotient `evenResidueSum p coeff c x / p`. -/
theorem evenResidueSum_lsb_iff_ediv_odd {p n : ℕ} (hp : Odd p)
    (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) :
    ((c + ∑ i : Fin n, if x i then coeff i else 0) % p) % 2 = 1 ↔
      (evenResidueSum p coeff c x / (p : ℤ)) % 2 = 1 := by
  set S : ℤ := evenResidueSum p coeff c x
  set q : ℤ := S / (p : ℤ)
  set r : ℕ := (c + ∑ i : Fin n, if x i then coeff i else 0) % p
  have hdiv : (p : ℤ) * q + (r : ℤ) = S := by
    have h := Int.mul_ediv_add_emod S (p : ℤ)
    rw [evenResidueSum_emod_eq coeff c x] at h
    exact h
  rcases evenResidueSum_even hp coeff c x with ⟨m, hm⟩
  rcases hp with ⟨k, rfl⟩
  have hlin : 2 * ((k : ℤ) * q) + q + (r : ℤ) = 2 * m := by
    have hcast : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by push_cast; ring
    rw [hcast] at hdiv
    linarith
  set t : ℤ := (k : ℤ) * q
  omega

/-- Equivalent `Odd` formulation of the quotient parity identity:
`modLinearLSB p coeff c x = true ↔ Odd (evenResidueSum p coeff c x / p)`. -/
theorem evenResidueSum_lsb_iff_odd {p n : ℕ} (hp : Odd p)
    (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) :
    modLinearLSB p coeff c x = true ↔ Odd (evenResidueSum p coeff c x / (p : ℤ)) := by
  unfold modLinearLSB
  rw [decide_eq_true_eq, evenResidueSum_lsb_iff_ediv_odd hp coeff c x, Int.odd_iff]

/-- Number of strictly negative even-residue weights among `coeff : Fin n → ℕ`. -/
def evenResidueNegCount (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => evenResidue p (coeff i) < 0).card

/-- Sharp minimum possible Euclidean quotient `qMin` for `evenResidueSum p coeff c x / p`. -/
def evenResidueQMin (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) : ℤ :=
  if 0 ≤ evenResidue p c then -(evenResidueNegCount p coeff : ℤ)
  else -((evenResidueNegCount p coeff + 1 : ℕ) : ℤ)

/-- **Sharp Quotient-Window Theorem (`≤ n + 1` consecutive integer quotients, `n` hyperplanes):**
For EVERY odd modulus `p`, EVERY `coeff : Fin n → ℕ`, EVERY `c : ℕ`, and EVERY `x : Cube n`,
the Euclidean quotient `evenResidueSum p coeff c x / p` lies strictly inside the `(n + 1)`-element
integer interval `[evenResidueQMin p coeff c, evenResidueQMin p coeff c + n]`. -/
theorem evenResidueSum_quot_bounds {p n : ℕ} (hp : Odd p)
    (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) :
    evenResidueQMin p coeff c ≤ evenResidueSum p coeff c x / (p : ℤ) ∧
    evenResidueSum p coeff c x / (p : ℤ) ≤ evenResidueQMin p coeff c + (n : ℤ) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by rcases hp with ⟨k, rfl⟩; omega
  let negSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => evenResidue p (coeff i) < 0
  let posSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ evenResidue p (coeff i) < 0
  have hcards : negSet.card + posSet.card = n := by
    have hdisj : Disjoint negSet posSet := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : negSet ∪ posSet = Finset.univ := by
      ext i
      simp only [negSet, posSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum_lo : -(negSet.card : ℤ) * (p : ℤ) ≤
      ∑ i : Fin n, if x i then evenResidue p (coeff i) else 0 := by
    have hterm : ∀ i : Fin n,
        (if evenResidue p (coeff i) < 0 then -(p : ℤ) else 0) ≤
        (if x i then evenResidue p (coeff i) else 0) := fun i => by
      have hb := evenResidue_bounds hp (coeff i)
      by_cases hneg : evenResidue p (coeff i) < 0 <;> cases x i <;> simp [hneg] <;> omega
    calc -(negSet.card : ℤ) * (p : ℤ)
        = ∑ i ∈ negSet, (-(p : ℤ)) := by simp [neg_mul]
      _ = ∑ i : Fin n, if evenResidue p (coeff i) < 0 then -(p : ℤ) else 0 := by
            rw [Finset.sum_filter]
      _ ≤ ∑ i : Fin n, if x i then evenResidue p (coeff i) else 0 :=
            Finset.sum_le_sum fun i _ => hterm i
  have hsum_hi : (∑ i : Fin n, if x i then evenResidue p (coeff i) else 0) ≤
      (posSet.card : ℤ) * (p : ℤ) := by
    have hterm : ∀ i : Fin n,
        (if x i then evenResidue p (coeff i) else 0) ≤
        (if ¬ evenResidue p (coeff i) < 0 then (p : ℤ) else 0) := fun i => by
      have hb := evenResidue_bounds hp (coeff i)
      by_cases hneg : evenResidue p (coeff i) < 0 <;> cases x i <;> simp [hneg] <;> omega
    calc (∑ i : Fin n, if x i then evenResidue p (coeff i) else 0)
        ≤ ∑ i : Fin n, if ¬ evenResidue p (coeff i) < 0 then (p : ℤ) else 0 :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ i ∈ posSet, (p : ℤ) := by rw [Finset.sum_filter]
      _ = (posSet.card : ℤ) * (p : ℤ) := by simp
  have hbc := evenResidue_bounds hp c
  set S : ℤ := evenResidueSum p coeff c x
  set q : ℤ := S / (p : ℤ)
  set r : ℤ := S % (p : ℤ)
  have hdiv : (p : ℤ) * q + r = S := Int.mul_ediv_add_emod S (p : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg S (ne_of_gt hp_pos)
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos S hp_pos
  have hS_bounds :
      evenResidueQMin p coeff c * (p : ℤ) ≤ S ∧
      S < (evenResidueQMin p coeff c + (n : ℤ) + 1) * (p : ℤ) := by
    have hcardsZ : (negSet.card : ℤ) + (posSet.card : ℤ) = (n : ℤ) := by exact_mod_cast hcards
    unfold evenResidueQMin evenResidueNegCount
    change (if 0 ≤ evenResidue p c then -(negSet.card : ℤ) else -((negSet.card + 1 : ℕ) : ℤ)) *
        (p : ℤ) ≤ S ∧
      S < ((if 0 ≤ evenResidue p c then -(negSet.card : ℤ) else -((negSet.card + 1 : ℕ) : ℤ)) +
        (n : ℤ) + 1) * (p : ℤ)
    split_ifs with hc0
    · constructor
      · dsimp only [S, evenResidueSum]; linarith
      · dsimp only [S, evenResidueSum]
        have heq : (-(negSet.card : ℤ) + (n : ℤ) + 1) * (p : ℤ) =
            (p : ℤ) + (posSet.card : ℤ) * (p : ℤ) := by
          rw [← hcardsZ]; ring
        linarith
    · constructor
      · dsimp only [S, evenResidueSum]
        have heq : -((negSet.card + 1 : ℕ) : ℤ) * (p : ℤ) =
            -(p : ℤ) + -(negSet.card : ℤ) * (p : ℤ) := by push_cast; ring
        linarith
      · dsimp only [S, evenResidueSum]
        have heq : (-((negSet.card + 1 : ℕ) : ℤ) + (n : ℤ) + 1) * (p : ℤ) =
            (posSet.card : ℤ) * (p : ℤ) := by push_cast; rw [← hcardsZ]; ring
        linarith
  constructor
  · have hmul : evenResidueQMin p coeff c * (p : ℤ) < (q + 1) * (p : ℤ) := by linarith
    have hlt : evenResidueQMin p coeff c < q + 1 := by nlinarith
    omega
  · have hmul : q * (p : ℤ) < (evenResidueQMin p coeff c + (n : ℤ) + 1) * (p : ℤ) := by linarith
    have hlt : q < evenResidueQMin p coeff c + (n : ℤ) + 1 := by nlinarith
    omega

/-! ### 1.3 Constructive Depth-2 `TC⁰` (`TC0Circuit`, `evalLTF` `MAJ_n ∘ LTF`, & Bipartite `MajOfLTF`) -/

private theorem list_finRange_sum_int :
    ∀ (m : ℕ) (f : Fin m → ℤ), ((List.finRange m).map f).sum = ∑ i : Fin m, f i
  | 0, _ => by simp
  | m + 1, f => by
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (list_finRange_sum_int m (f ∘ Fin.succ))

private theorem weightedSum_finRange_int {m w : ℕ} (wire : Fin m → Fin w) (wt : Fin m → ℤ)
    (prev : Fin w → Bool) :
    weightedSum ((List.finRange m).map fun i => (wire i, wt i)) prev =
      ∑ i : Fin m, if prev (wire i) then wt i else 0 := by
  unfold weightedSum
  rw [List.map_map]
  exact list_finRange_sum_int m (fun i => if prev (wire i) then wt i else 0)

private theorem sum_telescope_prefix_int :
    ∀ (M a : ℕ) (_ha : a ≤ M) (g : ℕ → ℤ),
      (∑ k : Fin M, if k.val < a then g (k.val + 1) - g k.val else 0) = g a - g 0
  | 0, a, ha, g => by
      have ha0 : a = 0 := by omega
      subst ha0; simp
  | M + 1, a, ha, g => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      by_cases hle : a ≤ M
      · have hnot : ¬ (M < a) := by omega
        simp only [hnot, ↓reduceIte, add_zero]
        exact sum_telescope_prefix_int M a hle g
      · have haeq : a = M + 1 := by omega
        subst haeq
        have hlt : M < M + 1 := by omega
        simp only [hlt, ↓reduceIte]
        have hcongr :
            (∑ k : Fin M, if k.val < M + 1 then g (k.val + 1) - g k.val else 0) =
              ∑ k : Fin M, if k.val < M then g (k.val + 1) - g k.val else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk1 : k.val < M + 1 := by omega
          have hk2 : k.val < M := k.isLt
          simp [hk1, hk2]
        rw [hcongr, sum_telescope_prefix_int M M (le_refl M) g]
        ring

/-- Parity step function `g m = 1` iff `qMin + m` is odd, `0` otherwise. -/
def parityIndicator (qMin : ℤ) (m : ℕ) : ℤ :=
  if (qMin + (m : ℤ)) % 2 = 1 then 1 else 0

private theorem parityIndicator_diff_cases (qMin : ℤ) (k : ℕ) :
    parityIndicator qMin (k + 1) - parityIndicator qMin k = 1 ∨
    parityIndicator qMin (k + 1) - parityIndicator qMin k = -1 := by
  unfold parityIndicator
  have h1 : (qMin + ((k + 1 : ℕ) : ℤ)) % 2 = 1 ↔ (qMin + (k : ℤ)) % 2 ≠ 1 := by
    push_cast; omega
  by_cases h : (qMin + (k : ℤ)) % 2 = 1
  · have h' : ¬ ((qMin + ((k + 1 : ℕ) : ℤ)) % 2 = 1) := fun hc => (h1.mp hc) h
    right; simp only [h, h', ↓reduceIte]; norm_num
  · have h' : (qMin + ((k + 1 : ℕ) : ℤ)) % 2 = 1 := h1.mpr h
    left; simp only [h, h', ↓reduceIte]; norm_num

/-- **Constructive Depth-2 `TC⁰` Circuit for Any Modular Linear-Form LSB (`modLinearLSB_tc0Circuit`):**
* Layer 1: `n` parallel threshold gates `h_k(x) = [S_even(x) ≥ (qMin + k + 1) * p]`, with all
  Layer-1 weights strictly smaller than `p` (`natAbs < p`).
* Layer 2: `1` top threshold gate with alternating `±1` weights (`natAbs = 1`).
* Total circuit size: exact `n + 1`. -/
def modLinearLSB_tc0Circuit (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) : TC0Circuit n 2 :=
  let qMin := evenResidueQMin p coeff c
  let w := evenResidueWeights p coeff
  let w₀ := evenResidue p c
  let g := parityIndicator qMin
  let L1 : TC0Layer (2 * n + 2) n :=
    { inputs := fun _ => (List.finRange n).map fun i => (⟨i.val, by omega⟩, w i)
      threshold := fun k => (qMin + (k.val + 1 : ℤ)) * (p : ℤ) - w₀ }
  let L2 : TC0Layer n 1 :=
    { inputs := fun _ => (List.finRange n).map fun k => (k, g (k.val + 1) - g k.val)
      threshold := fun _ => 1 - g 0 }
  .layer (.layer .base L1) L2

theorem modLinearLSB_tc0Circuit_size (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) :
    (modLinearLSB_tc0Circuit p coeff c).size = n + 1 := by
  simp [modLinearLSB_tc0Circuit, TC0DAG.size]

theorem modLinearLSB_tc0Circuit_weightsBounded {p n : ℕ} (hp : Odd p)
    (coeff : Fin n → ℕ) (c : ℕ) :
    (modLinearLSB_tc0Circuit p coeff c).WeightsBoundedBy p := by
  have hp1 : 1 ≤ p := by rcases hp with ⟨k, rfl⟩; omega
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · intro _ pair hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨i, _, rfl⟩
    exact le_of_lt (evenResidue_natAbs_lt hp (coeff i))
  · intro _ pair hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨k, _, rfl⟩
    rcases parityIndicator_diff_cases (evenResidueQMin p coeff c) k.val with h | h <;>
      simp [h, hp1]

/-- Exact evaluation of `modLinearLSB_tc0Circuit`: every Layer-1 gate fires iff `k < q - qMin`, and
the single alternating-`±1` Layer-2 gate telescopes to `decide (q % 2 = 1) = modLinearLSB`. -/
theorem modLinearLSB_tc0Circuit_eval {p n : ℕ} (hp : Odd p)
    (coeff : Fin n → ℕ) (c : ℕ) (x : Cube n) :
    (modLinearLSB_tc0Circuit p coeff c).eval x = modLinearLSB p coeff c x := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by rcases hp with ⟨k, rfl⟩; omega
  set qMin : ℤ := evenResidueQMin p coeff c
  set w : Fin n → ℤ := evenResidueWeights p coeff
  set w₀ : ℤ := evenResidue p c
  set S : ℤ := evenResidueSum p coeff c x
  set q : ℤ := S / (p : ℤ)
  set g : ℕ → ℤ := parityIndicator qMin
  have hqb : qMin ≤ q ∧ q ≤ qMin + (n : ℤ) := evenResidueSum_quot_bounds hp coeff c x
  set a : ℕ := (q - qMin).toNat
  have ha_eq : (a : ℤ) = q - qMin := Int.toNat_of_nonneg (by omega)
  have ha_le : a ≤ n := by omega
  have hS_eq : w₀ + (∑ i : Fin n, if x i then w i else 0) = S := rfl
  have hdiv : (p : ℤ) * q + S % (p : ℤ) = S := Int.mul_ediv_add_emod S (p : ℤ)
  have hr_nn : 0 ≤ S % (p : ℤ) := Int.emod_nonneg S (ne_of_gt hp_pos)
  have hr_lt : S % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos S hp_pos
  have hthresh_iff : ∀ k : Fin n,
      (qMin + (k.val + 1 : ℤ)) * (p : ℤ) - w₀ ≤ (∑ i : Fin n, if x i then w i else 0) ↔
        k.val < a := fun k => by
    constructor
    · intro hle
      have hmul : (qMin + (k.val + 1 : ℤ)) * (p : ℤ) < (q + 1) * (p : ℤ) := by linarith
      have hlt : qMin + (k.val + 1 : ℤ) < q + 1 := by nlinarith
      omega
    · intro hlt
      have hqge : qMin + (k.val + 1 : ℤ) ≤ q := by omega
      have hmul : (qMin + (k.val + 1 : ℤ)) * (p : ℤ) ≤ q * (p : ℤ) :=
        mul_le_mul_of_nonneg_right hqge hp_pos.le
      linarith
  -- Layer-1 gate `k` evaluates to `decide (k.val < a)`.
  let L1 : TC0Layer (2 * n + 2) n :=
    { inputs := fun _ => (List.finRange n).map fun i => (⟨i.val, by omega⟩, w i)
      threshold := fun k => (qMin + (k.val + 1 : ℤ)) * (p : ℤ) - w₀ }
  have hL1 : ∀ k : Fin n, (TC0DAG.layer (TC0DAG.base (n := n)) L1).evalWire x k =
      decide (k.val < a) := fun k => by
    change decide ((qMin + (k.val + 1 : ℤ)) * (p : ℤ) - w₀ ≤
      weightedSum ((List.finRange n).map fun i => (⟨i.val, by omega⟩, w i))
        (TC0DAG.base.evalWire x)) = decide (k.val < a)
    rw [weightedSum_finRange_int]
    have hbase : (∑ i : Fin n, if TC0DAG.base.evalWire x ⟨i.val, by omega⟩ then w i else 0) =
        ∑ i : Fin n, if x i then w i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [TC0DAG.evalWire, i.isLt]
    rw [hbase]
    exact decide_eq_decide.mpr (hthresh_iff k)
  -- Layer-2 gate telescopes to `g a - g 0`.
  change decide (1 - g 0 ≤
    weightedSum ((List.finRange n).map fun k => (k, g (k.val + 1) - g k.val))
      ((TC0DAG.layer (TC0DAG.base (n := n)) L1).evalWire x)) = modLinearLSB p coeff c x
  rw [weightedSum_finRange_int]
  have hsum2 :
      (∑ k : Fin n,
        if (TC0DAG.layer (TC0DAG.base (n := n)) L1).evalWire x k
        then g (k.val + 1) - g k.val else 0) = g a - g 0 := by
    have hcongr :
        (∑ k : Fin n,
          if (TC0DAG.layer (TC0DAG.base (n := n)) L1).evalWire x k
          then g (k.val + 1) - g k.val else 0) =
        ∑ k : Fin n, if k.val < a then g (k.val + 1) - g k.val else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hL1 k]; simp
    rw [hcongr]
    exact sum_telescope_prefix_int n a ha_le g
  rw [hsum2]
  have hga : g a = if q % 2 = 1 then 1 else 0 := by
    dsimp only [g, parityIndicator]
    rw [show qMin + (a : ℤ) = q by omega]
  have hlhs_iff : 1 - g 0 ≤ g a - g 0 ↔ q % 2 = 1 := by
    rw [hga]
    by_cases hq : q % 2 = 1 <;> simp [hq]
  unfold modLinearLSB
  exact decide_eq_decide.mpr (hlhs_iff.trans (evenResidueSum_lsb_iff_ediv_odd hp coeff c x).symm)

/-- Signed-flipped Layer-1 `LTF` weight vector for gate `k : Fin n` in the positive-unit-weight
`MAJ_n ∘ LTF` realization: negates weights on `-1` telescoping steps so every top weight is `+1`. -/
def evenResidueMajGateWeights (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) (k : Fin n) :
    Fin n → ℤ :=
  let qMin := evenResidueQMin p coeff c
  let s := parityIndicator qMin (k.val + 1) - parityIndicator qMin k.val
  if s = 1 then evenResidueWeights p coeff
  else fun i => -(evenResidueWeights p coeff i)

/-- Matching threshold for gate `k : Fin n` in the positive-unit-weight `MAJ_n ∘ LTF` realization. -/
def evenResidueMajGateThreshold (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) (k : Fin n) : ℤ :=
  let qMin := evenResidueQMin p coeff c
  let θ := (qMin + (k.val + 1 : ℤ)) * (p : ℤ) - evenResidue p c
  let s := parityIndicator qMin (k.val + 1) - parityIndicator qMin k.val
  if s = 1 then θ else -θ + 1

/-- Top majority threshold `1 - g 0 + negFlips` for the unit-weight `MAJ_n ∘ LTF` realization. -/
def evenResidueMajTopThreshold (p : ℕ) {n : ℕ} (coeff : Fin n → ℕ) (c : ℕ) : ℤ :=
  let qMin := evenResidueQMin p coeff c
  1 - parityIndicator qMin 0 +
    ∑ k : Fin n, if parityIndicator qMin (k.val + 1) - parityIndicator qMin k.val = -1 then 1 else 0

/-- **Constructive Unit-Weight `MAJ_n ∘ LTF` Realization (`modLinearLSB_evalLTF_maj`):**
For EVERY odd modulus `p`, EVERY `coeff : Fin n → ℕ`, and EVERY `c : ℕ`, `modLinearLSB p coeff c`
is computed EXACTLY by an `n`-gate unit-weight (`+1`) majority of concrete `PTFFloor.evalLTF` gates
whose weights satisfy `natAbs < p`. -/
theorem modLinearLSB_evalLTF_maj {p n : ℕ} (hp : Odd p)
    (coeff : Fin n → ℕ) (c : ℕ) :
    (∀ k : Fin n, ∀ i : Fin n, (evenResidueMajGateWeights p coeff c k i).natAbs < p) ∧
    ∀ x : Cube n,
      decide (evenResidueMajTopThreshold p coeff c ≤
        ∑ k : Fin n,
          if evalLTF (evenResidueMajGateWeights p coeff c k)
              (evenResidueMajGateThreshold p coeff c k) x
          then (1 : ℤ) else 0) = modLinearLSB p coeff c x := by
  refine ⟨fun k i => ?_, fun x => ?_⟩
  · unfold evenResidueMajGateWeights evenResidueWeights
    split_ifs
    · exact evenResidue_natAbs_lt hp (coeff i)
    · simpa using evenResidue_natAbs_lt hp (coeff i)
  · have hp_pos : (0 : ℤ) < (p : ℤ) := by rcases hp with ⟨k, rfl⟩; omega
    set qMin : ℤ := evenResidueQMin p coeff c
    set w : Fin n → ℤ := evenResidueWeights p coeff
    set w₀ : ℤ := evenResidue p c
    set S : ℤ := evenResidueSum p coeff c x
    set q : ℤ := S / (p : ℤ)
    set g : ℕ → ℤ := parityIndicator qMin
    have hqb : qMin ≤ q ∧ q ≤ qMin + (n : ℤ) := evenResidueSum_quot_bounds hp coeff c x
    set a : ℕ := (q - qMin).toNat
    have ha_eq : (a : ℤ) = q - qMin := Int.toNat_of_nonneg (by omega)
    have ha_le : a ≤ n := by omega
    have hdiv : (p : ℤ) * q + S % (p : ℤ) = S := Int.mul_ediv_add_emod S (p : ℤ)
    have hr_nn : 0 ≤ S % (p : ℤ) := Int.emod_nonneg S (ne_of_gt hp_pos)
    have hr_lt : S % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos S hp_pos
    have hthresh_iff : ∀ k : Fin n,
        (qMin + (k.val + 1 : ℤ)) * (p : ℤ) - w₀ ≤ (∑ i : Fin n, if x i then w i else 0) ↔
          k.val < a := fun k => by
      have hS_eq : w₀ + (∑ i : Fin n, if x i then w i else 0) = S := rfl
      constructor
      · intro hle
        have hmul : (qMin + (k.val + 1 : ℤ)) * (p : ℤ) < (q + 1) * (p : ℤ) := by linarith
        have hlt : qMin + (k.val + 1 : ℤ) < q + 1 := by nlinarith
        omega
      · intro hlt
        have hqge : qMin + (k.val + 1 : ℤ) ≤ q := by omega
        have hmul : (qMin + (k.val + 1 : ℤ)) * (p : ℤ) ≤ q * (p : ℤ) :=
          mul_le_mul_of_nonneg_right hqge hp_pos.le
        linarith
    have hterm : ∀ k : Fin n,
        (if evalLTF (evenResidueMajGateWeights p coeff c k)
            (evenResidueMajGateThreshold p coeff c k) x
          then (1 : ℤ) else 0) =
        (if k.val < a then g (k.val + 1) - g k.val else 0) +
        (if g (k.val + 1) - g k.val = -1 then 1 else 0) := fun k => by
      rcases parityIndicator_diff_cases qMin k.val with hs | hs
      · have hs' : g (k.val + 1) - g k.val = 1 := hs
        have hev : evalLTF (evenResidueMajGateWeights p coeff c k)
            (evenResidueMajGateThreshold p coeff c k) x = decide (k.val < a) := by
          dsimp only [evalLTF, evenResidueMajGateWeights, evenResidueMajGateThreshold]
          have hs0 : parityIndicator (evenResidueQMin p coeff c) (k.val + 1) -
              parityIndicator (evenResidueQMin p coeff c) k.val = 1 := hs
          simp only [hs0, ↓reduceIte]
          exact decide_eq_decide.mpr (hthresh_iff k)
        rw [hev, hs']
        simp only [show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, add_zero]
        by_cases hk : k.val < a <;> simp [hk]
      · have hs' : g (k.val + 1) - g k.val = -1 := hs
        have hne : parityIndicator (evenResidueQMin p coeff c) (k.val + 1) -
            parityIndicator (evenResidueQMin p coeff c) k.val ≠ 1 := by
          change parityIndicator qMin (k.val + 1) - parityIndicator qMin k.val ≠ 1; omega
        have hnegSum : (∑ i : Fin n, if x i then -w i else 0) =
            -(∑ i : Fin n, if x i then w i else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases x i <;> simp
        have hev : evalLTF (evenResidueMajGateWeights p coeff c k)
            (evenResidueMajGateThreshold p coeff c k) x = decide (¬ (k.val < a)) := by
          dsimp only [evalLTF, evenResidueMajGateWeights, evenResidueMajGateThreshold]
          simp only [hne, ↓reduceIte]
          change decide (-((qMin + (k.val + 1 : ℤ)) * (p : ℤ) - w₀) + 1 ≤
            ∑ i : Fin n, if x i then -w i else 0) = decide (¬ (k.val < a))
          rw [hnegSum]
          refine decide_eq_decide.mpr ?_
          rw [← hthresh_iff k]
          omega
        rw [hev, hs']
        simp only [↓reduceIte]
        by_cases hk : k.val < a <;> simp [hk]
    have hsum :
        (∑ k : Fin n,
          if evalLTF (evenResidueMajGateWeights p coeff c k)
              (evenResidueMajGateThreshold p coeff c k) x
          then (1 : ℤ) else 0) =
        (g a - g 0) + ∑ k : Fin n, if g (k.val + 1) - g k.val = -1 then 1 else 0 := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, sum_telescope_prefix_int n a ha_le g]
    rw [hsum]
    unfold evenResidueMajTopThreshold
    have hga : g a = if q % 2 = 1 then 1 else 0 := by
      dsimp only [g, parityIndicator]
      rw [show qMin + (a : ℤ) = q by omega]
    have hiff :
        (1 - g 0 + ∑ k : Fin n, if g (k.val + 1) - g k.val = -1 then (1 : ℤ) else 0) ≤
          (g a - g 0 + ∑ k : Fin n, if g (k.val + 1) - g k.val = -1 then (1 : ℤ) else 0) ↔
        q % 2 = 1 := by
      rw [hga]
      by_cases hq : q % 2 = 1
      · simp [hq]
      · simp [hq]
        omega
    unfold modLinearLSB
    exact decide_eq_decide.mpr (hiff.trans (evenResidueSum_lsb_iff_ediv_odd hp coeff c x).symm)

/-- **Sketch 08 Headline Constructive Upper Bound (`modAffineLSB_in_depth2_TC0`):**
For EVERY bitwidth `b`, EVERY odd modulus `p`, EVERY multiplier `a`, and EVERY offset `c`,
the scrambled single-clock modular-affine LSB function `modAffineLSB p a c` is computed EXACTLY by:
1. A depth-2 `TC0Circuit b 2` of exact size **`b + 1`** (`b` parallel Layer-1 `LTF` gates + `1`
   top `±1`-weight threshold gate) with all weights bounded by `p`;
2. A unit-weight `MAJ_b ∘ LTF` (`b` concrete `PTFFloor.evalLTF` gates of weight `< p` feeding a
   single `+1`-weight top threshold gate)! -/
theorem modAffineLSB_in_depth2_TC0 {p : ℕ} (hp : Odd p) (b a c : ℕ) :
    (∃ C : TC0Circuit b 2,
      C.size = b + 1 ∧
      C.WeightsBoundedBy p ∧
      ∀ y : Cube b, C.eval y = modAffineLSB p a c y) ∧
    (∃ (w : Fin b → Fin b → ℤ) (θ : Fin b → ℤ) (topThr : ℤ),
      (∀ k i, (w k i).natAbs < p) ∧
      ∀ y : Cube b,
        decide (topThr ≤ ∑ k : Fin b, if evalLTF (w k) (θ k) y then (1 : ℤ) else 0) =
          modAffineLSB p a c y) := by
  let coeff : Fin b → ℕ := fun i => a * 2 ^ i.val
  constructor
  · refine ⟨modLinearLSB_tc0Circuit p coeff c, modLinearLSB_tc0Circuit_size p coeff c,
      modLinearLSB_tc0Circuit_weightsBounded hp coeff c, fun y => ?_⟩
    rw [modLinearLSB_tc0Circuit_eval hp coeff c y, ← modAffineLSB_eq_modLinearLSB]
  · obtain ⟨hbnd, hev⟩ := modLinearLSB_evalLTF_maj hp coeff c
    refine ⟨evenResidueMajGateWeights p coeff c, evenResidueMajGateThreshold p coeff c,
      evenResidueMajTopThreshold p coeff c, hbnd, fun y => ?_⟩
    rw [hev y, ← modAffineLSB_eq_modLinearLSB]

/-- **Apples-to-Apples Bipartite Single-Clock Depth-2 `MajOfLTF` Upper Bound
(`bipartiteModAffineLSB_majOfLTF`):**
For EVERY odd modulus `p`, EVERY bitwidths `bA, bB`, EVERY multiplier `a`, and EVERY offset `c`,
the bipartite single-clock modular-affine sum `bipartiteModAffineLSB p a c` on `Cube bA × Cube bB`
is computed EXACTLY by:
1. A `ForsterSignRankFloor.MajOfLTF (bA + bB) (Cube bA) (Cube bB)` (width `= bA + bB`, unit `+1`
   top weights, concrete `evalLTF` bottom gates of weight `< p`),
2. A `ForsterSignRankFloor.ThrOfLTF (bA + bB) (Cube bA) (Cube bB)` with `weightSum = bA + bB`,
3. A `TC0Circuit (bA + bB) 2` of exact size `bA + bB + 1`! -/
theorem bipartiteModAffineLSB_majOfLTF {p : ℕ} (hp : Odd p) (bA bB a c : ℕ) :
    (∃ C : MajOfLTF (bA + bB) (Cube bA) (Cube bB),
      ∀ u v, C.eval u v = bipartiteModAffineLSB p a c u v) ∧
    (∃ C : ThrOfLTF (bA + bB) (Cube bA) (Cube bB),
      C.weightSum = bA + bB ∧
      ∀ u v, C.eval u v = bipartiteModAffineLSB p a c u v) ∧
    (∃ T : TC0Circuit (bA + bB) 2,
      T.size = bA + bB + 1 ∧
      T.WeightsBoundedBy p ∧
      ∀ u v, T.eval (Fin.append u v) = bipartiteModAffineLSB p a c u v) := by
  let coeff : Fin (bA + bB) → ℕ :=
    Fin.addCases (fun i : Fin bA => a * 2 ^ i.val) (fun j : Fin bB => a * 2 ^ j.val)
  obtain ⟨_, hev⟩ := modLinearLSB_evalLTF_maj hp coeff c
  let M : MajOfLTF (bA + bB) (Cube bA) (Cube bB) :=
    { gates := fun k =>
        SeparableLTF.ofEvalLTF
          (evenResidueMajGateWeights p coeff c k)
          (evenResidueMajGateThreshold p coeff c k)
      threshold := evenResidueMajTopThreshold p coeff c }
  have hMeval : ∀ u v, M.eval u v = bipartiteModAffineLSB p a c u v := fun u v => by
    unfold MajOfLTF.eval
    simp only [M, SeparableLTF.eval_ofEvalLTF]
    rw [hev (Fin.append u v), ← bipartiteModAffineLSB_eq_modLinearLSB]
  refine ⟨⟨M, hMeval⟩, ⟨M.toThrOfLTF, M.weightSum_toThrOfLTF, hMeval⟩,
    ⟨modLinearLSB_tc0Circuit p coeff c, modLinearLSB_tc0Circuit_size p coeff c,
      modLinearLSB_tc0Circuit_weightsBounded hp coeff c, fun u v => ?_⟩⟩
  rw [modLinearLSB_tc0Circuit_eval hp coeff c (Fin.append u v),
    ← bipartiteModAffineLSB_eq_modLinearLSB]

/-! ## Section 2: Concrete Unconditional Exponential Single-Clock vs. Curve Depth-2 `TC⁰` Separation (`secp256k1` & `secp384k1`) -/

theorem secp256k1_p_odd : Odd Secp256k1.p :=
  Nat.odd_iff.mpr (by decide)

theorem secp256k1_n_odd : Odd Secp256k1.n :=
  Nat.odd_iff.mpr (by decide)

/-- Every `secp384k1` candidate prime `c384.p` is odd (`p % 12 = 7`). -/
theorem secp384k1_p_odd (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates) :
    Odd c384.p := by
  have hmod12 : c384.p % 12 = 7 := by
    simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact callebtc384k1_algebraic_core.1
    · exact roasbeefMain384k1_algebraic_core.1
    · exact roasbeefSmallC384k1_algebraic_core.1
    · exact roasbeefTwistOptB11_algebraic_core.1
    · exact roasbeefLeanCert384k1_algebraic_core.1
  exact Nat.odd_iff.mpr (by omega)

/-- **Concrete Bitcoin `Secp256k1.p` Unary Single-Clock Depth-2 `TC⁰` Collapse (`≤ 257` gates):**
For EVERY multiplier `a : ℕ` (including full 256-bit random or golden-ratio multipliers!) and EVERY
offset `c : ℕ`, `modAffineLSB Secp256k1.p a c` is computed exactly by a `TC0Circuit 256 2` of exact
size `257` (`256` Layer-1 `LTF` gates + `1` top `±1` gate) and a `256`-gate `evalLTF` `MAJ ∘ LTF`! -/
theorem secp256k1_singleClock_modAffineLSB_depth2_TC0 (a c : ℕ) :
    (∃ C : TC0Circuit 256 2,
      C.size = 257 ∧
      C.WeightsBoundedBy Secp256k1.p ∧
      ∀ y : Cube 256, C.eval y = modAffineLSB Secp256k1.p a c y) ∧
    (∃ (w : Fin 256 → Fin 256 → ℤ) (θ : Fin 256 → ℤ) (topThr : ℤ),
      (∀ k i, (w k i).natAbs < Secp256k1.p) ∧
      ∀ y : Cube 256,
        decide (topThr ≤ ∑ k : Fin 256, if evalLTF (w k) (θ k) y then (1 : ℤ) else 0) =
          modAffineLSB Secp256k1.p a c y) :=
  modAffineLSB_in_depth2_TC0 secp256k1_p_odd 256 a c

/-- **Unconditional Exponential Single-Clock vs. Bitcoin `secp256k1` Separation in Depth-2 `TC⁰`
(`singleClock_vs_secp256k1_depth2_TC0_separation`):**
Inside the EXACT SAME depth-2 `MAJ ∘ LTF` / `THR ∘ LTF` model:
1. **Unary Single-Clock Upper Bound (`256` bottom `LTF`s / `TC0Circuit` size `257`):**
   Every scrambled single-clock modular-affine map `(a · x + c) mod Secp256k1.p` is computed exactly
   by a `TC0Circuit 256 2` of size `257` (`256` `LTF` gates).
2. **Apples-to-Apples Bipartite Single-Clock Upper Bound (`510` / `512` `MajOfLTF` gates):**
   Every bipartite single-clock modular-affine sum `(a · (u + v) + c) mod Secp256k1.p` on
   `Cube 255 × Cube 255` (`Cube 256 × Cube 256`) is computed exactly by a `MajOfLTF 510`
   (`MajOfLTF 512`, `≤ 513` gates!).
3. **Exponential `secp256k1` Lower Bound (`> 2^{119}` gates, `> 2^{110}×` Bipartite Separation):**
   By `ForsterSignRankFloor.secp256k1_split_innerProd_maj_ltf_gt_2pow119` and
   `secp256k1_compressed_evalLTF_maj_gt_2pow119`, EVERY depth-2 `MajOfLTF s` (and `ThrOfLTF`)
   computing `secpSplitInnerProd` requires `2 ^ 119 < s` — beating the bipartite single-clock
   construction by strictly more than **`2 ^ 110×`** (`510 * 2 ^ 110 < 2 ^ 119 < s`) and the unary
   `LTF` count by **`> 2 ^ 111×`** (`256 * 2 ^ 111 = 2 ^ 119 < s`)! -/
theorem singleClock_vs_secp256k1_depth2_TC0_separation :
    (∀ a c : ℕ, ∃ C : TC0Circuit 256 2,
      C.size = 257 ∧ C.WeightsBoundedBy Secp256k1.p ∧
      ∀ y : Cube 256, C.eval y = modAffineLSB Secp256k1.p a c y) ∧
    (∀ a c : ℕ, ∃ C : MajOfLTF 510 (Cube 255) (Cube 255),
      ∀ u v, C.eval u v = bipartiteModAffineLSB Secp256k1.p a c u v) ∧
    (∀ a c : ℕ, ∃ C : MajOfLTF 512 (Cube 256) (Cube 256),
      ∀ u v, C.eval u v = bipartiteModAffineLSB Secp256k1.p a c u v) ∧
    (∀ (s : ℕ) (C : MajOfLTF s ShortKeys ShortKeys),
      (∀ P Q, C.eval P Q = secpSplitInnerProd P Q) →
      2 ^ 119 < s ∧ 510 * 2 ^ 110 < s ∧ 256 * 2 ^ 111 < s) ∧
    (∀ (s : ℕ) (C : ThrOfLTF s ShortKeys ShortKeys),
      (∀ P Q, C.eval P Q = secpSplitInnerProd P Q) →
      2 ^ 119 < C.weightSum ∧ 510 * 2 ^ 110 < C.weightSum) := by
  refine ⟨fun a c => (secp256k1_singleClock_modAffineLSB_depth2_TC0 a c).1,
    fun a c => (bipartiteModAffineLSB_majOfLTF secp256k1_p_odd 255 255 a c).1,
    fun a c => (bipartiteModAffineLSB_majOfLTF secp256k1_p_odd 256 256 a c).1,
    fun s C hC => ?_, fun s C hC => ?_⟩
  · have h119 : 2 ^ 119 < s := secp256k1_split_innerProd_maj_ltf_gt_2pow119 C hC
    have h510 : 510 * 2 ^ 110 < 2 ^ 119 := by
      have h512 : 512 * 2 ^ 110 = 2 ^ 119 := by
        rw [show (512 : ℕ) = 2 ^ 9 by decide, ← pow_add]
      have hpos : 0 < 2 ^ 110 := by positivity
      nlinarith
    have h256 : 256 * 2 ^ 111 = 2 ^ 119 := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
    exact ⟨h119, lt_trans h510 h119, by omega⟩
  · have h119 : 2 ^ 119 < C.weightSum := secp256k1_split_innerProd_thr_ltf_gt_2pow119 C hC
    have h510 : 510 * 2 ^ 110 < 2 ^ 119 := by
      have h512 : 512 * 2 ^ 110 = 2 ^ 119 := by
        rw [show (512 : ℕ) = 2 ^ 9 by decide, ← pow_add]
      have hpos : 0 < 2 ^ 110 := by positivity
      nlinarith
    exact ⟨h119, lt_trans h510 h119⟩

/-- **Concrete `PTFFloor.evalLTF` `MAJ ∘ LTF` Separation on Bitcoin `secp256k1` (`510` vs `> 2^{119}`):**
Compares concrete Boolean `evalLTF` majority circuits side-by-side: `510` `evalLTF` gates suffice
for every bipartite single-clock map `(a · (u + v) + c) mod Secp256k1.p`, whereas computing
`secpSplitInnerProd` on compressed 257-bit public keys requires `2 ^ 119 < s` `evalLTF` gates! -/
theorem secp256k1_concrete_evalLTF_singleClock_vs_curve_separation :
    (∀ a c : ℕ, ∃ (w : Fin 510 → Fin (255 + 255) → ℤ) (θ : Fin 510 → ℤ) (topThr : ℤ),
      (∀ k i, (w k i).natAbs < Secp256k1.p) ∧
      ∀ u v : Cube 255,
        decide (topThr ≤ ∑ k : Fin 510, if evalLTF (w k) (θ k) (Fin.append u v) then (1 : ℤ) else 0) =
          bipartiteModAffineLSB Secp256k1.p a c u v) ∧
    (∀ (s : ℕ) (w : Fin s → Fin (257 + 257) → ℤ) (θ : Fin s → ℤ) (topThr : ℤ),
      (∀ P Q : ShortKeys,
        decide (topThr ≤ ∑ i : Fin s,
          if evalLTF (w i) (θ i)
            (Fin.append (encodeCompressedSecpPoint P.val) (encodeCompressedSecpPoint Q.val))
          then (1 : ℤ) else 0) = secpSplitInnerProd P Q) →
      2 ^ 119 < s) := by
  constructor
  · intro a c
    let coeff : Fin (255 + 255) → ℕ :=
      Fin.addCases (fun i : Fin 255 => a * 2 ^ i.val) (fun j : Fin 255 => a * 2 ^ j.val)
    obtain ⟨hbnd, hev⟩ := modLinearLSB_evalLTF_maj secp256k1_p_odd coeff c
    refine ⟨evenResidueMajGateWeights Secp256k1.p coeff c,
      evenResidueMajGateThreshold Secp256k1.p coeff c,
      evenResidueMajTopThreshold Secp256k1.p coeff c, hbnd, fun u v => ?_⟩
    rw [hev (Fin.append u v), ← bipartiteModAffineLSB_eq_modLinearLSB]
  · intro s w θ topThr hC
    exact secp256k1_compressed_evalLTF_maj_gt_2pow119 w θ topThr hC

/-- **Unconditional `secp384k1` Depth-2 `THR_W ∘ LTF` Floor (`2^182 < W`):**
Across all five audited 384-bit candidates `c384 ∈ allSecp384k1Candidates`, every depth-2
`ThrOfLTF` circuit computing `secp384k1SplitInnerProd c384` requires `2 ^ 182 < C.weightSum`. -/
theorem secp384k1_split_innerProd_thr_ltf_gt_2pow182
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {s : ℕ} (C : ThrOfLTF s (ShortScalars c384.n 383) (ShortScalars c384.n 383))
    (hC : ∀ x y, C.eval x y = secp384k1SplitInnerProd c384 x y) :
    2 ^ 182 < C.weightSum := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  let C' : ThrOfLTF s (Cube 383) (Cube 383) := C.comap e e
  have hC' : ∀ x y, C'.eval x y = innerProdMod2 x y := fun x y => by
    simp only [C', ThrOfLTF.eval_comap, hC, secp384k1SplitInnerProd]
    have hx : encodeNat 383 (e x).val.val = x := e.left_inv x
    have hy : encodeNat 383 (e y).val.val = y := e.left_inv y
    rw [hx, hy]
  have hnat : 2 ^ (383 / 2) ≤ C'.weightSum * (383 + 1) :=
    (ip_thr_ltf_exp_lower (by decide : 1 ≤ 383) C' hC').1
  rw [ThrOfLTF.weightSum_comap] at hnat
  have hdiv : 383 / 2 = 191 := by decide
  rw [hdiv] at hnat
  have hpow : 2 ^ 182 * 384 < 2 ^ 191 := by
    have h512 : 2 ^ 182 * 512 = 2 ^ 191 := by
      rw [show (512 : ℕ) = 2 ^ 9 by decide, ← pow_add]
    have hpos : 0 < 2 ^ 182 := by positivity
    nlinarith
  have hlt : 2 ^ 182 * 384 < C.weightSum * 384 := lt_of_lt_of_le hpow hnat
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Unconditional `secp384k1` Depth-2 `MAJ_s ∘ LTF` Floor (`2^182 < s`):** -/
theorem secp384k1_split_innerProd_maj_ltf_gt_2pow182
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {s : ℕ} (C : MajOfLTF s (ShortScalars c384.n 383) (ShortScalars c384.n 383))
    (hC : ∀ x y, C.eval x y = secp384k1SplitInnerProd c384 x y) :
    2 ^ 182 < s := by
  simpa using secp384k1_split_innerProd_thr_ltf_gt_2pow182 c384 hc C.toThrOfLTF hC

/-- **Unconditional Exponential Single-Clock vs. `secp384k1` Depth-2 `TC⁰` Separation
(`> 2^{172}×` Across All Five Audited 384-Bit Candidates):**
For EVERY `c384 ∈ allSecp384k1Candidates`:
1. Unary single-clock `modAffineLSB c384.p a c` on `Cube 384` lies in `TC0Circuit 384 2` of exact
   size **`385`** (`384` bottom `LTF` gates),
2. Bipartite single-clock `bipartiteModAffineLSB c384.p a c` on `Cube 383 × Cube 383`
   (`Cube 384 × Cube 384`) lies in **`MajOfLTF 766`** (`MajOfLTF 768`),
3. Every `MajOfLTF s` computing `secp384k1SplitInnerProd c384` requires **`2 ^ 182 < s`**
   (`768 * 2 ^ 172 < 2 ^ 182 < s`, an explicit **`> 2^{172}×`** bipartite separation!). -/
theorem singleClock_vs_secp384k1_depth2_TC0_separation
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates) :
    (∀ a c : ℕ, ∃ C : TC0Circuit 384 2,
      C.size = 385 ∧ C.WeightsBoundedBy c384.p ∧
      ∀ y : Cube 384, C.eval y = modAffineLSB c384.p a c y) ∧
    (∀ a c : ℕ, ∃ C : MajOfLTF 766 (Cube 383) (Cube 383),
      ∀ u v, C.eval u v = bipartiteModAffineLSB c384.p a c u v) ∧
    (∀ a c : ℕ, ∃ C : MajOfLTF 768 (Cube 384) (Cube 384),
      ∀ u v, C.eval u v = bipartiteModAffineLSB c384.p a c u v) ∧
    (∀ (s : ℕ) (C : MajOfLTF s (ShortScalars c384.n 383) (ShortScalars c384.n 383)),
      (∀ x y, C.eval x y = secp384k1SplitInnerProd c384 x y) →
      2 ^ 182 < s ∧ 768 * 2 ^ 172 < s) := by
  have hp := secp384k1_p_odd c384 hc
  refine ⟨fun a c => (modAffineLSB_in_depth2_TC0 hp 384 a c).1,
    fun a c => (bipartiteModAffineLSB_majOfLTF hp 383 383 a c).1,
    fun a c => (bipartiteModAffineLSB_majOfLTF hp 384 384 a c).1,
    fun s C hC => ?_⟩
  have h182 := secp384k1_split_innerProd_maj_ltf_gt_2pow182 c384 hc C hC
  have h768 : 768 * 2 ^ 172 < 2 ^ 182 := by
    have h1024 : 1024 * 2 ^ 172 = 2 ^ 182 := by
      rw [show (1024 : ℕ) = 2 ^ 10 by decide, ← pow_add]
    have hpos : 0 < 2 ^ 172 := by positivity
    nlinarith
  exact ⟨h182, lt_trans h768 h182⟩

/-! ## Section 3: Sketch 09 (Part A) — `GL(W, 𝔽₂)`-Affine Wire-Scrambling Gauge Invariance & "Funnel vs. Balloon" Bottlenecks -/

/-! ### 3.1 Invertible `GF(2)`-Affine Wire-Scrambling Gauges (`GF2AffineGauge` & `GF2GaugeEquiv`) -/

/-- An invertible `GF(2)`-affine wire-scrambling gauge transformation on `W` Boolean wires:
`z ↦ A · z + v` where `A ∈ GL(W, ZMod 2)` is an invertible `W × W` binary matrix and
`v : Fin W → ZMod 2` is an arbitrary wire-polarity shift. -/
structure GF2AffineGauge (W : ℕ) where
  mat : (Matrix (Fin W) (Fin W) (ZMod 2))ˣ
  shift : Fin W → ZMod 2

namespace GF2AffineGauge

/-- Action of a `GF2AffineGauge W` on a single `W`-bit wire state `z : Cube W`. -/
def applyVec {W : ℕ} (g : GF2AffineGauge W) (z : Cube W) : Cube W :=
  fun i => z2ToBool (g.shift i + ∑ j : Fin W, g.mat.val i j * boolToZ2 (z j))

/-- Action of a `GF2AffineGauge W` on an intermediate layer of `W` Boolean wire functions
`h : Fin W → (X → Bool)`. -/
def apply {X : Type*} {W : ℕ} (g : GF2AffineGauge W) (h : Fin W → (X → Bool)) :
    Fin W → (X → Bool) :=
  fun i x => g.applyVec (fun j => h j x) i

/-- Identity gauge `z ↦ z`. -/
def idGauge (W : ℕ) : GF2AffineGauge W where
  mat := 1
  shift := 0

/-- Exact inverse gauge `z ↦ A⁻¹ · (z - v)`. -/
def inv {W : ℕ} (g : GF2AffineGauge W) : GF2AffineGauge W where
  mat := g.mat⁻¹
  shift := -(g.mat⁻¹.val.mulVec g.shift)

/-- Composition of two `GF(2)`-affine wire-scrambling gauges `(g₂ ∘ g₁)(z) = g₂(g₁(z))`. -/
def comp {W : ℕ} (g₂ g₁ : GF2AffineGauge W) : GF2AffineGauge W where
  mat := g₂.mat * g₁.mat
  shift := g₂.shift + g₂.mat.val.mulVec g₁.shift

private theorem boolToZ2_applyVec {W : ℕ} (g : GF2AffineGauge W) (z : Cube W) (i : Fin W) :
    boolToZ2 (g.applyVec z i) = g.shift i + g.mat.val.mulVec (fun j => boolToZ2 (z j)) i := by
  unfold applyVec Matrix.mulVec dotProduct
  rw [boolToZ2_z2ToBool]

theorem applyVec_id {W : ℕ} (z : Cube W) : (idGauge W).applyVec z = z := by
  funext i
  have h : boolToZ2 ((idGauge W).applyVec z i) = boolToZ2 (z i) := by
    rw [boolToZ2_applyVec]
    change (0 : Fin W → ZMod 2) i + (1 : Matrix (Fin W) (Fin W) (ZMod 2)).mulVec
      (fun j => boolToZ2 (z j)) i = boolToZ2 (z i)
    simp
  have hz := congrArg z2ToBool h
  simpa using hz

theorem applyVec_comp {W : ℕ} (g₂ g₁ : GF2AffineGauge W) (z : Cube W) :
    (g₂.comp g₁).applyVec z = g₂.applyVec (g₁.applyVec z) := by
  funext i
  have h : boolToZ2 ((g₂.comp g₁).applyVec z i) = boolToZ2 (g₂.applyVec (g₁.applyVec z) i) := by
    rw [boolToZ2_applyVec, boolToZ2_applyVec]
    have h1 : (fun j => boolToZ2 (g₁.applyVec z j)) =
        g₁.shift + g₁.mat.val.mulVec (fun j => boolToZ2 (z j)) := by
      funext j; exact boolToZ2_applyVec g₁ z j
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    change (g₂.shift + g₂.mat.val.mulVec g₁.shift) i +
        (g₂.mat * g₁.mat).val.mulVec (fun j => boolToZ2 (z j)) i =
      g₂.shift i + (g₂.mat.val.mulVec g₁.shift +
        (g₂.mat.val * g₁.mat.val).mulVec (fun j => boolToZ2 (z j))) i
    simp [Units.val_mul, add_assoc]
  have hz := congrArg z2ToBool h
  simpa using hz

theorem inv_applyVec {W : ℕ} (g : GF2AffineGauge W) (z : Cube W) :
    g.inv.applyVec (g.applyVec z) = z := by
  rw [← applyVec_comp]
  have hcomp : g.inv.comp g = idGauge W := by
    unfold inv comp idGauge
    congr 1
    · exact inv_mul_cancel g.mat
    · exact neg_add_cancel _
  rw [hcomp, applyVec_id]

theorem applyVec_inv {W : ℕ} (g : GF2AffineGauge W) (z : Cube W) :
    g.applyVec (g.inv.applyVec z) = z := by
  rw [← applyVec_comp]
  have hcomp : g.comp g.inv = idGauge W := by
    unfold inv comp idGauge
    congr 1
    · exact mul_inv_cancel g.mat
    · have hmul : g.mat.val.mulVec (-(g.mat⁻¹.val.mulVec g.shift)) = -g.shift := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.one_mulVec]
      rw [hmul, add_neg_cancel]
  rw [hcomp, applyVec_id]

/-- Bijection `Cube W ≃ Cube W` induced by a `GF2AffineGauge W`. -/
def toEquiv {W : ℕ} (g : GF2AffineGauge W) : Cube W ≃ Cube W where
  toFun := g.applyVec
  invFun := g.inv.applyVec
  left_inv := g.inv_applyVec
  right_inv := g.applyVec_inv

theorem apply_id {X : Type*} {W : ℕ} (h : Fin W → (X → Bool)) :
    (idGauge W).apply h = h := by
  funext i x
  unfold apply
  exact congrFun (applyVec_id (fun j => h j x)) i

theorem apply_comp {X : Type*} {W : ℕ} (g₂ g₁ : GF2AffineGauge W) (h : Fin W → (X → Bool)) :
    (g₂.comp g₁).apply h = g₂.apply (g₁.apply h) := by
  funext i x
  unfold apply
  exact congrFun (applyVec_comp g₂ g₁ (fun j => h j x)) i

theorem inv_apply {X : Type*} {W : ℕ} (g : GF2AffineGauge W) (h : Fin W → (X → Bool)) :
    g.inv.apply (g.apply h) = h := by
  funext i x
  unfold apply
  exact congrFun (g.inv_applyVec (fun j => h j x)) i

theorem apply_inv {X : Type*} {W : ℕ} (g : GF2AffineGauge W) (h : Fin W → (X → Bool)) :
    g.apply (g.inv.apply h) = h := by
  funext i x
  unfold apply
  exact congrFun (g.applyVec_inv (fun j => h j x)) i

end GF2AffineGauge

/-- Two `W`-wire intermediate layers are `GF(2)`-gauge equivalent iff one is obtained from the other
by an invertible `GL(W, 𝔽₂)`-affine wire-scrambling transformation. -/
def GF2GaugeEquiv {X : Type*} {W : ℕ} (h₁ h₂ : Fin W → (X → Bool)) : Prop :=
  ∃ g : GF2AffineGauge W, h₂ = g.apply h₁

theorem GF2GaugeEquiv.refl {X : Type*} {W : ℕ} (h : Fin W → (X → Bool)) :
    GF2GaugeEquiv h h :=
  ⟨GF2AffineGauge.idGauge W, (GF2AffineGauge.apply_id h).symm⟩

theorem GF2GaugeEquiv.symm {X : Type*} {W : ℕ} {h₁ h₂ : Fin W → (X → Bool)}
    (heq : GF2GaugeEquiv h₁ h₂) : GF2GaugeEquiv h₂ h₁ := by
  rcases heq with ⟨g, rfl⟩
  exact ⟨g.inv, (g.inv_apply h₁).symm⟩

theorem GF2GaugeEquiv.trans {X : Type*} {W : ℕ} {h₁ h₂ h₃ : Fin W → (X → Bool)}
    (h12 : GF2GaugeEquiv h₁ h₂) (h23 : GF2GaugeEquiv h₂ h₃) : GF2GaugeEquiv h₁ h₃ := by
  rcases h12 with ⟨g₁, rfl⟩
  rcases h23 with ⟨g₂, rfl⟩
  exact ⟨g₂.comp g₁, (GF2AffineGauge.apply_comp g₂ g₁ h₁).symm⟩

/-! ### 3.2 Exact Gauge-Invariant `GF(2)`-Affine Layer Rank (`f2LayerRank`) & Subset-Wire Basis Compression -/

/-- Constant-`1` truth table over `X` in `ZMod 2`. -/
def constOneZ2 (X : Type*) : X → ZMod 2 := fun _ => 1

/-- `ZMod 2` truth-table vector of wire `i` in layer `h : Fin W → (X → Bool)`. -/
def layerZ2 {X : Type*} {W : ℕ} (h : Fin W → (X → Bool)) (i : Fin W) : X → ZMod 2 :=
  fun x => boolToZ2 (h i x)

/-- `GF(2)`-affine span of a subset `S` of wires in layer `h` together with the constant `1`. -/
def f2AffineSpanOn {X : Type*} {W : ℕ} (h : Fin W → (X → Bool)) (S : Finset (Fin W)) :
    Submodule (ZMod 2) (X → ZMod 2) :=
  Submodule.span (ZMod 2) (insert (constOneZ2 X) (layerZ2 h '' (S : Set (Fin W))))

/-- Full `GF(2)`-affine span of all `W` wires in layer `h` together with the constant `1`. -/
def f2AffineSpan {X : Type*} {W : ℕ} (h : Fin W → (X → Bool)) :
    Submodule (ZMod 2) (X → ZMod 2) :=
  f2AffineSpanOn h Finset.univ

/-- **Gauge-Invariant `GF(2)`-Affine Layer Rank (`f2LayerRank`):**
Exact `𝔽₂`-affine dimension (`finrank (f2AffineSpan h) - 1`) — the minimum number of independent
wire bits ("champagne glasses") spanning every wire of `h` up to `GF(2)`-affine combinations. -/
noncomputable def f2LayerRank {X : Type*} {W : ℕ} (h : Fin W → (X → Bool)) : ℕ :=
  Module.finrank (ZMod 2) (f2AffineSpan h) - 1

private theorem f2AffineSpanOn_finite {X : Type*} {W : ℕ} (h : Fin W → (X → Bool))
    (S : Finset (Fin W)) :
    Module.Finite (ZMod 2) (f2AffineSpanOn h S) :=
  Module.Finite.span_of_finite (ZMod 2)
    (Set.Finite.insert _ ((Finset.finite_toSet S).image (layerZ2 h)))

private theorem layerZ2_apply_eq {X : Type*} {W : ℕ} (g : GF2AffineGauge W)
    (h : Fin W → (X → Bool)) (i : Fin W) :
    layerZ2 (g.apply h) i =
      g.shift i • constOneZ2 X + ∑ j : Fin W, g.mat.val i j • layerZ2 h j := by
  funext x
  unfold layerZ2 GF2AffineGauge.apply GF2AffineGauge.applyVec constOneZ2
  rw [boolToZ2_z2ToBool]
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem f2AffineSpan_apply_le {X : Type*} {W : ℕ} (g : GF2AffineGauge W)
    (h : Fin W → (X → Bool)) :
    f2AffineSpan (g.apply h) ≤ f2AffineSpan h := by
  unfold f2AffineSpan f2AffineSpanOn
  rw [Submodule.span_le]
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hmem
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · rcases hmem with ⟨i, _, rfl⟩
    rw [layerZ2_apply_eq g h i]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))) ?_
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, Finset.mem_univ j, rfl⟩)

/-- **Exact Submodule Gauge Invariance:** Every `GL(W, 𝔽₂)`-affine wire-scrambling transformation
preserves the `GF(2)`-affine span identically! -/
theorem f2AffineSpan_apply {X : Type*} {W : ℕ} (g : GF2AffineGauge W)
    (h : Fin W → (X → Bool)) :
    f2AffineSpan (g.apply h) = f2AffineSpan h := by
  refine le_antisymm (f2AffineSpan_apply_le g h) ?_
  have hback := f2AffineSpan_apply_le g.inv (g.apply h)
  rwa [g.inv_apply] at hback

/-- **Exact `GF(2)`-Rank Gauge Invariance (`f2LayerRank_apply`):**
NO invertible `GL(W, 𝔽₂)`-affine wire-scrambling gauge can alter `f2LayerRank`! -/
theorem f2LayerRank_apply {X : Type*} {W : ℕ} (g : GF2AffineGauge W)
    (h : Fin W → (X → Bool)) :
    f2LayerRank (g.apply h) = f2LayerRank h := by
  unfold f2LayerRank
  rw [f2AffineSpan_apply]

theorem f2LayerRank_eq_of_gaugeEquiv {X : Type*} {W : ℕ} {h₁ h₂ : Fin W → (X → Bool)}
    (heq : GF2GaugeEquiv h₁ h₂) :
    f2LayerRank h₁ = f2LayerRank h₂ := by
  rcases heq with ⟨g, rfl⟩
  exact (f2LayerRank_apply g h₁).symm

/-- **Downstream Bipartite Gauge Invariance (`downstream_bipartite_gauge_invariant`):**
Any bipartite function `f` computed by an arbitrary top combiner `G` over a layer `h` is
identically computed over any gauge-scrambled layer `g.apply h` by `G ∘ g.inv.applyVec`, leaving
`nonnegRank`, `signRank`, and real `rank` untouched. -/
theorem downstream_bipartite_gauge_invariant {U V : Type*} {W : ℕ}
    (g : GF2AffineGauge W) (h : Fin W → (U × V → Bool)) (G : Cube W → Bool) :
    ∃ G' : Cube W → Bool,
      (∀ u v, G' (fun i => (g.apply h) i (u, v)) = G (fun i => h i (u, v))) ∧
      nonnegRank (boolZeroOneMatrix fun u v => G' (fun i => (g.apply h) i (u, v))) =
        nonnegRank (boolZeroOneMatrix fun u v => G (fun i => h i (u, v))) ∧
      signRank (boolSignMatrix fun u v => G' (fun i => (g.apply h) i (u, v))) =
        signRank (boolSignMatrix fun u v => G (fun i => h i (u, v))) := by
  refine ⟨fun z => G (g.inv.applyVec z), ?_, ?_, ?_⟩
  · intro u v
    have hvec : (fun i => (g.apply h) i (u, v)) = g.applyVec (fun i => h i (u, v)) := rfl
    dsimp only
    rw [hvec, g.inv_applyVec]
  · congr 1; ext u v
    have hvec : (fun i => (g.apply h) i (u, v)) = g.applyVec (fun i => h i (u, v)) := rfl
    simp [boolZeroOneMatrix, hvec, g.inv_applyVec]
  · congr 1; ext u v
    have hvec : (fun i => (g.apply h) i (u, v)) = g.applyVec (fun i => h i (u, v)) := rfl
    simp [boolSignMatrix, hvec, g.inv_applyVec]

/-- Real-rank gauge invariance corollary for any finite-column bipartite layer. -/
theorem downstream_bipartite_realRank_gauge_invariant {U V : Type*} [Fintype V] {W : ℕ}
    (g : GF2AffineGauge W) (h : Fin W → (U × V → Bool)) (G : Cube W → Bool) :
    ∃ G' : Cube W → Bool,
      (∀ u v, G' (fun i => (g.apply h) i (u, v)) = G (fun i => h i (u, v))) ∧
      (boolSignMatrix fun u v => G' (fun i => (g.apply h) i (u, v))).rank =
        (boolSignMatrix fun u v => G (fun i => h i (u, v))).rank ∧
      (boolZeroOneMatrix fun u v => G' (fun i => (g.apply h) i (u, v))).rank =
        (boolZeroOneMatrix fun u v => G (fun i => h i (u, v))).rank := by
  refine ⟨fun z => G (g.inv.applyVec z), fun u v => ?_, ?_, ?_⟩
  · have hvec : (fun i => (g.apply h) i (u, v)) = g.applyVec (fun i => h i (u, v)) := rfl
    dsimp only; rw [hvec, g.inv_applyVec]
  · congr 1; ext u v
    have hvec : (fun i => (g.apply h) i (u, v)) = g.applyVec (fun i => h i (u, v)) := rfl
    simp [boolSignMatrix, hvec, g.inv_applyVec]
  · congr 1; ext u v
    have hvec : (fun i => (g.apply h) i (u, v)) = g.applyVec (fun i => h i (u, v)) := rfl
    simp [boolZeroOneMatrix, hvec, g.inv_applyVec]

private theorem finrank_sup_span_singleton_z2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (M : Submodule (ZMod 2) E) [Module.Finite (ZMod 2) M] (v : E) (hv : v ∉ M) :
    Module.finrank (ZMod 2) (M ⊔ Submodule.span (ZMod 2) {v} : Submodule (ZMod 2) E) =
      Module.finrank (ZMod 2) M + 1 := by
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ M.zero_mem)
  have hspan1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 :=
    finrank_span_singleton hv0
  have hinf : M ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rcases Submodule.mem_span_singleton.mp hw.2 with ⟨c, rfl⟩
    have hc : c = 0 ∨ c = 1 := by
      fin_cases c
      · left; rfl
      · right; rfl
    rcases hc with rfl | rfl
    · simp
    · simp only [one_smul] at hw
      exact absurd hw.1 hv
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span (ZMod 2) {v})
  rw [hinf, finrank_bot, add_zero, hspan1] at hadd
  exact hadd

private theorem f2AffineSpanOn_insert {X : Type*} {W : ℕ} (h : Fin W → (X → Bool))
    (a : Fin W) (T : Finset (Fin W)) :
    f2AffineSpanOn h (insert a T) =
      f2AffineSpanOn h T ⊔ Submodule.span (ZMod 2) {layerZ2 h a} := by
  unfold f2AffineSpanOn
  rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_comm, Set.insert_eq, Submodule.span_union,
    sup_comm]

private theorem f2AffineSpanOn_mono {X : Type*} {W : ℕ} (h : Fin W → (X → Bool))
    {S₁ S₂ : Finset (Fin W)} (hsub : S₁ ⊆ S₂) :
    f2AffineSpanOn h S₁ ≤ f2AffineSpanOn h S₂ := by
  unfold f2AffineSpanOn
  refine Submodule.span_mono (Set.insert_subset_insert ?_)
  exact Set.image_mono (Finset.coe_subset.mpr hsub)

private theorem mem_f2AffineSpanOn_exists_comb {X : Type*} {W r : ℕ}
    (h : Fin W → (X → Bool)) (S : Finset (Fin W)) (e : Fin r ≃ S)
    {v : X → ZMod 2} (hv : v ∈ f2AffineSpanOn h S) :
    ∃ (c : ZMod 2) (m : Fin r → ZMod 2),
      v = c • constOneZ2 X + ∑ k : Fin r, m k • layerZ2 h (e k).1 := by
  classical
  refine Submodule.span_induction (p := fun u _ =>
      ∃ (c : ZMod 2) (m : Fin r → ZMod 2),
        u = c • constOneZ2 X + ∑ k : Fin r, m k • layerZ2 h (e k).1)
    ?_ ?_ ?_ ?_ hv
  · intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | himg
    · refine ⟨1, fun _ => 0, ?_⟩
      simp
    · rcases himg with ⟨j, hj, rfl⟩
      let k₀ : Fin r := e.symm ⟨j, hj⟩
      refine ⟨0, fun k => if k = k₀ then 1 else 0, ?_⟩
      simp only [zero_smul, zero_add]
      have hterm : ∀ k : Fin r,
          (if k = k₀ then (1 : ZMod 2) else 0) • layerZ2 h (e k).1 =
          if k = k₀ then layerZ2 h (e k₀).1 else 0 := fun k => by
        by_cases hk : k = k₀ <;> simp [hk]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp [k₀]
  · refine ⟨0, fun _ => 0, ?_⟩; simp
  · rintro _ _ _ _ ⟨c₁, m₁, rfl⟩ ⟨c₂, m₂, rfl⟩
    refine ⟨c₁ + c₂, fun k => m₁ k + m₂ k, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  · rintro a _ _ ⟨c, m, rfl⟩
    refine ⟨a * c, fun k => a * m k, ?_⟩
    simp only [smul_add, Finset.smul_sum, mul_smul]

/-- **Exact Subset-Wire Basis Compression Theorem (`exists_wire_basis_of_f2LayerRank`):**
For EVERY nonempty domain `X` and EVERY `W`-wire intermediate layer `h : Fin W → (X → Bool)` of
gauge-invariant `GF(2)`-affine rank `r := f2LayerRank h`:
1. `r ≤ W`,
2. There exist `r` ACTUAL basis wire indices `idx : Fin r → Fin W` and `W` explicit `GF(2)`-affine
   reconstruction forms `reconstruct : Fin W → MCAffine r` such that EVERY wire `h i` is computed
   identically from just those `r` basis wires:
   `∀ i x, h i x = (reconstruct i).eval (fun k => h (idx k) x)`! -/
theorem exists_wire_basis_of_f2LayerRank {X : Type*} [Nonempty X] {W : ℕ}
    (h : Fin W → (X → Bool)) :
    f2LayerRank h ≤ W ∧
    ∃ (idx : Fin (f2LayerRank h) → Fin W) (reconstruct : Fin W → MCAffine (f2LayerRank h)),
      ∀ (i : Fin W) (x : X), h i x = (reconstruct i).eval (fun k => h (idx k) x) := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Finset (Fin W), S.card = n ∧ f2AffineSpanOn h S = f2AffineSpan h :=
    ⟨W, Finset.univ, by simp, rfl⟩
  let m : ℕ := Nat.find hex
  obtain ⟨S, hScard, hSspan⟩ := Nat.find_spec hex
  have hSmin : ∀ i ∈ S, layerZ2 h i ∉ f2AffineSpanOn h (S.erase i) := by
    intro i hi hmem
    have heq : f2AffineSpanOn h (S.erase i) = f2AffineSpan h := by
      rw [← hSspan]
      refine le_antisymm (f2AffineSpanOn_mono h (Finset.erase_subset i S)) ?_
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [f2AffineSpanOn_insert]
      exact sup_le le_rfl (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    have hlt : (S.erase i).card < m := by
      rw [Finset.card_erase_of_mem hi, hScard]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    exact Nat.find_min hex hlt ⟨S.erase i, rfl, heq⟩
  have hconst_ne : constOneZ2 X ≠ 0 := by
    intro h0
    have hx := congrFun h0 (Classical.arbitrary X)
    exact one_ne_zero hx
  have hfinrank_sub : ∀ T : Finset (Fin W), T ⊆ S →
      Module.finrank (ZMod 2) (f2AffineSpanOn h T) = 1 + T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        have h0 : f2AffineSpanOn h ∅ = Submodule.span (ZMod 2) {constOneZ2 X} := by
          simp [f2AffineSpanOn]
        rw [h0, finrank_span_singleton hconst_ne]
        simp
    | @insert a T ha ih =>
        intro hsub
        have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
        have hTsub : T ⊆ S.erase a := by
          intro j hj
          exact Finset.mem_erase.mpr ⟨fun hja => ha (hja ▸ hj), hsub (Finset.mem_insert_of_mem hj)⟩
        have haNotMem : layerZ2 h a ∉ f2AffineSpanOn h T := fun hmem =>
          hSmin a haS (f2AffineSpanOn_mono h hTsub hmem)
        have : Module.Finite (ZMod 2) (f2AffineSpanOn h T) := f2AffineSpanOn_finite h T
        rw [f2AffineSpanOn_insert, finrank_sup_span_singleton_z2 _ _ haNotMem,
          ih (hTsub.trans (Finset.erase_subset a S)), Finset.card_insert_of_notMem ha]
        omega
  have hrank_eq : f2LayerRank h = S.card := by
    unfold f2LayerRank
    rw [← hSspan, hfinrank_sub S Finset.Subset.rfl]
    omega
  have hleW : f2LayerRank h ≤ W := by
    rw [hrank_eq]
    calc S.card ≤ (Finset.univ : Finset (Fin W)).card := Finset.card_le_card (Finset.subset_univ S)
      _ = W := by simp
  let e : Fin (f2LayerRank h) ≃ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrank_eq])).symm
  have hrec_each : ∀ i : Fin W, ∃ aff : MCAffine (f2LayerRank h),
      ∀ x : X, h i x = aff.eval (fun k => h (e k).1 x) := by
    intro i
    have hiMem : layerZ2 h i ∈ f2AffineSpanOn h S := by
      rw [hSspan]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, Finset.mem_univ i, rfl⟩)
    obtain ⟨c, coeff, hcomb⟩ := mem_f2AffineSpanOn_exists_comb h S e hiMem
    refine ⟨⟨z2ToBool c, fun k => z2ToBool (coeff k)⟩, fun x => ?_⟩
    have hx := congrFun hcomb x
    have hx' : boolToZ2 (h i x) =
        boolToZ2 ((MCAffine.mk (z2ToBool c) (fun k => z2ToBool (coeff k))).eval
          (fun k => h (e k).1 x)) := by
      rw [MCAffine.boolToZ2_eval]
      unfold MCAffine.evalZ2
      simp only [boolToZ2_z2ToBool]
      simpa [layerZ2, constOneZ2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
    have hzb := congrArg z2ToBool hx'
    simpa using hzb
  refine ⟨hleW, fun k => (e k).1, fun i => Classical.choose (hrec_each i),
    fun i x => Classical.choose_spec (hrec_each i) x⟩

theorem f2LayerRank_le_width {X : Type*} [Nonempty X] {W : ℕ} (h : Fin W → (X → Bool)) :
    f2LayerRank h ≤ W :=
  (exists_wire_basis_of_f2LayerRank h).1

/-! ### 3.3 Funnel vs. Balloon Theorem (a): Pure Information Funnel (`Alice → Funnel(W, rank ≤ r) → Bob`) -/

private theorem hasRealFact_mono {X Y : Type*} {r₁ r₂ : ℕ} {M : Matrix X Y ℝ}
    (hr : r₁ ≤ r₂) (h : HasRealFact r₁ M) : HasRealFact r₂ M := by
  rcases h with ⟨A, B, rfl⟩
  refine ⟨Matrix.of fun i k => if hk : k.val < r₁ then A i ⟨k.val, hk⟩ else 0,
    Matrix.of fun k j => if hk : k.val < r₁ then B ⟨k.val, hk⟩ j else 0, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  symm
  have hsplit :
      (∑ k : Fin r₂, (if hk : k.val < r₁ then A i ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < r₁ then B ⟨k.val, hk⟩ j else 0)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r₂ => k.val < r₁),
        (if hk : k.val < r₁ then A i ⟨k.val, hk⟩ * B ⟨k.val, hk⟩ j else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < r₁ <;> simp [hk]
  rw [hsplit]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := r₁)) heq))
    (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    (fun k hk => by simp [(Finset.mem_filter.mp hk).2])

/-- **Pure Information Funnel Capacity Theorem (`pure_info_funnel_rank_bounds`):**
Suppose ANY `W`-wire intermediate layer `hA : Fin W → U → Bool` (even with `W = 10,000` scrambled
wires!) has `GF(2)`-affine rank `f2LayerRank hA ≤ r`, and ANY arbitrary downstream function
`G : Cube W → V → Bool` computes `f u v = G (fun i => hA i u) v`. Then:
1. `HasNonnegFact (2 ^ r) (boolZeroOneMatrix f)` and `nonnegRank (boolZeroOneMatrix f) ≤ 2 ^ r`,
2. `HasRealFact (2 ^ r) (boolSignMatrix f)` and `signRank (boolSignMatrix f) ≤ 2 ^ r`,
3. `[Fintype V] → (boolSignMatrix f).rank ≤ 2 ^ r` and `(boolZeroOneMatrix f).rank ≤ 2 ^ r`! -/
theorem pure_info_funnel_rank_bounds {U V : Type*} [Nonempty U] {W r : ℕ}
    (hA : Fin W → U → Bool) (hr : f2LayerRank hA ≤ r)
    (G : Cube W → V → Bool) (f : U → V → Bool)
    (hf : ∀ u v, G (fun i => hA i u) v = f u v) :
    HasNonnegFact (2 ^ r) (boolZeroOneMatrix f) ∧
    nonnegRank (boolZeroOneMatrix f) ≤ 2 ^ r ∧
    HasRealFact (2 ^ r) (boolSignMatrix f) ∧
    signRank (boolSignMatrix f) ≤ 2 ^ r := by
  classical
  set r₀ := f2LayerRank hA
  obtain ⟨_, idx, recAff, hrec⟩ := exists_wire_basis_of_f2LayerRank hA
  let b : U → Cube r₀ := fun u k => hA (idx k) u
  let G' : Cube r₀ → V → Bool := fun z v => G (fun i => (recAff i).eval z) v
  have hG' : ∀ u v, G' (b u) v = f u v := fun u v => by
    have hvec : (fun i => (recAff i).eval (b u)) = (fun i => hA i u) := by
      funext i; exact (hrec i u).symm
    dsimp only [G']
    rw [hvec, hf u v]
  let e : Cube r₀ ≃ Fin (2 ^ r₀) := Fintype.equivFinOfCardEq (by simp [Cube])
  have hpow : 2 ^ r₀ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hN0 : HasNonnegFact (2 ^ r₀) (boolZeroOneMatrix f) := by
    refine ⟨Matrix.of fun u k => if b u = e.symm k then (1 : ℝ) else 0,
      Matrix.of fun k v => if G' (e.symm k) v then (1 : ℝ) else 0,
      fun u k => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
      fun k v => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num, ?_⟩
    ext u v
    simp only [boolZeroOneMatrix, Matrix.of_apply, Matrix.mul_apply]
    have hterm : ∀ k : Fin (2 ^ r₀),
        (if b u = e.symm k then (1 : ℝ) else 0) * (if G' (e.symm k) v then (1 : ℝ) else 0) =
        if k = e (b u) then (if G' (b u) v then (1 : ℝ) else 0) else 0 := fun k => by
      by_cases hk : k = e (b u)
      · subst hk; simp [Equiv.symm_apply_apply]
      · have hne : b u ≠ e.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk, hne]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq', hG' u v]
  have hR0 : HasRealFact (2 ^ r₀) (boolSignMatrix f) := by
    refine ⟨Matrix.of fun u k => if b u = e.symm k then (1 : ℝ) else 0,
      Matrix.of fun k v => (boolSign (G' (e.symm k) v) : ℝ), ?_⟩
    ext u v
    simp only [boolSignMatrix, Matrix.of_apply, Matrix.mul_apply]
    have hterm : ∀ k : Fin (2 ^ r₀),
        (if b u = e.symm k then (1 : ℝ) else 0) * (boolSign (G' (e.symm k) v) : ℝ) =
        if k = e (b u) then (boolSign (G' (b u) v) : ℝ) else 0 := fun k => by
      by_cases hk : k = e (b u)
      · subst hk; simp [Equiv.symm_apply_apply]
      · have hne : b u ≠ e.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk, hne]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq', hG' u v]
  have hN := hasNonnegFact_mono hpow hN0
  have hR := hasRealFact_mono hpow hR0
  exact ⟨hN, nonnegRank_le_of_hasNonnegFact hN, hR,
    hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix f) hR⟩

/-- Real-rank corollary of `pure_info_funnel_rank_bounds` on finite `V`. -/
theorem pure_info_funnel_realRank_le {U V : Type*} [Nonempty U] [Fintype V] {W r : ℕ}
    (hA : Fin W → U → Bool) (hr : f2LayerRank hA ≤ r)
    (G : Cube W → V → Bool) (f : U → V → Bool)
    (hf : ∀ u v, G (fun i => hA i u) v = f u v) :
    (boolZeroOneMatrix f).rank ≤ 2 ^ r ∧ (boolSignMatrix f).rank ≤ 2 ^ r := by
  obtain ⟨hN, _, hR, _⟩ := pure_info_funnel_rank_bounds hA hr G f hf
  exact ⟨hasNonnegFact_implies_rank_le hN, hasRealFact_implies_rank_le hR⟩

/-- **Mandatory Ballooning on Bitcoin `secp256k1` (Pure Information Funnel, Gauge-Invariant!):**
For ANY physical width `W` and ANY wire layer `hA : Fin W → ShortKeys → Bool` feeding ANY
arbitrary downstream Bob combiner `G : Cube W → ShortKeys → Bool` computing `secpSplitInnerProd`:
`128 ≤ f2LayerRank hA` (Forster), `254 ≤ f2LayerRank hA` (shadow `nonnegRank`), and
**`255 ≤ f2LayerRank hA`** (exact real rank) — identically for every gauge-equivalent scrambling
`g.apply hA` (`g : GF2AffineGauge W`)! -/
theorem secp256k1_pure_info_funnel_must_balloon {W : ℕ}
    (hA : Fin W → ShortKeys → Bool) (G : Cube W → ShortKeys → Bool)
    (hf : ∀ P Q, G (fun i => hA i P) Q = secpSplitInnerProd P Q) :
    128 ≤ f2LayerRank hA ∧
    254 ≤ f2LayerRank hA ∧
    255 ≤ f2LayerRank hA ∧
    ∀ g : GF2AffineGauge W, 255 ≤ f2LayerRank (g.apply hA) := by
  have : Nonempty ShortKeys := ⟨shortKeyEquiv (fun _ => false)⟩
  obtain ⟨hN, _, hR, hSR⟩ := pure_info_funnel_rank_bounds hA le_rfl G secpSplitInnerProd hf
  have h128 : 128 ≤ f2LayerRank hA := by
    have hlt := lt_of_lt_of_le secp256k1_split_innerProd_signRank_ge_2pow127.1 hSR
    have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have h254 : 254 ≤ f2LayerRank hA := by
    have hle := (secp256k1_lp_shadow_dimension_ge_2_pow_126.1 _ hN).2.2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hRip : HasRealFact (2 ^ f2LayerRank hA) (ipMatrix 255) := by
    have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
      ext x y
      simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
    rw [← hsub]
    exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hR
  have h255 : 255 ≤ f2LayerRank hA := by
    have hle : 2 ^ 255 ≤ 2 ^ f2LayerRank hA := by
      rw [← ipMatrix_realRank 255]
      exact hasRealFact_implies_rank_le hRip
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  exact ⟨h128, h254, h255, fun g => by rw [f2LayerRank_apply]; exact h255⟩

/-- **Mandatory Ballooning on All Five `secp384k1` Candidates (Pure Information Funnel, Gauge-Invariant!):**
`192 ≤ f2LayerRank hA` (Forster), `382 ≤ f2LayerRank hA` (shadow), and **`383 ≤ f2LayerRank hA`**
(exact real rank), invariant under every `GF2AffineGauge W`! -/
theorem secp384k1_pure_info_funnel_must_balloon
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates) {W : ℕ}
    (hA : Fin W → ShortScalars c384.n 383 → Bool)
    (G : Cube W → ShortScalars c384.n 383 → Bool)
    (hf : ∀ x y, G (fun i => hA i x) y = secp384k1SplitInnerProd c384 x y) :
    192 ≤ f2LayerRank hA ∧
    382 ≤ f2LayerRank hA ∧
    383 ≤ f2LayerRank hA ∧
    ∀ g : GF2AffineGauge W, 383 ≤ f2LayerRank (g.apply hA) := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  have : Nonempty (ShortScalars c384.n 383) := ⟨e (fun _ => false)⟩
  have h384 := secp384k1_lp_shadow_dimension_ge_2_pow_190 c384 hc
  obtain ⟨hN, _, hR, hSR⟩ :=
    pure_info_funnel_rank_bounds hA le_rfl G (secp384k1SplitInnerProd c384) hf
  have h192 : 192 ≤ f2LayerRank hA := by
    have hlt := lt_of_lt_of_le h384.1 hSR
    have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have h382 : 382 ≤ f2LayerRank hA := by
    have hle := (h384.2.1 _ hN).2.2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hRip : HasRealFact (2 ^ f2LayerRank hA) (ipMatrix 383) := by
    have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
      ext x y
      simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
        Matrix.of_apply, secp384k1SplitInnerProd]
      have hx : encodeNat 383 (e x).val.val = x := e.left_inv x
      have hy : encodeNat 383 (e y).val.val = y := e.left_inv y
      rw [hx, hy]
    rw [← hsub]
    exact hasRealFact_comap e e hR
  have h383_r : 383 ≤ f2LayerRank hA := by
    have hle : 2 ^ 383 ≤ 2 ^ f2LayerRank hA := by
      rw [← ipMatrix_realRank 383]
      exact hasRealFact_implies_rank_le hRip
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  exact ⟨h192, h382, h383_r, fun g => by rw [f2LayerRank_apply]; exact h383_r⟩

/-! ### 3.4 Funnel vs. Balloon Theorem (b): Shared-Input Bottom-`MC`/`B_2` Funnel & Per-Wire Funnel -/

/-- **Shared-Input Bottom-`MC` Funnel Theorem (`mc_funnel_rank_bounds_shadow_and_real_rank`):**
Suppose a bottom `MCCircuit (nA + nB) W` with `m_bot = bot.mcSize` `AND` gates (and unlimited free
`XOR`/`XNOR`/`NOT`) outputs `W` physical wires `h i (x, y) := bot.eval (Fin.append (encA x) (encB y)) i`
whose gauge-invariant `GF(2)`-affine rank on `X × Y` satisfies `f2LayerRank h ≤ r`, feeding ANY
unrestricted top circuit `G : Cube W → Bool`. Composing `exists_wire_basis_of_f2LayerRank` directly
with `LayerSliceMCFloor.sliced_pure_mc_hasNonnegFact` and `sliced_pure_mc_hasRealFact` proves:
1. `HasNonnegFact (4 ^ bot.mcSize * 2 ^ r) (boolZeroOneMatrix f)` and
   `nonnegRank (boolZeroOneMatrix f) ≤ 4 ^ bot.mcSize * 2 ^ r`,
2. `HasRealFact (4 ^ bot.mcSize * 2 ^ r) (boolSignMatrix f)` and
   `signRank (boolSignMatrix f) ≤ 4 ^ bot.mcSize * 2 ^ r`! -/
theorem mc_funnel_rank_bounds_shadow_and_real_rank
    {X Y : Type*} [Nonempty X] [Nonempty Y] {nA nB W r : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB)
    (bot : MCCircuit (nA + nB) W)
    (hr : f2LayerRank (fun i (p : X × Y) => bot.eval (Fin.append (encA p.1) (encB p.2)) i) ≤ r)
    (G : Cube W → Bool) (f : X → Y → Bool)
    (hf : ∀ x y, G (bot.eval (Fin.append (encA x) (encB y))) = f x y) :
    HasNonnegFact (4 ^ bot.mcSize * 2 ^ r) (boolZeroOneMatrix f) ∧
    nonnegRank (boolZeroOneMatrix f) ≤ 4 ^ bot.mcSize * 2 ^ r ∧
    HasRealFact (4 ^ bot.mcSize * 2 ^ r) (boolSignMatrix f) ∧
    signRank (boolSignMatrix f) ≤ 4 ^ bot.mcSize * 2 ^ r := by
  let h : Fin W → (X × Y → Bool) :=
    fun i p => bot.eval (Fin.append (encA p.1) (encB p.2)) i
  set r₀ := f2LayerRank h
  obtain ⟨_, idx, recAff, hrec⟩ := exists_wire_basis_of_f2LayerRank h
  let botComp : MCCircuit (nA + nB) r₀ :=
    ⟨bot.mcSize, bot.program, fun k => bot.outputs (idx k)⟩
  let GComp : Cube r₀ → Bool := fun z => G (fun i => (recAff i).eval z)
  have hcomp_eval : ∀ x y,
      GComp (botComp.eval (Fin.append (encA x) (encB y))) = f x y := fun x y => by
    have hvec : (fun i => (recAff i).eval (botComp.eval (Fin.append (encA x) (encB y)))) =
        bot.eval (Fin.append (encA x) (encB y)) := by
      funext i
      exact (hrec i (x, y)).symm
    dsimp only [GComp]
    rw [hvec, hf x y]
  have hpow : 4 ^ bot.mcSize * 2 ^ r₀ ≤ 4 ^ bot.mcSize * 2 ^ r :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have hN0 := sliced_pure_mc_hasNonnegFact GComp botComp.mcSize botComp.program botComp.outputs
  have hN_sub : (boolZeroOneMatrix fun u v => GComp (botComp.eval (Fin.append u v))).submatrix encA encB =
      boolZeroOneMatrix f := by
    ext x y; simp [boolZeroOneMatrix, hcomp_eval x y]
  have hN := hasNonnegFact_mono hpow (hN_sub ▸ hasNonnegFact_comap encA encB hN0)
  have hR0 := sliced_pure_mc_hasRealFact GComp botComp.mcSize botComp.program botComp.outputs
  have hR_sub : (boolSignMatrix fun u v => GComp (botComp.eval (Fin.append u v))).submatrix encA encB =
      boolSignMatrix f := by
    ext x y; simp [boolSignMatrix, hcomp_eval x y]
  have hR := hasRealFact_mono hpow (hR_sub ▸ hasRealFact_comap encA encB hR0)
  exact ⟨hN, nonnegRank_le_of_hasNonnegFact hN, hR,
    hasRealFact_implies_signRank_le (isSignMatrix_boolSignMatrix f) hR⟩

/-- Real-rank corollary of `mc_funnel_rank_bounds_shadow_and_real_rank` on finite `Y`. -/
theorem mc_funnel_realRank_le
    {X Y : Type*} [Nonempty X] [Nonempty Y] [Fintype Y] {nA nB W r : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB)
    (bot : MCCircuit (nA + nB) W)
    (hr : f2LayerRank (fun i (p : X × Y) => bot.eval (Fin.append (encA p.1) (encB p.2)) i) ≤ r)
    (G : Cube W → Bool) (f : X → Y → Bool)
    (hf : ∀ x y, G (bot.eval (Fin.append (encA x) (encB y))) = f x y) :
    (boolZeroOneMatrix f).rank ≤ 4 ^ bot.mcSize * 2 ^ r ∧
    (boolSignMatrix f).rank ≤ 4 ^ bot.mcSize * 2 ^ r := by
  obtain ⟨hN, _, hR, _⟩ := mc_funnel_rank_bounds_shadow_and_real_rank encA encB bot hr G f hf
  exact ⟨hasNonnegFact_implies_rank_le hN, hasRealFact_implies_rank_le hR⟩

/-- **Shared-Input Bottom-`MC` Skip-Edge Funnel Theorem (`mc_skip_funnel_nonnegRank_bound`):**
Even when the top combiner `G : Cube W → X → Y → Bool` is allowed arbitrary skip edges to `(x, y)`
with per-slice nonnegative rank `≤ R_top`, a `GF(2)`-rank-`≤ r` funnel forces
`HasNonnegFact (4 ^ bot.mcSize * 4 ^ r * R_top) (boolZeroOneMatrix f)`. -/
theorem mc_skip_funnel_nonnegRank_bound
    {X Y : Type*} [Nonempty X] [Nonempty Y] {nA nB W r R_top : ℕ}
    (encA : X → Cube nA) (encB : Y → Cube nB)
    (bot : MCCircuit (nA + nB) W)
    (hr : f2LayerRank (fun i (p : X × Y) => bot.eval (Fin.append (encA p.1) (encB p.2)) i) ≤ r)
    (G : Cube W → X → Y → Bool)
    (hG : ∀ z : Cube W, HasNonnegFact R_top (boolZeroOneMatrix (G z)))
    (f : X → Y → Bool)
    (hf : ∀ x y, G (bot.eval (Fin.append (encA x) (encB y))) x y = f x y) :
    HasNonnegFact (4 ^ bot.mcSize * 4 ^ r * R_top) (boolZeroOneMatrix f) := by
  let h : Fin W → (X × Y → Bool) :=
    fun i p => bot.eval (Fin.append (encA p.1) (encB p.2)) i
  set r₀ := f2LayerRank h
  obtain ⟨_, idx, recAff, hrec⟩ := exists_wire_basis_of_f2LayerRank h
  let botComp : MCCircuit (nA + nB) r₀ :=
    ⟨bot.mcSize, bot.program, fun k => bot.outputs (idx k)⟩
  let GComp : Cube r₀ → X → Y → Bool := fun z x y => G (fun i => (recAff i).eval z) x y
  have hGComp : ∀ z : Cube r₀, HasNonnegFact R_top (boolZeroOneMatrix (GComp z)) := fun z =>
    hG (fun i => (recAff i).eval z)
  have hN0 := sliced_skip_mc_hasNonnegFact encA encB GComp hGComp
    botComp.mcSize botComp.program botComp.outputs
  have hmat : (boolZeroOneMatrix fun x y => GComp (botComp.eval (Fin.append (encA x) (encB y))) x y) =
      boolZeroOneMatrix f := by
    ext x y
    have hvec : (fun i => (recAff i).eval (botComp.eval (Fin.append (encA x) (encB y)))) =
        bot.eval (Fin.append (encA x) (encB y)) := by
      funext i; exact (hrec i (x, y)).symm
    simp only [boolZeroOneMatrix, Matrix.of_apply, GComp, hvec, hf x y]
  rw [hmat] at hN0
  have hpow : 4 ^ bot.mcSize * 4 ^ r₀ * R_top ≤ 4 ^ bot.mcSize * 4 ^ r * R_top :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 4) hr))
  exact hasNonnegFact_mono hpow hN0

/-- **Per-Wire Bipartite Rank Funnel Theorem (`bipartite_wire_funnel_nonnegRank_bound`):**
If EVERY wire `h i` (and `!h i`) of a `W`-wire intermediate layer has nonnegative rank `≤ R_b`,
`f2LayerRank h ≤ r`, and every top slice `G z` has nonnegative rank `≤ R_top`, then compressing
onto `r₀ = f2LayerRank h ≤ r` actual basis wires gives `HasNonnegFact ((2 * R_b) ^ r₀ * R_top)`. -/
theorem bipartite_wire_funnel_nonnegRank_bound
    {X Y : Type*} [Nonempty X] [Nonempty Y] {W R_b R_top : ℕ}
    (h : Fin W → (X × Y → Bool))
    (hh : ∀ i : Fin W,
      HasNonnegFact R_b (boolZeroOneMatrix fun x y => h i (x, y)) ∧
      HasNonnegFact R_b (boolZeroOneMatrix fun x y => !(h i (x, y))))
    (G : Cube W → X → Y → Bool)
    (hG : ∀ z : Cube W, HasNonnegFact R_top (boolZeroOneMatrix (G z)))
    (f : X → Y → Bool)
    (hf : ∀ x y, G (fun i => h i (x, y)) x y = f x y) :
    HasNonnegFact ((2 * R_b) ^ f2LayerRank h * R_top) (boolZeroOneMatrix f) := by
  set r₀ := f2LayerRank h
  obtain ⟨_, idx, recAff, hrec⟩ := exists_wire_basis_of_f2LayerRank h
  let hBasis : Fin r₀ → X → Y → Bool := fun k x y => h (idx k) (x, y)
  let GComp : Cube r₀ → X → Y → Bool := fun z x y => G (fun i => (recAff i).eval z) x y
  have hN := sliced_cut_nonnegRank_mul_bound hBasis GComp
    (fun k => hh (idx k)) (fun z => hG (fun i => (recAff i).eval z))
  have hmat : (boolZeroOneMatrix fun x y => GComp (fun k => hBasis k x y) x y) =
      boolZeroOneMatrix f := by
    ext x y
    have hvec : (fun i => (recAff i).eval (fun k => hBasis k x y)) = (fun i => h i (x, y)) := by
      funext i; exact (hrec i (x, y)).symm
    exact congrArg (fun b : Bool => if b then (1 : ℝ) else 0)
      (by dsimp only [GComp]; rw [hvec, hf x y])
  rwa [hmat] at hN

/-- **Concrete Bitcoin `secp256k1` Shared-Input Funnel-vs-Balloon Law (Gauge-Invariant!):**
For ANY encodings `encA, encB`, ANY physical width `W` (even `W = 10,000`), ANY bottom `MC` slab
`bot : MCCircuit (nA + nB) W`, and ANY arbitrary unbounded top circuit `G : Cube W → Bool`
computing `secpSplitInnerProd`: letting `h i (P, Q) := bot.eval (Fin.append (encA P) (encB Q)) i`,
we have unconditionally (and identically after ANY `GL(W, 𝔽₂)`-affine wire-scrambling gauge `g`!):
* `128 ≤ 2 * bot.mcSize + f2LayerRank h` (Forster sign-rank),
* `254 ≤ 2 * bot.mcSize + f2LayerRank h` (`ShadowDimensionFloor` sharp `2^254` `nonnegRank`),
* **`255 ≤ 2 * bot.mcSize + f2LayerRank h`** (exact real rank)! -/
theorem secp256k1_mc_funnel_must_balloon {nA nB W : ℕ}
    (encA : ShortKeys → Cube nA) (encB : ShortKeys → Cube nB)
    (bot : MCCircuit (nA + nB) W) (G : Cube W → Bool)
    (hf : ∀ P Q : ShortKeys, G (bot.eval (Fin.append (encA P) (encB Q))) = secpSplitInnerProd P Q) :
    let h : Fin W → (ShortKeys × ShortKeys → Bool) :=
      fun i p => bot.eval (Fin.append (encA p.1) (encB p.2)) i
    128 ≤ 2 * bot.mcSize + f2LayerRank h ∧
    254 ≤ 2 * bot.mcSize + f2LayerRank h ∧
    255 ≤ 2 * bot.mcSize + f2LayerRank h ∧
    ∀ g : GF2AffineGauge W, 255 ≤ 2 * bot.mcSize + f2LayerRank (g.apply h) := by
  have : Nonempty ShortKeys := ⟨shortKeyEquiv (fun _ => false)⟩
  let h : Fin W → (ShortKeys × ShortKeys → Bool) :=
    fun i p => bot.eval (Fin.append (encA p.1) (encB p.2)) i
  obtain ⟨hN, _, hR, hSR⟩ :=
    mc_funnel_rank_bounds_shadow_and_real_rank encA encB bot le_rfl G secpSplitInnerProd hf
  have hpow2 : 4 ^ bot.mcSize * 2 ^ f2LayerRank h = 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
  have h128 : 128 ≤ 2 * bot.mcSize + f2LayerRank h := by
    have hlt : 2 ^ 127 < 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
      rw [← hpow2]
      exact lt_of_lt_of_le secp256k1_split_innerProd_signRank_ge_2pow127.1 hSR
    have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have h254 : 254 ≤ 2 * bot.mcSize + f2LayerRank h := by
    have hle : 2 ^ 254 ≤ 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
      rw [← hpow2]
      exact (secp256k1_lp_shadow_dimension_ge_2_pow_126.1 _ hN).2.2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hRip : HasRealFact (4 ^ bot.mcSize * 2 ^ f2LayerRank h) (ipMatrix 255) := by
    have hsub : secpSplitInnerProdMatrix.submatrix shortKeyEquiv shortKeyEquiv = ipMatrix 255 := by
      ext x y
      simp [secpSplitInnerProdMatrix, ipMatrix, boolSignMatrix, secpSplitInnerProd_shortKeyEquiv]
    rw [← hsub]
    exact hasRealFact_comap shortKeyEquiv shortKeyEquiv hR
  have h255 : 255 ≤ 2 * bot.mcSize + f2LayerRank h := by
    have hle : 2 ^ 255 ≤ 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
      rw [← hpow2, ← ipMatrix_realRank 255]
      exact hasRealFact_implies_rank_le hRip
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  exact ⟨h128, h254, h255, fun g => by rw [f2LayerRank_apply]; exact h255⟩

/-- Direct full-`B_2` bottom-slab specialization on `secp256k1`:
`255 ≤ 2 * botB2.nonlinearGateCount + f2LayerRank h` (gauge-invariant for ANY physical width `W`)! -/
theorem secp256k1_b2_funnel_must_balloon {nA nB W : ℕ}
    (encA : ShortKeys → Cube nA) (encB : ShortKeys → Cube nB)
    (botB2 : B2Circuit (nA + nB) W) (G : Cube W → Bool)
    (hf : ∀ P Q : ShortKeys, G (botB2.eval (Fin.append (encA P) (encB Q))) = secpSplitInnerProd P Q) :
    let h : Fin W → (ShortKeys × ShortKeys → Bool) :=
      fun i p => botB2.eval (Fin.append (encA p.1) (encB p.2)) i
    255 ≤ 2 * botB2.nonlinearGateCount + f2LayerRank h ∧
    ∀ g : GF2AffineGauge W, 255 ≤ 2 * botB2.nonlinearGateCount + f2LayerRank (g.apply h) := by
  let botMC := b2Circuit_to_mcCircuit botB2
  have hMC_eval : ∀ x, botMC.eval x = botB2.eval x := b2Circuit_to_mcCircuit_eval botB2
  have hMC_sz : botMC.mcSize = botB2.nonlinearGateCount := b2Circuit_to_mcCircuit_mcSize botB2
  have hfun_eq :
      (fun i (p : ShortKeys × ShortKeys) => botMC.eval (Fin.append (encA p.1) (encB p.2)) i) =
      (fun i (p : ShortKeys × ShortKeys) => botB2.eval (Fin.append (encA p.1) (encB p.2)) i) := by
    funext i p; exact congrFun (hMC_eval _) i
  have hres := secp256k1_mc_funnel_must_balloon encA encB botMC G
    (fun P Q => by rw [hMC_eval]; exact hf P Q)
  rw [hMC_sz, hfun_eq] at hres
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- **Concrete `secp384k1` Shared-Input Funnel-vs-Balloon Law Across All Five Audited Candidates
(Gauge-Invariant!):**
* `192 ≤ 2 * bot.mcSize + f2LayerRank h` (Forster sign-rank),
* `382 ≤ 2 * bot.mcSize + f2LayerRank h` (shadow `nonnegRank`),
* **`383 ≤ 2 * bot.mcSize + f2LayerRank h`** (exact real rank),
identically invariant under every `GF2AffineGauge W`! -/
theorem secp384k1_mc_funnel_must_balloon
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates) {nA nB W : ℕ}
    (encA : ShortScalars c384.n 383 → Cube nA) (encB : ShortScalars c384.n 383 → Cube nB)
    (bot : MCCircuit (nA + nB) W) (G : Cube W → Bool)
    (hf : ∀ x y, G (bot.eval (Fin.append (encA x) (encB y))) = secp384k1SplitInnerProd c384 x y) :
    let h : Fin W → (ShortScalars c384.n 383 × ShortScalars c384.n 383 → Bool) :=
      fun i p => bot.eval (Fin.append (encA p.1) (encB p.2)) i
    192 ≤ 2 * bot.mcSize + f2LayerRank h ∧
    382 ≤ 2 * bot.mcSize + f2LayerRank h ∧
    383 ≤ 2 * bot.mcSize + f2LayerRank h ∧
    ∀ g : GF2AffineGauge W, 383 ≤ 2 * bot.mcSize + f2LayerRank (g.apply h) := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  have : Nonempty (ShortScalars c384.n 383) := ⟨e (fun _ => false)⟩
  have h384 := secp384k1_lp_shadow_dimension_ge_2_pow_190 c384 hc
  let h : Fin W → (ShortScalars c384.n 383 × ShortScalars c384.n 383 → Bool) :=
    fun i p => bot.eval (Fin.append (encA p.1) (encB p.2)) i
  obtain ⟨hN, _, hR, hSR⟩ :=
    mc_funnel_rank_bounds_shadow_and_real_rank encA encB bot le_rfl G
      (secp384k1SplitInnerProd c384) hf
  have hpow2 : 4 ^ bot.mcSize * 2 ^ f2LayerRank h = 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
  have h192 : 192 ≤ 2 * bot.mcSize + f2LayerRank h := by
    have hlt : 2 ^ 191 < 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
      rw [← hpow2]
      exact lt_of_lt_of_le h384.1 hSR
    have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have h382 : 382 ≤ 2 * bot.mcSize + f2LayerRank h := by
    have hle : 2 ^ 382 ≤ 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
      rw [← hpow2]
      exact (h384.2.1 _ hN).2.2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hRip : HasRealFact (4 ^ bot.mcSize * 2 ^ f2LayerRank h) (ipMatrix 383) := by
    have hsub : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
      ext x y
      simp only [secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix, Matrix.submatrix_apply,
        Matrix.of_apply, secp384k1SplitInnerProd]
      have hx : encodeNat 383 (e x).val.val = x := e.left_inv x
      have hy : encodeNat 383 (e y).val.val = y := e.left_inv y
      rw [hx, hy]
    rw [← hsub]
    exact hasRealFact_comap e e hR
  have h383_r : 383 ≤ 2 * bot.mcSize + f2LayerRank h := by
    have hle : 2 ^ 383 ≤ 2 ^ (2 * bot.mcSize + f2LayerRank h) := by
      rw [← hpow2, ← ipMatrix_realRank 383]
      exact hasRealFact_implies_rank_le hRip
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  exact ⟨h192, h382, h383_r, fun g => by rw [f2LayerRank_apply]; exact h383_r⟩

/-! ## Section 4: Sketch 09 (Part B) — Smooth `XOR`-Budgeted `B_2 ↔ U_2` Interpolation & Mandatory `XOR` Recruitment on `secp256k1` -/

/-! ### 4.1 Exact Binary-Gate & Sharp Total-Size Accounting for `b2Circuit_to_boolCircuit` -/

private theorem compileB2Op_binaryGateCount {n g : ℕ} (p : Program Boolean.signature n g)
    (op : B2Op) (w₁ w₂ : Wire n g) :
    programBinaryGateCount (compileB2Op p op w₁ w₂).prog =
      programBinaryGateCount p +
        (if isAndTypeB2Op op = true then 1 else 0) +
        3 * (if isLinearB2Op op = true then 1 else 0) := by
  unfold compileB2Op isAndTypeB2Op isEssentialB2Op isLinearB2Op
  split <;>
    simp [*, boolStepCast, boolStep0, boolStepConst, boolStepNot, boolStepAnd, boolStepOr,
      boolStepNand, boolStepNor, boolStepAndNotR, boolStepOrNotL, boolStepXor, boolStepXnor,
      mkBoolBinLine, programBinaryGateCount_gate, isBinaryOp]

private theorem compileB2Op_extra_le_budget {n g : ℕ} (p : Program Boolean.signature n g)
    (op : B2Op) (w₁ w₂ : Wire n g) :
    (compileB2Op p op w₁ w₂).extra ≤
      1 + (if isAndTypeB2Op op = true then 1 else 0) +
        3 * (if isLinearB2Op op = true then 1 else 0) := by
  unfold compileB2Op isAndTypeB2Op isEssentialB2Op isLinearB2Op
  split <;>
    simp [*, boolStepCast, boolStep0, boolStepConst, boolStepNot, boolStepAnd, boolStepOr,
      boolStepNand, boolStepNor, boolStepAndNotR, boolStepOrNotL, boolStepXor, boolStepXnor]

private theorem b2ProgramToBoolAcc_binaryGateCount {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g),
      programBinaryGateCount (b2ProgramToBoolAcc P).program =
        P.nonlinearGateCount + 3 * P.linearGateCount
  | 0, .empty => by
      simp [b2ProgramToBoolAcc, programBinaryGateCount_empty, B2Program.nonlinearGateCount,
        B2Program.nonlinearGates, B2Program.linearGateCount, B2Program.linearGates]
  | _ + 1, .gate prev line => by
      have ih := b2ProgramToBoolAcc_binaryGateCount prev
      rw [B2Program.nonlinearGateCount_gate, B2Program.linearGateCount_gate]
      change programBinaryGateCount
        (compileB2Op (b2ProgramToBoolAcc prev).program line.op
          ((b2ProgramToBoolAcc prev).env line.left)
          ((b2ProgramToBoolAcc prev).env line.right)).prog = _
      rw [compileB2Op_binaryGateCount, ih]
      omega

private theorem b2ProgramToBoolAcc_size_le_budget {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g),
      (b2ProgramToBoolAcc P).size ≤ g + P.nonlinearGateCount + 3 * P.linearGateCount
  | 0, .empty => by simp [b2ProgramToBoolAcc]
  | g + 1, .gate prev line => by
      have ih := b2ProgramToBoolAcc_size_le_budget prev
      rw [B2Program.nonlinearGateCount_gate, B2Program.linearGateCount_gate]
      change (b2ProgramToBoolAcc prev).size +
        (compileB2Op (b2ProgramToBoolAcc prev).program line.op
          ((b2ProgramToBoolAcc prev).env line.left)
          ((b2ProgramToBoolAcc prev).env line.right)).extra ≤ _
      have hex := compileB2Op_extra_le_budget (b2ProgramToBoolAcc prev).program line.op
        ((b2ProgramToBoolAcc prev).env line.left) ((b2ProgramToBoolAcc prev).env line.right)
      omega

/-- **Exact Binary-Gate Identity for `B_2 → U_2` Compilation (`b2Circuit_to_boolCircuit_binaryGateCount`):**
Every `AND`-type gate compiles to exactly `1` De Morgan binary gate, every linear (`XOR`/`XNOR`)
gate compiles to exactly `3` De Morgan binary gates, and every degenerate (`NOT`/`const`/proj) gate
compiles to `0` binary gates! -/
theorem b2Circuit_to_boolCircuit_binaryGateCount {n m : ℕ} (C : B2Circuit n m) :
    binaryGateCount (b2Circuit_to_boolCircuit C) =
      C.nonlinearGateCount + 3 * C.linearGateCount :=
  b2ProgramToBoolAcc_binaryGateCount C.program

/-- Sharp total-gate bound for `b2Circuit_to_boolCircuit C`:
`(b2Circuit_to_boolCircuit C).size ≤ C.size + C.nonlinearGateCount + 3 * C.linearGateCount`. -/
theorem b2Circuit_to_boolCircuit_size_le_budget {n m : ℕ} (C : B2Circuit n m) :
    (b2Circuit_to_boolCircuit C).size ≤
      C.size + C.nonlinearGateCount + 3 * C.linearGateCount :=
  b2ProgramToBoolAcc_size_le_budget C.program

/-- **Smooth `U_2 ↔ B_2` `XOR`-Budget Interpolation Theorem (`xorBudget_interpolation`):**
ANY full-16-gate `B2Circuit n m` with at most `X` linear (`XOR`/`XNOR`) gates compiles into a
semantically equivalent `Cslib` De Morgan `BoolCircuit n m` (`U_2`) satisfying:
1. `binaryGateCount U ≤ C.nonlinearGateCount + 3 * X`,
2. `binaryGateCount U ≤ C.size + 2 * X`,
3. `U.size ≤ 2 * C.size + 2 * X`! -/
theorem xorBudget_interpolation {n m X : ℕ} (C : B2Circuit n m)
    (hX : C.linearGateCount ≤ X) :
    ∃ U : BoolCircuit n m,
      (∀ x, evalBool U x = C.eval x) ∧
      binaryGateCount U ≤ C.nonlinearGateCount + 3 * X ∧
      binaryGateCount U ≤ C.size + 2 * X ∧
      U.size ≤ 2 * C.size + 2 * X := by
  refine ⟨b2Circuit_to_boolCircuit C, b2Circuit_to_boolCircuit_eval C, ?_, ?_, ?_⟩
  · rw [b2Circuit_to_boolCircuit_binaryGateCount]; omega
  · rw [b2Circuit_to_boolCircuit_binaryGateCount]
    have hsum := C.linear_add_nonlinear_le_size
    omega
  · have hsz := b2Circuit_to_boolCircuit_size_le_budget C
    have hsum := C.linear_add_nonlinear_le_size
    omega

/-! ### 4.2 Concrete Bitcoin `secp256k1` `XOR`-Budget Tradeoff & Mandatory `XOR` Recruitment -/

/-- **Bitcoin `secp256k1` Exact `B_2` `XOR`-Budget Tradeoff (`secp256k1_exact_b2_xor_budget_tradeoff`):**
Wired directly into `ConcreteCircuitPush8.secp256k1_exact_u2_binaryGateCount_ge_783` and
`secp256k1_exact_b2_size_ge_516`: EVERY full-16-gate `B2Circuit 513 256` solving exact 256-bit
Bitcoin `secp256k1` ECDLP satisfies simultaneously:
1. **`783 ≤ C.nonlinearGateCount + 3 * C.linearGateCount`**,
2. **`783 ≤ C.size + 2 * C.linearGateCount`**,
3. **`516 ≤ C.size`**! -/
theorem secp256k1_exact_b2_xor_budget_tradeoff (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) :
    783 ≤ C.nonlinearGateCount + 3 * C.linearGateCount ∧
    783 ≤ C.size + 2 * C.linearGateCount ∧
    516 ≤ C.size := by
  have h783 : 783 ≤ binaryGateCount (b2Circuit_to_boolCircuit C) :=
    secp256k1_exact_u2_binaryGateCount_ge_783 (b2Circuit_to_boolCircuit C) hC.toBoolCircuit
  rw [b2Circuit_to_boolCircuit_binaryGateCount] at h783
  have hsum := C.linear_add_nonlinear_le_size
  have h516 := secp256k1_exact_b2_size_ge_516 C hC
  exact ⟨h783, by omega, h516⟩

/-- **Mandatory `XOR`/`XNOR` Recruitment Theorem on Exact `secp256k1` ECDLP
(`secp256k1_small_b2_must_recruit_xor`):**
Any exact `secp256k1` `B2Circuit 513 256` that beats `U_2`'s `783`-gate floor MUST heavily recruit
linear `XOR`/`XNOR` gates:
1. Unconditionally: **`(783 - C.size + 1) / 2 ≤ C.linearGateCount`**,
2. Under any `XOR` budget `C.linearGateCount ≤ X`: **`783 - 2 * X ≤ C.size`** and
   **`783 - 3 * X ≤ C.nonlinearGateCount`**,
3. At the Push #8 full-`B_2` frontier `C.size = 516`: **`134 ≤ C.linearGateCount`** and
   **`259 * C.size < 1000 * C.linearGateCount`** (strictly over **`25.9%`** of the entire circuit
   must be `XOR`/`XNOR` gates, directly explaining the A100 `DiffLogicNet` `XOR`-hoarding surge)! -/
theorem secp256k1_small_b2_must_recruit_xor (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) :
    (783 - C.size + 1) / 2 ≤ C.linearGateCount ∧
    (∀ X : ℕ, C.linearGateCount ≤ X →
      783 - 2 * X ≤ C.size ∧ 783 - 3 * X ≤ C.nonlinearGateCount) ∧
    (C.size = 516 → 134 ≤ C.linearGateCount ∧ 259 * C.size < 1000 * C.linearGateCount) := by
  obtain ⟨hnl, hsz, _⟩ := secp256k1_exact_b2_xor_budget_tradeoff C hC
  refine ⟨by omega, fun X hX => ⟨by omega, by omega⟩, fun h516 => ?_⟩
  omega

end RhoFloor.TC0FunnelFloor
