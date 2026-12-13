module

public import RhoFloor.ConcreteCircuitDepthPush
public import RhoFloor.ConcreteHardnessPush2

/-!
# Concrete Bitcoin `secp256k1` Circuit Breakthroughs #3: Universal `U_2` Inversion–Fan-Out Tradeoff (`267 ≤ C.size`), `769`-Point Dual-Basis Multiplicative Complexity (`256 ≤ nonlinearGateCount`), and Unconditional Full-`B_2` `384 ≤ C.size` & `3 ≤ depth ∨ 512 ≤ size`

This module establishes three unconditional, non-generic lower-bound breakthroughs directly on
Boolean circuits (`Cslib` `BoolCircuit` over `U_2` and full-16-gate `B2Circuit` over `B_2`) for
Bitcoin's concrete `secp256k1` elliptic curve, 100% kernel-verified with standard axioms only:

1. **Part 1 — Sharp Universal `U_2` Inversion–Fan-Out Tradeoff (`267 ≤ C.size` on `isValidSecpXBool`):**
   * Proves by backward wire-multiplicity induction on `Program Boolean.signature m g` that EVERY
     single-output `U_2` circuit `C : BoolCircuit m 1` computing `f` satisfies, along EVERY
     monotone chain `xs`:
     **`countDrops f xs ≤ notGateCount C * 2 ^ (1 + binaryGateCount C - (C.program.wireSupport (C.outputs 0)).card)`**
     (`countDrops_le_notGateCount_mul_two_pow_surplus`), and when all `m ≥ 1` inputs are in support,
     **`countDrops f xs ≤ notGateCount C * 2 ^ (binaryGateCount C - (m - 1))`**
     (`inversion_fanout_tradeoff_sharp`).
   * Instantiates on concrete 256-bit `secp256k1` curve membership `isValidSecpXBool` using its
     `128`-drop monotone chain (`ConcreteCircuitDepthPush`), proving
     **`128 ≤ notGateCount C * 2 ^ (binaryGateCount C - 255)`**
     (`secp256k1_isValidSecpX_u2_inversion_fanout_tradeoff`) and lifting the unconditional `U_2`
     size floor from `265` to **`267 ≤ C.size`** (`secp256k1_isValidSecpX_u2_size_ge_267`).

2. **Part 2 — `769`-Point `secp256k1` Doubling Chain & `256` Dual-Basis `GF(2)` Relations → Multiplicative Complexity `256 ≤ C.nonlinearGateCount` & `512 ≤ C.size + |A_out|`:**
   * Kernel-verifies a `769`-point `secp256k1` affine doubling chain `P_t = k_t · G`
     (`k_0 = 0x84F3CB8E2AEEC266BFCA470B84E8266161F0F2FB80C3E07655E0885253FA5CB2`, every
     `k_t ∈ [2^256 - n, n)`) together with `256` exact dual-basis `GF(2)` relations via a
     `196,864`-bit outer-product XOR check (`spread256 769 cm * row`).
   * Proves for EVERY full-`B_2` exact `secp256k1` ECDLP solver `C : B2Circuit 513 256`
     (`SolvesSecpExactB2 C`):
     - `secp256k1_exact_b2_no_affine_output`: NO output bit `j < 256` equals any affine `GF(2)`
       function of all 513 input bits (even restricted to the 769 nonzero chain points).
     - `secp256k1_exact_b2_nonlinear_ge_256`: **`256 ≤ C.nonlinearGateCount`** (exact
       multiplicative complexity floor matching all 256 output bits simultaneously).
     - `secp256k1_exact_b2_size_add_andOutputs_ge_512`: **`512 ≤ C.size + |A_out|`**.

3. **Part 3 — `140`-Point 8-Octant Triple Verifier → `3 ≤ C.outputDepths j` on AND Outputs, Depth-2 `512 ≤ C.size`, and Unconditional **`384 ≤ C.size`** on `SolvesSecpExactB2`:**
   * Reuses the first `140` points of the verified `769`-point doubling chain (`pts140`) with a
     pure-kernel `262,144`-bit `spread512 512` matrix OR-accumulator to certify **all 8 octants**
     `(sj, sa, sb) ∈ Bool³` for every output bit `j < 256` and every distinct coordinate pair
     `a ≠ b < 512` (`secp256k1_exact_all_octants`).
   * Proves `secp256k1_exact_b2_andOutput_no_depth1_child` and
     `secp256k1_exact_b2_andOutput_depth_ge_3` (`3 ≤ C.outputDepths j` on every AND-type output
     gate of ANY raw `B2Circuit 513 256` solving exact `secp256k1` ECDLP), yielding
     **`secp256k1_exact_b2_depth2_size_ge_512`** (`C.depth ≤ 2 → 512 ≤ C.size`) and
     **`secp256k1_exact_b2_depth_ge_3_or_size_ge_512`** (`3 ≤ C.depth ∨ 512 ≤ C.size`).
   * Simplifies `C` under `x_0 := true` (eliminating the infinity flag on all nonzero points) and
     proves `secp256k1_exact_b2_lmix_child_forbidden`: the internal gate child `v` of every
     mixed-XOR output `o_j = x_a ⊕ v ⊕ c` can lie in NEITHER `I_coord2` NOR `I_coord1_AND`.
     Combining injectivity of `o_j ↦ v` into `I_coord0 ∪ I_coord1_XOR` with coordinate-input
     capacity forces `128 ≤ |I|` and proves **`384 ≤ C.size`** unconditionally
     (`secp256k1_exact_b2_size_ge_384`, `+42` gates past `ConcreteHardnessPush2`'s `342`)!
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.ConcreteCircuitPush3

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitPush
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.AC0Floor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteHardnessPush2

/-! ## Part 1: Sharp Universal `U_2` Inversion–Fan-Out Tradeoff & `267 ≤ C.size` on `isValidSecpXBool` -/

private theorem drop_step_not_eq (a b : Bool) :
    (if (!a) = true ∧ (!b) = false then 1 else 0) + (if a = true then 1 else 0) =
      (if a = true ∧ b = false then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

private theorem drop_step_and_le (a b c d : Bool) :
    (if (a && c) = true ∧ (b && d) = false then 1 else 0) ≤
      (if a = true ∧ b = false then 1 else 0) + (if c = true ∧ d = false then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem drop_step_or_le (a b c d : Bool) :
    (if (a || c) = true ∧ (b || d) = false then 1 else 0) ≤
      (if a = true ∧ b = false then 1 else 0) + (if c = true ∧ d = false then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem countDrops_not_identity {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ∀ (x : Fin m → Bool) (rest : List (Fin m → Bool)),
      countDrops (fun z => !(f z)) (x :: rest) + (if f x then 1 else 0) =
        countDrops f (x :: rest) + (if f ((x :: rest).getLast (List.cons_ne_nil x rest)) then 1 else 0)
  | x, [] => by simp only [countDrops, zero_add]; rfl
  | x, y :: tl => by
      have ih := countDrops_not_identity f y tl
      have hlast : (x :: y :: tl).getLast (List.cons_ne_nil x (y :: tl)) =
          (y :: tl).getLast (List.cons_ne_nil y tl) := rfl
      have hstep := drop_step_not_eq (f x) (f y)
      rw [hlast]
      simp only [countDrops]
      omega

private theorem countDrops_not_le {m : ℕ} (f : (Fin m → Bool) → Bool) :
    ∀ xs : List (Fin m → Bool),
      countDrops (fun z => !(f z)) xs ≤ countDrops f xs + 1
  | [] => by simp [countDrops]
  | x :: rest => by
      have h := countDrops_not_identity f x rest
      split_ifs at h <;> omega

private theorem countDrops_and_le {m : ℕ} (f g : (Fin m → Bool) → Bool) :
    ∀ xs : List (Fin m → Bool),
      countDrops (fun z => f z && g z) xs ≤ countDrops f xs + countDrops g xs
  | [] => by simp [countDrops]
  | [_] => by simp [countDrops]
  | x :: y :: rest => by
      have ih := countDrops_and_le f g (y :: rest)
      have hstep := drop_step_and_le (f x) (f y) (g x) (g y)
      simp only [countDrops]
      omega

private theorem countDrops_or_le {m : ℕ} (f g : (Fin m → Bool) → Bool) :
    ∀ xs : List (Fin m → Bool),
      countDrops (fun z => f z || g z) xs ≤ countDrops f xs + countDrops g xs
  | [] => by simp [countDrops]
  | [_] => by simp [countDrops]
  | x :: y :: rest => by
      have ih := countDrops_or_le f g (y :: rest)
      have hstep := drop_step_or_le (f x) (f y) (g x) (g y)
      simp only [countDrops]
      omega

private theorem countDrops_const_zero {m : ℕ} (b : Bool) :
    ∀ xs : List (Fin m → Bool), countDrops (fun _ => b) xs = 0
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
      simp only [countDrops, countDrops_const_zero b (y :: rest), add_zero]
      cases b <;> rfl

private theorem countDrops_coord_zero {m : ℕ} (a : Fin m) :
    ∀ xs : List (Fin m → Bool), isMonoChain xs → countDrops (fun x => x a) xs = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hch => by
      have hle : x a ≤ y a := hch.1 a
      have h0 : (if x a = true ∧ y a = false then 1 else 0) = 0 := by
        split_ifs with h
        · rw [h.1, h.2] at hle; exact absurd (hle rfl) (by decide)
        · rfl
      simp only [countDrops, h0, zero_add]
      exact countDrops_coord_zero a (y :: rest) hch.2

private theorem countDrops_congr_p3 {m : ℕ} {f g : (Fin m → Bool) → Bool}
    (xs : List (Fin m → Bool)) (h : ∀ x, f x = g x) :
    countDrops f xs = countDrops g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y tl =>
          simp only [countDrops, h x, h y, ih]

private theorem wire_castSucc_inj_p3 {m g : ℕ} :
    Function.Injective (Wire.castSucc : Wire m g → Wire m (g + 1)) := by
  intro w₁ w₂ h
  cases w₁ <;> cases w₂ <;> simp only [Wire.castSucc] at h
  · cases h; rfl
  · cases h
  · cases h
  · simp only [Wire.gate.injEq] at h
    exact congrArg Wire.gate (Fin.castSucc_injective g h)

private theorem wire_castSucc_ne_last_p3 {m g : ℕ} (w : Wire m g) :
    w.castSucc ≠ Wire.gate (Fin.last g) := by
  cases w with
  | input _ => intro h; cases h
  | gate u =>
      intro h
      simp only [Wire.castSucc, Wire.gate.injEq] at h
      exact Fin.castSucc_ne_last u h

private theorem wire_univ_succ {m g : ℕ} :
    (Finset.univ : Finset (Wire m (g + 1))) =
      insert (Wire.gate (Fin.last g)) ((Finset.univ : Finset (Wire m g)).image Wire.castSucc) := by
  ext w
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
  refine Wire.lastCases (Or.inl rfl) (fun u => Or.inr ⟨u, rfl⟩) w

private theorem sum_wire_succ {m g : ℕ} (f : Wire m (g + 1) → ℕ) :
    (∑ w : Wire m (g + 1), f w) = f (.gate (Fin.last g)) + ∑ u : Wire m g, f u.castSucc := by
  have hnot : Wire.gate (Fin.last g) ∉ (Finset.univ : Finset (Wire m g)).image Wire.castSucc := by
    intro h
    rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
    exact wire_castSucc_ne_last_p3 u hu
  rw [wire_univ_succ, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => wire_castSucc_inj_p3 h)]

private theorem programNotGates_gate {m g : ℕ}
    (P : Program Boolean.signature m g) (line : Line Boolean.signature m g) :
    programNotGates (P.gate line) =
      if isNotOp line.op = true then
        insert (Fin.last g) ((programNotGates P).map Fin.castSuccEmb)
      else
        (programNotGates P).map Fin.castSuccEmb := by
  ext u
  cases u using Fin.lastCases with
  | last =>
      cases hnot : isNotOp line.op
      · simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and,
          Program.lines_gate_last, Line.mapWires_op, hnot, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map, false_iff, not_exists, not_and]
        intro v _ hv
        exact Fin.castSucc_ne_last v hv
      · simp [programNotGates, hnot]
  | cast u' =>
      cases hnot : isNotOp line.op
      · simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and,
          Program.lines_gate_castSucc, Line.mapWires_op, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_map]
        constructor
        · intro hu; exact ⟨u', hu, rfl⟩
        · rintro ⟨v, hv, hveq⟩
          have : v = u' := Fin.castSucc_injective g hveq
          rwa [← this]
      · simp only [programNotGates, Finset.mem_filter, Finset.mem_univ, true_and,
          Program.lines_gate_castSucc, Line.mapWires_op, ↓reduceIte, Finset.mem_insert,
          Finset.mem_map]
        constructor
        · intro hu; right; exact ⟨u', hu, rfl⟩
        · rintro (hlast | ⟨v, hv, hveq⟩)
          · exact absurd hlast (Fin.castSucc_ne_last u')
          · have : v = u' := Fin.castSucc_injective g hveq
            rwa [← this]

private theorem programNotGateCount_gate {m g : ℕ}
    (P : Program Boolean.signature m g) (line : Line Boolean.signature m g) :
    programNotGateCount (P.gate line) =
      programNotGateCount P + if isNotOp line.op = true then 1 else 0 := by
  unfold programNotGateCount
  rw [programNotGates_gate]
  cases hnot : isNotOp line.op
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_map, add_zero]
  · simp only [↓reduceIte]
    have hnot_mem : Fin.last g ∉ (programNotGates P).map Fin.castSuccEmb := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨v, _, hv⟩
      exact Fin.castSucc_ne_last v hv
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map]

private def activeWires {m g : ℕ} (W : Wire m g → ℕ) : Finset (Wire m g) :=
  Finset.univ.filter fun w => 0 < W w

private theorem activeWires_succ_zero {m g : ℕ} (W : Wire m (g + 1) → ℕ)
    (h0 : W (.gate (Fin.last g)) = 0) :
    activeWires W = (activeWires (fun u => W u.castSucc)).image Wire.castSucc := by
  ext w
  simp only [activeWires, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine Wire.lastCases ?_ (fun u => ?_) w
  · simp only [h0, lt_self_iff_false, false_iff, not_exists, not_and]
    intro u _ hu
    exact wire_castSucc_ne_last_p3 u hu
  · constructor
    · intro hpos; exact ⟨u, hpos, rfl⟩
    · rintro ⟨v, hv, hvu⟩
      rwa [← wire_castSucc_inj_p3 hvu]

private theorem activeWires_succ_pos {m g : ℕ} (W : Wire m (g + 1) → ℕ)
    (hpos : 0 < W (.gate (Fin.last g))) :
    activeWires W =
      insert (.gate (Fin.last g)) ((activeWires (fun u => W u.castSucc)).image Wire.castSucc) := by
  ext w
  simp only [activeWires, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_image]
  refine Wire.lastCases ?_ (fun u => ?_) w
  · simp [hpos]
  · constructor
    · intro h; exact Or.inr ⟨u, h, rfl⟩
    · rintro (hbad | ⟨v, hv, hvu⟩)
      · exact absurd hbad (wire_castSucc_ne_last_p3 u)
      · rwa [← wire_castSucc_inj_p3 hvu]

private theorem trace_gate_last_p3 {m g : ℕ} (P : Program Boolean.signature m g)
    (line : Line Boolean.signature m g) (x : Fin m → Bool) :
    (P.gate line).trace Boolean.interpretation x (.gate (Fin.last g)) =
      Boolean.interpretation line.op (fun idx => P.trace Boolean.interpretation x (line.wires idx)) := by
  simp [Line.eval, Program.trace]; rfl

private theorem biUnion_image_castSucc_wireSupport {m g : ℕ}
    (P : Program Boolean.signature m g) (line : Line Boolean.signature m g)
    (S : Finset (Wire m g)) :
    (S.image Wire.castSucc).biUnion (P.gate line).wireSupport = S.biUnion P.wireSupport := by
  ext a
  simp [Program.wireSupport_gate_castSucc]

private theorem program_weighted_drops_le {m : ℕ} :
    ∀ {g : ℕ} (P : Program Boolean.signature m g)
      (xs : List (Fin m → Bool)) (_hch : isMonoChain xs)
      (W : Wire m g → ℕ) (M : ℕ) (_hM : ∀ w, W w ≤ M),
      (∑ w : Wire m g, W w * countDrops (fun x => P.trace Boolean.interpretation x w) xs) ≤
        programNotGateCount P * M *
          2 ^ ((activeWires W).card + programBinaryGateCount P -
                ((activeWires W).biUnion P.wireSupport).card)
  | 0, .empty, xs, hch, W, _, _ => by
      have hzero : ∀ w : Wire m 0,
          W w * countDrops (fun x => Program.empty.trace Boolean.interpretation x w) xs = 0 := by
        intro w
        cases w with
        | input a =>
            have hc : countDrops (fun x => Program.empty.trace Boolean.interpretation x (.input a)) xs = 0 := by
              rw [countDrops_congr_p3 xs (fun x => Program.trace_input _ _ _ a)]
              exact countDrops_coord_zero a xs hch
            rw [hc, mul_zero]
        | gate u => exact Fin.elim0 u
      rw [Finset.sum_eq_zero (fun w _ => hzero w)]
      exact Nat.zero_le _
  | g + 1, .gate P line, xs, hch, W, M, hM => by
      set c := W (.gate (Fin.last g))
      let W₀ : Wire m g → ℕ := fun u => W u.castSucc
      have hM₀ : ∀ u : Wire m g, W₀ u ≤ M := fun u => hM u.castSucc
      have hcM : c ≤ M := hM (.gate (Fin.last g))
      have hsum_split :
          (∑ w : Wire m (g + 1), W w * countDrops (fun x => (P.gate line).trace Boolean.interpretation x w) xs) =
            c * countDrops (fun x => (P.gate line).trace Boolean.interpretation x (.gate (Fin.last g))) xs +
              ∑ u : Wire m g, W₀ u * countDrops (fun x => P.trace Boolean.interpretation x u) xs := by
        rw [sum_wire_succ]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [countDrops_congr_p3 xs (fun x => Program.trace_gate_castSucc P line Boolean.interpretation x u)]
      have hnot_img : Wire.gate (Fin.last g) ∉ (activeWires W₀).image Wire.castSucc := by
        intro h
        rcases Finset.mem_image.mp h with ⟨u, _, hu⟩
        exact wire_castSucc_ne_last_p3 u hu
      have hbin_gate := programBinaryGateCount_gate P line
      have hnot_gate := programNotGateCount_gate P line
      by_cases hc0 : c = 0
      · have hact : activeWires W = (activeWires W₀).image Wire.castSucc :=
          activeWires_succ_zero W hc0
        have hcard : (activeWires W).card = (activeWires W₀).card := by
          rw [hact, Finset.card_image_of_injective _ wire_castSucc_inj_p3]
        have hsup : (activeWires W).biUnion (P.gate line).wireSupport =
            (activeWires W₀).biUnion P.wireSupport := by
          rw [hact, biUnion_image_castSucc_wireSupport]
        have hih := program_weighted_drops_le P xs hch W₀ M hM₀
        rw [hsum_split, hc0, zero_mul, zero_add]
        refine le_trans hih ?_
        rw [hcard, hsup, hbin_gate, hnot_gate]
        refine Nat.mul_le_mul (Nat.mul_le_mul_right M (Nat.le_add_right _ _)) ?_
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      · have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
        have hact : activeWires W = insert (.gate (Fin.last g)) ((activeWires W₀).image Wire.castSucc) :=
          activeWires_succ_pos W hcpos
        have hcard : (activeWires W).card = (activeWires W₀).card + 1 := by
          rw [hact, Finset.card_insert_of_notMem hnot_img,
            Finset.card_image_of_injective _ wire_castSucc_inj_p3]
        have hsup : (activeWires W).biUnion (P.gate line).wireSupport =
            (P.gate line).wireSupport (.gate (Fin.last g)) ∪ (activeWires W₀).biUnion P.wireSupport := by
          rw [hact, Finset.biUnion_insert, biUnion_image_castSucc_wireSupport]
        rcases line with ⟨op, wires⟩
        cases op with
        | const b₀ =>
            have hbin' : programBinaryGateCount (P.gate ⟨.const b₀, wires⟩) = programBinaryGateCount P := by
              simpa [isBinaryOp] using hbin_gate
            have hnot' : programNotGateCount (P.gate ⟨.const b₀, wires⟩) = programNotGateCount P := by
              simpa [isNotOp] using hnot_gate
            have hsup_last : (P.gate ⟨.const b₀, wires⟩).wireSupport (.gate (Fin.last g)) = ∅ := by
              ext a
              simp [Program.wireSupport_gate_last, Line.mem_inputSupport]
            have hsup' : (activeWires W).biUnion (P.gate ⟨.const b₀, wires⟩).wireSupport =
                (activeWires W₀).biUnion P.wireSupport := by
              rw [hsup, hsup_last, Finset.empty_union]
            have hcd0 : countDrops (fun x => (P.gate ⟨.const b₀, wires⟩).trace Boolean.interpretation x (.gate (Fin.last g))) xs = 0 := by
              rw [countDrops_congr_p3 xs (fun x => trace_gate_last_p3 P ⟨.const b₀, wires⟩ x)]
              exact countDrops_const_zero b₀ xs
            rw [hsum_split, hcd0, mul_zero, zero_add]
            refine le_trans (program_weighted_drops_le P xs hch W₀ M hM₀) ?_
            rw [hcard, hsup', hbin', hnot']
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        | not =>
            let u₀ : Wire m g := wires 0
            have hbin' : programBinaryGateCount (P.gate ⟨.not, wires⟩) = programBinaryGateCount P := by
              simpa [isBinaryOp] using hbin_gate
            have hnot' : programNotGateCount (P.gate ⟨.not, wires⟩) = programNotGateCount P + 1 := by
              simpa [isNotOp] using hnot_gate
            have hcd_not : countDrops (fun x => (P.gate ⟨.not, wires⟩).trace Boolean.interpretation x (.gate (Fin.last g))) xs ≤
                countDrops (fun x => P.trace Boolean.interpretation x u₀) xs + 1 := by
              rw [countDrops_congr_p3 xs (fun x => trace_gate_last_p3 P ⟨.not, wires⟩ x)]
              exact countDrops_not_le (fun x => P.trace Boolean.interpretation x u₀) xs
            let W' : Wire m g → ℕ := fun u => W₀ u + if u = u₀ then c else 0
            have hsum_le :
                (∑ w : Wire m (g + 1), W w * countDrops (fun x => (P.gate ⟨.not, wires⟩).trace Boolean.interpretation x w) xs) ≤
                  c + ∑ u : Wire m g, W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs := by
              rw [hsum_split]
              have hW'sum : (∑ u : Wire m g, W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs) =
                  (∑ u : Wire m g, W₀ u * countDrops (fun x => P.trace Boolean.interpretation x u) xs) +
                    c * countDrops (fun x => P.trace Boolean.interpretation x u₀) xs := by
                have hsplit_term : ∀ u : Wire m g,
                    W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs =
                      W₀ u * countDrops (fun x => P.trace Boolean.interpretation x u) xs +
                        (if u = u₀ then c * countDrops (fun x => P.trace Boolean.interpretation x u) xs else 0) := by
                  intro u
                  simp only [W']
                  split_ifs <;> ring
                simp_rw [hsplit_term, Finset.sum_add_distrib]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [hW'sum]
              have hmul := Nat.mul_le_mul_left c hcd_not
              rw [mul_add, mul_one] at hmul
              omega
            have hact' : activeWires W' = insert u₀ (activeWires W₀) := by
              ext u
              simp only [activeWires, W', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hu : u = u₀
              · subst hu; simp [hcpos]
              · simp [hu]
            have hsup_last : (P.gate ⟨.not, wires⟩).wireSupport (.gate (Fin.last g)) = P.wireSupport u₀ := by
              ext a
              rw [Program.wireSupport_gate_last, Line.mem_inputSupport]
              constructor
              · rintro ⟨idx, hidx⟩
                have h0 : idx = 0 := Subsingleton.elim idx 0
                subst h0; exact hidx
              · intro ha; exact ⟨0, ha⟩
            have hsup' : (activeWires W').biUnion P.wireSupport =
                (activeWires W).biUnion (P.gate ⟨.not, wires⟩).wireSupport := by
              rw [hact', Finset.biUnion_insert, hsup, hsup_last]
            have hspan : ((activeWires W').biUnion P.wireSupport).card ≤
                (activeWires W').card + programBinaryGateCount P :=
              program_biUnion_wireSupport_le_card_add_binary P (activeWires W')
            have hc_le_pow : ∀ E : ℕ, c ≤ M * 2 ^ E := fun E =>
              le_trans hcM (Nat.le_mul_of_pos_right M (Nat.pow_pos (by decide : 0 < 2)))
            by_cases hu₀ : u₀ ∈ activeWires W₀
            · have hcard' : (activeWires W').card = (activeWires W₀).card := by
                rw [hact', Finset.insert_eq_of_mem hu₀]
              have hM' : ∀ u : Wire m g, W' u ≤ 2 * M := by
                intro u
                simp only [W']
                have h1 := hM₀ u
                split_ifs <;> omega
              have hih := program_weighted_drops_le P xs hch W' (2 * M) hM'
              rw [hcard', hsup'] at hih hspan
              rw [hcard, hbin', hnot']
              set SupCard := ((activeWires W).biUnion (P.gate ⟨.not, wires⟩).wireSupport).card
              have hexp : (activeWires W₀).card + 1 + programBinaryGateCount P - SupCard =
                  ((activeWires W₀).card + programBinaryGateCount P - SupCard) + 1 := by omega
              rw [hexp, pow_succ]
              have h1 : c ≤ M * (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2) := by
                rw [← pow_succ]; exact hc_le_pow _
              have h2 : programNotGateCount P * (2 * M) *
                    2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) =
                  programNotGateCount P * M *
                    (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2) := by ring
              have h3 : (programNotGateCount P + 1) * M *
                    (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2) =
                  programNotGateCount P * M *
                    (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2) +
                  M * (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2) := by ring
              rw [h3]
              omega
            · have hcard' : (activeWires W').card = (activeWires W₀).card + 1 := by
                rw [hact', Finset.card_insert_of_notMem hu₀]
              have hW₀u₀ : W₀ u₀ = 0 := by
                simp only [activeWires, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                  Nat.le_zero] at hu₀
                exact hu₀
              have hM' : ∀ u : Wire m g, W' u ≤ M := by
                intro u
                simp only [W']
                by_cases hu : u = u₀
                · subst hu; simp only [↓reduceIte, hW₀u₀, zero_add]; exact hcM
                · simp only [hu, ↓reduceIte, add_zero]; exact hM₀ u
              have hih := program_weighted_drops_le P xs hch W' M hM'
              rw [hcard', hsup'] at hih
              rw [hcard, hbin', hnot']
              set E := (activeWires W₀).card + 1 + programBinaryGateCount P -
                ((activeWires W).biUnion (P.gate ⟨.not, wires⟩).wireSupport).card
              have h1 : c ≤ M * 2 ^ E := hc_le_pow E
              have h3 : (programNotGateCount P + 1) * M * 2 ^ E =
                  programNotGateCount P * M * 2 ^ E + M * 2 ^ E := by ring
              rw [h3]
              omega
        | and =>
            let u₀ : Wire m g := wires 0
            let u₁ : Wire m g := wires 1
            have hbin' : programBinaryGateCount (P.gate ⟨.and, wires⟩) = programBinaryGateCount P + 1 := by
              simpa [isBinaryOp] using hbin_gate
            have hnot' : programNotGateCount (P.gate ⟨.and, wires⟩) = programNotGateCount P := by
              simpa [isNotOp] using hnot_gate
            have hcd_bin : countDrops (fun x => (P.gate ⟨.and, wires⟩).trace Boolean.interpretation x (.gate (Fin.last g))) xs ≤
                countDrops (fun x => P.trace Boolean.interpretation x u₀) xs +
                  countDrops (fun x => P.trace Boolean.interpretation x u₁) xs := by
              rw [countDrops_congr_p3 xs (fun x => trace_gate_last_p3 P ⟨.and, wires⟩ x)]
              exact countDrops_and_le (fun x => P.trace Boolean.interpretation x u₀)
                (fun x => P.trace Boolean.interpretation x u₁) xs
            let W' : Wire m g → ℕ := fun u =>
              W₀ u + (if u = u₀ then c else 0) + (if u = u₁ then c else 0)
            have hsum_le :
                (∑ w : Wire m (g + 1), W w * countDrops (fun x => (P.gate ⟨.and, wires⟩).trace Boolean.interpretation x w) xs) ≤
                  ∑ u : Wire m g, W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs := by
              rw [hsum_split]
              have hW'sum : (∑ u : Wire m g, W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs) =
                  (∑ u : Wire m g, W₀ u * countDrops (fun x => P.trace Boolean.interpretation x u) xs) +
                    c * countDrops (fun x => P.trace Boolean.interpretation x u₀) xs +
                    c * countDrops (fun x => P.trace Boolean.interpretation x u₁) xs := by
                have hsplit_term : ∀ u : Wire m g,
                    W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs =
                      (W₀ u * countDrops (fun x => P.trace Boolean.interpretation x u) xs +
                        (if u = u₀ then c * countDrops (fun x => P.trace Boolean.interpretation x u) xs else 0)) +
                        (if u = u₁ then c * countDrops (fun x => P.trace Boolean.interpretation x u) xs else 0) := by
                  intro u; simp only [W']; split_ifs <;> ring
                simp_rw [hsplit_term, Finset.sum_add_distrib]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [hW'sum]
              have hmul := Nat.mul_le_mul_left c hcd_bin
              rw [mul_add] at hmul
              omega
            have hact' : activeWires W' = insert u₀ (insert u₁ (activeWires W₀)) := by
              ext u
              simp only [activeWires, W', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hu0 : u = u₀
              · subst hu0; simp only [↓reduceIte, true_or, iff_true]; omega
              · by_cases hu1 : u = u₁
                · subst hu1; simp [hu0]; omega
                · simp [hu0, hu1]
            have hsup_last : (P.gate ⟨.and, wires⟩).wireSupport (.gate (Fin.last g)) =
                P.wireSupport u₀ ∪ P.wireSupport u₁ := by
              ext a
              rw [Program.wireSupport_gate_last, Line.mem_inputSupport, Finset.mem_union]
              constructor
              · rintro ⟨idx, hidx⟩
                fin_cases idx
                · exact Or.inl hidx
                · exact Or.inr hidx
              · rintro (ha | ha)
                · exact ⟨0, ha⟩
                · exact ⟨1, ha⟩
            have hsup' : (activeWires W').biUnion P.wireSupport =
                (activeWires W).biUnion (P.gate ⟨.and, wires⟩).wireSupport := by
              rw [hact', Finset.biUnion_insert, Finset.biUnion_insert, hsup, hsup_last, Finset.union_assoc]
            have hspan : ((activeWires W').biUnion P.wireSupport).card ≤
                (activeWires W').card + programBinaryGateCount P :=
              program_biUnion_wireSupport_le_card_add_binary P (activeWires W')
            have hnot_mem_zero : ∀ u : Wire m g, u ∉ activeWires W₀ → W₀ u = 0 := by
              intro u hu
              simp only [activeWires, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Nat.le_zero] at hu
              exact hu
            rw [hcard, hbin', hnot']
            set SupCard := ((activeWires W).biUnion (P.gate ⟨.and, wires⟩).wireSupport).card
            by_cases h01 : u₀ = u₁
            · by_cases hu0 : u₀ ∈ activeWires W₀
              · have hcard' : (activeWires W').card = (activeWires W₀).card := by
                  rw [hact', ← h01, Finset.insert_eq_of_mem hu0, Finset.insert_eq_of_mem hu0]
                have hM' : ∀ u, W' u ≤ 4 * M := fun u => by
                  simp only [W']; have := hM₀ u; split_ifs <;> omega
                have hih := program_weighted_drops_le P xs hch W' (4 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + programBinaryGateCount P - SupCard) + 2 := by omega
                rw [hexp, pow_add]
                calc _ ≤ programNotGateCount P * (4 * M) *
                        2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2 ^ 2) := by ring
              · have hcard' : (activeWires W').card = (activeWires W₀).card + 1 := by
                  rw [hact', ← h01, Finset.insert_idem, Finset.card_insert_of_notMem hu0]
                have hM' : ∀ u, W' u ≤ 2 * M := fun u => by
                  simp only [W', ← h01]
                  by_cases hu : u = u₀
                  · subst hu; simp only [↓reduceIte, hnot_mem_zero u₀ hu0]; omega
                  · simp only [hu, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' (2 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) + 1 := by omega
                rw [hexp, pow_succ]
                calc _ ≤ programNotGateCount P * (2 * M) *
                        2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) * 2) := by ring
            · by_cases hu0 : u₀ ∈ activeWires W₀ <;> by_cases hu1 : u₁ ∈ activeWires W₀
              · have hcard' : (activeWires W').card = (activeWires W₀).card := by
                  rw [hact', Finset.insert_eq_of_mem hu1, Finset.insert_eq_of_mem hu0]
                have hM' : ∀ u, W' u ≤ 4 * M := fun u => by
                  simp only [W']; have := hM₀ u; split_ifs <;> omega
                have hih := program_weighted_drops_le P xs hch W' (4 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + programBinaryGateCount P - SupCard) + 2 := by omega
                rw [hexp, pow_add]
                calc _ ≤ programNotGateCount P * (4 * M) *
                        2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2 ^ 2) := by ring
              · have hcard' : (activeWires W').card = (activeWires W₀).card + 1 := by
                  rw [hact', Finset.insert_comm, Finset.insert_eq_of_mem hu0,
                    Finset.card_insert_of_notMem hu1]
                have hM' : ∀ u, W' u ≤ 2 * M := fun u => by
                  simp only [W']
                  by_cases h1 : u = u₀
                  · subst h1; simp only [↓reduceIte, h01]; have := hM₀ u₀; omega
                  · by_cases h2 : u = u₁
                    · subst h2; simp only [h1, ↓reduceIte, hnot_mem_zero u₁ hu1]; omega
                    · simp only [h1, h2, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' (2 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) + 1 := by omega
                rw [hexp, pow_succ]
                calc _ ≤ programNotGateCount P * (2 * M) *
                        2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) * 2) := by ring
              · have hcard' : (activeWires W').card = (activeWires W₀).card + 1 := by
                  rw [hact', Finset.insert_eq_of_mem hu1, Finset.card_insert_of_notMem hu0]
                have hM' : ∀ u, W' u ≤ 2 * M := fun u => by
                  simp only [W']
                  by_cases h1 : u = u₀
                  · subst h1; simp only [↓reduceIte, h01, hnot_mem_zero u₀ hu0]; omega
                  · by_cases h2 : u = u₁
                    · subst h2; simp only [h1, ↓reduceIte]; have := hM₀ u₁; omega
                    · simp only [h1, h2, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' (2 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) + 1 := by omega
                rw [hexp, pow_succ]
                calc _ ≤ programNotGateCount P * (2 * M) *
                        2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) * 2) := by ring
              · have hu0' : u₀ ∉ insert u₁ (activeWires W₀) := by
                  simp [h01, hu0]
                have hcard' : (activeWires W').card = (activeWires W₀).card + 2 := by
                  rw [hact', Finset.card_insert_of_notMem hu0', Finset.card_insert_of_notMem hu1]
                have hM' : ∀ u, W' u ≤ M := fun u => by
                  simp only [W']
                  by_cases h1 : u = u₀
                  · subst h1; simp only [↓reduceIte, h01, hnot_mem_zero u₀ hu0]; omega
                  · by_cases h2 : u = u₁
                    · subst h2; simp only [h1, ↓reduceIte, hnot_mem_zero u₁ hu1]; omega
                    · simp only [h1, h2, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' M hM'
                rw [hcard', hsup'] at hih
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    (activeWires W₀).card + 2 + programBinaryGateCount P - SupCard := by omega
                rw [hexp]
                exact le_trans hsum_le hih
        | or =>
            let u₀ : Wire m g := wires 0
            let u₁ : Wire m g := wires 1
            have hbin' : programBinaryGateCount (P.gate ⟨.or, wires⟩) = programBinaryGateCount P + 1 := by
              simpa [isBinaryOp] using hbin_gate
            have hnot' : programNotGateCount (P.gate ⟨.or, wires⟩) = programNotGateCount P := by
              simpa [isNotOp] using hnot_gate
            have hcd_bin : countDrops (fun x => (P.gate ⟨.or, wires⟩).trace Boolean.interpretation x (.gate (Fin.last g))) xs ≤
                countDrops (fun x => P.trace Boolean.interpretation x u₀) xs +
                  countDrops (fun x => P.trace Boolean.interpretation x u₁) xs := by
              rw [countDrops_congr_p3 xs (fun x => trace_gate_last_p3 P ⟨.or, wires⟩ x)]
              exact countDrops_or_le (fun x => P.trace Boolean.interpretation x u₀)
                (fun x => P.trace Boolean.interpretation x u₁) xs
            let W' : Wire m g → ℕ := fun u =>
              W₀ u + (if u = u₀ then c else 0) + (if u = u₁ then c else 0)
            have hsum_le :
                (∑ w : Wire m (g + 1), W w * countDrops (fun x => (P.gate ⟨.or, wires⟩).trace Boolean.interpretation x w) xs) ≤
                  ∑ u : Wire m g, W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs := by
              rw [hsum_split]
              have hW'sum : (∑ u : Wire m g, W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs) =
                  (∑ u : Wire m g, W₀ u * countDrops (fun x => P.trace Boolean.interpretation x u) xs) +
                    c * countDrops (fun x => P.trace Boolean.interpretation x u₀) xs +
                    c * countDrops (fun x => P.trace Boolean.interpretation x u₁) xs := by
                have hsplit_term : ∀ u : Wire m g,
                    W' u * countDrops (fun x => P.trace Boolean.interpretation x u) xs =
                      (W₀ u * countDrops (fun x => P.trace Boolean.interpretation x u) xs +
                        (if u = u₀ then c * countDrops (fun x => P.trace Boolean.interpretation x u) xs else 0)) +
                        (if u = u₁ then c * countDrops (fun x => P.trace Boolean.interpretation x u) xs else 0) := by
                  intro u; simp only [W']; split_ifs <;> ring
                simp_rw [hsplit_term, Finset.sum_add_distrib]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [hW'sum]
              have hmul := Nat.mul_le_mul_left c hcd_bin
              rw [mul_add] at hmul
              omega
            have hact' : activeWires W' = insert u₀ (insert u₁ (activeWires W₀)) := by
              ext u
              simp only [activeWires, W', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hu0 : u = u₀
              · subst hu0; simp only [↓reduceIte, true_or, iff_true]; omega
              · by_cases hu1 : u = u₁
                · subst hu1; simp [hu0]; omega
                · simp [hu0, hu1]
            have hsup_last : (P.gate ⟨.or, wires⟩).wireSupport (.gate (Fin.last g)) =
                P.wireSupport u₀ ∪ P.wireSupport u₁ := by
              ext a
              rw [Program.wireSupport_gate_last, Line.mem_inputSupport, Finset.mem_union]
              constructor
              · rintro ⟨idx, hidx⟩
                fin_cases idx
                · exact Or.inl hidx
                · exact Or.inr hidx
              · rintro (ha | ha)
                · exact ⟨0, ha⟩
                · exact ⟨1, ha⟩
            have hsup' : (activeWires W').biUnion P.wireSupport =
                (activeWires W).biUnion (P.gate ⟨.or, wires⟩).wireSupport := by
              rw [hact', Finset.biUnion_insert, Finset.biUnion_insert, hsup, hsup_last, Finset.union_assoc]
            have hspan : ((activeWires W').biUnion P.wireSupport).card ≤
                (activeWires W').card + programBinaryGateCount P :=
              program_biUnion_wireSupport_le_card_add_binary P (activeWires W')
            have hnot_mem_zero : ∀ u : Wire m g, u ∉ activeWires W₀ → W₀ u = 0 := by
              intro u hu
              simp only [activeWires, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                Nat.le_zero] at hu
              exact hu
            rw [hcard, hbin', hnot']
            set SupCard := ((activeWires W).biUnion (P.gate ⟨.or, wires⟩).wireSupport).card
            by_cases h01 : u₀ = u₁
            · by_cases hu0 : u₀ ∈ activeWires W₀
              · have hcard' : (activeWires W').card = (activeWires W₀).card := by
                  rw [hact', ← h01, Finset.insert_eq_of_mem hu0, Finset.insert_eq_of_mem hu0]
                have hM' : ∀ u, W' u ≤ 4 * M := fun u => by
                  simp only [W']; have := hM₀ u; split_ifs <;> omega
                have hih := program_weighted_drops_le P xs hch W' (4 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + programBinaryGateCount P - SupCard) + 2 := by omega
                rw [hexp, pow_add]
                calc _ ≤ programNotGateCount P * (4 * M) *
                        2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2 ^ 2) := by ring
              · have hcard' : (activeWires W').card = (activeWires W₀).card + 1 := by
                  rw [hact', ← h01, Finset.insert_idem, Finset.card_insert_of_notMem hu0]
                have hM' : ∀ u, W' u ≤ 2 * M := fun u => by
                  simp only [W', ← h01]
                  by_cases hu : u = u₀
                  · subst hu; simp only [↓reduceIte, hnot_mem_zero u₀ hu0]; omega
                  · simp only [hu, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' (2 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) + 1 := by omega
                rw [hexp, pow_succ]
                calc _ ≤ programNotGateCount P * (2 * M) *
                        2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) * 2) := by ring
            · by_cases hu0 : u₀ ∈ activeWires W₀ <;> by_cases hu1 : u₁ ∈ activeWires W₀
              · have hcard' : (activeWires W').card = (activeWires W₀).card := by
                  rw [hact', Finset.insert_eq_of_mem hu1, Finset.insert_eq_of_mem hu0]
                have hM' : ∀ u, W' u ≤ 4 * M := fun u => by
                  simp only [W']; have := hM₀ u; split_ifs <;> omega
                have hih := program_weighted_drops_le P xs hch W' (4 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + programBinaryGateCount P - SupCard) + 2 := by omega
                rw [hexp, pow_add]
                calc _ ≤ programNotGateCount P * (4 * M) *
                        2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + programBinaryGateCount P - SupCard) * 2 ^ 2) := by ring
              · have hcard' : (activeWires W').card = (activeWires W₀).card + 1 := by
                  rw [hact', Finset.insert_comm, Finset.insert_eq_of_mem hu0,
                    Finset.card_insert_of_notMem hu1]
                have hM' : ∀ u, W' u ≤ 2 * M := fun u => by
                  simp only [W']
                  by_cases h1 : u = u₀
                  · subst h1; simp only [↓reduceIte, h01]; have := hM₀ u₀; omega
                  · by_cases h2 : u = u₁
                    · subst h2; simp only [h1, ↓reduceIte, hnot_mem_zero u₁ hu1]; omega
                    · simp only [h1, h2, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' (2 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) + 1 := by omega
                rw [hexp, pow_succ]
                calc _ ≤ programNotGateCount P * (2 * M) *
                        2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) * 2) := by ring
              · have hcard' : (activeWires W').card = (activeWires W₀).card + 1 := by
                  rw [hact', Finset.insert_eq_of_mem hu1, Finset.card_insert_of_notMem hu0]
                have hM' : ∀ u, W' u ≤ 2 * M := fun u => by
                  simp only [W']
                  by_cases h1 : u = u₀
                  · subst h1; simp only [↓reduceIte, h01, hnot_mem_zero u₀ hu0]; omega
                  · by_cases h2 : u = u₁
                    · subst h2; simp only [h1, ↓reduceIte]; have := hM₀ u₁; omega
                    · simp only [h1, h2, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' (2 * M) hM'
                rw [hcard', hsup'] at hih hspan
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) + 1 := by omega
                rw [hexp, pow_succ]
                calc _ ≤ programNotGateCount P * (2 * M) *
                        2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) :=
                      le_trans hsum_le hih
                  _ = programNotGateCount P * M *
                        (2 ^ ((activeWires W₀).card + 1 + programBinaryGateCount P - SupCard) * 2) := by ring
              · have hu0' : u₀ ∉ insert u₁ (activeWires W₀) := by
                  simp [h01, hu0]
                have hcard' : (activeWires W').card = (activeWires W₀).card + 2 := by
                  rw [hact', Finset.card_insert_of_notMem hu0', Finset.card_insert_of_notMem hu1]
                have hM' : ∀ u, W' u ≤ M := fun u => by
                  simp only [W']
                  by_cases h1 : u = u₀
                  · subst h1; simp only [↓reduceIte, h01, hnot_mem_zero u₀ hu0]; omega
                  · by_cases h2 : u = u₁
                    · subst h2; simp only [h1, ↓reduceIte, hnot_mem_zero u₁ hu1]; omega
                    · simp only [h1, h2, ↓reduceIte]; have := hM₀ u; omega
                have hih := program_weighted_drops_le P xs hch W' M hM'
                rw [hcard', hsup'] at hih
                have hexp : (activeWires W₀).card + 1 + (programBinaryGateCount P + 1) - SupCard =
                    (activeWires W₀).card + 2 + programBinaryGateCount P - SupCard := by omega
                rw [hexp]
                exact le_trans hsum_le hih

/-- **Support-Parameterized Universal `U_2` Inversion–Fan-Out Tradeoff (`countDrops_le_notGateCount_mul_two_pow_surplus`):**
For EVERY unrestricted single-output `U_2` circuit `C : BoolCircuit m 1` computing `f` and EVERY
monotone chain `xs : List (Fin m → Bool)`:
`countDrops f xs ≤ notGateCount C * 2 ^ (1 + binaryGateCount C - (C.program.wireSupport (C.outputs 0)).card)`. -/
theorem countDrops_le_notGateCount_mul_two_pow_surplus {m : ℕ} (C : BoolCircuit m 1)
    (f : (Fin m → Bool) → Bool) (hcomp : ∀ x, evalBool C x 0 = f x)
    (xs : List (Fin m → Bool)) (hch : isMonoChain xs) :
    countDrops f xs ≤
      notGateCount C *
        2 ^ (1 + binaryGateCount C - (C.program.wireSupport (C.outputs 0)).card) := by
  let W : Wire m C.size → ℕ := fun w => if w = C.outputs 0 then 1 else 0
  have hM : ∀ w, W w ≤ 1 := fun w => by simp only [W]; split_ifs <;> omega
  have hact : activeWires W = {C.outputs 0} := by
    ext w
    simp only [activeWires, W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  have hih := program_weighted_drops_le C.program xs hch W 1 hM
  have hsum : (∑ w : Wire m C.size, W w * countDrops (fun x => C.program.trace Boolean.interpretation x w) xs) =
      countDrops f xs := by
    have h1 : ∀ w : Wire m C.size,
        W w * countDrops (fun x => C.program.trace Boolean.interpretation x w) xs =
          if w = C.outputs 0 then countDrops (fun x => C.program.trace Boolean.interpretation x w) xs else 0 := by
      intro w; simp only [W]; split_ifs <;> simp
    simp_rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact countDrops_congr_p3 xs hcomp
  rw [hsum, hact, Finset.card_singleton, Finset.singleton_biUnion, mul_one] at hih
  exact hih

/-- **Sharp Universal `U_2` Inversion–Fan-Out Tradeoff (`inversion_fanout_tradeoff_sharp`):**
For EVERY unrestricted single-output `U_2` circuit `C : BoolCircuit m 1` (`1 ≤ m`) computing `f`
with all `m` inputs in its output wire support (`m ≤ (C.program.wireSupport (C.outputs 0)).card`)
and EVERY monotone chain `xs : List (Fin m → Bool)`:
**`countDrops f xs ≤ notGateCount C * 2 ^ (binaryGateCount C - (m - 1))`**. -/
theorem inversion_fanout_tradeoff_sharp {m : ℕ} (hm : 1 ≤ m) (C : BoolCircuit m 1)
    (f : (Fin m → Bool) → Bool) (hcomp : ∀ x, evalBool C x 0 = f x)
    (hsup : m ≤ (C.program.wireSupport (C.outputs 0)).card)
    (xs : List (Fin m → Bool)) (hch : isMonoChain xs) :
    countDrops f xs ≤ notGateCount C * 2 ^ (binaryGateCount C - (m - 1)) := by
  refine le_trans (countDrops_le_notGateCount_mul_two_pow_surplus C f hcomp xs hch) ?_
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
  omega

/-- **Concrete `secp256k1` `isValidSecpXBool` `U_2` Inversion–Fan-Out Tradeoff (`secp256k1_isValidSecpX_u2_inversion_fanout_tradeoff`):**
Every unrestricted `Cslib` `BoolCircuit 256 1` computing `isValidSecpXBool` satisfies
**`128 ≤ notGateCount C * 2 ^ (binaryGateCount C - 255)`**. -/
theorem secp256k1_isValidSecpX_u2_inversion_fanout_tradeoff (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    128 ≤ notGateCount C * 2 ^ (binaryGateCount C - 255) := by
  have hsup : 256 ≤ (C.program.wireSupport (C.outputs 0)).card := by
    have hall : (Finset.univ : Finset (Fin 256)) ⊆ C.program.wireSupport (C.outputs 0) := by
      intro i _
      obtain ⟨⟨x, _, hfx, hff⟩, _⟩ := secp256k1_isValidSecpX_all_256_nonunate i
      exact mem_wireSupport_of_sensitive C isValidSecpXBool hcomp i ⟨x, by rw [hfx, hff]; decide⟩
    have hle := Finset.card_le_card hall
    simpa using hle
  obtain ⟨xs, hch, hdrops⟩ := secp256k1_isValidSecpX_exists_128_drop_chain
  have htr := inversion_fanout_tradeoff_sharp (by decide : 1 ≤ 256) C isValidSecpXBool hcomp hsup xs hch
  simpa [hdrops] using htr

/-- **UNCONDITIONAL `267 ≤ C.size` on Concrete `secp256k1` Curve Membership `isValidSecpXBool` (`secp256k1_isValidSecpX_u2_size_ge_267`):**
Every unrestricted `Cslib` `BoolCircuit 256 1` (over `{AND, OR, NOT, const}`) deciding Bitcoin's
concrete `secp256k1` curve-membership predicate `isValidSecpXBool` has **at least `267` gates**! -/
theorem secp256k1_isValidSecpX_u2_size_ge_267 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    267 ≤ C.size := by
  have hbin := secp256k1_isValidSecpX_binaryGateCount_ge_257 C hcomp
  have hnot := secp256k1_isValidSecpX_notGateCount_ge_8 C hcomp
  have htr := secp256k1_isValidSecpX_u2_inversion_fanout_tradeoff C hcomp
  have hsum := binaryGateCount_add_notGateCount_le_size C
  by_cases h10 : 10 ≤ notGateCount C
  · omega
  · have hle9 : notGateCount C ≤ 9 := by omega
    have hsurp : 4 ≤ binaryGateCount C - 255 := by
      by_contra hlt
      have hle3 : binaryGateCount C - 255 ≤ 3 := by omega
      have hpow : 2 ^ (binaryGateCount C - 255) ≤ 2 ^ 3 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hle3
      have hprod : notGateCount C * 2 ^ (binaryGateCount C - 255) ≤ 9 * 8 :=
        Nat.mul_le_mul hle9 hpow
      omega
    omega

/-! ## Part 2: `769`-Point `secp256k1` Doubling Chain, `256` Dual-Basis `GF(2)` Relations, and `256 ≤ C.nonlinearGateCount` -/

/-! ### 2a. Precomputed `769`-Point `secp256k1` Doubling Chain & `256`-Bit Dual-Basis Column Masks -/

private def chain769Start : ℕ :=
  0x84F3CB8E2AEEC266BFCA470B84E8266161F0F2FB80C3E07655E0885253FA5CB2

private def chain769 : List (ℕ × ℕ) := [
  (0x6735d9af0f4ea11c00db98456d15732176b6fe22ec206a4bb626f4109fe6691d, 0x39abc3da5266e3c0b2da57f6a05afd094f76b393fb0b8cf90b38296b68364f4a),
  (0x233c8f16fc8d218cd613da582fea4824f1f6453c7b114a26c41c2e57d7bdb901, 0x59f9e273b01ebe7087ef493a78dd613adf6c42074054ebef49f3e850dcdb64fe),
  (0x1e0679daf3560b083d474b640b717ed53e9400981c589f0550613da62f25769e, 0x9b366b4f6e7af72f9031ad57900a58e79be8aeca36139541fee2e6240437ef35),
  (0xcbc420e63ffb5a77c55cdbebe1c9c4aaaf291cd744d7752ed9e36f97d43bc210, 0x4e05cd5bd29ac9397d17d4eb6f8814c163dfcbf70f65ec5763c6b797c3d2b347),
  (0x26321f5217199907674d7fe36f0cb3a5fba401d73de0f6a4393ca50f7c40d1e8, 0x5d1248cdedd482e3af27e9fcf7dc7f5a6dc4786fc0fa4cc808bef64b764ac85e),
  (0x2eb988e1d733e9840d3f244189b7dcc5f69cf492867cad9f0eac2a94fc22efa2, 0x9a6e969ffc6e063bd6bfb0d1ba72e9c41676984a80a2ca438a8f5c29bee652e4),
  (0xe962ee4574561a86eefcff3a08ce782b8bbc4277c460a151fb16069777445db7, 0x8beb01201b4327f3d2493577283a4925cf44c2bd4ebe0ae03c7d987fef5ce58d),
  (0xe0e7183464306dbd6fc1b59d9a5e55abfbfab979cfc45604e57a2c80d0080ed5, 0x737022030ffd0b511d3ab122ddb0a4938e5c1ab0fe78cb0db250920c93498b95),
  (0x2255d51c7291d5aecd42543f0845be275110885d04b92b611d26f309ed0e7115, 0xf4778811cfa3b4fe8a9d9e6956e74cc72a24c0bc9195aba63d8a8d27c2e72978),
  (0x31a4b8c3e66f5cf5243e6fb1cda460069dde97d787cced3099f0e7c4062657bc, 0xf086818450ea479789ae734a9189ef5e6a69dec8444a698e5ab1095ccd1e2115),
  (0x208058b35bf3017ed76a6f0b238c437a7264c956b12023a041b160cea5430bd6, 0xb01d4ca54c1f4af3236e505303853c92eb1eaf3e1dda053da09af990f9deeb7b),
  (0xad95243ec9e98f097917f13c3792c3a852f474e297407d98765a6ead8cd5cb6e, 0x9504d87b4784cbd91f171efacccc053b91767ff56b3d485fe068a1dead72c36d),
  (0x75f1a184865193b35d46b11619b17772b68eeb61ae82e443e1fdf74224e15c15, 0xf948e1402b7ad49b2a5a8a6b7dca90e9c65866da0280732a30e5c129f869b130),
  (0x70f9327a97587ec12df30c5f5a72ee8b70ce68761087a19f73a02f36d3daed39, 0x5b87af03957b5ce80cac61800307b2f453e3aa7f4f1e0a20311df2cfb157c958),
  (0x15b16519aff3272f805eb30c20042121983b39aebc0037f95938844768cb612d, 0x084796d989b0c92d7d3a0321917a8b8fefe977883fe6a616ad8c15aaf5115771),
  (0x606299789354b5b103dffb25b9deb36d19733a042472cc38979f51884af659d1, 0xe739c50e387d2482d92bafd0338f2d118dd94199f647f6ed54c54e974431ac44),
  (0x0629a3034e5cdccc5f27c1bc895ac7d267cb41fcb096e9311af15e159100f820, 0x1cf39cdf811d70496007f6290e8571f858336744583fcf1427ffbd09819d579e),
  (0x6dd04788369c24259220449b281be9fe89699dc5ee969c9fcbe8a4298eaa649b, 0x60e88f0bd5cdb302b38c663cb649135faa22f8c575f107f932d711f4905b3d07),
  (0xd19007e6b02a10713175285131518d3c097d807cd520af9b108e964abc4e1239, 0xa2979551f8fa850f1dd0a6e130a343a794f1222f42ad4cf0e09900fb8d8946f4),
  (0xc347ad8967cf7cc028668119491d82dfcbbd3e878869bac7765fbee035e17412, 0x8674420bf8dcf99304f5723489ab9b200e256dad32d348e3fd1f62a4394201f7),
  (0x1cfd5742bcaac19e02da4d3c47e122bc663cf576a451e9a70944128f0d152c1d, 0x0ae42c519295961c3345553c59d6f1f7afcf6c718ea470fd3c8a27bec9a50627),
  (0xab99ffa10c035f996dd568317031488c4dbbacc64b18edb40a0730222dc8c8b8, 0x60e05e7f89a0f95f02b0915a10363d23bbd2d1dc36068d8db7688937fb7e4397),
  (0xe4378ca1ada7eb7a46f3794ffba66cf69d8d95404173e91be1fac972bbf86394, 0xc8ed9da217b32cae2e83d7ec60c9138fbbe436a94eadabd39e01aa1114845627),
  (0x310da16d4328cb7fd82e0926f7f6059a496ae2a1aa63cd5519566bd6ff9b060e, 0x7409b5be707d53b5df7f8a716e8eca55763e40aa0b29b1d5efa0d2832b8db7df),
  (0xbffa214526e54e7cedc951d0d428c95723c98d004d78dc3679784b2409f5ae65, 0xcf91d8f1fd3f28fda9698c6c96962de1ce29537b54c68dbd7ef6de97f2f19b29),
  (0x34c30377a0e37c999f860c96d291c6153839787c777585c40ed12a83954725e3, 0x639c741ffc20488d53ab93fbd186d51c57dd1e16de911d88b9623c02acb0b6e6),
  (0x463d2fe6fe25f175e680cfc58ce221afb77016adb01bc9836ba468267505d2bc, 0x0b13158e9e3153a328a7f8af5879a584c58e7e3007849687a708a690ac283774),
  (0xe34ac7094b42fe1efc84b2419d4fd54f06e880fe5d9a5fc94a69e93c66155a8a, 0x142bcf0cda1800b65ea11a9829d9732534faf1840826f7469fa834cd11352c9b),
  (0x5f39812df5c01d0abe86b2a493fc9ef1d49820205155498eb2c45b245c3b6fcc, 0x20d0809e104739242c715236909612b69d5b35c7d20a263b4421cbead3f13d0c),
  (0x8c305e7a4d72a6020b4b4c0913588efaab1e7918555ac2e6b89238b1b1fb83d4, 0xd7bc3db7655a6b68518be76e29e83ca12a38a997cc1dc69e6784b2aba114a7ac),
  (0xd13c4f31ee8886cd4c5cd27054b0342d31407faaf1968c01a52800082e7029c3, 0xfc40b1f675e8afdb72834cf16e0ccfe3a5d7e5feaa8c1e3e3ec70b29707d87a9),
  (0x96d8c26871541abe4817424b327d800a9448c602858cc797855db6c2bff18ed6, 0x39d5ccb6bbb58e7c58c721d43eaa879087c05d4a79750f2875c2f2973d5f914b),
  (0x86d2047d3f7a42acf2be4e0f48be8a7feb8ce15b490211b30b9b8d90ddd703b1, 0x02187d368d36a3cad841a950860820a8501d217fee9cf965f3d6fbe87116f5ac),
  (0x0e6e6157073010567c8b16d22fab0f128035521233223cd19545dd2e9db51653, 0xb50cb6fcf44e7c0579168550b3af801dc5f30af85113ec14c6b58c04b534609c),
  (0x31c514bb3d8de60416a9b090fe59eb91dadfcc7f1438a02ae54b6339de7ec421, 0x1a4e874a07201ac23ec9c5c757ba65ed0c12e46321f7def435ef830f512900fa),
  (0x5538228affe55f9c4f62fca573a15af39c43a189315df26b66c0a5082c63d9e6, 0x8540d2d252974d791fc8ffbe77fe784f7c79a5fcf3540883157fb1d5ab3498de),
  (0x3367742ac4fe069ddc91cb2cbd9b648d07d1f115b830c9159810298b83ea2cdb, 0x7759c6137892d74d7e329b07d5460070c254715a3667d2f9be151c6fc11e6573),
  (0x3a830fe956cfc207097aac17d4c99fee05b5279942f3416db7bcf7165f9f453c, 0x174a77976d2380dbff39573d78014477ee49b212500719408cc30773921c91c5),
  (0x60d5c7f153f91a13ea9e57ac8d17c4052767d21d169af4eaf81c132642c2f22f, 0x0c79ae69484e629ac1425aacfb9822f4af3483df623b2fd2dfb7c255c1d5950c),
  (0x1978f755754b9bd6b5d8a31f17f51ac5a09e778e91c3e1ebf7c877b4dad91524, 0x5da2b711fc2e2071c83a85177e8cdc88e9a9c6365e8ffec05860794d602ff5bf),
  (0xc9ab25c548dc7610d806b4b74acf2feb2018f2bb614d4f3bf51b2597fda20624, 0xaf18c30ea2d33aa51a62617319934c758e4eec39a0dab437a79269087edbaf66),
  (0x74723ab191e75244cea2905db4fc95c1ceb450b48c849611a50d296dba8b8a80, 0x65a1de17a3af45c545c0d0051966ed7a05bdeb1cb12cb2a781fbaaca10032659),
  (0x38dc143992c0d5395cbb4b0497a3831a56a1de9e2b3b43b490422b1ec77abf7b, 0x97456504841f8b88902516d9ec2be5cc5d4cefb5d578d92210002f04d0faf742),
  (0x2194fe61811e4cad48f9b187d20f71120f9f2c716612a51d72d135bea74703d8, 0xb08902ac6fe6fb9b579c9f03a79aa9f55a0f62e662a874bbefaef3d7eca4e69d),
  (0x69fb26064c5b4aa1130b76cc9f8c441be7c4115bd70fd0d994e2b02ce1ac4e21, 0xf667aac0b5de1441b0358389419e493c00dc34c19184388e417b025afae27bd0),
  (0x96fdeb0ab334abc150cdae8c411051cdd7111a277261eafa387cf742fbf6cdbf, 0xf1f0a96b82a71564c105c2f29153cfe347ad8653bd08e6f9a02c533028e588dc),
  (0x4d12d8447603b27574860a05009b4c4876ef6404cc9e4a382fb98d628c59c582, 0x406c8fd758f9d7eb4a0458cb355bd4fd76dee4982c9fc83d970e31c9cd257dee),
  (0xb0c79123c8dc7d4ef6002dc821857182c332b3f7cf916014004e875f786e3693, 0xd8432dc3f6f772f82331f76c06af40ecee7d10d62af66f74417bce183f54eb26),
  (0x211bb453f1ca498ba5bd96d9b9f8061b6cd0f8b0ef61e4b87926af66fc2acdaa, 0xfafa4aa25d99d307d1f3737621f8fef613f51913de18cc0adca7cccf678a82a6),
  (0xf622f9da6ece4b4d0f55089de13ca5d19184b927ef6c519eb607127568d90790, 0x1073545f83ceb1b5e9066a16ba9634e4ea69e9255053a7712055b71334d91423),
  (0x06bf9c2908cfefeb4fe719f2f2d39d3477af15403b548a0b2ea88664ec1704b1, 0x445c0b6e105a065b49f4291c4ab554426703e31ca2bda0576421e9f3efe79c4e),
  (0x067b0b1c88cddb909425f9cfaa21a502daabbf9331e7ab823c71aa5781d0f559, 0x5e5f931e8db2ecd17d0e0f0ef8df2c3e7465c65372e180c64eabe608e9df6588),
  (0xbc6efb99584afb4eb31991135eaf76443b2d8e1e906c741327ca6ac7ceb01027, 0x78c8d63ece0778b3812dfdbca3fe0572b6fecf85e4100d77f9fb96041724f655),
  (0x8886206c588d76aa821ffa64f509ce4dc9db1c9bd19c26fc70de58fecc2c85a3, 0x1470fcff26bb1606e645643588ee5dbea8faa9618c86c8d1503913d97f25ba8d),
  (0x8056b6d9c694e2119288a4f9ff2ee3486928dbe2b15e66f3b0d340cb160ccf34, 0xda5e94902dbf65bd9e110c3c975349a463e015780250f89962a460106ec193ac),
  (0xc9d9cb1ad275489113972f5ea551ae1cf38f472c1829b293a76237f2572bd184, 0xf534e2f0b0ea090438a865d779b5e92ef1c1e612ff8d630887fe62c12fff3cc0),
  (0x212c04a4c8c5bd6c88eddfde258d94b0009b8260c9f605d6617b96b2855fbe4c, 0x27973f084635a673d0f7858b0c27fb6d1c13f9cedcdc5fed4dfa58d722a55823),
  (0xf10df464a532e7baba762520f3b1369d34f6098150edf1d35bde0a7baf7b2f9d, 0xac1c1fbdb8b55a6c10215f64ae942e09f486a29693cadb9f1ea264ea58d0bd7b),
  (0x281969b4a72f83cbbcc7a0e8ee898dde430cecedb740aa0d1e319845456c70fc, 0xb24afa0c8059719b29723220b2ab233399ce00e04bd36cda64060ebc91e982a3),
  (0xb212a508ead65820aee7bf1c307c24be8b7292fb2adcb063aaeff25051957193, 0xd736e8066a6eabeffde03259f1a77da2b1b68ea446b83f72fdfe808862ec8156),
  (0xfb9236a39cb806ab9eca8a44ad8266e19b22c8a381529f2aa294649c818b8d60, 0xc82b9ff76436d375eeea748635cadbb30e2a69c1c8850afbba10c19d394c6b8f),
  (0x418fe1707936fb684cc924a8460d7bbcf968be4f4c6609f2e375484d86c03654, 0x170dfdd7bbdd0438d51f1efeed59ca7c2fc0971f015c651f586803f4f8f43baf),
  (0x048cd02cdbe92a843a81ac968d2c6eaa919cfd3db712ff87bbb99ac759e67104, 0x317dc2f270ded11627f2c22646a7ca078e8e4255428f35b77c9792d77b9372be),
  (0x8cd8e88a0169441a8afb214a2013d57fa8a3df2db569142677433ce1939ffea1, 0xe65f0a7478eed756a5f96b6177460d80776b09913dd985248fa2a67fd6d4b6a3),
  (0xb53449bcf3e2028582549980ce0c9415e09f65597df4f7da5967e4b22b37e6e5, 0xcab06146b291532a8d0938ac2443c8d0b1cfc799eac07cbe755713366263dfc6),
  (0xfd1f8e4295a428f268602a1332d5def22044fc77080a30a938da7e1a739d335c, 0xa1a5845e8bbe0696ed38d2f196c5528798576d7b1c8dd946cb0e22097dd3ec17),
  (0x48c31b9570ebbebc420824a2b137ed239fb0be5d1a104f614a00cbc138ea33ed, 0x72fd4fcab63019e2aa314567a70fa73e0a0fbe741e3a8cc0ea2a8c41b00bd5b3),
  (0x93d9aef7b966dc5515e96c5e8521d0d10c90faa1bc20c8ba4ca7e364f71b1107, 0x273bf326be82abb92c4b8a758c549d1ec2480b8d662a4461d8e20d22e154ef77),
  (0x043a91d6463a27c1184dd25a4cce8f670b505152ffa016bd629d2030b2b69df7, 0x3d06bb8a9ba59f92ad9c40c6dc734f3e272901d763b17b5336f0c2ba5260cdf5),
  (0xf126ed36df234535b69806c9c14fd15855ef54fcb2c4b1df471d54d1d7bbd486, 0x9b70a33ba2b697de981a726a8763b12a63844e1418cc6dc062fafad9a62068e2),
  (0xba163b19ae06c6def9ff1e3dd1799b46799be7c1456ee50efffe44f7e68f5cc3, 0x5ccda4fd09b61c06d803ac7edd8a79d7743b9feef4034efe77cba95022a2bbd1),
  (0x99bdd9876cc3170bcd794d4af7d5c8afe7432f24f24789a4ab3bd3c5873f675b, 0x2a96cd7006f0623181a3a470d66196a176645a4d3f57d45defbb00a5cb659de1),
  (0x9f798d28262c2cf8722bba26efd057c16a0fa69e3554a55e300a7811ba1a02d0, 0xcce8aea8ba3002c417f96bf414d871041a3868174b25c12c26be76cc6dab5b7d),
  (0x8139f1d8b8b69f75071c110c1edc4c0d00c568959ca2d5e1dde73fcdde29e5ab, 0x6fb7abf6661bad62d14162f21a506219ccae0b3ea3ea82b247113e374e706f21),
  (0xf61687001facfd3a4883d6ad1667083b15680753eebf0298e3086203a02f985b, 0x130529cacb045f4c797011be32dfc2123a1d14b9b274730c20a3a441e3418d77),
  (0xe07501f749a1c6bd82d728abd9afdf890d3867dedac4d998f067ee925d1ff523, 0xe63bb85cc0e810fbc397fcc084e9a82d3acfdfa63de5daa801f9d778827cc5e0),
  (0xaddbce9724e771cb3f34cada549c96dc08e984ed9ae4188a89420c59875a6a06, 0x0023f5a1756549624308ca9b947c9ca5e4450d9ea666586c5f8099da35214d4b),
  (0x1137b2d9c92436ede9f10eaf4ba53aeabeee4b35e621565065909f9c04266341, 0xf4bf83c4e27eb58b1af85cdd3fd844a9b0530af6dd8ac3566d6d093e3721bbc6),
  (0xd74e59e137657fdff727a8c5af30a80affcfc29ce9a95588b3f8ed102b5411aa, 0xbba4bbd7d09e60b5249efac4c08cd9badfd3bdd7758fbb50a1cb45a3f9a877db),
  (0x1a6acc3fa14e251cc38e28959d721c2aec20bec24a95b5eecb9bc33534708351, 0x44dd8428a58342c614f3e7bc78c4975d47c130676c09cd66990875ceed7a5218),
  (0xb320554fb26b67ebb06e92e9b49ceffd7f9b532f6f295cb1be3ea6fcde7accf3, 0x0cbb130157ae2272e4ee929f0b7c85004d3576e5b0fc25fae31021fa97e8b204),
  (0x1858827c4753c10d5ec5a40c2e95ada5f49f59e5e4187b3d7ed28e870fc3f09e, 0xe735311cddea17986935f999cc2cea2481f5f24aa033aede5861186b61a42778),
  (0x66a654c5d8b89b56903ce114cdd98b646548fda1a405683fc9bfca0ef8cd1439, 0xd12f81db9a4f36beecee45a9ddce9eb3f34d01d53a37b6f49859544f3eeec4e1),
  (0x7a4ab1a7ed0f6bf878957259b79308df32c5b07a59e0162e19e824e50f71dd50, 0x7be24cda84f4084ce22e7419c98a777ca02b0609eed7e9d060fc5033ab1193c5),
  (0x804b695b0e14b9574533a84f22c6b3e222a3fae972410facd64dad5046dcbb36, 0x1e31806bd4e564ce0c369730fd1aca553590e8855fec52d3c7f33679c6f30071),
  (0x63b0ca7bbc84a4fe2a576d53df51e09cf36038cd0be2aef7ca0c21c2277fb9a9, 0x819f4507e8bb30ebe9ba7a3c64ca0f275eb8a8aeaf4d8d8d90745eca030a53a3),
  (0x0a6d5a3b2ce1ad45c50c781237e8ffb15561cab2c951af13a715eac281f8bc26, 0x1efeb0f79c028a5b40619dc70d5a7b4c7f042288d865dfd20c0eddd08f4640c5),
  (0x687d90f45e16b9989509d9376105a26e38dccbe9bca7b568b3ff080f3e7fae36, 0x7125c5c0742c3f36ceaa8d1e96a92336bdbc7b67e910d1e8894666bfe4ec768f),
  (0xa6b51ef0635476ba0dd64a070dbae1b03d40ffa04540db807a8c25a016934b59, 0x34fc0622c03f0d265d9586abc5ddee790ce9f55cad3ebe078b9c5dbcd29c76c7),
  (0x5864a15ac500138a92e6f7b757700ce2acb33dc63a39381356789c5b5e80e934, 0xd9d7d3fc91cf5b94de6b3164818bda7b1f94b769a0140a0818edf314a27a22c5),
  (0x76eec11365efc3d126a77ba8e75286c6c874a7a535178a719ac578ac2d7c0da1, 0x2851e7756d133177d967f0eb312f9010ada431a4a36472924f104597cf38f81a),
  (0x5568b9b2abf287b878549106d6c5fd39697c945d036b012c7b11a360cec2d12b, 0xee2ccf0a4d1edd6ce35f5b46a6b94a43235d7099346510c336b2e59908358a6e),
  (0x82caf7a546f8aa08d6c4e9a2a000cd53c3c8b1da3c7f855ca4e8d3fbc1e162a3, 0xa65916b4821898c57b9a14c94a9744a18cb42534d7ec6e1d716f82181ced7874),
  (0xca6af44dd13f54e31f3b49abbb4ab59ab1ba111f8d406aa52d1aa68d8bb6fc24, 0x69183ba2f68cf15d76bddf466e52d437ea63bb2d229d0ef62a9bc0ee85225adc),
  (0x68339aa474e817507bbf3e99195fe0b99b4b92fa2f6c4ac5126d49d07714105e, 0xb4577719708735e654dfc397551052b30c410db2b4695c0c4e4293fecd7c7b6a),
  (0x05a3d07c5cb14f5cbe76dcceea16a7fc1640e2e8b369daf9d1b9c8985716e288, 0x469d4e680cc51765007a43940615712b89a91e77ec4e281ae10c3ba711ad85d3),
  (0xfed1f65a43a7e5efc3cdc402d1afc6f5d691ebe19eea39d9a9828ecc46cec736, 0x56b90ee82869b2af1f90b9dc2699c429ad58b27d2e6c189014784335ff742d5f),
  (0x77ed36af15d4022005db6c1cda1da032321bb494112606aba5166c620c4b37e2, 0x2ccda12d97bf3d15125959b69233690118b19077c1eff515e83cdd8ffd5d41e7),
  (0x7dbc4f2310321efddde3689e3279b301632cc3f9ab3f8bd2985f2d6f10ced1bf, 0xec1297914813b75635d9857b2a5db5b7311b89a3b041de2476aac80c7e011708),
  (0x7c47bbe84801fda0c3fbc15a6ae784cf0d50d1fd70fdfa2ee6be14c195dc0d4c, 0x5f5fcb635e147ffab4236da91ed57eabd5d707819c3155f4fb67de5ba522cffc),
  (0x7d15f70d76d83d74c13ca0cf80361b33bc6c410c51df17a52925e4d53d7c6e5f, 0xade2dfa925d05383b4a7e1bcb177b8b1daf06041d7a77ef692b44cb909df7c71),
  (0x610e03661c569be20771a0e34eb88077615eb5291e370d4b136ae96501fe0933, 0x525bf643591d97ed4fbe8d459a27b970279a25c2b8add99c8ba7fcf50ce9d16c),
  (0xda624e3bdea4665723a78f663e04278e09fb30ce6e1b24ce1e8b20757ca40a70, 0xb2a3f1c3f1d4a19d4e8416e3a5d4078f815809aa52c9b4a2bb5c9ed720c3351b),
  (0xcb5855304900a2d853224488e3618e2768776f67e5a8b9276ce9de216bd10ee1, 0x3743aa0f8677631a42ed570c52c928d09a26a9338e3636007421a2c3b4fb554c),
  (0x16873e904f2f39ed9b9da917c3e59bfdce5e64a593472bacfb61322b698e0976, 0xbb67ae3aac518b596e748b486bafc3817ed846e34566667e487fbaa28f16aeaa),
  (0xc1d617f8d3a819caf71cde87be65470212a67983617d2df79ee3e9a5e10b1910, 0x70235e71e41a211ab86f512e2e90a1016e9ffd42e1a5b4bb9197be134e73b0ce),
  (0x2e0e66ad1e2519187907a17692a69931ba13ce823d9677ad3e815f3d7e9162a7, 0xc0e4fc8868b903de05c6cef6e4eaeec375a59ed2bfd03e2b119bbf1e45c6357a),
  (0x557e648d4b8b93f5224d5194bf9377e1643e6a6be34811c0800115ad19956d36, 0x6eda103c2d917d00e3864f20d66a49fe10009999ad2be4408337fdd95b35f069),
  (0x9a63104744c59fb967c7a66c37d4338a952fd217a420c580934be6b0eda5d4ad, 0x06fb28ff4e7242136f27b1a738a8d29f08912d96b42ccf599d33251d0e674e59),
  (0x04df823ca1693d0e3cb62b950ac39ee2d8572ad92dacc1e71f7f3e15470e4974, 0x7621eb4b227c50e42be3c2fc76c3854e65180aa91cd24b132e6dba5692f688be),
  (0xa7163a195b204979d7e94cecb2877dd72b765f1d4da1629cbb04948301ee2c95, 0x6aa74f854e5be85f07fd4139e73af6420b63ebca105592fe5bcd3c31800232cc),
  (0xb57b0cd4f8e0f56c6c4c2850c5f9adbd07552fec1cb424061a942aee0a011bba, 0x5e9cb87349e4379f3d3bc75b80ec06e34b977a9048f17d27df26c30c7d548746),
  (0x9659f8ec8f68e1dfa278149bf0a2c89e40e7e9e572d3a2c8ef2159a8fa71d352, 0xa0bca989886d5a05549e5dc59e4d58c4e274ce708d4d4643cd712acec0454749),
  (0x532c2400f2da0d25ca9d4e11d395a0af62f267ab613bc26115b2dff985d3c406, 0xd13f77a1371066767da15b2596fd4875d625a946342f8af16073b19a0469421e),
  (0x77ac7c472615531440061fa8333170b68da950dfea14942dbfcb295a83292128, 0x9a9540fb15cbeadfc056c90f1a3125266b58742a9431bce5430210c139f1933e),
  (0x1d941511c8c717d143c91503bced453438285826ccb1448ff81bb09fefe498cd, 0xb43b475765dbfb2aaf25e1cccf94576a5d91bdf1e4b429409d756774f5e61da1),
  (0xc8e1a92027032adf2b2a164cc5962118c15f9aa649247c476543e025cfb3255b, 0xdeeca780cc029b06fa23395e3a32d0faaaa9b408c7059f87dec0d01454a9b034),
  (0xdc3e18b4545bf4051f1c31b2ac4056a54acda360ce606c9d02d13a878433e929, 0x53c55a93b13fe63f292da8fbeb8cbf2892fe12344ce56af064a30ae39e49d0b3),
  (0xfcfcf48a0442946c396c00448fc9f2118b6b869539a8973ad0330eaf2c8e018f, 0xd9bc4fe8f5e69313ce337060b53a2337504380b3ffa6cc72895091f323ac9a15),
  (0x8546ac0474973ad5bb7f61d8996a1a7673c0242bcf8457c3f23d3a396010aced, 0x189f273a6f472d8ce8cf13252276ace0d69d45ed702250f297ae6732ddf94339),
  (0x21029949c0e0da9953807d2f29c0a887eb3177b7cc1009e26017810ccdf0d3a6, 0x6fd22c8723c1c5ea0156ea7596252290138e3444b8ec27e5ffece54c4d319405),
  (0xeeeaf8dbf2f31aa085a2f958a9eddd8481307d14ad217be1a7450a1f7ee8d342, 0x23b0a2fb44cd0a1c8f5009952c08d00199978964549b42ff19b347c7e3d94b6d),
  (0x1c6d34e53925a11b1e1f20ed64054882c752d11a029d85159ed28177aaa06b0b, 0xe2bdfe1508ca5f1dfc9a289a2fd312d1fdedf0b00b6be3bdd17a97160ad6dd76),
  (0x03ee5602ac9a25a20dca9e0404acfcb673c766252fcc5849547ac5d608798c98, 0xd5f11d1ff20475310de7435088c47123dde1f0eb78030a100b2476aa57ef4449),
  (0xfdf0bb35b8663bb15c7dab5d6c64d459a60c55a7308f30520e5ef1d1792fd28b, 0x741794d0199c5115971c75f393184c0a4a940462386e3d35795f20ea8897fd0f),
  (0xe6d66ea9d1ea55dfd33a01a49e354c3f0adf51bc9e6b80d648a88f26a52796d1, 0x4c296d111f0f4b2784bbc486a21b7abe837824ac2e8d983543ec1eb2f95bc5f3),
  (0xd53dcdd8e50cf70c8742b9ca95d13c0e905ce06c3f9170a26821e1d9af371f88, 0xd7a7232957bd50c7f0252825302d8738b876620bfb729a7f148b6d40962a7173),
  (0x29d1e2877560ebefaa6d69bc8a430de39678d1adcbfea2f3a8a00fbeff78a701, 0x7f26a59213b6548b1c787d40d8b98dc37e84ed70fa933b3afe75a5b44a410dea),
  (0x9b17240b5f258a798008da8b6c7ad2c4b31d1e333e6f5d9c70de4d99fa8e352a, 0xd6097984f7da4963f54bc8f522d4e6c4ab192464de7f650b3420a66430c11dd1),
  (0xa4871f01c269d366fd61f989afa6de2601ec585356b45461e793bd3d701cf09c, 0xd124f2de81dfc1319796cb5870718e27959f6be148c9ad64770c0aa8f27e6f1a),
  (0x371bb80161e79df2ca7316982ddb5bb2aa651e9bd0665346f12b8e9fe0676938, 0x57a02eee8c87ed3c2d80171fea2dc14360317b7f063c97e17048cbfbffdcd16f),
  (0x9748715ae2503a15ff052fa4b76f1dfde06923fa767685b26d682cd94da9ccb1, 0x30cdcd72e3e12fbab161aaa84fdc2798eec464a95fb3f8f4a990e1aaf2bc5ba8),
  (0x966418223ec7db27ede10534cf35817fb7c24c919868cdfd3015e4d31be7a145, 0x998d9b0303edb0f9404427355f56fea79182ccf0ac796bb94a8433a9a25691ac),
  (0xbf550f7c34b96a3cfeab1cee3801b039cdaaf121234ac3367f1748aa32edf3e0, 0x7afbdeb35c172f4f4fabb3b7f2246184de0fe41a6d84b1e50c4cc3be565a6fb1),
  (0x9ec3837bc8a6e03dccf103ab9293078834cf2173f44a244ab9b3ad8f06dab412, 0xd893816aad898892105ce2d142fc154d749e7767f901249a99529f654c4927b3),
  (0x9c0bd46f39bbe90866cfe58c1c275d17ac2118ca7945a8f46368fd02b190d1d9, 0xaf345d47c9858aca02e7bb9eefa45cbd633a5e9703d8a6342d0097be5fd06bd3),
  (0xb79ef84d68b623c17839d686e079beba5b7aa38405a9d3af0268b6245b88cc44, 0x1654d26ba53cb2c9d50bdc78f5bfbff743be4f9805a6bd642187b59741cd2a54),
  (0x53f913769a85a47768a8bbc26df4c5992440aa4deace4bd4d0b6d0858ef79639, 0x0012f18d1fb64b1e2583453d9fdb5dba67f654ca48af0dded3fcd50de1d6271c),
  (0x850578df98f768705782974b94b9b0aaf879fb470ccdb284715bc4234c21ef3f, 0x71d9daa65e6270c550150c9b0d2753c853d672a31a031c98a542567dc232858d),
  (0x1d5d6af8e702d1a27a0f6bf98b0ee004b6db87290df952dd0abbce6ce73c3353, 0xe8e97b5036c3ec25050ab717d958a417724106f9e85b7b038f03b7aa23740c08),
  (0xcadaad53bfb618b13e9f531a7cd8041e528c77c1f4adfc71bfc22d7522c805b0, 0x6f37e9e32837412faebd1b8b5434ffcb28d758c49c7b4826eea43ec72b21fe64),
  (0xfebcef60d3f91e81222e575b5ab3584e54e43799628c0f429f708da873007dd8, 0xc174843f9ff6079d13552f276ecd6cb1268fb29c57b04f7db88318827240586b),
  (0x27ebb59d95e388a0630fd70e1c2cf872c5f62bdcb7c4aeae501b1e381ee4b037, 0xd6f85b704562249b5cc7adc665299d1d2539bf0f7f83a0f1e8079dd2078fe56d),
  (0xab6cec48368a1c39af74ee392e8bcd0c5cc2db160461a0f9a98e4d392b854172, 0x4e82fdac2179f2af75cae492fe7291e8165f45f8a08f68d5294af13f8c23c4d9),
  (0x872150d36a281aecc6fb401437b0a99a21a5664cade9686b888f890772433888, 0x8abe316a728a30578113d0fd93ac672d55870be1a7e13bc123218df6d8dbdb0c),
  (0x71dacd8cbf5ff988aa4503b8dc6205d53c351a225874cf1d589acec1e5d389ab, 0x55a358831873680c90e8843639822b5ac12469547e5ef45c5028047ddd3317df),
  (0x97fba9f9fd8124cfbcfc7e2247652aba83cd565d839f2fcddf9eeb5fb2d2dba0, 0xc836ec16d3ce815f047260ef73115af4a8b0256e7906c033432bf76aa71df4ce),
  (0xa05ea0a9cd4171d0aeec6fa093bac11b3360fd3e423bccba4984a16b23ae7c8b, 0x40d6b1a2e609162921017eb23fcd4154efa6fc47efc63b541ac46124038caccd),
  (0xa8a107e5a81cf9140f205e073338de2a7dd76d363c1acaaa359e149732afa098, 0x78661e909adc8d10dcf6f55d4400cc539afd506645c9201aa0df9be1d9c9fb77),
  (0x7922782430cdab40c4334877af1891d9387bb4945831611c49115086831915b5, 0xd53be7831361efbcdde7956bd80f1242e45b5bc07847988c7411ec19e67856f0),
  (0x03dc3e4f6c37751cae93829ca303617868f7491c28f640a97da532472889c925, 0x890a3c28599aa7b52e89961d4fee2a86df3ea40e2d1fe7fd77d8622620820a6b),
  (0xffa8292679cf29e759e31aefed62b71f3a8056b99c12f030b9748802d92347cc, 0xd4026387ec81b8f65132ad766d4e9401edab6b70ad699257fb185dfab859aa33),
  (0x4cf6b1c758146e448733b45f84a56f0a1a965986196d4a5d7eb3825a128b79ac, 0x5e47e8e3802534f678ef43d0364264c10d8284e807018844e478f289b2236a70),
  (0x24181c9b9c256f09adf8933121aa9edc964aeb06a15cae6ae32399fb56f11333, 0xb68a49d3003598774bdc82869d63833700630410bef21fa9fd6044b636645a01),
  (0x5088048077373fe68cdb566e432ec58826411d508cc4231a22d6a907c4a3499e, 0x0277455c04f967383b145f367681410fb5006ed710672f27de15e206f4d6542b),
  (0x5351656defa2989706e309b62d905fb91b619aadb13917a37b0d5fee7898d309, 0x6e09d934346882c17f72ae7ca6444a92eaa7577f69ab233579c3f29cb8c52805),
  (0x8cd654a23b74b748a50cfdec7cc50500f7192436226d19f4dc2b3e1bf5220632, 0xef8ed2c752fd76df09c446c1c3978410393d6cc8f845184351df5be9cb2afdff),
  (0x29a20add43226a388a6a2f9237a02c3c650f6cb64d97ba2a4edd86b834f9fa7d, 0xea604b151c72566cec735a618841ea86aaea1de4e7dff8ed616bc0da8068a2ed),
  (0xfdef844e6d82b7ded8ceb279b821bca26666ccacb01bb5c06308f3ba6b535b4e, 0x7fe9989ed6f5492c5da586913e0c0406070296ed783b46018d23cb95d3b1c85b),
  (0x4b45e3d9d7460a81ebc13d5cf7490a5a7fc4aaab841ef1d3f259ce08d74be4e4, 0xdec0f0a5e43be3860d979cc9a4f62a1a1c2ba93fad047ac46515f5ecc3baa916),
  (0xe3521b8887c8d3fd4497b1235abe835dd84b43e8da30bf3f6c90c18ee2b8c1f9, 0xf8d8b09ea71ac3ddff5ff9632dfdc340b96f86a3018c4794f0bb3a7ab397a9df),
  (0xafe6d7cca76f15fdd520671b0af1bd2b229c107d4172b1a6adcbd62c21d8524f, 0x21cf78568000c227b0f7097d9252d691b78f13c9184d7dbddcec64f1f8241ed9),
  (0x9ec6e325d88453903c827eda913c4b53e701ec3ccea873df505eee5c10080ea1, 0x1fefe56ba1154cb43dd39e636b7ad19e51799da8a303a5c1852c07902dc5c72b),
  (0xd643d8f138e10f88910e05d29558691f2ae5172598814a77e5345d83f323b2ba, 0xcf726f85cd72753f69340d0c473b74b4b5e342eb90cdcecc9902fb829a1e9ee8),
  (0xaed8b2558267851ad764bf07a6ee5899f6b94031762b952fdc6224212237a2bc, 0x329f0dd71c1d2568476ca473c6b52c20ae061c1a5aaa335f417681fda1860310),
  (0xf02e8954d55e59515929d9551aa0585b2929178467f52fd6f3fc1372d96aa85e, 0x1a19beb53335bf80a7b83ad29303dfde83ebd0fb00cd6cbbfc0ed63544bfcaac),
  (0x8ab9dd07757682c709b7de68f425b4f35a9d04f8e99684d45499206a40855200, 0xf543dbb1cb70a7e8f5581ae5b422759ac3ccdbce6dc73d8c5085517686a886ce),
  (0xb1c545ed943638df0468a5f62533f7abda8fb072ee1aadba2ce765a1f2431325, 0x1a3be03e30dce37fa687ff21cdd2aa9781ce1b9e2d77fe8706a07850a5043538),
  (0x00d27960b303397f592a7c0f0f06c41fab9ec63a63536cf4fe670544e4040d83, 0xdead1e24816dadc63ee2248f70492ad9c5e7f9bbaef34dac616136e005242cbd),
  (0x7e550596c082a6e469f2f473ac85f6623bcedacac86e59a4255e18e87dbb736c, 0x09be5210496d2f8b101c8d661722850c75ad2f67ea2d95ae87ff25d6d5fac4b8),
  (0x35de38d80d1965320a436bb2600602ae39a7f493bb8e72fb36b0e9c6d10fba93, 0xc3d6cb24d4a7e2506129ef845dd80c4985bd92838c68dee326bb1e00b788b750),
  (0x56be98edb41cb9761831ba5231889d39cd2bcea073e62fac60ac8f88a4d42df2, 0x399a75cc78aa31e87a874e094e59d8d4f4ef43b91bfb7c3a15af0b98a5071743),
  (0xccca64827626a24ec21a09bb957c2674f8717b8488a50e2f7f6d1c603fac26ca, 0x16c95f9503e7e5fba1791cf8f6e8f53ce890c5eaec7b53533092f7ff03471422),
  (0x82fb0b8606c54f5a3ae3d270080498f5db314be8d6a1b03d5257c272a61c8e90, 0xc43546f0c4cd2331e3d3239ebbed51435a7a9c0552cdd67a29bf805977a83ae9),
  (0x2f70f458ca4a04928472603e7165773f41be842a4d738e99aea554215ae2b28e, 0x217eb99d513284489c37b150f5bf93dbce54bd84a0016bc3b10159686c139f8d),
  (0x73070f948a7161051b11c88490f93e440c6d0cc72479b3f964762367c86b8ef6, 0x8b85f5620110b6df6952a0c522180ec809d790fd70bd2e666351f3ac7127f8c5),
  (0x33da6969d9e9a84c12b631e2e00c2c53f7266cff754ea30a349b6b3e3b47c233, 0xe02b07fee763ca4df63668757dc36222ee270ec11f321fff7d268ff1fa592e40),
  (0x473b7754f23bb0c60f04a0890650db5313ae58f2709c8b644bd51b904908b5e4, 0x47b67b9a97ed6b2564f7beb400e6758fcf26de08691a57751ad65160cbd43374),
  (0x5abf654471b58b0f82de442ed6d7c3cb8cf9a37423c82b7bdcceeaab77467d71, 0xa5e97b83c5e7d66055e6f10b9c0ce0fb16b39b217cc1b069601fa89908ce8e9a),
  (0xe161a16ca6e1abe52c4fe9d9cd83230dca71c39d76e7a0b241862ee747a879ba, 0x26f050e8ccd50fafa0cfcd8e7ec6318f23e6a6568f30b77e0b8eae466cf6d8cb),
  (0x7a7361d3bdf3b37f192882c769ae24e5633095c77d84828170a78731cc07a963, 0x1b5f044b06628458eb561cfdb53651cfb1e450efe11bf725e6f83b97a225d875),
  (0x10d76eb5180fb3d1d78d27d07c00128f201adc6879932715589233978f0f7337, 0xc6c728afc08e78f9f35fa52850d2f2263a27f895a3aa1b8b8ea15aadc3317f7c),
  (0x4b451ec29666c85366a0216830d2aabf4e56ef106c318811b488df401f37e85a, 0xc634573bf0f2cbd543bd5bb7d0f10c434dd6e1b0128692b0c437aece3f8c3c17),
  (0xde882387eadbfc4b01a725f92d3c09c54a464ea7cd79e1f8a53bbea32f369206, 0xfbb1555a7dc6492ae5ead0bee3a239d58e514905227513577dcaf42183cb4d07),
  (0x9e966411d91726041ab62d5692b370116c2810ba16490999375972e3871bd04b, 0x9520274856ea5d86f73e23c83c85b92730c962e1d0de98b9070200b2bf36f946),
  (0x3f653ec85cca0c3fd0bef3472cc6c2433287ae6c9106995f1feb45d2e2e963ab, 0x67746e220a903e6b3e67d285139927b4449f40639f57ea30301ecc74b681ed33),
  (0x0b8ab5c06bf73232ded652209a5a8213c8df545e63354dfa6af5911f13a1badc, 0x81067251dd6ebc816944e80ae29da1268bb36b31d5b4c5fb3545157e9aa837ff),
  (0x884649f01da10b0c3cc225bf3c412f170c78a7461794e4668da6ef411caf0a60, 0x67103068bd640b9b683518cbcea146ca083ffd1edf3fdf9d1b0aee87b96a347e),
  (0x2989158323276af45c1e419cc97e95633a1fc27e0fb078520b6b35838f7b920e, 0x69131007192e08233105e7b18ddba74e3f7c8bbf551a79470b035bef0eec39c3),
  (0x6a741f4cb6a5dd51d28483a675c16870b282d05f2ec647e74ded6e462a0a3f2c, 0x2c641058a100e072ae1bc4927e72e8fecef547250c5d339bbbcfa447b4979ae5),
  (0xd101630a4d007b9c2926c07e6dbeb17b3ecf61f7cf9c10c41154b47672431a58, 0x31a75f7eb9a462f63fddc59452eb11bee273836627abbba1a16b43c81ef9a185),
  (0xda6c245b526cc95c3db89415dbbfa1c7f5b6e74e4c889a910f451ce4b5a97026, 0x387b10486a42e8fd58bac20aa5a04582df21fff7a2078cfaadf1571c98847b32),
  (0xc877ac7df41d0efb005f89187b892308a9c9f919ac43ce85b0eb687b555c4363, 0x0ab0cc9d573c2b8d64b6ea984d4e08841808cfe97f593b1fa4135574be0d93d7),
  (0xb7c2f2730e6740b759350b547269ea7d81f5ddc86f16e149c62cf82588db31d7, 0x988cf0f54440566d183c159ea4ebcb0fbb9883a035c67bff90c838a215df5b04),
  (0xb4651871d083a3dfb50c000d4b7d7f1d403d6c8a4ff347ba186fb7d176f07222, 0x29982d9760b785c3c135e41ed8a99f321540dd3fcd128d91f85ffc7e17a0d356),
  (0x601fbf1996dc16b6dad8092fb6af2a47d92b753888704aa43218cdeaffdf81a1, 0x63be818293ecde0f501546b6996fb492dab9f1c976d7f1506c1645d9ce73955e),
  (0x78e47b85f09bc24501acf31281b4d51d397ba2e5f759eca28ec440647a743096, 0x674565f1d9b841e09fb5e42c913619144ebe673d0a04ff9910d72399a9ac92bf),
  (0x526854b1b80143393e039b8ebfee8454fa1908bfbcb6ebf766fd73f0656305ed, 0x7e4cdbba05903a37ca185688603cc1cc8b0c19d77ec6a0ab3d04244ae9292303),
  (0x813310c8e49e8021aecbbf46c0f2f32b283ad3035d5365c9269fc217529929d4, 0x2694488fad2dcf7d03ebb4a65e9cb6804df36aeb7fbb8de6ea8946d6c8016b36),
  (0x3f819dc62147d7124bda9cfddfe30d35eb62ccbbf4cc00a60d028105e062f8c7, 0x6aec953bfa37f1c094107eede668949a45a94c2357c89dd3225102f91254645e),
  (0x35603c15a673a415e28e3d4236f8b635e3bc54bd9adf174ac1f04ec5c6f7176d, 0xf96d73f2c2f315a6674af062a40af38dec65205e9531c3ce14be888f05c8eb94),
  (0x278b210a235a0b9fd5672d3bb5ad446865e5274bb9bb26fee5796bbe9b451b52, 0xc84a2c21db790c870a494a387e6ca5136e2c7427c900ac9ce881197bef20d4ea),
  (0x03254e54901a2ac62c523a6c7adfd036cdb3abb91c189ea9335ac7fe2b4c4364, 0x5e91e359c874abbe7f668a03d7b1b2897ce1c00287b6cbbd94a893a1e6a8df34),
  (0x9bf68317ed809444e655f253725946e52c2e3e9ad5b1ce2b0c32a0d5bec43b10, 0xd1b42c44133da37fbbc6783f0edba58658591c3a3c65c1f39721ba431abc228b),
  (0x40a7b16a9c26e55836544e6e382891bc2d1899dff086170c7e9332541ddc6862, 0x6eac1790c3ff6b54bb0fb79b1477ff4654091d62ad8126744e76c67406a83ffd),
  (0xf15ad3071f4cb02bee9fa21a40faa75aa11135bdae93e268067b384391c1817a, 0xe0108bd61657534a273c9958b304df023eaea315bff5ff665bd3c84e9b61fb9d),
  (0x43c667ab232a0f738f972c93344e0e6edbedddd73c82e46e28f1937fe28f8d8b, 0x88491465cbdb0ce25b7e53115a6f8b30aa0a20049cd3a5f1ba5cc7e5fadcec5e),
  (0xa8fcc08f3a446fd7dd630e41cb8800a41bc242fa12b51835fdaf3a91759f4ca4, 0xaec819464288fcbda98bcc0764304029cfd72b4552f76b66692555046c3eb913),
  (0x9c8f1b4b6f978b98e3265d00583495547943bac196ee922bf8a67f2d84bc1b91, 0x62a3cc67f35f2446a013bd26f013c469fa3ab77ed90c7c8facf82505f46237e4),
  (0x27aac9fe7482a678b2f94f16c08f1a48c2093657326340c5211191dc6a09c944, 0x3342513968b25b2640e031d2f18491da5ae86131b898705a1e7a06018419d2cd),
  (0xc644bd9a314461a7208ec8d252e35cf4eb5814152c883d419766f3b6b0adb651, 0xdf98e83b03dbfc80c3d2c0a45edb91149236332a53591453d90b8497692bea5e),
  (0x26ae520b28826a3955a0debf036c7046224a245534014431f0a4ea3b4352dc5f, 0x4c4344afc81baf0a1623a9f1ca34493fd55eb688909ea9eb8f57026dfd407fcb),
  (0x9fe51823ae6a6858ae3325ba75066d3a8e0fe774149730a7bc2164012ae4be94, 0x0bf4c17f55a31daf81d4bda9ab816a09ba5cc744ffddaa4eb166ef4069206956),
  (0xb1fa1630a1f6a4f46b464b778f6378cc004a270b1341f453ddcad89b7508e946, 0xd85d7ff4eb38c2e5213b943ab283ed33d21b518217721191ad685d4f5a7d45f8),
  (0x53e8fa145b08a94fffd94a2b1d3524b75a50926013bb8d2e1228513145f2298d, 0x2864f1d942d6bef4edb2d1347142ecc42f2b06bc087d2117c22dedc84f612db9),
  (0xaab382e57e29bacc7ff7743c3edb66f97ec2f22169388d70c4f53dabab061e35, 0x663aec3a0f38ea8da26ec2bf8dbec1a33b228e6b709d097881ca5d2bd701f7a9),
  (0x3abf8935b157f7d69e999b585c34de84c45997765f493e0a3bab19c8f27115f3, 0x2ced1e8a419204ee3c2b85aa5d747612a0d761be4ca18ccffe00d799661214ed),
  (0xa946101a6a3c2b23bf0ed88965c256c9a4866918a3293ef511d0c878e4b38c7a, 0x3b74660fce6fe7ce34b49c2ceb168b4e9a560e651911e074151278da304bd4f3),
  (0x7d770e589fd6dce1235e8a07c3d8e9a6ef3b80932d6fe84f32920be389302e55, 0x7fe03b565246699429e699a20175daeb0380107d39dc32490305b4ceb015bb07),
  (0xa9f600af8ab55b55ad5b08c0f04df45a1bcc011f27aca79e8632a56e751cc63c, 0x9a2307f6cde2a13b4a787fa977771608627d40b37d34b16ee6bda9e2ded11832),
  (0x499d282b540d2a68bade86365d55fc236a6b6177618baa8d4fd2efc1788372f5, 0x598171a78fe5768c6a3701c49561b12dc9d7f5db720a8bf41a960df255eb3978),
  (0x82930d1ad32463f73c0e0f508661e8afe887f143de0e2b591cee738c15a5f492, 0x901f36fd12a7b2cc4faf41fba41a4d5649e8a9418d778ea2ea9206257a7aeab8),
  (0x7e96cc219bde18f3fa3ef89d033299d2c320a58b213b197b1b271e45daf2ef88, 0x313b8070b5d05770bbc8bb9b0cb3efe0a7b62b5f40d8fdb66f81e6878177c3bc),
  (0xe3c51b7d6eca3c36f045c8c7872c4d4d6f1642a3a72ae2deaf21c0f77e3211ee, 0x88e8c2cc587c8ebc0ff79e814f1168c9280eee546cd24b945c94b6d1d9191ee2),
  (0x2879ba89b70f9aa4fa854eb824a95d7da8c129f7b946ca8764b6bf41fc34c2b0, 0xae74f6ac93705d158ef112609e80567ff3af0a18f861395e4812534ba5208c26),
  (0xf19cff0b1a602ccb5c4fbd04f940275b7da1dae51215e7394d290b392819b68b, 0xd6c5348bd47316ef19bf4f61a69753f92744b0ab6821f7dfb62cca80bb326a16),
  (0xf1e95fa0e7b0d120c1c515b51232a3eb74bf1f8074d065624ca6339c5304331a, 0x83bf4b238fe74781eb00af3600c0f60ba2fe544cd255d1b4497ae6a1771a3f7c),
  (0x4aa07ed04e1e4d53b4d61ea1c79e2e142b7ba95b5a8c81ae0d841854439685e8, 0x213f82d776353bebbcf13b576e65aff50937eb073e1a9ed7326822168b44e551),
  (0x84d02b427e4abeba6b0edc3351e095d79d160c5addddf7aaaefd622fd7ef6b88, 0xf29057ab3d4213f130028ba53cbdcb6b989a52d93ca47de1e3766c82daf334e5),
  (0x528ca2a18def7e1363da8666c9243b778aa315042692bf80d81cfb28dcd64453, 0x58ecb0602a4e83e29c6bb7382270817a9c768a1a2054b179f6601f5aef5d0d7c),
  (0x7e1be533be4319b62d09c3ad082c34a673e934bbd1220491ed9826cd02b568ba, 0x0361e1479520a1e5dc500875d1864c3e0aa08aaaeeb7ae0b09089ba19e719c66),
  (0x642b581068b782d24ccb170fb1c83f0bc78ee66b00da0f02bbaf746ba0b21d8b, 0xd26d5a9e39ba510b1a8f0bb3692030d1c74dd5ec151ac18aa6cbe36d4d8fb1f2),
  (0x344bab019a4378a3f30e2c7a5145d6ab18162ea8fc584541ac1c7ba266590553, 0xc851b8eeab2ddbb2ebe551c7945aaa69082c29d5957613001d0d3f312e6fd7ab),
  (0x8210958052b597afcfba0cb27eb53df254a98c962cb40d94ca718a6d8045761b, 0x2e578e381a34c81219bcd6f7f7f796c316812b50628e8c5fb9149a25ffbf0324),
  (0xfd4dc27123a54ec37b321e3c8207c2cdd06a216547c30e7dce1265dd1651505f, 0x2ec2c67074e03f43fecf8e28fb34b3df8193e0ab530ff5e5b18221aeb67a6cb9),
  (0x0747c81688645d201187462dab06be663f09aa7b9e7fc349a100bdb0b81f2d47, 0x3494c1626a7642aaffd890ee221b5e0f9ae5c0bb2cb6d1446758f85f385020f7),
  (0x157d3d12f71c346214ba79f8842a527926488a6c438937113aa7d1228466c9b7, 0xec2cbecb124a5ff928a10d1be74094e8d6214a3cf7a9540b650b92b597f14840),
  (0x5eb1a57785c52b5b27a3dc4569947956b5107c888f542b71d188288ee9662854, 0xa09b2e926b26a2a45b4281344174894601f6b1421cb3a7debe56c6b8430eef33),
  (0xb69f7be87331eb34c1c68f63be941c91631cde10ae5fff85ef641e5cc5449806, 0xb1871b50d48b958f42bf6ebcbff0af1597a8aef897b92b0b2bf30d8a9d96d4f7),
  (0x071b5ace4a3924e0c0cd0866a167cfbfdaab6e01971317dc3f6ba02ed7c250bd, 0xe1749616bf4d3cd08fbfc00278e741baf637e1982e99b565d61c59b4c705fac8),
  (0x9652d670546a865c940e8ea53b1cca2bfbd0408bd5bc2385a583fcc2756bf505, 0x8efd7218bcbad756ea73f6e1db6daf1506b39ba259a4a0260e59a970ec7b0c0b),
  (0x0f03c5b0a2aec882696ba7b2e93b0242e9b449f4a21f4165f6d8bf43b68c7899, 0xe50b1eb623481193d1cbc0ed35f6aed0a88419a57d9c72aac8abac5d45702538),
  (0x598a4d005bb37b6970eb0b3dbc47b328f41ab046177f60e2929b5adbfb77a69f, 0x69f4f7030cc9bda8085a3d48b3b3c8f817c725778999d516ad21dab29c712585),
  (0x1ca9a08f04734c58bac1eecfb44e44c60a7290cb0d598559a1347113ae154844, 0xad66c6b22fd47d908ab9365c959e4b3c8a52477a43756c6a7899c5e2857611e8),
  (0xbb1061070e479745cfaccf33bedd1e8d60e027e17d0cf672e326414634e4969b, 0x6176d9ac68e92a130680daf9a93877ae4ef874daf5d5e2b3db66a17dbda1209f),
  (0x8e86119a6ca1f660ba30fbaf01c9c2a84541adc4dd7c9918d84c105a428c3e6f, 0xe7c3f7600bbb847c8df954612df5df8975f5228eaa7d8daf66415dc870191951),
  (0xf8bf1fce5fe44be87e39a17d1a1b2eac6241bb9856c30568822643698e9df87e, 0x92f4147f9c4c94331f11c36d61ec077bb3f49a74d7b662c3b2b087811c96b226),
  (0x8d47fa5fb2eb67ed045f546e62028c1b4490e51745ec044ea26ac6a0d001611e, 0xaa7d5994d8e44c65ea355ab5fd8593cc2945be8b903a128a16dfdb879da09c34),
  (0x49d9aae5a5487f584d3c3a9d495e979d588849771b9ab8e28598b2f3d4f80bbd, 0x22d926b74c93b36c189c8d5dac28cc6438ad341101f9654a11daca1b8d3d61e9),
  (0xfa63867a6c7be55b232f8929beb488e7e2d089767410981dc092200026821002, 0xbeecfaec8e7fda49a7d5ab8629efa637d33d0ac06b543b112630b417b01852dc),
  (0xdf4d1aa25d314d1e5f623e0d885ab5c87b5e692fcae8de4c52f1f1fa540356ff, 0x871aa7a720cec7dfd761bd855aa4382d1748e7f5a3d8015bb95ba9882d53a8d4),
  (0xefb23692f99af5999f791d4257652674219c6dd951da63566d922460a42a6514, 0xf382f29283577a6f936ef739e01cbcd207ab47ca065d2fc52b414b5a84a76ecf),
  (0xde41c49509903c0ec00f332c457971e011f617881ee6e78907b0771d20da6182, 0x962dd494b55254f0c3e2b7164ce0de54cd8c1bbd47c6ecc68b8be1a85fd93033),
  (0x4aedfe0b3f59989f14e0c2e85d3b1b1d9036f128488e71539e3e02e1ce28642b, 0x5bf85f810bbc43e7486ff2ca7cd67f5e90df06a1f786185dbc1100f70da9e9cb),
  (0xf23a247e2af9c969d4cf3be336197a8ff478ab397666c86dd7ce575729180cdb, 0xca3785b1a943e5fef9c4a5701ca4f8d43abfa0119ba43d9ed3e8989a05883061),
  (0x5e4371228bb0e95126463da9ea98f38a81ac113a2394c59c5f12a57968678646, 0xfc95fa5832e32be44eff301baeea5f19e10d1ba793f8db54cc25b19913671e34),
  (0xb418803928444b830896d070630bdaf881d06de54c7fb91a4ac1618576d71da1, 0x6026225436cb83e8805580f4897ed9605fc385b1c84e211e21b230500065d07a),
  (0x31708ef4ad5570f7adcba276e2c4d7bb04de8e6e0178a1edbab0129f56a539b7, 0x01cb7f9c343d4e160b95dcccafcf2b71b208fe1e4c237ba52740e57757350c76),
  (0x37317e9338294e30c3e1d081e550fda4bfab775d9345ad7c131405a7ef2e9952, 0x5951d81f7214f39c7ebdd4cf201e4bd22623de45341cf528cd527a5f69687196),
  (0x62299930ae0d8dcfa1b8ba57b4fa079c7d569d690308b821e137c60331289149, 0x54ebb3b7f438e737d53f53174ca5797d3e988de2942dcee088cf150c356d28b5),
  (0xa4b35de3680561882dd51857b0a440cca57aaa133ce56e695e6a4e5b3f0faecd, 0xb87ab90387ab0bca6f12e6e5fb25e8dcb8b8632a8b03413675e70a7b1ec4e9bf),
  (0xec276b2cffcfa04014010d20b856f5db19b9486d54adcde107cf1ba0e9f7da42, 0x8ec89fd3cbd2e18e873ce0729c698c7114fd586818ae4407fad43885ab9af3fd),
  (0xa8e27d7e2a67f4e61de30ff3f2a79cda32646f021a2ea015ab640f652fa229f8, 0xae6c3319c0addcce344f2a6549c0bcfb9dea39187dcdd9ddd371cf7b2c4889aa),
  (0x157a264c97b5cf721b8e408827503e35a5796b5163f80d831d3800a16c5ccdeb, 0x68eeb3fa59eb19f07345cc80ffd40490531456dd4fef5196bfd512b70fd238c5),
  (0x2fa194bea3f12d072fef18c8db51ab315f834db71cdd8be800f8980bf429a811, 0xe259cf79ad262e87792a47af3fabfd89639f8d47aa9afd85b9c3557c60df4c2c),
  (0xe146a5d1bcc4be158edf91474a6b371b8931ca8d1e699e2beb19a933b0be0f38, 0xdbbaea6186a25d08f4f026f29778569c627354d090c5ba4e16c976f45f625669),
  (0xef87a0be7b844a36e913bff1f0f4e465aa99002bb830b2a6cbaee593024b8096, 0x48a404b585cdbd09e4630720a65a9646e047c4ec094fae2d931adf0f5c596279),
  (0x85fa04982c6229cf625f1bb4e97270ec82ddc9617d356db89592d2eb1c6685b1, 0x5cebcc666bed51e2aea7eeabde99276fec4fbb2c5918f86d3ff686190595ce95),
  (0x94f1503d2955b10608e2ada126dae5af6e12380fbfc710a3f087c1b82b7f64f9, 0x07a6be75c9d65ca5d683ac9db5cbbf9abc085468c8b082fe7f1347f721bca1e3),
  (0xe8219d31dd3a36bfa4343838016f7039d507c79938356c51137563e7751e6483, 0x73b30ce81db3c9ee833f27052485ea1dadd0c03abc4f0ba76a99e4fcfb9548cb),
  (0xf2367329c24f888cf2d1ad8a0a56c6fa0f7ed6bfe14faaaaad1e52721c8bd059, 0x57ac7885025a8cc686a5f53b20b0cb020cd86bce758ba44c4fa83de18487c495),
  (0x6ce60e8a10f0bbf30e8426957f0942aa55d03a2d888707a09c152f39cfe47a9b, 0xb99cd1d6263a75adab8c947a385fdfefcca73c3b6e544de7d9ead8f0c0c833a7),
  (0xfe4c8c4c375dfcd2dacd3e4cffb15a828d581c42d808bfd16a5aa35fe55a65a7, 0x4629da83019f7be94ca61807c386e7a70acf19aa0622947a56e8ed6ccc5a5505),
  (0xcd2a58f43f5df0de23263ce279cdb02e8913de5effbde6bf60e7e19f6003240b, 0x9c4816c8b7b12ce174069184e9449033df87819849819e87ca71795407657c90),
  (0x0323d7a9d8720a8634136f87009c79b3a6e78276fcf970aa4a27034c8cc42728, 0x396f9e0ef54e7768534c9aac20f90662f5e39d63d2eac70e2e3799d02d25a8f5),
  (0x2dc3efeb0dedbf3b890ffc02fb7a6a72aa2dc74e4cfb8dd186e7cbaa59f87f6e, 0x0e4961d92cf3dfb1685e435533b22c7e846b24d1727ba8e34dc636e761b6d3fe),
  (0x49fbe150c8b340aaae3437ec03add8a0ab11dd1b9a8331a80d39b6bbdc988a0a, 0xb218d455ae0bffa6698c32186675497aeaf41ba4edbc8d3b045c81cd0f435d42),
  (0x3634c8d1dbe463eeb4a03bb83b0f80c60b9099993f385b7bdf2db4282fcb95b1, 0xafe65a367bd8533c8d81c8fda8b90b5b5d8e09632424bae8c988b6e4c9a4fea9),
  (0xc9ca17a081b151cc919f531a5f1166059f251c70be5092df09b71249360f87db, 0x9e8a8fcb171243ad006de0d1de8a84a3ed8acca5b18c5314ecee91cc1579717f),
  (0x80c0c69801f8a3efeba6fb9baf258e05e527f54afd50d16de17972c4ea1e4296, 0xade817b61550fbcbf45e7e101807479b746374c716e0139714a481563a9c597f),
  (0xde980429729c2b9e8aeb92a41cd30f165454974083f51b6b14af76ae20251515, 0xa4b7d5a594d1f2e9cca7460057ad0dadcb7a5ce01272be12f8f2cde62b2fc29a),
  (0xd9227054d86e628fdf160362a894cb6ec8a9033be44b410aa9cb716c9be3e851, 0x127d217ef675c030e9e002f7f89c36f14941bed2b5788a760263bd3fb660d52b),
  (0x5eef29c753145a31f6ba11ac5aefc1a53b812b49a3c029b0d29b6dcc00f06cff, 0x441245a73a672e5c2bdf341341f08e64292513f05e961e5d642827f827388f3c),
  (0xfa9881e7f7aa8fc57897709c61c556ef8ba950c97b02525e78e10809fc204642, 0x98cb8337c08ef50f5dbccd6ab10f13a6808b4c2a581948137a994fdeb3287457),
  (0xf54e2efd1e6a09ab2e8211ac0f1e18337c276b43bb2944f05da48e427bcc8a5c, 0x6d089571c79f31de33865031b96b690381e9bcac883fe6d1097383bf00410c32),
  (0x40d5feff3d8bc19c4fee90e2b0e35b1b54f805591d7205563d5907e1b99ccac7, 0x4986bd2dd39ea8136c055e4aedb8238ff6495d8f34752b61b04cd242042896a4),
  (0x3dad9a148a687a762c50a74df283a3ac66cf080d0f35f9c65460554c4a6901dc, 0xb3a45db75f8fbced112efb1a542df0e2842eb857fb5e943df3c14182132de7e4),
  (0x0ce6042572c7b06727aec20053997a65f00afea35f52e9911782320a7f2054cf, 0x80492a70b36e5a9b99b7dfe864878831eed6f93fdc4ef47a62afc82b894d90c0),
  (0x8556c1bcef30fb3012bfba521a536b73f974b19142bb4f8ec733717b5eae9f82, 0xd60ba7d8312ac649bbb92ea1bc4cf0df6c70d322de4716f315a1763dd0f6fd6c),
  (0x920bff910497593ea7fbefe215251feba78a1d21405be107727725246de089ec, 0x465eec76edbdaedda67d28c20e8d14a2f8a78447bf0576afb1794223d5f8bde5),
  (0x252f4e0ada37592a23c318ea6fcb6868ed74f345f8bc02df2e74c9202a04bfe2, 0xf5fc058fab61f5c749a2f5a733c43f0529250dbfc6b396d7eed42a406c253ea2),
  (0xa71849f3abbc319cf37d36a43d9063684ad260997a53cfb1a9f6b4a8019d07d6, 0x4279dc841b6c4114c477d6c6731184d61ac7dadd29f4efb9e4fcbbb76d099129),
  (0x983a1ed18d3c288b9ff32f77c0c2612cda6533679a032cc55d74e4b5354ea0f5, 0x40b6c5b690a953416e31ecb72b0d64c41ea1622d9e57d2bd1b0df33dffb1f5c9),
  (0x0a15a406a27229ecc08d82adcbf41c432cb3961c2e7f1a97dcbf6d08638c0371, 0xd0a833c71e8062ebe26d52a8a08fb7ed2206b80cf23c02c7f9a66a062ff2fa8a),
  (0xf0082e9283111d9c818887fbdd686332648772f42a97c5cfccdfd790f7ae281b, 0xf048507649810304d651374001f2af6436fda67eee60a907cab3fd6b544dd090),
  (0x46505b5eba81e08cd543394b58e3e32dab09926962127bb6ae0340b78fec965f, 0xcad609a51683576c8823bc3b040f14c3f911d991b52a01199f0ed8c0eee7d443),
  (0x25b66ddf1b1b445eeb80c9f37f8678354f2da09bbc4f478c3f4f3b42443919a3, 0xcfed5825a83af735ebef64093a1aac10163cbaa6dcd61fa9c46e6fdd6d96952a),
  (0x6d31977c3a13a27a81c6e818ee484c688b7917282cd9972a908baf7653b52cc9, 0xeecbae320670d65003af44339d206b9577886fdf6318e2e76d9961f8d7bae713),
  (0xb8ccebe639b8ca18e22b8561872d7fca0978793e50265a0943791fa8b6bcbeac, 0x54478c4cc332676ae81a5417184e061454a4f363bd32365e6263c722919c6f0d),
  (0x1390272ac09ff0b65f1858b2e9fda1d3d82ef614de98b6784ba7161750a31181, 0x29b58c7d477413e63cc68e350e4d9c943f877192ca380139df1a56f5d33f8fae),
  (0xeb0796c90cf5287359e7b2d08f7c7b69b535f3571fa02a51afff419f2f264642, 0x7b0efa841564d316471ac4baec0c66ddf18e5ba0f868486691d0af7fba44e2e4),
  (0x953eb6c9a50a66e79c4267d751e067b8e85e7d0ea99270922375abe73efd47b0, 0x6de8e25d533c840f7c845dc9e4d84901b276bf4267ace56b2c1cb47d7b4cceee),
  (0x6752346f548f3de10710e438df1ba8d51461631bce00d2034eb08661c4ed7776, 0x071436fb0d02ebae2ef31fb6f6deda3f0124bac7723ee38899beeb5a35945479),
  (0xc80cf89c0bc54bb68777bd08b31ea6fce1c80efbb15aade439ab2616baa50581, 0x49d77c8bcea56bf52477e3250707b6929c98ad69f6556567c2f29f215673f52d),
  (0x4a5a954202cfdb082595be13d5995cc4146c2a415152f6b4bf7f7b2358f68f74, 0xbe226cb6a43e6a7235cbc06f6ec685f57f379f7090e6a4bb4c7dc8683c5d2c4e),
  (0xd5848b147cd95f625059013b34e6093107a023c573642dbe2df6a4fd159ddac0, 0xbecc531d70a63bc4ec8d2485174f8a8e44ca4a3476694e72b58b95aaabba6560),
  (0xed33d40f17e77971bc5560e23b6d3bef598ae07d6c8055bc70b7294ab2d68a2a, 0xcab41cf74bb3926f5c04d1bd5cc9fde0f20e8a561b214c961f49b0db58a7b6ab),
  (0x970235e80ceed14ea18d034f39b5c4b93fe8766e716d83941f36b9869580ce3a, 0x56ea8b6c87e83dabf6f1f2badf36b302fdd4681cbbd96ff4f0b5237d8fbaeb5c),
  (0xb9a3681798935f7932ca85d896b5b954bf356da2eba6e822474ad00032a8acda, 0x1c261e0cb2d6d54a5b0bf486f31b754fc24a4cc60dfd3c53ab3d89ea2a1ea36b),
  (0x6e861782d088ae2bc074ea929304d034501b69829c6b62fa47b02369f98e182b, 0x18ca6b460339e363a8360c0bf8fe01cbc7d5489459c5aa8c5ec64414ac12f894),
  (0x61d68c9552b6bd5e32e34f93ae8c28398e80793160de1c44ff56c53662a2062e, 0x6e54d9deaf64748de5ee1ebfec0d842f588c38fabaef19a14b99278ba00aa773),
  (0x10f332e485883d99cdc4c7ff930e3c2295208719f64fdb787c512c8ee2a9cc7e, 0xa31ab92a6ab14e5d4f92d5ce5956ef2dc1221fb16773f37c6c3af91829a7df1c),
  (0x2a799ca1f66eac7c87766a5e9c503e1e5064452bf8acc0ceb99340857b660112, 0xadf48235546ea1d19df47334a4aacf3f788bc73aa7e2b2db48c4ade9e08ce0bc),
  (0xa71af74445a37cd6d6e4ff6b8197022547a1dfcf2811035b22d943daaa15fc07, 0x580a3b98f94cebbc6e5908c34f3271684f75ef30804d9cc447615536f84084fb),
  (0xc8d3b968765564b75736dde687e0207e4604665b226de69e511fc0f37915d130, 0x787394938147f3e96caa6c76678f9efead9d48a891fb82d39746898848eeea08),
  (0x0c965a41b75be36e8581b958078658ce2f7d9e2e44f78be2814316e3609c1e68, 0x592a7fac9cabd9d99b645c9bd0096dd8cd4118befa1ce51e10838a2f0f920f7e),
  (0x882a750207925971dc92ab1226e5effe12b8d12da4ea9249537ff2a36d05e241, 0x8329e644413b590aa5196393f1e7f9795c72782d6cb777d179dabe9a7d5ac4aa),
  (0xb128b6b657d22caa0650abea4a03a7dde78fa57e686bf355a81ea1caeb768604, 0x9063703db62aa9a2694501cdfd8fe7fd443625ff5a95183461e7f9303f751938),
  (0xea6711e231f851cc835e18fc7b171c7f7682cff770763d3f07b5badf1b13d234, 0x4e0b1ab04c62c1cd7f5dd21cd48fc97dd31afaff9d90c2e90743b63fa3aee696),
  (0x08e28260c172ca1bf3d609596b26e5823ff0619d78406b570e31c97f3f10b4d8, 0x0829a77319aee619571943546599341a54b592339e19367e9763bf98678f2fd4),
  (0x965016773ed34ca6c3664537ae1218a9d38d819fababf8ee7cf40d93d6def0d0, 0x05081a97353d36f64b5e43cd5a503caeb5f12cd3544466718407dcb250004eb9),
  (0xb6a3fe65feec19bb30510b6ac189e37ebcef2c191fdb2a0c66679936da916b09, 0x80a722d776241d7a7d62ac3516b70cc64fb15c5e844bec1199edb83ecf52838d),
  (0xa6cfade90163b9b96e77cb9f9f73be14e907f36c4f8aa6b4307a9c5bf2934a1b, 0x7fd1b695ca81ad2084478b85de9ea3dc27f37d135182b72be047c1a527d6f751),
  (0x3c69ec7656ebf32a7d3ecf16926988040c66998bd1cc438b13310d832d4d84bf, 0xdfd69e579722c4020d5462b95310f0ab11bed676f771f778b477aa907941f55d),
  (0x884d3b890625f9df891b3396761543675dcf1f8c1c2370e352784a69ffc656c6, 0xb9adc30bf42764f7b79dd249f8f5bb36de4419a3ddcc1e4f7ab5f0bfdb027950),
  (0xc844d6486deb2efac1cf727ac765e48c2c90752f1e67f69434033930f3f43bf2, 0x2e3d8e3fc1f30cf958b043b65d1b83edf8ded03dae06f76b8f9300850d87a142),
  (0x8c81d692f30ba1b12e62096586bef6b29b7f787ade7e61d4d1a303f79d5b8094, 0x0c923c360c81f621b44b1a18d474075ca9d70596333f1ba78da7716589024afd),
  (0xf53c49d914df8fe1d1b483fa51801890dc3aacb961f02a0d78bb038f05a29517, 0xd0fa9d0aad55a095251d1f72c431f1a53a764b86bb62a0a7ec17fd04cd16ce04),
  (0xa65e160629b493b119baed091bf27f21ac120c399e7e6080ea05725de4e084d0, 0x2082d8202423a4533e3c32ca87e0cf1bfb6ad98f07027c9e7e4e975aab2e8b43),
  (0x3ad95c616ea7a3aecebb4f8838d3ee52a25f2c2c03c5841f4b99a988e3a8c1a3, 0x0b1c709a1c20530f55346325b628213d9f3050b0b3c77a3dfdff5598910fa556),
  (0xdd00d51379c8243fb415216a747434329c74586423612ab37936a4ad9c80954f, 0x91eb3f84bcec09f8547a19d376b4bfcab3d5b83d4590e4b800f9404915dc808e),
  (0x0aa0208643e1e8bb8881578a57f9ef467d61e5220e94b7c58ff92d07440bb0e8, 0x21df8bc26bab758f5c73dc245e6f4f1b6b65e31480f696d85faeeec81b41af7a),
  (0x7098c69f0149131fbc611114b0fcd2918425cccf5966da72c3264bd43b08dc14, 0x58a6113acc652d83dfc1f3186c6a6d969d40386ddb9485046049256b094c4253),
  (0x9ff9e047c9bd465fdc660e08b3f5ee6128e66fffac3f3a860d7d9343ec54981f, 0x0383ffe8571c74183c7a5654a9b21a0511a2fd352ca9e936ad916aec5d50a487),
  (0x9b1936a2d533f7b5abdaead688f23ca13d6ab95e029da842b40e14fce77a70c1, 0x047d016771ec2ee7162f75f8c773d03344918d6e742f57f78e9c89e8f510055a),
  (0x8f243cf4a125a65bc221d61905aeb4d0ed0c2ba2e1e64cb0e16df3ba2c3d5451, 0x29b44953bb07a74e9004eda258f69f028a063c33f7dcd5bd9203627c2e3eb655),
  (0x7cd226f3cc9ffb5a690743e37735a3876d84ee375acc3d3cf7fb49d8d5ed420a, 0xbbef8feb6fc0fa34bd1f2fe9271ef1aa409e9dced2b7c47751160835c5c2fee6),
  (0x4335865e4edb03ea16de1285ba13fd8b44ae6734a09ba5a68db1f8f8c95be10e, 0x80ea01f3604bc3fac89f5ece93624a2ec1a32753e97cc8ebcd2bb6ee0514c2e0),
  (0x1df4492aeabd1ecbab94223dbdd19829e9f9785c8e72c49599a56499a6c0a1fa, 0xddfcce194e520313446f03abd5f75e6b8e1e41a12fc64c2d10c1ee17079deaa6),
  (0x230999bc390c9f0d79ad2983e24ae84a6680e2a165ce8c19437808ca2cc55d89, 0x98c9d7b24e50495460362d815420364347dc18bc173f4244b9b56e6c75b61919),
  (0x46c52e0dd24c275fbe8b0062e7946450efa0d93f2a5b0444ec44e2593d2595ae, 0x200a679622c1037295a79a1d95bb75e038736e04dfb8b4c65813e6d28b87ad6d),
  (0x1d1b2afdece7e90c1b34043143d3b78ce2792f67d088893222767c4d9136e640, 0xff249405056bd789fa0ae10bc0a14c97f8d7e5d475fd968a09d50c3853588628),
  (0xc19c7c4bf43e651b32206bca5b8a197f3b607cd3796586d4a620e49e5a443661, 0x3ff2a1aa17bd8a45f7fe971852fde5c88cad55c6882696759821e04d870237e1),
  (0x3b9379d68328cb524fe2cf195f54d753f19699e1de51c81e3b07c9e3e9d9bdf3, 0x6395a1c39d4fc76cb37d26ca624290908704c18b511bdbf4553850615c01bfe3),
  (0x0f7a571a355342a48e70ee9a0a16b647f654d7e6cd89611a31e6c8c4c4116e81, 0x63cb88476e379999e68c39e13406fb6e37f7fd67d71c01a355ef14481606cc18),
  (0x2044de9b8c8b3c3080b8fa972cb8c4ce13af1aaebf9c6ece175853905c621636, 0xf9e37ee343f8f6abf1873e8e67f7bac06ec747a9fb77b8dca8bc7b36c7e07c6f),
  (0x8b3e568d49d01e240c4e40c32fc785fd0e73596486ceff036ab7b03d61db2878, 0xb456dc8313160091de7d46c483ac04f2aa1216e486e09d1bb9ad537da1fbd2f0),
  (0x02c21486cf17b9f282193aa2a6fca9c8eaf5fe6f97e2303d9eb3082392156908, 0x60aaf02f7a2058c80c51628c4939a37c93c9bf10d42cc5d1cfbccedf1572498d),
  (0x79ab70957889ddc5cd8892a57821308c014fda5ca4e44405eae47ab51655faf9, 0xb5edea938242b3680a993a26d4304e9ca78d35a29143cb0c2c4197ff9a465e0a),
  (0x67559e5984a7aa5cc00117003b01702ff8bba1ed40bfe387c7dd33a7dd381b3f, 0xff28e8bca83775f8c1fdce0c3a1742a16297c3f44194483402abc37ff7fa2128),
  (0x899db108ecdd4da0568bd56ba758ad588c0679cd825b82615c749b10a3fde1ad, 0x370faa4177d99efb82547233757392ce27c18274bf459da37c302b3375521dec),
  (0xe4d86a6da4bce31a9e5038a7f2607c5a2b68436379942054dc9141d2cbbb1f7d, 0xde84c20d0396d0e3038b5dabc6ea06aa38fe4839188972104c1b8a233f6a86da),
  (0xc41e103337bac3545054a435c8b20d0f99a7243eb7a0f3701a811ea3922760e1, 0x9f9aae449baee3046f04c0476cce7b004d2d62839a31e6a9f359ad3953df40d2),
  (0x7b0cb3858aeb85fdcacc3b7ac1941866962a0b6df29b008b673c93a683a5985c, 0x39fd0d817bb7b8bc9e798043b4ee7e196e092961a8fa71336300c0edc061bbea),
  (0xc635363eb20329dff9a045d0ddffdd4324ae455146637e011117b9a28ded1415, 0x42ef1a9640328c082aea19b23705dfee22fdfc5ce632acaeed3b32f99ad8c27e),
  (0x37484363d66e4a853024cfb8c8a4cfb82482c6c795a6c3eeaa6c30382c657562, 0xaa33721cccd2c0003290e2236f168af2ebb058e42fcfa584c0324bbb2249856c),
  (0xa27b3ab8f7e9d40e75f29881e13c4a53970c1244d46a0d46bcbac57aafab857c, 0x524d3f4ee9da65c16b2b0f5bf13a798c89de3c8746b2b1ce789fe99f387a92ab),
  (0xa7c61722061b8a7b75fc0b113d77c28c7c2b5d6092848bb8a4d94578f37858fa, 0x76cb9b083e65990cb66f619d8c2ea580cd7e3d367fe7b7123c5745c4e1d30a9f),
  (0x992e095b34de6c7758248af2102853083325f43f430c76c3e1f76dbe48589df3, 0x0930881558e5ebe54674902181fdce66edaee41a5b6186703b335654fc1d510b),
  (0x0324092f213005d0dc83ebecf220802b86d9669c666115ee216feff1d8f4a530, 0x4de3104308111087c0ee500462e8dae1144ca4e26230f7f0a08f0e37b0223f9f),
  (0xb65a94fc63ba17b82feb6b586f7c3823cbf32c80f0b20fae3df667a91cc79cdc, 0xde63517e8460177df2367c62d1f5b9a44d8a08523887a2ee8cfba5c91bdc0153),
  (0x2a35d65949d2321e23f7f64b7c28eaa15f11e13d7536f36813fed558e0ec48da, 0x72b3cceeefdf02322ac37566abcad1501a26f62d097e71c09f307e54866e8a4d),
  (0x11d1bf33c1c61a47397b9e4de6b321fbba6f071a31f8855460d37ef0544a7082, 0x992007e12688138288d2e32648b457deae5aa210bae20b118cc5105f3c398256),
  (0xfd6c7317ecabdefe93e9fee4420c5cfeeb042cad03d2b13f2cfc1ba8b3056da2, 0x7a1ed6f6093f1f58c55a4cdf3c0001224ac5e0e0ac1b5c9742f0a06779f0998e),
  (0x13101cae7e884626efb6a56f9d017a13ed7d6709dc9fbc876c44640019089efe, 0x3d713878d8bc6bde28b66ec256d13c81c2c4f119443886d00f25db96b9cf2508),
  (0x06050fd629b9be674eb27fb0638b6bd02f3e106d5090fdb6be47e12df77627d7, 0xc358a498ba5f0cb4004e41ec1cb4364360f59558d1d1c37ccf85a7c8774a1de1),
  (0x6308173f3848a6e4b0c185b5e5c503cebba146fa6f05b0d6d70d98231cd1b9cd, 0x8a274f4a269991d90172a3a88ae9f0e50222e89b1a02454aea48013a2f4efea8),
  (0x81c6c2e237e1ecc427ba5555909b82e7673a372a5cb458fc70c09249cf66944d, 0xa8ad799b35a4ccdd5ed3d4b694752ca70333a91d5187a899ddfac162c284d7ff),
  (0x2fa4ebc054ba3ed835c8ab22be39783878a78be829e2b6302d5c5ced34154dc8, 0x8c8f862d8a0c73a00facfe82dfce9a1091255eeac3da593ee414de8d346e9012),
  (0x9d8e0d2171495f115139c3f591418dddd52cbd33558cefddc7f4f8b0dc69cb7b, 0x0a8f7c7ca27c802d9ab81591666f7b8cb3529f63d1eaa5b0c0b568f2350cb990),
  (0x64fa34579b54d02ca5e8ea8a4b7fe49b3607f4ceb664439bb424aab993672013, 0x024f033b5fb1f0877643827ab356488eda26df5b935e651f72cb11d0bb8ff2cc),
  (0x6594a89824d919b2f1ad83ea61d384bf43a793533b83c0ad6c5179edc164902a, 0xc616f74b77371fea978854d69cea0f27bea43ad8ba9346c395ac34b1c2c6726d),
  (0xced79c0114f6475f2064eb66e5da22e68a3c61cef41af399b603e76f1afb51b9, 0xe6e38e32266b37e4b4eb6e82bd1081f56838c6038dbb7e46e7ac56b0f9667cac),
  (0x0b186e86ae0c6913941385bc0898a452d422dbbaa6fc1ced178fcd2d4f30081e, 0x8d6a842aa4c4863c68d9794177816e97d42faedda97f4561cb0c4d60ad9e1836),
  (0x1944510a8eee8a0dc3773a764c15418b0782a65aa044fde43170e88ceb5322d2, 0xc251b0183f9887afa801826aea5e461b63471702590ae348ba8982e496025f42),
  (0x281fbee3cc8c3ea4ea5ce6cc6cec36a84ea853e6b195deff057fd4a2d124db5d, 0x4f255e4895c307e2f87620b9f6a9d5845af32b4af7c2ad933de68539c9d6d12e),
  (0x1ee003d3064a0abdeb86847d0652881fa149fda48c22cecfa836db2988db3e56, 0xe3584ea76bd9acb2c086cf69fddc381c6e1fbead3d647b2070c5b7ab9df96ac4),
  (0x592117f43596154de822f8a3c999e75a36ff8857d8c7bacda3d99d58b787535d, 0xc5bb9bac6881daca2afddf6b81bc16947acc5c761c6101f4ad2ca6c9f7d2584b),
  (0xb9f2ccbc25bc73dae2eb2dd64d7d5d9c2fe9896812ac141944576a5a099771e3, 0x605e715cc4150a3fdfc454af3d05dd5ee6c9142315da20d0def5bd616c95984c),
  (0xbca6d8aacc4f4cfcfa947157686b4f3a6d4b950fe327f0a612936881295f676a, 0x0bacae9d2e3b705e99bc5e3f8169ba436cd6358751b93bcf5cbe579c3bae8a34),
  (0xa63b7bd93bdf8f135212ce4ae1c9828203c15314791fcc1c94594f9212f06b54, 0xda3f34392a96c72d8f1e403df94803d9071f3b8ffe15f730369f88dbe9718e86),
  (0xb22ad8319ab9a9c72110d88a7187445098e497b172bc06c79aff2645d94a19ae, 0x246745a18cd02c7873959490745eb5571ff624580beae26feb4a1c095f2fc42b),
  (0xa9ecbc3eb3636a47308e16d44baeccd305bb02775964c8a060dbffd0effacc12, 0xa2f24c7ec8febc594277bf03396c1110fb321a781c08caa460eb3af77fb1f35c),
  (0x2d9d10eeeec0133350c07876a5fc8d15693d982157ef517af22fe4ad25a5c719, 0x665275f76d54fc7f2f51a32ac01638e8a612e26a9bc388504a66427dd13add17),
  (0xe59298aa2e590acf2937c8b5f2241a6c4e3ca9d25410821343661c660346e37b, 0x0e791d84e537f5316783b852e6e12ff880dff8355b6e19e37d6900113136b074),
  (0x8332dc50e2510b377183b593400797af49fef5a8522510db24bd24c099f400bf, 0x4c63cc8d4cc293b0da720e67cc7a0ba2aae273b971a3203cd2d089e7541da63f),
  (0xeaa643b0d5d6b668f59f6c3de9e2af911adc9595bb7020ab6713507888aa6bdb, 0xd6ccc26f0d12839719fc44fe6ce0d313211b2f1b88b07660e6d4d28fd293ea72),
  (0xbdc821f18a5180a2a5157597b751f0c3cbff7f1fd5396bab192e75eb4eb55db8, 0xdaf4174c3dddd84d91af8808d82ab560fb5abadda644f0ae5363d87bb3093fb6),
  (0x6e99db9cf69c00de894e1d5439f0b4959ae2cbb342b11fdc309fe56fa59f4154, 0x93b42835c8e63991f8988706a581913e52bd1cdd5da5cf867534e25c4519b36c),
  (0xca0c1e4548ba2d4065b89b1df05cf607efba336cab629e2c65e18dd0c68d3143, 0xde67b8fd3e1749786fc0450bb957fc6087a0797514ae6d2e84223c2f0870110c),
  (0x212ba97d8155910709746628cb183e3887cb5f89da0454c41702990b14b424f2, 0xec0d99719a89729ff0df214517ee252b7266b9f6e58513d65ce8eba13778f10a),
  (0x6da5978ff0e86bd5c9af57cd356882b51bd1055eb7200695177dd16205a4d37e, 0xb1a7b510b09acf0e3f7f9c0f5d14fddb346a107bb7f7e4d50323d8b383cbe04a),
  (0x0da40d5208489122e63622c7c9054872afa0cdf1a9865e5e4005c529e1ac9a2c, 0xd53de7979cd30af7646187e2cb6cf422b364675f512b163dad269fd37a58f5d3),
  (0xf05b222436b57ff980119886c52d83c6f0668d8e694c2c0e9cffe137e445a558, 0xaf1729e5eac325191040f6c2541cc6093acaf990851e87c95fdf892cc5e93106),
  (0xee844ad665acc872673e9cff4a44cd21c913d6b0ceeaaf6a21354b6565081ecf, 0x949ee660a7ce443f5c5b57e6419f884460da12bd6d3dce0cce767acff065543f),
  (0x674dd931b423100ca5848adba69f9f44687fe8beff072bd002ea0e9e737d852a, 0x87023e4b003061dca99ad90ddceaa749c3a652527fa49d08ae1c162568ae7cbd),
  (0xdfeb3f93907d5a6891f4c99fe8428961f7218acb8ec6497e66957456632e78b6, 0xcdb85d11377b612fa297bcadba984c491ec152d1dacdaaec683a673d0208f434),
  (0xfba3765f50cd17a6265b3514a34cc42282aceb2838cad374c9f685646356dc7a, 0xf582fc6a42090e3d6a69a205f471b4523cb821eb1ac07d4bea4930f446d1d2f6),
  (0xaeee6aa416e50f9295aaa28f0a5387b09a413da8a2da0bf1c5bd5d8a6eff8494, 0xf92d831468426e5370528e4d6f1d078586206f8a379f2d3c24db73e7d234b5ce),
  (0xf52e9eb70ddaa0a5604af901e659b18ccf1bebe4c855adef5a80982d405627e2, 0x5022512b134a23188c6e6c337288092522f10c475bb02242ec58088847d9c9af),
  (0x154fae77a148028b5b5a3ce84b1aed9dba6764c91fd64fdf1949a51354d84283, 0x1867163d3abe7d390914e0dcfbd323906ea02fe802739d37f7304472096665ca),
  (0xe09cce7bfe50590bd8749e282e84867279e62138a6ce9c44d70e8bb3d61d4d40, 0x9e037b7a79bb4d9eebffdc72e0610c3bab852250b8243fb1b855414d14379e2f),
  (0xe61decfc9af90ed6ce2bc20e6830d6fa275fc40e69e5a086a5286aff91d23ca7, 0x8735db44cf2012752e8c34f4b0fea195201be209a666ca90e03ab57777fccf8c),
  (0xdfc1e96650248c9702cfb15dfb71c8c16fcc255364beef91e7440f00b5ab9bde, 0x7dbf1048c097226545a3f87be85b45605fbf34534303cb3e44bdf35873239507),
  (0x0190cf72aacc9e506de328e8925b1694f782dd6964e89de70e8d14d31ddcdbb5, 0x28bfeaba5a15e55a022ef85d2d5aa3c80fc5e6bb90f19fd0fe471dba485c76a4),
  (0xcb9f549fe58c841ce6780feb0a583ae82d542b599197aa67ecd234ae80d0ed75, 0x8f1a53af5b83f26c33f16e9b9bd8f89c73701d767dc3a9746699c67e35d6a993),
  (0x0cd2dbb20ec8676d020d6f6ad0055d803f359b791ae929deeabf9209262afb15, 0x4643890ee48743972ad22f802dc7ebac87db2794ecc00c82f935973aa40ad779),
  (0xdd798872557b95352e2ab30425b0cb9669af32489fbf70990a42bfa759c2b232, 0xe2d8037293ed1e101fbce67cd079eb20ed3466ba8a55b551c69e8f49e92cd8ba),
  (0xf98de130fc72c59fe4fadc45719193c5e796af02be0c04a4c081fb0b46c7add1, 0x1cd16d94de2bbdc755eef09a5351b88a2fc116467bf6a37cd20d8d7105cfc32f),
  (0x14ee570b1487d556cef43b9ab0b710aa44112b901fce9dcc48662657ef53f91a, 0x4cbd07d164f041159fecaca10b2262a7c66c36d42bb8eac92d7615f2abc02af8),
  (0x9a871ba895987cf71fe560f8e1647321e4046fc1b3c0d811691d9881228512ee, 0x828df9717007c812511fccde7f27d68927ce703d7a876468c0d2e8792a24179f),
  (0xad4e9ad66bd97e3bb24f15afce7e123fe992a213921eb652221829235249ff65, 0x46f2e070bf0f09b0a5e61abb477d7217bfded68dfbe484d34501d074dfd41b16),
  (0x505d0a0903e10daee2ace6ce56624ed02cc278b4f57c4741a4dd1bffda4bf215, 0x0445766e985cf94cd390c76aee188176bcbd9a88974a16e8daaf1cb8379cebd2),
  (0x0e774e5550e87cf8dd25e4fb60cfc8e3ce01fc9558f547469b4cc158a9353d87, 0x9ca03964747f604618a9c893b2f0d2540386c1dedcf3b72d68360cec977f4ba4),
  (0x69952ff147212493d109dc7daf87cf6436efb8774fa0122eca7ae397136253c5, 0xf761d48e41693b0eceea76bb59e6e65545bbb19117756d5fe1fa5e758b24d2a8),
  (0x926d6a8ac371f601f428bbff4eaf08bdf14990a7fe8131c4263c8c349e43674c, 0xe2a9f8d3be0d31d2e1d14634cfad82234a1e128d66a16dff82dc9ce849634764),
  (0xdc082a2631c625549879589dd11144f7192243dacbaccaabf7915a7158cba3e3, 0xf4d8f44c8d7c52965159001e997987886aed69a4eeb828653b1852cd41fe975d),
  (0x99529e4d6eb1cc2e8119e0168ced32aa87231a42032460159ba8b6d551c3dbfa, 0x6e72a835e58f1ed9d6b6e53b2c369ccb89d069d9dc4c84680964ad38c3fce27f),
  (0xce640c423013e50c7ff531656525fc4d46c61bfe2b088e2627f409ff2c830955, 0x16359f8aa749e06ff39bba7d81bac36e13d913d03f3fdc28d7a3444ce2580069),
  (0xfeaf96dbd332655fe09d551ef50c2ff4a6067b50b3943e776c2ece6c83ba7e8c, 0x8413e03e5c7d2390d880b516da7c8484b0b35f2b42e8cc452dfd27af02d2ea80),
  (0x753e6f7aad936295c8528b93a432dd7928c476bd772791d4b4360ff9b9fba85a, 0x0314f295b7745f66262698b7bd68c239da93b2d52d1018876da4b98e58c73bac),
  (0x6a1256c921d61a57b0a493b168b9cc15b62b928bee54fc6dd9eee93e1a40a0be, 0x757c5bca62c628e116365002ea828ced542a4b5a56bf636de24202943789e6f7),
  (0xb2d668e59ff776ce55d984614903483a5979fad1facc5292e681ebcdb3db3aeb, 0x4f4244e1fe7a272abd78c692dc04acc073a5d77a7e4fe90be5d813c420ab0872),
  (0x2c91844485e8a9e5f6093ff1d75041a1f7318be47e930827668552fdb3194d05, 0x8800d1a0ee427d42ef919bbe7975f9a6dae7e047d61a47f077467ee7342f22fe),
  (0x5a9b439c02996a66136c0b1badf803519dbaabc171d445f858aa4d8e2685a754, 0x60da87913def397ab83737e78608c5f95787ae11d544173797d58222e8feff2f),
  (0x6a1d7fab90915115d52055a090de8681f5d2e358eec3515a541f11e87e944aab, 0x5cde1a584381dd910f4a0beb1f4af5823eeae7533ca679017b604d752b7e30ed),
  (0x4e8437c0fd2468d023c2b900e389aa29fa83edc11cae3fd52b7a230c51a49707, 0x64e4f44003f2a2cb0ead2e112a7607286f7667c564b0e1a71888d5002c97e0c7),
  (0xae86632e5b73b68975243252493c1a8e2a129a15009de129d333f172b54655ec, 0x89123fbc048efd536584e967b3e4d82033b66f12a98a44e384d300c2ccd526af),
  (0x43667c237ec31a5bf69831b42747252331b2d8a1551161cf65142267e95df1a8, 0x2ce3eff3c34d1ef5e6af8a8095ebe0b2b36c784922cb808da19045e9a1e0112a),
  (0x166b01cd2da4699953c3040da409a11c3da52b6646b295e99b3f5f06690b716c, 0x4f0990c7136c5c3c4052aecce44c2a359ac67fdaca0f324bd379d9d698f2cc27),
  (0x3e64ba83c2de15dd9a5763dd58ce4115cda3c9fd217d08dd82f731a3c84467f4, 0x9c345b061ad804a54b471093f357c2845bc5de543734f2aec2747a63149eff46),
  (0x29984baaf479faa22d336ffd63bbdc70b3486606530f002b860f37e3dcaf3769, 0xa6d13740909147331093e75b8f774a50459cb6a637f70661f96f029fbf70a141),
  (0xfc9a98be59ff2ba3bcf9a48167fd243d0d7a224405807b583f2b0593e437daf5, 0xcb308be1769735d18eada1854f2dd063c4c0a39ddc303e21a2b01fb5cb663439),
  (0x8b7af28db4283f38f20c29ceb4af98f60100e50a73788a64da6798e1db6977f8, 0xaff31f88eba2992cf17d9f2fb673fc898e78d3410fc7da84380d462087dcb5d2),
  (0x3358abfe0e144f44a14e4809a4e8b4b0c1ac11a08036155092d36f97c6e67c48, 0x0654d0b200585751af3924c86562a318c282b07d4cbea16621fc90746c1bf8b4),
  (0xa327399cecba560494db3f875e53f05500c0c1ddcde23eabfa2aeb60b82857b4, 0xe336ef9a142efa02bbbf8e868cd76d83cb76a9de82e63aa6329dc2e4766c11a1),
  (0x13f857c24c6096df0b8a34d5d8270e08c6163b0ab6899581f63274a7605e0bf6, 0xf495e67c11535436c32007567a4aaef86c3c8db4d3f07f59096c08c64e481c94),
  (0x184e7f5a3fdf350dc129072c26a8f9d6a479a35263704c29dc322ca77b842883, 0x2f0414571e7b1f486341c71dde5be8ef8467a94cf489bfa46799929904ef7278),
  (0x9161663ec413f92a63b87f5b64f5cbdeddd56b3b3422c8a50e5876676d83322a, 0xf77ab27cf6deb2ca1d0a765a9736b0d4ff9fcdd971ea6cb1fd5be779c1c01047),
  (0xe265802e6746ef4dd317cfb3861dabed064cce5cf14dcfa3097e5a4ec2f23bf1, 0x65247eecc469e87fe799dfcc66f22b26b8d627377d9339cf14d6a1220c719e37),
  (0x5c6ffa925dba4c709f6de5f25e49cc117a4e0b0e53a7654cf2da70cfe2c7b8c2, 0x748aa6e59fcf909ece5471dddf1b095b73666427cfdec6a8905e8e393b2a1fb3),
  (0x7de999b138e08058948e10eb1f411aed749d4ce9bba175c255803dacc3c9890d, 0x4400154165059fb775f6a5e88c3cae04ee2f05a81ff0a0481f34fbaf30539e6f),
  (0x852df2376fb45b6bb2152c9ce533ad02713548044ae1948a3a7c2017f6ae2487, 0x1b1638894f1d54f32c5f6830e6a31bb019d28e69905550162d4ae8a5b9b66c3c),
  (0x5902797cc0acbbaaae206c5734c87e2d827e5d0347a0f63bdb5b15665c1ccf2e, 0xf243c9c5f8182adb31f8dd75821fad2b097fb96187dbd18b5d91c8e6c1b4d60e),
  (0x64c757e538b96f27a3f6f1653aabe89930c08c53d639ce47150a25cea1f7c683, 0x41bb0687945a811b8a06279d73e04d60a7c7edd4d280ab86313ae40465fba721),
  (0x89286f5eba3617c57c4fbfd70663a9eedae896312e702a3c379ef0e7c8142ae6, 0x246555afc6f41e8b8bbceac8867cfa08b65caa04d435d00022a76357293ba112),
  (0x055bf342f54f2a1b1bb69f84bb9f4188463e9488a3f11ff7bd48dbfb56576a16, 0x7c87f0b5e85ff1e079ad8f71614afc1385a7e5c40457b85c8911cb8925c5e308),
  (0xd5a6c0bc832282c08235a43b611c1b1a04796817bf7eb4c893dda99009fd2eeb, 0x8ce69af4009ced02656ff419af3f0e959cf5ca0f13b898ef1ea35b86ebf1c6ae),
  (0x280880b82f3824cdca2f4001d853b3060917a53d8c9e4a50fc5f547f9997a075, 0xa6fd1c32b924e50adccb9c2d8dc3aa5a442b0357bb7ea6375c0bf90390b12fcb),
  (0xa3f94752afb9cdb54bb0058fb18a327fe64b768dfbbf62aa0b5c8a66e4e07c43, 0x4e79b3ee7a02e2fd2cf720e490ca66d5e2298edab39ead3982754f84974c2c96),
  (0x7c579f88b2056f44a83d5f90e9abd16eba35d1b7446b4bfa1b6c90d7c80fafc0, 0xb80a29f6fdbff386cb6754324de280de22a9913959b20374b8d9b34778c2a792),
  (0xa733bd7baf8dec16806758309d625f282ec2a5c9f867fd36d65f71bd12ef03a3, 0xc9eb29b9b9878144f94bb08380148096c27531323fa7de5528169ede150e7018),
  (0x32ef059421d25ceec23ae677bcd7eb8dbe3c3b5f78e3b6421e2975b499bc9b5e, 0xc3804e5c3bfe335b5c49027be77dd47f260fd14407b3da9b8fc85c30fd580c53),
  (0x0fb398aa3c92e7ebce2bdf718f91acc7fb8ff842f374a14eb7fd3d15a28804ce, 0x3eb28b253e594e7361f08f1b62a675410d1bc920b7499cc6952d753180eefbd9),
  (0x1ccdce963de10e3cc381e0900ac6673aa614fcbc3fab682471171cacde7eacc8, 0x79e9b5544fdc377e34cafb80341ef79026339beba6b3c410af73341948ff4d18),
  (0x292249bf869562de578d34f3da96e8eec2ed0979b12556618b4d2d8693784fad, 0x79a05360696dd2fbf97b3c879e8796671e2a0d5c8e062f786276ecab3fa69011),
  (0x4bd0f4d1476e6c61cbb0366ad8d5b0fd736cfca39a44e10ed4ec712c71b52562, 0x0494ceef6d007174810cee455f8f8f50880cd451eb3d29c8ceb9ddba6e1f902f),
  (0x35d8f46460c31c9510ada57ece8225f2088ead4bf667443bac5e13bad785ccf4, 0x8fbbee127acab160cce3be7894bf8b94509338cb8be39ed1a21a9b63bb397d17),
  (0x2a46f380a2265bb87cd3f78c9b58aa3375a9de5bdad064e6b0acbe48fe2dc29f, 0x5972b49a45b2ee11fee31adda01058b3dc644fe8246b4f72a2ea074582e39a37),
  (0x18ba9140469b206e78e6a958eb4a186b4da2b3fb132fb4f95f7f78d83111d51b, 0x086ff39004f55bcdd44e656fca86769b3932d861b583fef4323fa7fec82d759e),
  (0x49f313e6cb8d8ed51830ae4880ad980a657d6777509a5da200a2396a56c6a264, 0xc32f5a42b185da8847572b3ad679752570db3fcc8f468b452572f0496b4f2286),
  (0x6ffb83eae50f531028f20958e43692de82cfbfc8fe99fee7e25a65158aab6341, 0x716d7e0fbf339b88cd6455c48adccd01e4ea22b431e16bb5be00d22ebb20cfc9),
  (0x96193091e00d754ebde54011d083c6e411741d0d5c75eb510aa2bade60bb43cc, 0x1495d3558d403fadba1c9337588e6c1ca009d0e723c94c1aa62c7752d51c9b87),
  (0xad7b540eecde3b4842dbb471aa6f83c5d7c4ca278700fcadb439ba77eecd2ed0, 0x043c7c9a32a2f55c8104a04a24a0cb5b1200a6f4a37ff0ac5d8ba510bf92461a),
  (0x35ca4875d83559127cf92fa48a16ed8bcb4807b574432bbd3294f4967b39f976, 0x30afaf11937ef1d3e4b80d18388f3e81c1193e74761c50ab1200c71dab4e0382),
  (0x3f84f1052fea244f322b65ac7cd3ee92a525760a4b1a85b22751d6c70cadc0a3, 0x17510fce6efb08713c14dcb8addd1967d650ed8b999a997665b6638663ee48f7),
  (0x2531252fe3b7768bad52e29ca535a48a30d9cd85f9ae35aa19e867fc0015ce28, 0x223efa969bb37d21f2674c6881d4775366ef3b54895618d04edf6ba535778bf0),
  (0xaf863d5a4c145ed163608adaebb2cc0e60c12dbb7f8b7a11c17663c4a21c37f0, 0x49b10e363c230966cdb78af342c6aa06dbc100ba5535380c2aa2f9efcd630e54),
  (0xa3a36085a18e09903657cf3e32354a49e5bcefe3597f68bacfbd2a1b6f9d390e, 0x6612c1a96a84cf7c7d1e4d566bc4f892a6dfbf0061eb4995b964ed9ee1704fc6),
  (0xc1c393be82faee934cbcc441397f3007e17ef2dda200ebc3e4cc8f7d362407ef, 0xab13714370971c6ab4b6266786e0a46e6a7881a72c0f9e8e0581940fa7982798),
  (0x736902e432d169986589ddf72629db0d6203bcbc6450fdefb38799960736e1b1, 0xa3c246fb5bcfb8f36daf95deaec419b1cce0a1085f63b90d45a4acdd2ded00d5),
  (0x1f6fe7ae96f8423975543821054930eaa14cb9a70ef19f26a41007c09d509332, 0x4ad4bc529d7a37b4d964a86569cc67e36e26ba4d6619ff00460c6ea41c9f867e),
  (0x1e952a6a633fbacc05547d5f0dd4ddc4f8378326e204f9b76edae64d4c54530c, 0xada98ce1768fb67acc0abc37222d617c7960774bf27eae099397ed9e71079fa3),
  (0xd125292557f018b6405c68fb66a94d20232ce3ec06754e45ef83e58b99152ceb, 0xaf4054c8bb157eb6e7a13cc7c067dc04a255101b17d2fbbb071ea9ba8796eb8b),
  (0xacc9bbc6ecda7f4edf47470f09f48cfb0be284ce74db7db5d09517dbe963cc0b, 0xd95a2d95b5219787177ce08de52576c0218bff640db5a655876c297d279aa935),
  (0xccac2ec0a39a4b0db7e3f870d4b08fa22e7d1ffc8126b6d6011c425f25a0dfc5, 0x0f4b61a890904ef9daf678890f2c8e1bdb38339a78f08c89859f38ce4de9ecc6),
  (0xabe8079308fb95c54771673c2d53cf527eaf93850c798fc7f262cfa1359e53b9, 0x85ad78c634fbd36924054185f136cd7a6e7f95bffb39019249ed2c0ba4efecc7),
  (0xacd76725d2739d6a2edad3ab26acb006c59cb1d9b9655879c5284245184c454c, 0x33eb7d17f31e8145e78af566379fbca5588e1087dcd9b72382090396cd537fd3),
  (0x651f76080aa010ec2a238ab15970f52b74bcc9c9a8ecf37cbb949ccde3328199, 0xfd3197804f5cf62ca9ccb772bf0f92aaa31108678ee6b4be891ded29fdaa0ace),
  (0x05608b88d3ad401f013d42910523043b3b0c95be8bebda03e833884b1f370bdf, 0x10079f6d0aadfc286054e9c9cf8312ed8ad02f3092bb2d9c35a79ac82bf21528),
  (0xdb1f874a8e90250a3b1831d06097e8dcee41030c646269074a64932f9f2b7ce0, 0xc0c6bb9eaec3a7aaca3f618ad65f0b2bb4dd9d6359932b84fede677b3a6f6840),
  (0x91cfe66d67b280ef98a49434c7f6d631430d6aa69f9b0bdcd50e4183f4d9fba6, 0x3d5cedee6b07e27206b35e2ebfe663789840455c0828679e593b34fa82828648),
  (0x9e2499527efec7e2370bc4626dd76496a54e97b07da6e9db62eb31289144d598, 0x98b01d8bd17c8db40e1da40f56721096d3c626ef2e4dbfc7f712ab998175e362),
  (0xe4680c64de78005a846862232b39fc83ac46041a45b01df0d8c27025aef1ad89, 0x7ba97dd8e90ad3ce763429b043ef00f1308cf1051fd0354771eae2be05d93227),
  (0x506aa8e55d129b192cb0ee916d760b19fcf37c8949b96151c664221c158f7534, 0xeaad92998041362196d6c89e70d0c60a86f8d596836824ba196892bd6e11a552),
  (0x4ed09e02932839e08415c41606bf1f91eee7f231266606a19d8dd0822634357e, 0xf73594b5a4241c2af714ae6b7c7df46ca3daab2ca62dc9f36deec91f11659a03),
  (0xb387a931d6e387832e1031ab198f941cac7cf76b1ac1a22db56f2c98708b9d5e, 0x1218a76f9e72d02d1cffc4ffc27a69c2919dd3737d0eb55678ed436d74a2be25),
  (0x4eafea28ee5555bc05e3a3c3ba71684e6781158f09446e449add63f49ea2913b, 0xf915b437ebe50798e803617e707b5d99fd1eb02ff0f543f6374b47517514d098),
  (0x2f90c95cec1cacf62eed48e9160093f8ab55f612a122f27c3461a1b5ce2fecb4, 0x586abd311a1e9cc7e2e64a64458598cf39d1eb7e9dd795550e2f52c0b2f905ea),
  (0x45d9d4afa704d2c8ccb855c275a5257726f256ba641b5b1c35a050f070f2766d, 0x5636914e4c25f4edb82c9185f8238fb95fd4120cee604d45a09cd65e0a3984e5),
  (0x835fe29d52a70ae9958a8a06b508b4d8b56a9e53a5c8883276bfe33d88dff8a3, 0xb0df5b23ed4c85767752570e9081e8d55f5a9371bc4f4268e0e42d2737b1a0ab),
  (0xa49a8e0c361d89fafec5563a2ae8c4fa65d2d070441d3b213789bb7d8831a3b2, 0xcfebb9d662ac98511c7119fba5584d3934b26ac01227c524b309cecd2aa9a580),
  (0x3a02aba2d5960cc4927d79c6216277805020555490b1e9aca51744ec3779142c, 0xe23605b78b88fc095cd9635d2022015fd3d0ecb9f4ce2d5ea99827a91264f6e4),
  (0x0361a157bdc19867022dfebf08a8bac907dcc9ac064859879cb06d012849635e, 0x839fe8aa5f1d607b3c6fe9b053642825d35b77331ce0770cb498278bdddbde90),
  (0xc3c7d0070e85f3c77bce7d81d20a7e7e0a20fff1822119f23899b286dfbbb76a, 0x136ef608a8d3a49f75284ab5bf2a3887d5086867bd49dac9157cdfce17762587),
  (0xee29168d1e027c94eac97afd3e3b5638c0f26d4bd6cf7c47657c45852773c5d4, 0x625dae5fcd031cc711a975f66d2b0e91400a51bcc6cbcdf4e797de040487b941),
  (0xd11c2a8a3dd740ede46e6290844f54a18bd42ac87bd2dc45b1240bef240f1fda, 0xc514a5ee98ee6da5b8df43ef4a2d0782f0b785ff7463b92ba8fcb2f80e79c349),
  (0xbca4b14dc2f9f29b52d4e7716703be435a5d7e2bc9846430f18b4d0ebfcef7be, 0xc98d1e9b7698425f77a628b09bd91aa21ab7cd3d89a2003676def697cae89779),
  (0x05cf1e505238a123bf46431e542d7fb4176bfe43e18972b7b99f102fe6cecab7, 0x8b7414e06e090421ad49a4e84d9353cd046a3946b8cf203ac320723847d3ae7f),
  (0x322fa13c59f13355aff60f7be88cbf73f602b3ba9b5d3745859ad682206454b7, 0xe3e2406c41d3de70758e16b2f9a0fd14139471182da6f48e9f465729fdbd51be),
  (0xffb8dcc5524a3d535025ae6e6e391b4b728f84fa0e7a2cacf55260c03fd926c6, 0xe1796a8f4623eae974cc4e9e3cecd576ffc0d932e00f9811dddc40194797bcb6),
  (0x90f68f853e8d6101595a59439179d88507f9f6389a1a9335c3ad69aa5ec70c8c, 0xd2ac6a1f044ec3d147a2f079b5c51eaf656f4b8ed77c21724fcb5aa6100f0ad3),
  (0x28e27a99afab26cbf742454b699b64bf5459100d154c70ce7cd6f50d3ef04ac5, 0x538e5fd0e8007b65635b078b020f08909d38908194f8fc4fae7c974718eeb116),
  (0x90eb5932528ef124e303ca480214828e33f93ffb72f5e84616b1dc78b7ea8dd2, 0x24d76ae6c77feed376a3f292e9170b770b82b7df8a1c04cd5c2c2d52dbbd0fa4),
  (0xb6c691e015c6ee111f723db6136950417b76f0c780338ed43b3de8972498ef82, 0xd8bbdfe0afc1f51b3f9463071873d90f1d1cae481e7ac3edf4851c220209ddfe),
  (0xde5678fb5288533909d5106845e474e1731e2fde3d809c841cab16b319ce88a1, 0xf48b4cd3686d90f1bd419e031af6abd02bb7c707de45da1d19785fa15ac49d3b),
  (0xd59e0295183484d68cea8eb625702d88fc84d4706ec0fd9008f646833bf1615d, 0xf5e1fbdc6a34ce997dda318440af352ae74d301004e4a497ba12d5083e8f3ebe),
  (0x1c195bf8a40c64cd4486c5133710817f6f0ed08bca51221b38d427f697b15d41, 0x3bd8f5a909926cbba1f7fe1a989d6f3b12679f5a6308246c9112012ecb68649f),
  (0xbeb64c80cc18b52620f29c0d0392fc4dc59b87462ef107d4a90b449285fe7d6b, 0x4d947c7e2f87f9ae5bd846dc6af586b4409fcefb2710bae0c2e9ad3591bb2976),
  (0x158f04397ca76fc525709ceaafbe8cdb004ab7a1c65ae3d48f49d14a50cc0d40, 0x008128f653853911bf82d292b51da849a11033a3e47afc42dd1bdf9c9c8fc0ee),
  (0xe348c3993825e4b73224850e945ddb58d98ed8b9d6e9a29aea83b7efddcf26ea, 0xe6b0ecfd540714f2fcfa606560185909ea37895c6e8a7b303e6f1f27b56921e6),
  (0x3ec9efa06795285da8580575ee15ddc31d1f098f7d7e9a326dd66416541b69d0, 0xb7c40e5bc25f61919101ab4f70fd594660921cfc43ace4dc68269a907e6cfcdc),
  (0xd3104844b7c973dee76d25d4e64a1265f9ed3f5e30b52fdf53a036cd6105907a, 0x35f01d0d5eb94740218f9c2cc0f47172b1386eea3f47da2fd5c697bc919cff8a),
  (0x9411236fc425a39f080e6dd02fb46632cd5e190359c89517258488618467e4cb, 0xeef60d64be17aaf47c45caf11f3fc6c95a9762169cef67388d1e4db284e20b44),
  (0xc216787c24399c62271ee76534e010b445fd7bfe7fff9db7bda752922117ed0b, 0x1e0cff411954ca1f97e5d0b835ae1b576ab6c18d7c189bb495c5b70c4f1fe5be),
  (0x89c6707ab2b8771b11a4fa9d0b90c18b1489fbbe64f40793ce7807559466f246, 0xb44c54aa9cd7d8fc6e835be48c5f77fb93c052b2eb333c23fd44fc6a064343ca),
  (0xade810e56c7346c8c58907eb6d700e5c393ff19eef51ee5200c43d89e525dd2d, 0xeb31b1c4902ca3ede1edbd82d643e5db3b6c38cff29fe2a5e27a2ffbf13c1a9a),
  (0x70abce599ce62312a0f6aa302456a424f98ca410311cbb290ffe7ba3b3f82810, 0xbc29014147f998dfd5b3141c24e3d138072e52cce57bad866d8d4c8067cd93ee),
  (0x04c1f6d8c62ac20b9dd8c4f2753c0e32267e85060cc70e36de66557be2ab6716, 0x3a194d3480e1d7d1a5be39b129b9c10eb4cd7675a0e81770b00725a9d2d5935c),
  (0x3c7387a121902afd7fc0295a44c9ecb03897788e62c4d4b0fcc185cfade63c80, 0xfc862777e80e74c799f95643e7728ec0eadb6de9544ea44f9be3995d7777bc7a),
  (0xa4fb4ae9023a1711afa8ad1102adba5af0c0e94139ed551f9a7216c58688dcc0, 0x7391da1ea7ba5f100489ba2cb3e35fb1ea6952b32c9f6145ab826278ea4352e5),
  (0xe31f5095fec5ed3abd0123bf2928748140f14934f7a40ae07a2327fc61318b20, 0xaac155fe6a31856580c4f917be9b8fe106b27207182d858cfcdfb7d5b9803ac9),
  (0x85124fb679f630721cb5deb6d7bb5da4a8afb796443d3ab241af9f4aba596e93, 0x57294ac678bfc680d11b11bb1648554dfc75cb79dbda05e8d3afcc707eb2fe5f),
  (0xefde7c4fdfc77716933d161ebf6b635b6040d28714ada020fc27397fc40fe24d, 0xa363a21eab73e8851bb4c7a2f6b695a96a6889b676bdcb6420b462597eefa1e4),
  (0x7b430199951e552fc2ec468d30e46ac50de9fadf7957bfb19374d6cf5ba12e0b, 0xc38449e6726ad77036d6fe767c1fdeed37d8bcdfbf2ce207fa1b1b7abd0ca03a),
  (0xff2538955ccf5f698925a70e0543e93942bb90cb4bb1a55df1aa5b13e2218a9b, 0x03bb17f9e851418e26dedb20b5b5226ca1fe0c7b7336c35c444a01200415f870),
  (0x7d177f7e2b6bd47332eb829daae1171abccdc2af214216eed9f84997e1b93751, 0x08d3698aab4c990fe70a53b451a2fc115f3c6b5bf31ef5f42fe08b7c800346ba),
  (0xd0a8d9865d1c62bf0d2f04638080e38eb11914b6314bab0e8e798f13d5e828d2, 0x5b0798ab1a794191e667b360b3aadee8b5074c429637fb87e51b1f1f4a3e4cd4),
  (0x3d2194f0c6c67ae6430f726f575270b39e2ecf5fab542bec5caee412054d3247, 0x68bd47dfc2509d789fe8fd52a65cfe442fb8fce35fa4db8c6aaaef5e1fc6934d),
  (0x1535bd29efa3e349d453f841d5b659b0cc6166228b72e23e1c6aa459f607e717, 0xcacd09174ec4cb9492eb5219db87c47238da74175d07662e5e9ea35bc25ac8ea),
  (0xd6b1d3507273c550f8bfff49a76bf9b5165eb9cc045847c185900351618293be, 0x2bf21d834eb32e32cf492cf665df7bb203a5b6005a07be384596d09e1bf6011e),
  (0x1ec88a8a8e23807d9c627f80b512ecd11a17b0abce607662cbf2c6f807f02879, 0x067e05e0a87cdf7ceab21ca7e69efe7b8cd6b5ae3f4de08882c401d15dbad6a5),
  (0x42a616d05a8850bc5367846cda6b500468b7bf5001d1814a762b74b998f66de5, 0x4874c59f04e90dd37da05f8bee0dba8ad411ada372d2db2425f29ef4893e2b28),
  (0x7ad90db9f04fda93a2468cf59819c20b5a6545befdd52b9c0f320c042b07fc07, 0x2f2d97fd535b01393951ca9a1f8f174b491e60472013b8566ceb0b86cac59629),
  (0xa00e423a4a9cd65b0b5139db839a31ce66fa1b1ee0f064276b71a9f839e7ec64, 0x35f944ea7b36f059684ba2b3548917c8683e710be970db36beeeca48e1c4d8a2),
  (0x6060b2f1429d837df773edc077a863578ed09c71b4909f461c62ac2e97db8bc1, 0x0aaac42eda1021abf3bd5f8ebc47c10934e6d7998470178b5b16aa3ed8e1c690),
  (0xfbc4aa375af824a6d8dbffe6e7f0bc186f0774452c2a1f6c74ede9f419ee26a4, 0x138b66048359a9c114b8b2397c649935252d0fdb314e628da851ce4a681ce57a),
  (0x364e38ac8d60148798672d4f8bbd02123f44e2252ff6d6f6868d975ae297f2e3, 0x6064117561e671a30d3fda9e6310cfaf068d5b67a8344154af849b2afe520f77),
  (0x270bdf599cb1d2f84015bb0f5fb037967e3a5298637b4ecc429c3e3d076e561e, 0x5e839663659bf88fdd63819aa07902dd0ba327dcdb5c6915317f7c706ce73e54),
  (0x702a7214fbed0cda7b66204e28e643d20f1a59f1d518da93c10b22d266b42b33, 0x189fee2e16996feb03d2dd08f0210aa982865b91c96630a321abc224c5ecf14b),
  (0x401750c1269b2f6a60680848b5f0e07de9f55bcffd2643f43d346673545b425a, 0x3228c465ddbfc396cac18485054d8a68def47ed6c60aa6f332822a6eb7fd0b65),
  (0x088af2f0a1afaf3a1097b07da6cfda368639bb029e5a516f9e951669a18a63f6, 0x9ce96b433f1882a76841c392b2d1c8fecaebfd1c39e282d743a8aac6ecc4d043),
  (0x9b6bf13b526c06c0616fe0d33d20dbf58bd98f3bd8e88fd48b8b381adb3eb5f4, 0xd04fc31267d75ecba779187da4e65f57f6f9e65fb43b9f8b332a6e316c14fa01),
  (0x13e4244168cf1aecd9b929ade949cba03cf23f5dbf3294b09148d80a8ce18b83, 0x4893dcc8d1a474ce348ce37392945fc47266ac85079f6721da47b38be6212ab5),
  (0xeaf8df5e8a9f68ecab74caeb9993f6891ddcc16ebc355b391da59f11a8817417, 0x911bda72de720e3987cd5b049973468eef9e3e2afda8b3fccdb33a0074f42125),
  (0xce1b7bc2d143ac3b4cb41b30eaa94c83b008b198fc3cb8a37fcce5a01ff22656, 0xdcf1b59d6053eb04c9b0fb92272f420d4932bd6287e196e8d26214695fb60ff7),
  (0x2b6a24bfa109ea66dd85931c1be326a2712ab6195fc87a8c4865aca6a363dec7, 0xd2051ce4573a501982d8f5c0ede4bf81a67291cfd20929192a0b14aef1296f7e),
  (0x252091105e40a3f4e53d778afd8a2b2da67af1a19dfda9d7c2285e707c07adb6, 0xa885dd2a29f7812c8455a9d23e92a61dd5bd52aaed9b0c6afde1ecf18477bb9a),
  (0x289c07f93ab13d1625be4d26e8353022534f07a9e00726e58bf722a1e66cc76c, 0x669e46b79b43c25c2ce2cbfd48ab7301effbedf83d5e9188249f8cb4021c38a0),
  (0x01a6bc3a9be844a161b4db3a7cd36a95a7cec518c3a58f97426c063d86b52d31, 0xbe065bd42d0df928921fd80be3def51730e9daaec7f41a969f53b38afc6768de),
  (0xc103d2e0720295cf41fd5a784c66d1c32d6d94338e509c08264c48dbb1a5566e, 0x2ecf4f39441723f36090b45d73fa102528174720eb22b7d6558d714d7a3259b6),
  (0x588f0b3b92af97d5b414d1c20854696b332de51d490576d084f8d7f251501a3a, 0x47a09423f6723ba09451db9545f9ee07d5cccdd3881399dccd88474a2ed28d77),
  (0x83fc54d2787ac060f4ab355d1026aa471f0a0da240ce6012bf2e71de61cdb6a0, 0x374d6de297e92a17f307da075c435b3f069410c3f255371368b04a4be58a84d2),
  (0x14dd6b59f0f1f8f96b0c59cde0e2ba6b5530e3f600d1a7e9ed5c92f9925c4469, 0x1e9b77a88b732a975805a6c5cefaa64ae4f2f40cfa3ec573079c19b0a70b8b91),
  (0x066dfe91cb54f73e9aa57ab9cd41c816f94212d4a4a33ddbf3b5e5cdc17a7b3b, 0x42f48e48b365fb92505a8f33f2f7365b40bfe1b70988859648e6ca2d0c98879a),
  (0x4f8ad4d3aaa9f6d81a5bd2c25a7d801e1fcd3edc76d421c22090669a3c23e72e, 0x8e41499c1e4aa2274efc9fdfd1235b5374a21169f74e463d85eb7bd35e44b1ec),
  (0xc971fb0a9cc106a71c95f2e13b76c76183a62f14d7eeaab5917fc15b74de1c38, 0xeb80d543a12365958f92d031a1eef87a2707173d766ad9f15c78e61fa3d9b749),
  (0xf980c448006917c77aaba8ebdbc9554e5b2d47bee66078a550851e6b83ca918a, 0xa1a85fb6b295d98ce8b0a4be5701d4d807f72e91e1bbb0d0c1b8f03adff11d30),
  (0x01f0cb7fd3766c09f9c65f0e735d1bf799ace054fd703ff691f8615d60fa9832, 0x29b8f89b7b09defb173ec8973fc0bd0f95ee589029ea8c7851c19d544b988d45),
  (0xf0e66019749aec43021a36893c4a48942afcd96a5ea1af890b057b64ce217252, 0x9ab272c31ffe83856ced06fd5369413f7b061a137dd079db23ed46f0d198d197),
  (0xb61075481560af8459882f560a35a729c658ae7155724f2574babde43c9d8214, 0x2bdc96a536e32f19282fef2e5629e4eeef72df45b6dcff46e25d3cfeae9a87e2),
  (0xb325b392c94ea628cc5ea2c2a5427220619c3a3d617acf2f7a6e065ab93fed4a, 0xcf7b5fe06169f2ec22a6e6a3f47917be04c4bd1dee3a94070994dcfa01abe4e7),
  (0xf1d4729eb0edc795cb1d597f89b5f801800a54f4a93c2c8e66d6719897ae8963, 0x9a466ba4fc897ab0e477d2fb0937cbc4eb9c7e13341bed176f7c078cec46a82a),
  (0xa4fb09419df493b1c269f1e51441f7e2d48a83936d4429ef4829192429e2f8cc, 0xce8659030a95d80f002058cb9f966cfb3ef6bc86e1458209da373b7d8e3ed03d),
  (0x5e93a2e8554fc66f31d373b18a15992c3a1936943ed2fce95f521d0cbc0907c2, 0x85d62aae9167db52268f9b92b86cafc499d614027f26148cf448d7ebda637a14),
  (0x4585f6e4bab3665814b490c97f8786992b7affbb60914cb7c8f42aa712fcbba9, 0x2f7d9677b2fd51f2d0e3f661ab0a59ea01b4fdcdedae12115a14647b56d74eaa),
  (0xd00e82610e647ac364f6791a7eb748255a504d626f7d5c838f2fba09d84f59e2, 0x76f5a16823042304f4b9ae08c616182f3056f1c40e9142bfdf87cd041d1e8f39),
  (0x516e92a1a34b7993daa5f8f449696153bf7ba9dc150403ebf34c55db73ff5a9a, 0xe9eaa6d03ab8523183cdc610fcc7fc06f49254f316c645a8f9420bd2374abe25),
  (0x8b2d727f37e407e5500e5e8a64ec05ce1116e4853c4435e43032d1c0ec31dc7d, 0x4ba9afb17af532460e410ce3116aa76de310a190f27df0bf9ef1e9475c88b1d2),
  (0x00eb0f5a1eef579a67addb7648180354b5b607d7a99a17fd773bd101c77f0e36, 0x4e7cb46e82b88687839d307c351ae148d1c28b59eb551e7ddad14607753d8389),
  (0x431d812c703e55b20d4796328e1b2e179a1e7c6b87532270a6c171049395ca40, 0xfb431a08f6a2e6c418685f22bcd85c1b4878b3d13b63ab222f2307d1d8c2ed9c),
  (0xd8aaa4c953e21bbf2cdc797174305e55c87441b2e525f0746b8d4ae3367b9ee8, 0xccf937c69262b853261152eb99d0c49c5659fc0a17915c788f7ce632f72af86f),
  (0xf2fcaada0388ab6f1ddde1d0b35f597a1f6dbba54ca74a4f9f4418a6a4350fce, 0xc3e250a720df109fdd4361f88ef3fd608187d58f9452c4936abbec289f6911d8),
  (0xb5aa848e11fe08a17b35ddbe7e163575590ad801610b74523eb4718c4a8e395d, 0xf36899b359d9907eb7f5b261a1138307b8e60b218aa5bf29b2103215237b4c20),
  (0x4330832259cac9924fa8b8b15b66ef0ccdc5b6849e283bd91c88f71b05255176, 0x84ca8371433471ec81dd638bb925d26b917e8b4c71fcab800f6da81b58cc869b),
  (0x7636a5eb8f27d32543988c64db3c23f683e594a9bae578929e28e1bc49ee08c5, 0xc7c399fc50ab20ff9ad83b4490018e58ff8b137ae1c8648343889c9ac9104fbe),
  (0x3c8a2de28e0685c0f345e207d2b06dcc498957c88ed9b874b154a29b5d905e30, 0x3fad5a9da18510de1559fc13a3229c21364be51c1173f5df724f3a45cb0a608f),
  (0x0e809d5999cfd3601966162dae7542d8f95626dc7d1f912d83df005e07fe2d10, 0x4ff18417fd1fe957491132ec3ae10f0df4df76384ee069f069859a6143cb0dbd),
  (0x25b5b863079d3bc0bc93a3d54430738f4591b1cb2520c5b72e17358d0140fbc8, 0x36971161dbd494f6b02d20da92288eb114df4567e9b20ec6c2013597b6270fc4),
  (0x5bf35b803a842d0c76337585d0f1ac3f1dd30890dc4fb394b65bfacd68eedd84, 0x420eb37f2052cf36e5773676df3263e631960f830164dd41c08157cf48ddb9ee),
  (0xb6da70b9fff83f7185ed2551c470b3523e09a2e342acec1570c74fce2dd2dede, 0x4abeb0a1420553d40d9527eddddcd1e53a63f98184c25432740ea9f3f24a0d64),
  (0xb6fcf9f4b48d53e957167756b04e51046730050097f48a04bfdc8d145b830c59, 0xc2977e3e84f70df3b12abf3d389d283d50fb27de762613df270d9a0074573d04),
  (0x7276c567edaec0ecd623facbf769a171cfc41927874a722b7dec1bddeff6711e, 0x00ff4adb5362c3aa9cd53988c2827fdc207c6ec72e603650a9a5c2a4bfd5e0b6),
  (0x366d69f10005c2d2281bdbd7d585a80b28c944c35a779be58efe4750779e4bd0, 0x14c2cbf64457f4bd4f372c52a6904bee17d245fd4d87d9a290d35639b3f647dc),
  (0x3c47f017d5a54fb9347418c386d2a2a34203323af856f0bea68b879c72577ef6, 0x9b3a829f662558bb9a0fd41237ea0696b634a2d1812d268ec2ce11fe5decbd74),
  (0x41ae1bfd6961bc874ebe85ce51ff7bd762d481c2cde23efc7195182418d43d29, 0xe5e3ec577459aff6e7e48ad1de6856442d3fe59afae448c015d56fc86b4294c1),
  (0x5705b35f37c1b1cf38473e3e4d0beba64b7e28b800f261ff8d647dbf8e99590a, 0x4264e8e33863dcafec1fb8ead75edeb782a522e00ed52b9f64525e88c94bf5bf),
  (0x70ddbf17f5fae99e5533dc9d6161f0ada8f0de06538ca25474821df26ab5e371, 0xed1cd53e18df0351f6ce162ab96599fde49bf9d56fde55a1ccec56498982bc41),
  (0x924d208ff41d846ac61993bc57df84e63d0e637cecd1b1c959d064ed56fa9ec9, 0x2da44ee1e6797c6fa2614fdcba28946d7fbc2d4e6cd37efcb31f03e15458fd50),
  (0x982cffb16e7efe2c7efbd97c5a86276be4019982c3f5b6106f58c52695698be7, 0x3c9475d3ac8804bc6656f6cd19c7a5cecdc652e61cdc3be0e6f2f34d942d8290),
  (0xe90f9ef9034f8ece314794fa840f8b419d4eb39c0cb09d656bca2c2e0dfb0b76, 0xe914d57c3589a51f48fbafe4519c379b160f7b41129a5191196f3013746124fa),
  (0x1334705afc1a4a77cf9c6a939da216861af0f9f969b6aac8c3abd46e68990699, 0x67585c99bed4cb89ef77b2d83c913dd9c2ef71b3588cbc51c3ba862783e0b44d),
  (0xaf4cba8bae7da4c0fd37e5a0538346bed32c2bb9f1fc6913005bb28f723c409b, 0x0cd31ade2498a954154582cdbaec0b01a5b1c8a31f5f14037eee9202d29c0750),
  (0xff5adcd2565d19cb6035dda149de086470ac7f13fce7cbaca509732645fff90a, 0x5b0feda49caf29d05a5b1705095f1ce25c0e47d97660fe31a48a0a93f7dbd74b),
  (0xdda8f0d99fb51488a7e33692221f4f6c8bae498fc2ab759e7caab09db747e966, 0xbd0c3e301a907f215db832d4ca756302cdd29dbd98e48e2e8d74ed8e7acbc6b4),
  (0xed4ef1819418742fc9042907a21b137a49693e87b3b38f9c73acf390addcb804, 0x2bcf567a1c128a09259911cf6fbebde9061d1900c0d28aea2226697716f12c98),
  (0xd606f0a8eb8c672337cece10b1b14da97eb720c839de64dbe600d26f8b4142bc, 0xf9704e5818ba8746e09147ae105d7c4fcfc13b38275226538af12a2904dbf074),
  (0xb20b73ba8aa19e1bf0bbe38148407f9f56ab04f0f1cb3b01c89435ca92544b2b, 0x0d057447473f16473dc07ad15fa4a764655f190c777851f8b1f0638f87c298ad),
  (0x8bb20c9e5e86335902648e803e52f0aafc54b6e3891cad0ad4c56bebfb8334bf, 0x877a1b3c4b76c18c262b8f2d3c732e13acb66ee6a341093a0f008b9ba85087a4),
  (0x10644b22022423aa77b2ba7212438706a21f7d9989140b4187e0007fd7f1a0bd, 0x85621afad9de132c1f7344898d75facaa8bab4e3776342070926d604b70510a6),
  (0xe2e63d7a305575786291207c15a5975b30329a6ef4f0bfd2911c45eac2a72ba9, 0x7f5a46b931aa9c67df48fc6e149b74a46e4792e2870f72898d99c286bb53c7ee),
  (0x6cf3f124c2561ce938210bb985459a40011e83097fa5f87f29136babea523c07, 0xcb810e0a88f52c350ba1e6f57baa52d9abd795568ef032f3a671c88f38a544d4),
  (0xe369ed43e5fb0db5a0815771f2080a188a8f5a3af1593db8cb07b54f0ed44e83, 0xf0b507b7fd87aacb9da52323d437f4cd9667b793e66d10ba06397bb5db493a0c),
  (0xe919e42db74d57faea3e739d5f11fe5b83866dcf1e94994beea69b91e608720e, 0x978ecf2b349455716342f2ed5c0773f4d233af46055c52db52362d87349f6b8f),
  (0xf770d719586213c7c28217e255c8570c8a7d307c2ad4b6bd9eb8e0d6f367f165, 0xd7dcb66557c171502ba1f593e4e995cc0f6ed9ffd701911455c08c378542024d),
  (0xdd9578665e058c3bc5408bd571e7bbc3fdbb8eb6504c9b720ec2112193c16695, 0xec2e1caf890fd6567371a4526b5f617d9a669b3754f8d708f7dc74953c3c7263),
  (0x816e069dddfc9fcc4fb9a638d07f217a5045e9200fa2a1e3df269b57345e19f7, 0x6cc34a77fc665ed2ec46d6c92db2e3625782c369bd8ab67cf91b98b85db08b06),
  (0xfc0679f5e7505c4d59b669df2e7a4353e380c2e04707f47b74363c3a13d26058, 0xb3cb93ef04a6fee5693764e8286fbf9f1ccd98c440c32d52b5cc13244d67149b),
  (0xe7f24010e6cd6d79249eef7b046140a6a3ce76171b05ce2a8364ab80fc4ea6f6, 0x54cc4751d3f1f7ee817e799fb61bf9c5218d831f1ae10ed93cdb821c494bd8ed),
  (0xac8b1c79804a1a7dbe4d19962325706ce90d4d2765d3422c11d2b97ab0a3fe0c, 0x1bf3cfeb3565b45e4519e99c58dd6f4ac8ed7a4595be8a879827318c8c7d7ee6),
  (0xcb816b8157f32506bd2a7d30d55a7d7515d0e7e0a4ef666306b374ae81df17f2, 0x4aaee6cae3cb87d55eb7103490469948dc307be5a92fa64e5d2b194cd7814c9c),
  (0xd5391e26e816a2301e90a681444a04b125a946fd7f97ab9785c8ee4db15a7866, 0x7d9ebd029b9de4c11830d5fe52cc17e4e794e7c33cffb97063789a3eb708bffe),
  (0x823b66958504b9a4309bc8ea32ceb42ace687626a0bb95b334af5e01ef596672, 0x9414451611f3594184c63936f19b468714031b28cfcbe9239a44465b63cb55cb),
  (0x56829737dace78537a218cf61c7ac16f832cf83d7556f7895cbcd5ea52108027, 0xb4f9e0b2deb11dd6fc3a249a4314346df038aae14ceb3143156da693dde17c5c),
  (0xddb6a542ab5c8a6bd7f3511c26226dde0a16a3722abf997086da5d53fd0189ea, 0x410e624498bfe41bd082f704754eda9a0c4e6429f70bb21c036bfd515db40fef),
  (0xea3248a6e16085d266e722b6917407feafebdf9fc3f799dc9f7b7ada04cc6a31, 0xc1bfbbd8a69bd8f2cb6398828840ae040ed512f686cb73d3e612ca5b8fa12e3b),
  (0x7aca98db2c80e1c5de98d5e782e71cd2cf60d43ae8f522cb9df2d5ffa1b9e062, 0x46cdbd954b8487a6fc7314935e199cbabb0e2db07f37d6e5a81297cedb8f47f1),
  (0x1d2ac6399e3635b9d74a25cae7849b567135931f60cefd1f600975a41fe2059d, 0xd75c9100f757581f5504c4ee678df7ffeec776dde53e83687eb6a44e555c7aa4),
  (0x7c7825380a7bfa5ad7d18836790cfc9d614d0b45ec07dea9a2db03fab2496590, 0xe4c9d1a34ae8af6ecd882c69d98cd2518f85745d17445ef94058d92a5ebfee9a),
  (0x642710820624ea4dc7cb764122518d902431ac7ce8febd818a2bb4de431c2333, 0xc1c28dca2d40b6e95a3a2f05a5bb9a8c76767f0d282cb74d26d366dbbf7a805e),
  (0x0302593dec93c7fc80d11f7167204771e19b27a156d7dd2d390414e611beebdf, 0xe9530dda6912a4b85eb7675a196da09b4d7f3886e0589e500fafcd9a4e116585),
  (0x4d909c2ff83c2b75ccbda3c19b4af55dad78f2264d021164a7bc34ff9c9b601f, 0x283e36e76cc9779e8f12821c7efd02dc31dbf12df18dcb1572cfc1b913e56ce2),
  (0x65e9847f542bd394b62d3bc6bcb67d452f3820fdbecdb182c3b61134e65916f1, 0x6eb8f9f675c79b060dcd20c4a0ab32e94a08c534a3c746b9bb02658391c27d3e),
  (0x3f61e603724d4fade928e85573d8eb607285c8f25b844406ceb84f026447888d, 0x5f7326aab4c3342c73726a9fc0ba1bf1b6cb66a09f6d1ccb4d8b8cf2d18b083e),
  (0xf8fec7c61a41b747c0025f2b69322a8800e79b8468f32667bf27d2629f97bc5e, 0x6cf13b2363246f1629eaddbed0f53d5a148b411f452ec24b647dd2543315c3f3),
  (0xca42245f762b16d2a3bba75793a35f3598022a4efa2e4079af99d4b2dce65c57, 0xb146ea2416c1427ebfce7993c334f1874d07cea70c641c167d82e0cc3ef53785),
  (0x298b07e2b1feb608bc0b1e55791c9ddad0fc4611109cf6736db6adb3ec277fac, 0x8b9fdafcc309a44bd6d8cec2ebd4489d363ff6cbc23beeb31f9f57a658feb0e5),
  (0x68762be05fd07881617adf15fca495f17b75e2d93e69a2ae22b20328c2784373, 0x0712f1776127fef8ebd6255da29beb9e808a34d2027d24647f1c027549d61fd2),
  (0x45feba4b0f61b1c24c83ca311ed6180ad381d8cb3ce4d7b71926151b398e89c1, 0x1a5bcca5a363d3098611f8081cd244c279978d4279e234b1cf0e15f08bb47836),
  (0x9eebd617609eaa5c9f975487933ee88f3318a3856de4420839a1dd484b109f57, 0xc55a3181eb2ee37e18faef93e089fe9ec58d108e4447b387cab467c23f1365b6),
  (0xc180e1279b1fa5f24214fb9bd4be05f0c5cce7c9244dab40d5cfbadaf47066ef, 0xa297ec23740ba9d9e20ba627f7481febd78e1fafa3bb14ab195599b2929e701b),
  (0x4b04cb38fdb5c14766b99d71bbecab7c8a6c26c47ee6014739d52cb67de8cf80, 0x8dfd93966ddc6902aefcc5ea927ab76655e49483a751104c7e84c84e729902d7),
  (0x73abb3cac3f4de11e9601cc9d7cdf52c7f3ea00d11b0e6f58713dd5909d7c66a, 0x515fdbe572d20c96d2d42a54c807f308f63a35965815a3e8c27c58493a357095),
  (0x44d50d610b08f03a4b4c6a62b6e9727806857f873e6c707b4cc776e1203ff3f1, 0xaf6ea770845fea3621dc6da9f9a574f3c76fe2aba0e5567e2a58ed75b6299821),
  (0x54ecb5c47719d2f12c19dca1f6b1b8df950b3bbef7873e07c60618c53fee5caa, 0xc3c50c96074df70ca374de2803ecedd5f327c57388dbb0fed778636509a25b40),
  (0x96feeffc7d87dbd0e552687289f245966a79fbc888df69ec6a803c99a43828d1, 0x8dfaedb042ff976c2ee697b7a4e656f84d3eccb55cdf315891562d8c5d2599f8),
  (0xf07083cdba6b03bbf9542e4263103fc5422c1165598d83f83412693847d30253, 0xa2a3ce5c6ea91b4d0b2e04bfdc234bb993e7dac0c8b99ccf5328d7704d63f804),
  (0x04b5f20be247cabc425b6a684a38ed99553acb77d806ba5da88dd94013574363, 0x56281202546334ba3b4940b359b5e1e6a6289b733a548a04c97ceeba6b562970),
  (0xe171498670eb64d34225f995b5ddc4b2dab6dd4932499855f25b33b0cd7385d4, 0xca5d2b66c83857543e9c927a921995f56a9b55c95b7f1d02b6d8b9bb08502b9c),
  (0x11927af88b71244bea5d0ec858d7e20f7ca82d57c52bcc874d32e8283ad18fdb, 0x85975403ca21e1163b640fc7cc87ccc745e4674d13e89da96a5de466b4f6e453),
  (0xbadf4a5badd3ffd6f8a2c4182bfef0c2b20038c0d775d10c774fa47784a6e146, 0xd7fced194d58351161b87bf6ac93e326c080afbfbc6f67901dcaa451eed14d92),
  (0xfe3967de24cc111ab7b45d854a8093638eccff76253dac0520cb85a865fbf0c6, 0xe743dbfbad3899312b69f5e580ddf18703e90bc821cd0bc0fe375112aad19af1),
  (0x017f7e374e0b19bfceca42af1fdc5cf93607690f42c54e46a22771d0e1c1f8d8, 0xfff487f0b4a1101ce9d16c4c459a03692e349a5897cd27ef9d47af214ff4d271),
  (0x83b7ed5fbfee865ffcb0c7ec4eed43d950af95623ca7a642be6dc6b1de9a6abc, 0xf25e1a06c8b3660198415dc3b67518066e06f9f07c55f442a521d51a15f5d8b5),
  (0xd452d55bdd9836f66a417f054f1654252d4e5ce6903bdf24e3a8073f8e4e0839, 0x34ce64dea3e6278584e936fe0f697bc2dfe3948867c2827975da3cc840be9150),
  (0x7c86a338740869a7ad76b79488f046685765394b7df8b27a46948fd31ce53654, 0xf60ed93703b9005366dd09e814fca8fd6363a1a090bf2e962101177ea6d43606),
  (0x4ec3e9c9eab49f9d5df39db290dccbbb58f4bd12350d9ff08b1f6bd39b65d2e6, 0xadc97ed93e3ddad59d9043096151dcbb32306a0e2567f9803e43347fd16d903a),
  (0x5486aff2b28ef901ce40ad7935ef097362231f4945bfeac07996d7f245407656, 0x3d25d1b159f689cfcd334191de895b4256936d097b3b40adf522a3319aaa4480),
  (0xd74e2adcaf9725d14daf11d12be5b43f735388330e73afd74f10ce6f9e95295b, 0x971f5c6921d076db64d608f9d4e5d1c307521ec3606dcad2c2b72758db5328d6),
  (0xdde195491e7bc952aaa1d28ce53ef72c7fcbd2c5b61c55837cdf9aecd8f25d35, 0xd2667793ac28af386d161aec67d3c6d5f1d5754fa4e4b637c5241aaca52fe79d),
  (0x617dc92bc852447e065c655a4208d62e8254e40558beb16caded4ff15dee5332, 0xb94539d2dc7a44e111f62275b119248b0a9822fe8223dd7cff24b83855a4f729),
  (0x3c67b64eb9c6e8060aafd57da4d522f4f15dc6846f6c88330a14d18b471ee679, 0xeaf4ab370021c2556c265f9ad33775456636c9285c0ee47b11bff19db2f0a4a9),
  (0x7cfdc50ccbf8726517c18b9175248a57591d86c60d5c65ca973fba89ac6f369a, 0x44a20b5388d0a319d2a769aa2690b425b16c3827c391064c436b3b297267c5a9),
  (0x5daf23e7dd915a0fe8c6e060b45d2319c04093b235f1e78a1d66c3c817d5bde3, 0xb143ea7a787f062e9848bbf7686f8187802f34df4f352215262a7fd9223b4844),
  (0x33f49c5963076f9214428757d3df9b46178c8a231af7303cec1e41f6f2fbc652, 0x433517bad5a471176b9ed708f926f2f1361dd641b0cf2dd0b1a8319f48864667),
  (0xf0ca792d85a6e1a3bc0802c7fe3f735e53b6700d4eea68d15c25d56531ff65bf, 0x61abd3522b0e779b627e4ac9245e6c1845f278ae833aa7b68a0db676ad6fefdd),
  (0xd78d6b7cac1e388f64587b7efdf325203e7cc43b7f8fb7ee6864e40d12765798, 0x2057745a00b11c3f78b5b7773886de810baad6591d6a6d8cb53ddfd20c8faa48),
  (0xc0c1d8e6115d238cbf5711c6585906c9888484ced905665c7aa2178046402638, 0xab13363b8aff2627a8a0cc3e9db367175428bf60498bf444372e016312d44428),
  (0x71077019f3291e3aca09430afad4c1dc1878b1cb1b90183beca35d364331e7e2, 0xcb7769ef9b21ce25d8f583e2e2441bdb95daefaad367253b5e5223031e0d253a),
  (0xe7d51d68e95ade57522d9fd02bd8ebd878049b247d1195f057195fa695f59992, 0x314851235da9420060364a73aec3be60dbf8f9a871893678fdfda9b9f6516ef5),
  (0x12059c7be5587a85eb74392b6df49b544b3eccaf14ce72d0c9242b46a8b691e4, 0x5d9b4c351dfc8cefa2c6507768c9a5b8bccade123a1bb94e1019e335ca858faa),
  (0x4b01d5d49e1837ef3887078a8a50f7b08ce30732313ad8ab525bcad5bd816cfe, 0xd18ca9a5c707b06cadee4093f46345351614fd5301c907fc8d1ee7173e4f7620),
  (0xa43b7bf97828c39985e2ba07115ca16ba9c50db1b9dfc787b7b43578c6f2fb81, 0xfe7cb6487e5c38e1644e433d5eb270eeaea19bd9208963e5dc2883ed4f363ca6),
  (0x914f66ada9a8425772acd05d3f1d901626feb1f0a15e60af22657d4b1c71cd40, 0x721187e6695ab7e5ba35ebd9dfe0f2ec401faf2dfcdc61c75e1206cb1e85e199),
  (0x23117cdc024c16029c5cb35f73cd738ee1310757232d2205e06c71e27137cc34, 0x2fd2c8a85ec7f1ed812b71567b087f7bb3a520c2cffb4b5d9ebb995aea92692a),
  (0xe13a9bf43a7eac8866e4d78ec1e628f6d46b17910dcfed59c98506675e790de4, 0xb5bc2cfeafa2469048549582cb72bda9134b3a148d5b8236398dbd4a6be257bd),
  (0xffb07c1ee370bf555e0a47e3f6e6223f9511aa78964767c9bd216bc839745058, 0x2c0a53b41caefe3666240883f13a144ce65e80694222163948c2dcf95b85147b),
  (0x60e26a8b0fb7ee82aca5a905571591426bfda1e7a5626bb108696eddddb86deb, 0x2d2f8066debd7a32eecd2433bb6b2839a6db2e53a885ef7292b20dc8fde0e4a2),
  (0x79704780cdad2d52bf45f4cd91425585d4c5e9730f4a0712b02faee9e270f24c, 0x8b7dbd3dbde33664c48e3f73b4f3e2e0e2d0dd436048d9118499820e8cbbddd3),
  (0xc8a493ac597fca57ef79db549210e7855cd6c389583324bdba43f53daf1e74b5, 0xb8e4bb09e0962509df6b3466983aed6024aeb5307ce14c8c14d3ca1beff0e37c),
  (0x861f95e728ff8ce8a7b1f7ef21966f08aed2a81648c838e288763cc3ff04edfa, 0x3271490331bc22f84104c82e5ef2677b71307903cc0067aa639a9403bbb2797e),
  (0xd99508a773e98b3eb16dc3a039d9205ffb94fa90dc053d77bcb1741b5509c64c, 0x9a464c5a4dbe1d641fa5c9792eecc1b987ec84833f800d60b2a66552fa0fc80d),
  (0x2b40b7a8d9f46d2641578f122beceac441f48df0a0e2de93398c190c94583e77, 0xc60be8be6d00fb0c41fa6c7716bc5f5c35e4a724b387282c8469056c09157857),
  (0xa59a88ffb710de32b0eb39e15f5b157868a727357d6963b5c072a6c43250f3c8, 0xe2c1ee87ddd8c33489ddcc3fad3a3cb38c504f77ed7c3773c701531c2ca5cc47),
  (0x39a926e4250936facb6ae6821c14637dca8c3ab95c158cc35e8873f06129a2b3, 0xf04ea69ac070e9919bda5c574ef9777003f15242444a80ba8c67429ba492b99b),
  (0x6422b620b352661fd58bd8160d25bfa65c8455dfa3ad4b0939f30f2b05e53b6b, 0x32e639c9d62f7878d26ff8801a95d4c91fca0036d795e2267f3d3bdc7be2bd41),
  (0x80df0f37f166f34e748682b55d5eb3d69390897f6d6aa3bea14a0dec640c5f06, 0x2aac884507db437a8053ee1b40e34a3db346983301f8247c3935447af5b5e393),
  (0x7050e1cf9f992c8fdfac805f7e91d7be680a764c8ce4e075bfd370d42d8d0df9, 0xcaa8e53072fdc3a2ce922e19c3847499056cc3bc900878394096e4ea28cff43c),
  (0x8b3216967c4b72d1f34327fada7d8d4b5441cd5d7b477486c94d5f4476a814d8, 0xca2f3befba941087b7ee1e6d93d6cc9cde185e8bf0bbdad4b89bbb99e57d6a32),
  (0x496443f679fc8cc74cf0f74b6661b97ce3c5c59b394c7bae17efcd79d92f4572, 0x95bf2e29376ac592102454b9ea89b4bf74c35c17147cd3193d81bc81d831dccc),
  (0xab375dcddb3252ced0519a4dd117db04be3bae5a3a360275b0a6c7333ab67d49, 0x66582061d4433bdd3483bae5eccd347b9a13b4e7684bbad1296ccbf095ecaa20),
  (0xfd4c4f2cd43391b64b76ee545db7e1c97bf19f921bf807231daea4bcaf8452c8, 0xb277802f2195b8710e4211bd5a15fd45792be4b9374d676488b327f974a79b0c),
  (0x3ccef8561823845eb189711c0c8bd83c9ee1c2fb90e34e2de33aab790e1161d3, 0x3ebadf5e13507099ba582f919f4f228261a9eb651d36bbaf2125a309cb85f389),
  (0xfd9ea40058ca7ff98882301e48a50de82723b01e51917214be136db8706c7887, 0x98beac408b6674dbebc30b770b0300f51465893a074b0abeb8b4ef247ee89c64),
  (0xb33a1fb1dc50610856dd4be8259422b2705c7e7ef5c2338152e8ff5e80858d49, 0x1b156d3c9ea4b7895a156e476cd168ab652896cff258eb34accf6d8d87b4b194),
  (0xf802d75ea40b82f8bf03d60c639affceaa968d36240afc6a2ccf0c7ab0396a11, 0x8d4c778da94c50e6194d957313877f5b5cd8762c32767a10fd657786b8a796dd),
  (0x2a4260e9148ddadf2470ff5b6563018ec0b2049fd954d8c00d2c236b6d7c64a3, 0xbfc54e064f9c6c1fe374bbc347c0a89bbeef24b4913687db9e8742d122d3d67f),
  (0xacb1065db028a6a04900d53e38f0cb0723d379d5fb6a6d86b5eed7acf08b650f, 0x731520409d7e01735aebcaa139dbc2ae3a25f4d1b17b8ff6435e486de0547cbc),
  (0xcc1746d91b2b5a86385306b27ebb25693ae8733501fb918e1e1a6bcf2d21d290, 0x0f15929da16b1a7bc64898ccf2fd7ea69333ce008d65530549aa82484879b9f7),
  (0x568f2664f5d7e2727e626727634a444b650ff947f5cd27ed2f007bd3021fbbc2, 0xade3a7407ad33bdbac8aeff5e44d9e958cdc792fe4b44ac028336bb99351849a),
  (0x7e7b2c2bca6aedd049c8bdcce48b2884b7c33d8abce36c37608ada413bf9ef1a, 0x39fd44b0c8020323d2465a979cc8efab9a9511d028f4a31e97aced3a6bccea01),
  (0xadd16ae5aa0b7e2a67db37903795159f0891e4f275adf5942c649385209c4e05, 0xe94ec4353594ce5909151ad7de7929ddb2922ea92c2ba5df3da52fd13ad3d14f),
  (0x418fc08872ca4c111b9cb0c8a8c08236055f3b4fb8d96bf9e2cb07148a984cd5, 0x0c333e7454e96b005355da57562bebac915e03861eef5158c7d31f8da77709e4),
  (0xfbc0abc7639abf11633a2aad2da7ef24d558a0850d6ed05db283e2c2e89a7e24, 0x042f32d7944af019361a3d2da42bf9ffe5844a675bb7a9c2b7694202ab652772),
  (0xdce8f58532d2001e2e4d40a8e280a8b8694514e496234290c53ded083f348c7c, 0x3d6d2845e422031245899b78d11b81f0ef737c655e185ef90f7adab35e35cf3e),
  (0xc606f00de87fba9d2a0324299ef5ebae90e1d46148bb8e352eb34577836d59cb, 0xff2644210a07a8fc4dfc4d022fee34ba748990c7de7e0f8025326a726739ff01),
  (0x2826b5192be2af170e2215d8458c61d97fbc630574ae1f8fc90bd7d234f81f4b, 0x4a49d4aa5e34903b4412942f783e4f964588e0b52ca4cdc622ebd0889efb63ce),
  (0x34b7ffa2425f0edf0477e5e7bafb0f14a6bdb86fa80bdc55581d35bc676490e3, 0x282907446d13dbb5eed0392136e1de736a48f0c74627e562544fd4c9687c118b),
  (0x6210f6ef797aee7d8fca6df3b39a9c0a8ff02351cefe190762a5930141e88290, 0xd5e547e8025611a474db46f2d40222bc7b8474b8a8534e4fdf574f642a2bbfff),
  (0x709525118ca5ad8f2851358f348b82b3d4357e9ba463d03c1507d4c39aab76bb, 0x9e024243384455aa28cdebc00812e72cc1fe61d9d597091ea37393b91dc1dda5),
  (0x495a1de6ba3d3c4ed8779017007aa229c8370366cd126f7e384b97691226bebc, 0xe9d4b9a6b47087929412eb05a1c9ac0abb10effd7ea4b1bd514a6cc384724c42),
  (0xefd8623a87117fb3c0060ecc7cd5f9cf094eaaeb06e42b2d2c4e6fb15b79d5dd, 0x6eab87af481e81273e94fe6c1b5677fd36fd0cdc34d4677ea498afe00d268d66),
  (0xbc35646483836e0b15e4c3b9caadf49abc9a3a681d36a6be976d9694aa232256, 0xeae37d288512c0cde07de7796c2253674f690065e2b057d04f3e3bb5dd56a612),
  (0xc1e2ce127da65e5b3db29485e35aa59fe6516a98cf5616d00daed3c4c327826b, 0xc262b517ec32f74f866a44b0a8cd0410d908644f10ae309431693a552a5f4b7c),
  (0x9541443b2d50dcf005c8900e1447b0118bdd5ed19663b442ed7f13fc3ea27319, 0xbf26829d0751ab4d2d918b00713d507611887a28c05e40f418318d4e9d1c814d),
  (0x1ec649192c3f6dae4ae27f755b19bdc8cea73e6cc47de85916bdb74a9c8a55b2, 0x1c50745142c1ead35447d0c0d0dba3303d59042ea1895988d12eb4c2cb61bc73),
  (0x62f5f8770bd1e10a55fb3f81f3acec0874cc49f0bb4fd2228581f0f6b54425a1, 0xca08b9c921166ac2fd4e96441ab966e7550eb8d5476b03b64277a563797d8034),
  (0xd7391020ccd65062cfe3bd56a5d8d0e107160ad45671c90da14fc64cf2093b35, 0x80ce74e7a91c16016edcf2deebe39c3cba73e25e72014cf8ebea13306e37efab),
  (0x2cb4f643fdd97f8e954b50c4fe36284968f9e391809fe38debde71244aba3080, 0x1eb2903b44ddf70178080aabbe73fa15d5c99dff9376f8ec64dff673f9098138),
  (0x242d6f82ec20b25a0d84ae75a5025b9108ba8763341a10963dfa269295b27009, 0xf75c4c4355a0b3a349aaf8fb6eda122c52245550b36dd2cb7e74043c0eb01fe3),
  (0x3793e8b681b5abb709055555d293b9d91848d3378816c607bf1f55fab9e4d4ae, 0x378d67516c8c5b1bfb4943ace25f656d05dafa02e94c7e0aada515f018b79b53),
  (0x142312f345f75cd56914a44abc1de78549ab9cf4c0dcacb6a47bb9dcbb6d4aef, 0xd6773c718ec3d678db597aabcb00fcdd03d4a811ba5fd1bc7e43060393e6fc41),
  (0x6c79033cee5f867eed0d65267e0ff7f07c70a57dcb7e92a70b3cbef62b16262a, 0x79abc06641546ace735ef9da84bb678a0be27870dc7d139ffaaa24bd56b798cb),
  (0x621f6efec65e5b2deadbc972e62c857fb6f227bcee13bbfe120d9bf619d97a01, 0xf13febe9b35042e5b65af6ff60ddff14c3e94dd9389770cd219c6e911fbc557d),
  (0x550874bbc62b49bdbaed8dc8bed27eb61ea36a5f8f8e7b6e63ae65716f18812e, 0x424a33032ab38cb45d150db2b1ecec409f31d7142084d864b192505f143768f8),
  (0x8e7e603c1f2e0d76eefda517c34a382164da2337ee753d852bf659ccbfcf0c4e, 0xe7436eeb4cc8c3025ad1a3e5cc1702edd7265aa6074809e3cf55a41d87539dea),
  (0xa479390841ba6ad8d0d06b62de5b431e520b1dea9af83180ddd3d461b8f0ce1b, 0x548e0165baadec8bb7a8299ed9a335c625070f9843cdbd43db3b39341ec8f438),
  (0x56f53a381ff0a00d22e4332b4f6b34613451889a9e7b705a62baa5dce81801b8, 0x7e638d6acf05ad4a76f2dd4fbe073561c58d92ce2058299221c75665b089761d),
  (0x86c7b120f70854a695a099e486f1a5051d45d9cbb90259a1501f1cf68fdb5d88, 0x4848ec29a184da36021622c34b895b22f74102f85e3de11989e4fb481e27e3b2),
  (0x67e4c604445591c8e29154ba500d76b3bed936ce7cf4d47c6434b6900ab462b0, 0xcce75cdf111c1ff1ec81be031b7a43062758ac20cddb3f4fbbeccf32044123a2),
  (0x57a446ca2a149dc1ac8ea76facbe47381c22200342d4b8493e5b7ee565ff9f17, 0x5d6d7490af297c3d2cebd8a5ca84de018e9de1ef31806451e51657a3ba915a47),
  (0x47e40b9d4ee29dfb4d98a1ecf9d20de406d7b269660925d6ea0af467576c2124, 0xee2288fe379321ac010f6d37907cfdd0df6f72d52a1c0bb01de3b38bb28d45d1),
  (0x2179903815966e91079f67538a7745250c57d0cc5047085353b852d86bf6bb9b, 0xcfd4cbf393bb58531da8449367f5e7e0de7422402d093835724d3e068c58221a),
  (0x90520efdf54df0d6e06a1bb4567855257169aa44d2dc185144bc799a312dde9c, 0x8f764278789bf8ac7342bbe57859a37bbbf9c3d2523f9f45ceca9e87eb0d15dd),
  (0xff6138c90ca7b0ab63609b45509e139be7a66fb8eb713a7704a6583e56426c7e, 0x7fc8f888397823f3fa8b5a37e168ee0fe50aa4b31dc1f2cc284a47eec777e163),
  (0xfc93d1f857118b76e3c4a22a6b5f7ce02e36e61279dc38769b13f424c5ad89ab, 0x3e04c36c5a01ea468805be6472c5f8c6358062efc865d2eaeb7e1857364101f4),
  (0xc86ed7f940a1f5e4a24b90254b6568e722b09683c01846ca4b13ad2317b4c26e, 0xfc3e37d911eb72c3d13ab65295e4ddba073115202d2be4e5796c2d7c07ec2935),
  (0xca74904812cc2283bb15f7f24df41fe90e4be494a4309acf506b2f887cb2a747, 0x8a0b32ce1e12e1cf17438cf974ce9c658aed6e550fde9740430d2aa5025baf87),
  (0x61df35fd8d779d81739f9d1116f474a28a3ed50b6a6be1f2f9886da26070e375, 0x897c03c5f147eb647f109e9a6c403167e7e94e9c280249d02dd5cf8bcf028ff9),
  (0xdff77315bc32646cd85f55f3159eb8d69ed6cc027cd51e9b3d67739cd14a5727, 0xb5682dad124c5492b6b57546fa50b8ae7568502c6734221ba2514eb4d351eb77),
  (0x708500455a33d65917d0bd32f3f37c30763055f417a8865bfcd57d519c597037, 0xe172543b7d25606588e2b1ebeb1cfe5ae3019796ee85e5760dc27e7bdc1ad646),
  (0xb0891f4bdfbd24227a9d7966e272d6a68feb80a4aa1ab3ab06bf5256f66769cf, 0xb7e178e1945a57c3219878e504e09f3d0097dc3192018c97d8ad27c87a49ee8d),
  (0x775c021cb64e05c943aab67655238f5b020a3d80f850ec4da400f51b8082de61, 0xb5b6cb761d82f33c57208e096c08d5e884fefb85be6b8a0b3b65834a35f88cd8),
  (0x8cdff9ccf203b85a86c36c33f35fb2842223d9a591729e5d41e7e20e1ff82ce8, 0xb8e3147c7f716a9344fe6c5e62195dddda13911acf14539df81b4604b2953ec9),
  (0x5155b20c5bf6b99ef0c0d6e9c28f2b73311e8d3b2666404095d89e4c0babe796, 0xcc1335cb34abbf224ce37b8449891f5d27d3366f1def8dcc2f6c3bf106b8674f),
  (0xad938985dfbde4e5daff448711cb09954f81f313efcd95098ac7250c4d935810, 0xde60106f650dc8c83dcf13bafeeea74f277da580f9f0d09c0c5b8c04b4ff9d83),
  (0x3964f403def5c4e98d9d93fb9a9de559a136e979373932196af6f09f0ca0a177, 0xbd5188f7991b1af39d1f015295efac7aed838d70b924fff1a9ca2d12c78213a5),
  (0xd207a51ca87ac1fe53b69f4c63ecaaa962f8e6f696a5fcfa13ca008ab7d80d18, 0x07e56d5a65251b765ea5b21d45b3921e571f6bce6866e6b2677307741cec8a1c),
  (0xbfb2bdd5de8fc9913129dc32f6440c961ccc344d05f08d460ed1bd4a4694d4f9, 0x063bdc0646fae247a6d885962f1dca8fcc982a265011e5a18285fe3e76c6049c),
  (0xbc9e129db323ae64b3524f2371b674078f9c0b516350c73a81414bea553b0b9a, 0xf71c986fe5b93c1bf458ab1e6611014be5a242d568f6a3cc5ac695aee879f0e8),
  (0xf32fb1b7ce8dd618d8934511f98dfd895d3096ff6e2b80ca868be36cdc6cacd5, 0xb8d481388d46cdb53fae08b96f8a8551b681b22b9f560b17b604f3afb46fa4c9),
  (0xaff23b2ad3902ec6fc9fb627161a4533a1717db608b48d65c0c67a34d0768307, 0x46db03a02297deb9e3897feea26c4bae2fa314295aa3ddbe3b8bac5036d0bda0),
  (0xffaa8093702d7606d756d76a370e9f5fe7b460de2881f049e925e8906dd0e892, 0xadbb25cb17f590bcbd5286887805909335f65c54c922add74fd9b1a38ed9d277),
  (0x7b467402a1112128ae94d77fbeb946bf8f75dbcd12c38b8e313879d030fcc9c6, 0x0c4945baf788b2dcbe182cc75d27c0f9ddc93a1244c0faa95c0a8c8fc22c47d3),
  (0x18e19d9ba680e967338ac85050897435a201aaa77fbbf2e8080ae9186440eacd, 0x003e6ecb6689d02d936c0dcdb43986bfe18df71183dd8f7b66f93d0c2576542a),
  (0x9718b626808eebbac89986aacdce7fc6853b838d8c32ae030d5ed2fcf4c44234, 0xbf32155852f6208b39365c4a518ff2e7916ddb59145c82ef86eb63b9d0f0563b),
  (0xf9f3e00bc78dfaa24e4e796cf5097af5b991cec1656ecb499910d270d7b10590, 0x2b45814f3ff76f176388a60205d4976fe8681d60f9ecabb61d7a161128d77cbc),
  (0x16060dd1baad432d697edc2687ad539295607dabe9cd27ff0ef56ddc6d499ad9, 0xd3f7525e2de37f6929b4973b581c4ff4acb9e6365900dc5b66a5fce59669e37b),
  (0xd2efc4238288eb6a021ecb93c627eec653501ac1d714d3df23f5d8fe27130c9c, 0x864eba11849d938ca1a92292a38b43e695f4b135dfc7501b59ef52de518e69da),
  (0x99093cfb2551d90b3413b50327bf4ead22ef79dae638a5f1089ee361163b7661, 0xafd9bd9fe4ea67729e48adf91b24c77ac969244cac93f8c6cd1f6943fe35743e),
  (0x8601a4d994e5a0338be420cb5bb5c25b039fc3a8848a7349f75674cda5f83649, 0xe0b249c167c2a50679057608bd46f97e9057d84524d2240242e3f879be116b2b),
  (0xe2d28ea6304faab761a7a23093e1bd89150530105fa07a3287e6da425710674d, 0xcee9e8edb04e1dac71d64fc4b5ce7cbaee028f706ead76d3e79370ee479accdb),
  (0x89c7c7f321ab588832e66cc93c8d42a0f8e3e8075a9ce50e88002bf131c56299, 0x02552da027206913a1ffdb98157d00cf39e7873b32e8f7fda15c33ec1b388b8e),
  (0x4eb764b8c96795d2234c2fcb857bdc11412e84867ef72e4a4f732977676f5c47, 0xf13d8dd0e3f2dfaf0ddfb865ff5640d6f243219eb0a697f60bf6279aad5b6782),
  (0xc9aa908c8ce0d1601d124d40f965e552243853cc6a15d1803efa7edfd9202484, 0xea35b06ab962dbcc99e694b47c15a28f8307d1d50684a192121bca50a43758e6),
  (0x63d022336aebfba33ebff965609edf0c92d5e797222236cc79ed95de50982a86, 0x05199b36eb06e536e519bb6cfbadbb4cff0823790843093db78b69663a298cef),
  (0xaf58c0a389ee167af0ac74b436c8924bfaf4345b4d6351546b8044af29f000ce, 0x0807e748c2d5131b31e51af4b48ce488b9e890ae12548d7aa60d3066d48e142e),
  (0x887619383a141a2dee2b3a8b99def506ee342d0ff879fd5f3c03eb3deeabc999, 0x5f9053b9afc6ccc912eb35e110ee97dc5c80396791e5920880ef7692fef68dfa),
  (0x5673ac766a03dfd6c547d79fcd42a612ad020229314572594d1efd1db3b1fde2, 0xbb12688c3697f83b46ebda3a06de73b5055ac8c76e9f5a5fd116658db16159d9),
  (0xe27028d91d28ac288b6ed11872b76d9041bc8f42908da9107c974b771763405b, 0x23272acbaf7b6951fc557b4449405ffa6ab4ef04533761887f6a52ea5d5eeccf),
  (0xae9b5e2d4fa3539323729dccf6a18aeaf3c526c4539e7cd725a065cb00568c3f, 0xc1c80c0b390f37083acb68eb1e1cb1788f047715e62dd532e7ace13d6dd1857b),
  (0x49c341bc85849adcfc004d11fea421c1a22e25f837cc7a6357605b1e71bfbc72, 0xf950aaf16701b4f0c031bce7ef439488900936ef159ed6c4dba2572ce982efe7),
  (0x2bf8e0a0340e20d4d8bbf4d86ad9c5027653c5330c2235f170186ad137858541, 0x4884372d89915b7f77730b41191adf9f36c3ff4e1e9be90a79ee0865bca8c7be),
  (0x8faae756137e7b29ad23219255ff002d4095b9d4c1c89494858d233703dd2477, 0xe3631e867fd6267d6374825d712ecab71eab889238efce9bca8d4dbd15a670e3),
  (0x28e957f4e8d6a6b870dc1d56ceb4f85ddf8b22865d62fcec744c8979fdc69b2e, 0x9e7f29345a5ae2829d91ae4f0895f383d994ec8522f941d7398fa8878c2a44b1),
  (0xdd32bd5df6b42770aa412f6e3b63d006c4d910914a1ecbcb058f83447b534cb7, 0x8a5fa56d706ba03e24339072cfeca12ceced50e65cd4171cba97291e9f99f4d8),
  (0xe88a6928e495e736d901c2b19f6dd4ea189078a164165c3684a6b50196901be8, 0xbb6b59c3338bd5399021cc544e92862af6758c7e9fdc8338d30971cb1e8eefaa),
  (0xfa56560a47cde7cab6b969664c7e077d9ec25e2c8620cfb6a9913cbcb434cca6, 0xa5c6c39fd592696de9ff842315cc87a61b57193e00fa4ca604f666b1b8022759),
  (0x35a4cc9ed9e166a5414aaa21bf5cf103c7016d435b8eed214cf6dece9cea1d68, 0x0f7290bd3f97b2e5ec6cc0642922c03af42d6976fac0a15c944b4f18f0d99f7d)
]

private def colMasks769 : List ℕ := [
  0xfd86d8ebfb0a75f92f9e2c040a54ac94b458179ccf426a9cf10c981f15def984,
  0x179abd95064a6b5b1559b6f45d6aa326ea12be1c5fa9b1e0a8857fd051fd0de3,
  0x506a521e8e43580cdd3e72083bb73ee4f3e6502ca6187dba4df3b708f015586f,
  0xa5fe595e3e05ade698f281bcb81757c5b43af93610945b46c295d6ada626934b,
  0xc0b2a9f6d08c4cd9d9f78bb4fbb06d9071d446bc1e1c42b713f6e709cadbb615,
  0x434329fba305c412c7cb79826fc449e4815eae19f54e886bb519eb66777b15aa,
  0x51a1d6794be2530dbcc38cedfdd07f03c7ce9d0d9ba31dec41537a08aaa3d984,
  0xf8a011b01a103fb8e0c7f97bf1e75770240fac5803a744dacddbfca066f59be6,
  0xf55e0d3cd27a3011167c398647a33edae3ec659cfbbeedf5d3cc9cc0ad9d7feb,
  0x1bd1317f1f7c314c565c834634240593be922dd8284ce354e925f0d95e822799,
  0x730259cd6f9d2f036f44cdf77a16f445104bde4a225f8f5b9b0cbf70b0e1b491,
  0xa38542751c1192a8e1af40b91befd5125d9f0ea3d8f60e3176f0a22b9f8cc031,
  0x071583b2b55948a6003c88cb900f45b085dabd313df263291be99305955b8e1e,
  0xc12a9ff624caa418240a0ea6ed457188a202e99bc6c8ed0e5751f9bdbb34a216,
  0xc4b202598c256cec7ac46392cfb7a2a232827d06d2dd468d0e6a2a8a90755cee,
  0x8dc6132db91c76501baad8f75dd1424a7e80c43df4ef7a1b0c993437097b1f65,
  0x761bccd9301270616e72064eba21e68c7946d23ebdb442bcbd8b7596b0d4cba9,
  0xf3c2d73011cbf66f86097393cf0451278ad46edad70cb242a3376cac4fdc193c,
  0x06a641380768ec388d1f2e656b4f77050041769da798ac43e61172817b148cb8,
  0x393cd612570f6b66df2973022b7594c0ed32c945957a8af312f625a3f01cc26d,
  0x35bf86ec89cb29ae162a134bd7209675e05f8e14bd1808a9a078b4ef21dd8728,
  0xc3244256cdb9e60eb4e8afaeb4c9240f313c9e50c099c9864ffa8d7426ce6ea5,
  0xf3cb0c773475ccc75af833bac8a7514d93412c0ec72d87064bc687a7f9f47eb6,
  0xf577448b67bf85bc28fdfb5153e8d1f4779af15c307c7311ea5d4c2e87a56d05,
  0x9eb17f232ec698048d6b1a45f0e8e27a1cdc9e5459ff1e9180080baaeb90b3e4,
  0x254d8f9854933b20d32c737b8d0896ec12872dcc272c266c93a19483a058d107,
  0x03a7137a9100e27acff5ab7c9c4a781f42b69ed4440fe8383c999a9d3e8df299,
  0x0c7e205be4552f0d3f03fe4f57a12d4aee879b3a31ad80e3adea7bfe3e9b1f27,
  0xf01678ec48a176003d8a2bb2cd5421c9610d9770c437e411e214865e6bf720a1,
  0x668eb5df184a82ac31dec3f71893619f611ad558de8de197a015eccc13cd37a1,
  0xf84547cab0e1c777196924d8f4e34e791ac2d4501a80527f129451759105d4b8,
  0x99968dc624928f404dceb3c4358e71ac3f8275797120ae90874a1ad70238e710,
  0x5374787e508ce8c46944ddda7ed3c3eba594b26250445583524c3c795a9d570d,
  0x3903760a17c0ada9539cc0bfca2f428033c51f203229ee6e5523e27f7cf610e8,
  0x6fb9407fbcc687cb3594fcd485f99d6879a4748f5cdbb3fa6ed32462bbe0ea87,
  0xcffeeee6db2bd1a44c8fc24e6785885d95a4412c7baef769f65c24656ee7fb08,
  0x4e83d72b4e64245afbeaeea404748a958ddd3a75782281679fc4fe079bf05369,
  0xd107a657cc3e6c40148e4b1785d1a52d82501dfab358a4f3da7b9bb292f6f833,
  0x3848c0b90b33f9e47191a82c94ba0c9d8bfcd4c750eaa485ca9daf4d54483ceb,
  0x6fa42c599be365d4a1d135434881c524dcebba09e13d862014da5aa26e1dc214,
  0xc565a38cefc698d2fb9cb6a0fc0dd0536d6de159a9e981c2a96f28562b9259bc,
  0x19fa82b91d4b888655e7f877b37644fb05d30f86ac95a33b2e48938bd57e30e8,
  0xca4e24e691944c12e3ec3ac38f3cb29f5540abf1501e7a6b6cbfe4a7bcf24825,
  0x099313d8c0504c9db1dfaf37e7c6673726c40938e20af95074a81867bfd1eb93,
  0xe751f809d6c60a0bab6cd73bbec0e0fedc44645f696486831ea393db6f71be96,
  0x7d62989605a6c700273dc6b9619e4575a8bd925f6058f38aa0393e1de6300b90,
  0x037ddc5f6ff9e0910794f48b740a39bfffaa20d992bca967a716adc9fe0167bd,
  0x8a4aaf616ec157c028d957c90304b28ac3c0621e69f528f796e1d60d87a67c91,
  0x9b759cbbb0a563e13247f30301764ccd57a5f5d8e7a420b14d8538b0af7b8d40,
  0xebc5a1eb7be56fc00897d8a0ba6d4a298cd1893bb75ef7b7350585dde097b612,
  0x485fec157d169623eac4118ea525c9be47d55c19a8454bf62c757b000cf5b385,
  0xdb933035635deffe3feec9b8237c908cc116f72270beeda9b8fb2d4c2f27e72b,
  0xb3dbfdf13eb58be943154e96737a22a9bec04e9a61db0f15089f7c811c329d8e,
  0x96c3a0e10f0b5b60bf9cd65d99b40c431f57d4c498b83a063c2a97852a96dcac,
  0xffe1eaf0dbd332c63a0f82455e88b840e3912ae140eb75a429a8f5796a2d39b0,
  0x66593c7b73fdfaa09fd2a64abfe69b0ebe236adf04437ef33690e7765dc635d1,
  0x62b8e24197ce3bcd6f5e3a6ee2d4370912d3d58f877eb89d51178ce33ec489f6,
  0x24220ba215d827b68778723e778b9d8b8d7b41fda4655a80ed33787114819b7d,
  0x89a52af97cc828f4b611e6dd4a3f89942812cafea577fcc7a65236f84ffc772f,
  0x43e3416097b29a93f51d8836255ac79ec32ee1531b99ddef8af7adcd1e91b21f,
  0x31c6b9cf1a08740cff0033a6081ecb27ac253bc9cabdc169f276b1faadb565d5,
  0x4490962e959768ad47d9baf25b254c8f6b97b56a91f0160294094bf4f37d8881,
  0x735303904492dd2492621352f71dc195c1244a4ffbb701a349e331882a72021f,
  0xed62389ee3cc015bf6eb0fbd5808e754111c3648fa39ffbe82681fb4d8b6fabf,
  0x0a9bc73b3d96e2ddb843bb87d2d31844b6436a0bf0c7a6eeb65e96e315593e76,
  0xb8672425360c3dbac4f75e38f7041578ac6a66749912efa50fd81c2651d935c7,
  0x5070e46482a851470dd1c45d902002e4f906dfb5506f9b5a01690ef79bbaca0a,
  0xc5e9824920926b46750b8faee6863a2d986f3bc6d39520797fde89c6c8c8c629,
  0x41b8622b54a5e8dc848e3c025b6a71b2ccca714ab7a5d7f4a7d0bfc2d8e36810,
  0x910113b93a36b8e9aca4696cd6e4007f4b3f4c413295e0289b488d0b4d550142,
  0x2d123d30c0817d019a845631eb04b103db4c2d818a11b674cffff703176b6625,
  0xa84f7ee32181762937034deb7f159408d41a81997f05b68ef86e0176704fa9ce,
  0xe21bf7436294e9ae0660dea65662129ee24e81f32512bba0e4d6ca1435c365c7,
  0x8a52132121014ae5ad948ba44de53e711f5deb11a4493123de4a6414609a9584,
  0x52f65fe61a958135d27959c0d73af7462ec3ce7d3ec8f70a7a40ba00b1dc8d5b,
  0x940a37bb8ed9e75416a13516bc7d8d92b3b176f7c8a21beb4bbc17804f89eabb,
  0x4749b861117e52a060f03fdfe62a49fa9fc6c7247ec7e06f6d65d7b7a0606c7d,
  0xb3488d3fb8c480ff3a666feec8cb551137737771c353412042387f5ca1b5833d,
  0x97cbdb51346142242582838a39d3cfe3ae08e7a17b0b44e7e9eccf1b13f14b67,
  0xfd687ab7dda34087b7f3ca8fed2fbaaa781885a1c64f45c8d09d683b33a24361,
  0x768f2f0e7cc64ab4fb1dba4462905d0dc358c54fa9825d59010a49d10e5da036,
  0x855b720c282ddd789c576899c4e00e259467690ecd0b4e6c330e5f07105c5c65,
  0xcfe4b55035de857ea0ca24a08c8851fd69db8f4f39942d653a71c91e2c137807,
  0x76ac89f13d27eac3f8b18127085f029b5336f84edd359ac3d0635963e715f6e6,
  0x0758cd22a600d99f8ab15f10c30313da972c4ec204cd953761933058b8ac6291,
  0x4e180d01ec87f7784f2b0e108619c4894bdcc984d87d5bc1b3c7a0b9f02dee78,
  0x150ca6e2401de658a7567f7442e3c7064c870c1207fc1979cd585ec78268da2b,
  0x239ae295f5f4f315beb0e4878608ee836a62afa285488bae7c2fe6a471e61a1d,
  0xdf21277acff16dab4773e7e736f73ec5510c6e4465c841a9e55df54bb14b663d,
  0xe842d52ede06137f3b702ca1665d0db96352716c67cafc1f479d29a1679e133f,
  0xced4616e36f8680f7c8cbd9c27178acca179580989a955951e4da8774bf18018,
  0x35f2341f4e00202ff181e3a40153f1fc33c83fed322dcd2127ae59ad98f2d670,
  0x6ccfa31caf8bd07f0c32c67620f961af7f41b8b4d7e0b34fff99144e11ad369b,
  0xe995a60a2af29c4c16a13f39510289dc3f68cdde4c12bd9583bccd702a2d3dac,
  0x57e13bbd4e082ed2b152de25ac496f6232756d14a5fca00e5d6956577eb610ae,
  0x573dd26d3709a89e009fa2b80d8caf7cc1e6bfe9a535697d8759a0276d8e9e03,
  0x9b6b709093c1614be0c1c7b67f8111a1d06b813f620cc5fb4ceed67c3ba41609,
  0xb0ed632ed8cf9b3710074074bc60a4918cee5f8db83cf6dab738fecc9a7b49cb,
  0x00ec5003b4bcf0bedfa3d0caaf9339e35916a86c46a602dfd6003d5db56ab962,
  0xfaca6c0977f438c5426fe030e46071bfa1155ec2f30dbb388139ab6157f4fe91,
  0x47c62bad491a921c805822d4c8dbdf1b3b39c65b97a18de9887f6cf75f722e42,
  0x205f6bf6fce88ef9d6bfbdf63dc40936bd3744d1e43adf397299ed70b009aa9b,
  0x3198ab9defda1869e8487a38939413682a3dfd6a34f04192e2996b0c72cc94d0,
  0xef5fb463a6d454f93c6bb0bb079ecdc1b0e3998a5731360e405a24de57c0f298,
  0x8aa388b7a5a01047c2ef21b38443b4e5f479651aaf4b79d2a93ac26e91e163be,
  0xb9ce9ea65b06fe63503524417ff6cd1f38611b536f9ad90b9b47f787c112fd88,
  0xd6b2eacb209d1f456a6c9d96eb7d4fe2417269c8a320aeee3b4e0888a74496c3,
  0xc432150e548740a7fb93eed1ed2d6087bb92eb9069a589f7da42ce8954e62b98,
  0x80afea727b7602c5ddac3b4012c819e18c763af758e2742f401ccb57b5cb6fa3,
  0x9c9dbbd7c5b3c92aa137b195c7051cfa7988e2e9a7e48301edb58625f7af37e9,
  0x452d1d4feee323ca76ecfd8303f92c317e0e652b9caddd465148831e38ac8c82,
  0x4b51bb3810f183551df46e4a913a9834efbba4ae48b75e9ec70296cfe7fc1310,
  0x53d87269cf385a6223c0476181a8f7548606dbadabb7f3be778deeb77e3e0b7f,
  0xf198d084c78084006908011b0ef33bebdef213eebb9679e34f12df8bf58a8d12,
  0x1e2fd37db95459841101e370bc1c0dfa3c3270884dab4e4d4478e8f4700a224a,
  0x035bd00a2d5eb39def19fb9741a19dac37bf9fbb005e586bcd6b8cafbd3acd30,
  0x6c1d946f6a78e2898f3df09f51038d8f79aebf0d1afa959d188fb77740449b2e,
  0xc20a72a19854f9a02ea38d25590b9c573f2a5510d8e7513bd72f292901a991e5,
  0x1143a806c5326003d16dd6c81680c4f7be48d92c529e6f0d7e4fdac6f8a396c9,
  0x347af889b8d1fa995fab181fa0d54687e355e64bf5b5ba6f6c35b0a56ba70024,
  0x6290035af28c6341184f771895cbdd7ae8fdb34448073c0e0b75b087980a84a7,
  0x071e489fb6f4e442a2b8ef456b61be9ee42198aaa900764a59ef585e6deff498,
  0xc9747af2896a6d4bf7e5cc5c09521945d2e891e3c546b3ab84e75cc96d646b2e,
  0xb8039d0e1f41ff3d2988791c09fd8a3b5f1e2023b0f510bddb053292570f7d5f,
  0x4e2f8bc52f713b94b6aef318bbb0002dffc86643f4e053b370e61b34618888e4,
  0xca18879623153c01ea05087af7701a7a63b6fdb7882330a6589793e4caba2988,
  0xe241af9ad6f507a91641dff11d29e726694f435d5b8b6c81e0da8f0beca321b1,
  0x2c34717dfcf39bd08ae76909d2d631d36ce8ce0b5035acdbfb8da42df36106fa,
  0x15e771750cef364c2d3b7b283eb897bea105a35b12ccbca64cb50fddd1b99bb1,
  0x110438118e5d0f930c371aafc8fbf8604a30c2513c87c994d072aeef017fbaf4,
  0xf0b7c9b7f7083b469d48f8a5462c837f87d71ed55b34e2084edc0cb642f9ea2c,
  0x8341b3cb17025084849555658cd34aee43f8d30952dfc112537082244658f9a7,
  0x5b4fcbc91d0ce8e3f103acdd939513b368beb16669270872b4e50dfa2f6e6b9a,
  0x662602bfba3729eaa4aa3220296f6083620f542d3883a2e6200a7b75502965da,
  0xcd74bbbfda712fe2fbcc1d01212e73241fa64ee5a1cea38c44ffde758222bbf3,
  0xa3ea3000875482ea8c8e524d79b775a5291f5063535164023625cafc18aace3a,
  0xe1b1fc3b9bc191c3952c8fcb0267c32c60cc612238975c44338316eba7ac5a62,
  0x32dc02e3974be335ce5dc33cc71a4be316843d43913ad9212a62173b53171684,
  0x8944610a86421712b7f4c34c21cef227edff11ac08cbff7de8c5c74afcb2f3b1,
  0xbe2d730feac23fa5245507629cbb660428e835aab05ad2e361f6a9e94ae17985,
  0x4969d978cfeda82c9ad4bdde87e786302807257c4a0a760f019a324db3722b7c,
  0x631de4e1863f82922a4e65c20bcda1c51088225859b66c6235733bbb6dc5e9d4,
  0x7691551522532194f45e88dfbee17ea6f806ff83508dcdc6dcc284f3859abb67,
  0x340578818fafca6e610b34a1bd2cf73600673c4b65ae07f7d74d8f5c137f7ad9,
  0x128ee2adea773e75f618f85c0528ed5b0a25593c6bf6496e55ad0f2d25eab117,
  0xd9d9f46c79a17080bfd6450e3d76f5fba760da4d4059e481cc88346417b38a25,
  0xd14cebf59e615e55bb252647310527d256991f62bdbe7724785f4aa5e72454ef,
  0x83c70ba1865b9f277789e622a734d8e479528ea05af6294cfc40acd632417b03,
  0xbaa52ab8fdfa115db8f5e8adcad1249d9c774ca60b99cef0915d0310aa5a594a,
  0x0f5c22b87aa128532a889418a781aaf71877cd26dcc3e25ea1f8ac3b6682173d,
  0x2750fd83ab0d8bac6494b4349e908a1caa0f1797fbeeea57db2b4860ed8f4357,
  0xfcd981d9f827ce3567279e0a049ef676e35c3e8bb51a039530bd3bd7d91533bb,
  0x4b6e9d774b3ff9a644cd5bef5662a02ecb54410f7ee9f8a4e683de5c99dcb92e,
  0x4f5c4290636767ae61bc6023aa691ac9898d0e2598f0501f6b73de10cb1b3bf5,
  0xacb91d58bb46eb89028954dc913d2534f12d1c559baff910514f5869bd484e13,
  0x88984ad9c8f28e717552885130641c3287cf844232aef73ab0978540664d3b73,
  0x611d88c6617b930da66c0e8af865faeee95ae99732d11b7f17d47f79214ac166,
  0xdbb11bed1a95492e2859018b29b28bebb66e5dfafccde37bd93e4591c6140e52,
  0x9713f4d9e197bb8d7050e146d05ddb4c94ade4b0704c18b509874e7a728f42f0,
  0xa2e5b931ff9ac8a9b3b9114277a74b5435807af5f9d4e9feea2a442a6eaa5373,
  0x97b9f5f06d5cbd2da11afe8fed317798a40eefca88de847a638855fc096994f1,
  0xd12694d7219a864bd0cd51150ae9821ba8f3e81e5dc587d1ef4fe38dec2c35e8,
  0xa893f3e10609398d77869e7e6b1a447a31d3c3e55eb14fc6861d4a91d4ef800a,
  0x4ef454927f4fbb1308142129230e4a2b50a248204e6a69ad334bf76e1851aea7,
  0xa3647eabc0ae4c4a15eb6f457803419b386b9ac0643f06bbacf8fa3327882cb1,
  0xb9998edc0932be0051eaff2db6c71f135261146312bdace8285ddb7096b1dc71,
  0x0f9d05914b29084aa79f5fca0ff4cb2a83aa1db0906351083033e028f2753991,
  0x2fcb7cb0be36c68bbfd04659eaaf2be5b74d9d9f3fd0b2983039b570e2d6d6e4,
  0xdde919e40713d88021d9a4da6d1f93484d8847e7617b0b29724a2c382060d570,
  0xa5dc69653483c79f7094638d4dd3ed03b21376dd52139058afb7ae233011b98a,
  0xb0857c265906fb19ee9d83fba60a5f62dbf3dc632ae7f68d2ef51e00e4524d40,
  0x2417d7612629f0300affb60d76b9a56ffb5ba282e8a7fe2cce9884534afbdb75,
  0xe36544e9c5aa11365727e2a6125664a6ccf9d6612dfce7cb1e8b62ebfc5a2631,
  0x3f992c4681f58823a30d978d6b7ba2995cec0b6df1b85a62b8f846d2ab7c3804,
  0xcbbd61242613298df036fefaf7f5df590cff693a7e0c2fa762a0d16759d2d5bc,
  0x349616c41342a029490f87b880128f0a73121a845383282b14764fe8e4ded3ea,
  0x0737a6d3b2a838c284ad3eec31463c57a21bbe87acdc5ff20298c64b80e75fc4,
  0xe9ad2a96afea58333fc20cb7dcb959a7b4183acef836464a9ec8b3914d332c28,
  0xf678d8c8e2e87d466cbcac78703890d6715f4e74cdde3a1bc0bcae4aff6932a7,
  0x24912063f9a6de5cb685444f1361528357daf5706f94a9bfe75125a4d4307148,
  0x4dbee8b6b36f00efbdce72343b60a1c7ed76a4d759bfcde7fd7ce625b7c22934,
  0x05f16464eebedb200fa1d3636c116714fbd7d664ed8cda259cfc22e145fce0f3,
  0x3a293360b69b30864b126a51c69c746406ca8397c2f56b05704f4d12ddee7502,
  0x30487f78dae5605a59c47d62fb5be4876b7a90c1b1af00cfe183dcf4be7a8832,
  0xe62686d3b8cbe6c6f9bca1c1895926cf78a16c32d6f91a34f2df790cb11f1cdd,
  0x51d7a3120ca5133a781a785c07bde3bcbc720cc092540176eb6aa6f8426a4123,
  0x71c1821381b092ca2b6da52cddf15d08d986ef2a9efdcf79a0585ea83f2a43d3,
  0x2346dc324086841868e90fbc8ec3511d1b413d887a9c9f4f80994e4f50e9a719,
  0x1b44c01df88f9e207bca7def6a06197f5fc9fd583b2a6e80b7b01619d8316bfd,
  0xf7c8dfc1c1fce3136fa8b3fe9963d1082e80098d4887bcc4b43aa80a3cd60dc1,
  0x141d559a1b64fdbf08bcc07d93c4479155bbff7aeffa4fcbe42e20d45d206e88,
  0x308d235945dacc69f92917f83ecf9a6e4818c4f7a29c17b0231bf78aae47d751,
  0x303424064a697d8d0e67b7384bd99793e8d27beca55fa2f3e8a0115d4393923f,
  0x55e70417abb80052e2ec3d65afec0e62c70f20bb784f5e495da889094ce46631,
  0xe0fcbf9a2c7e3bf262d12a3d189118940bfa5ca115926c63823dac81d41d5fe6,
  0xd0049f5531a1831f431eb8564ccd0f995839cb40ed84a8c2d3309d88562f263c,
  0xb5c5d168899b97cf7114133b94c480a9d8f454832b8a888514208b29e07dbf34,
  0x2f9f714735795ae40668e2a3d5c7a817c0003d75ad777da50f67d3a0d34fa85b,
  0xd779ebed55e36814384c1759e955026a57e0e5f051c4074b1bc5d3db08e5405f,
  0xd0a0b09f742fa288136451d517aa957e3e5faba0316bcab81ce195108fcfa67f,
  0x79c0cf3919ea7943cd8d8891bd7382f17848e24251aaa7b66a10066058e31780,
  0x2298f167228170a72f8f0bdf2f8b1ccc3f436392d6120d1e7e4396ca2dbb9975,
  0x30f32333b1744e26842a55fd863fed695c2da0eb8ce9db34efddc1538c05c8d7,
  0xed58d509522822d27b39a32f8f151b9ab7ee6af20ee3759df24f51ef5dfd130a,
  0x026c778382f8dbe95d54029887443e61e3ca4991db094c19532d9b5d093b276f,
  0xbc46d50e06fd38a69c8050ed2efde28da6777e21c5c6475327ea5d0818f87897,
  0x63d727b4073d62bf329311ca48279124721767206adcf58d25a4f18cb40b93a2,
  0xec1561fd342994335825052ef449a1a439f0054e4a257be0de7cf20279fd5223,
  0x4e45f446f4789ba15f804985edbf73f695fad5865130bd46cad0b7f996d10dee,
  0x077c02eeca5804fa5b9f539903721bae06b2d00f123736fc2dd1efc0c574d242,
  0xd3800227461940b829d1915a8d2d3b8109fa15d05e7d670f18b4dd1eb5db476b,
  0x1f0caba6e3ef4b9cd57053e06678cfd549d7b81ab709bc260d903c26fe7c1382,
  0xcb1d12c2e34e734243ac918c4d85a164bb2225f76198aac6163a62cf9464ffb3,
  0xec5a4d32e39b5fb7bc558400eb1e3c99c2785d39999331086718bf588a91a838,
  0x3d8c9d9b79e731e850e1c50fbac370686ff49a00da24c8463fea00178600e210,
  0x3df95ca02c65657e9681ee44a4620a9d4c5942d3ac24031838de6b7fd2017ad0,
  0x99e9e56b58dea68409be7a0e16c366730c7740fbad38f925e18522a54542ec27,
  0xcc2eb98e12ecc1037b7241ab4401c7183d33feb28707635155b73c0d6d05050b,
  0xc67ca95ecebd586b0fcf8b570e3a5dc1dfb90314b0e1bfe5fd37cd2c8f2915aa,
  0x972a8439e8deca133b7b16db25f309b8276edbd126ead8808c9cd0ed673285f5,
  0x45c1e611c0ca53ba0785a5558b686a59035a54a355edd850e5d4e52ebcca36a8,
  0xf0560191b303dea5a02d7f3afbda15f40da6eb526ecd08ebd68813c78279fee0,
  0xd26fd3841e645f4842d8ac55ea44e64149a65f30c233048edf4084d49c8d7efc,
  0x6e32deb7f192fec69fe8d0e3a660d1d1986d2af4b013215dad702645f225a9e9,
  0xca562cbb55db2b45c3e1988b2693e44f2bb0aa132d2776de7227b76c04969e75,
  0x546e13d8779f0aee51a522c9e42b9a61f7ea075e93a5374101b019101217272e,
  0x8e5bbb3fc1ec3ede750d29c8216c44678640c7cf2814ac123a5dda0996be5636,
  0x790c651f23655912e552ff44a7959cfc5af92e5ddba52f56d3d71f428fbdd12d,
  0x878f9e3d1ab6ac24fbb2de258d3fc91f0611a3380d06681507195b3423aacee3,
  0x777c81734a6e8466067a52829083ce78f2ec18fc5d00f5efa174ecd3e5071abd,
  0xa4982a6439999e0e1603cce619c9027d98f8821dac68d52d4e5f8357b01163b9,
  0xf6d5735421bbde6a34c06bdeb73be154255a932f1818ea5260aae6c50575e14a,
  0x6b661f766be80ae3df5e36f9d1d226947e40c8db6b49b749b3c93ab245201fff,
  0x8eb8027f9b04afe48f9be3b5efc14ccf16fc3aa016d13ddf7338fdc337df68ac,
  0xfa9845e9a4738139c1912dd39c1c5b151998159de19dcbd213dff2aef9762767,
  0xa3f2b239cd7902c68001ae16f35824afac91c54a73eae2436e0e6701bd138efc,
  0x67b7015c7dc2d1a0799458abf769f364a3bb9a7731aed2035c2799e68a047af1,
  0x4d2d98d839e859ea7ff014c8cf796ad350a719c94a4dc750f78b854040ce6af7,
  0xdd16669bc0590d8c69b5d2b48feb2d408ac91f7ff47e80b68820f6d0796207a5,
  0x5303c62d870262923d3856cd19c4160dec864aea24de8edac7841168a7acfdea,
  0xf103f4df3e47653d07a452073bb3d35260fcf51f918836db07a39849e7c94ce5,
  0xc91153d2fdf2760f05599b92493f14d8cd6dc7e26b34a7f6c8911add3c17f539,
  0xeb7cecdc2d6ec9b479464f67748fccb1802a5156c9bd5b50d1c4d9b3022cb31e,
  0xfe2d0db8182e448f65617452f73d2d93fe8924057a1793303243f635cf7651e1,
  0x023625176b5132baf48b7a6039af49ee7dabdae1ca3644317aee98363950706f,
  0x61696a3ad4e90f50478eaa468e04e84c04aaedc37f6bae96d12cc396258129ce,
  0x85c5919036fc5f4b9b118ffe0d63b1c03878546a6cb0a31b64f2415b9591764b,
  0x93b617f263453742c2e7b3878a38c7116066a1d3c67aaa43323e68c94e7e6a2e,
  0x517cbb269b885800ca3861d516404608ec0c004c6402a5a040904ac3ebd8edc9,
  0x0eb83eb7f9c34033f2010f250e4a311b79663c2e28554016627b4b069ed03bb8,
  0xd90ee877f4a31eb77fe88e12c170dbd4c1bbf2caea0e5571a34d76131e36cebf,
  0x28f17b37a76fa7dc61c18bb755b229da6591a56ce974dc15935f286715cbed64,
  0x7b2bc5df6104eea7ee503b2aeb83105a62ea3f9f7bec6d70e5056a63a9103469,
  0xd30792a0a6347952d75a5105028218fa2f4f3becf429b41fd34ea2f545220444,
  0xb0f2f2b0addb0c8878598e088b90bebaf69c1e6a239caba890026cae31641890,
  0x88325fcee941251dc73dca16c9f051ac01f0be5c81e485de90d5b00978d2a3c6,
  0x653decf8c2b6d080fe562b192e441cd1ff3799760fe35aeb7606e0fc93ba6a3b,
  0x3c0406bda82dcc89d53a44b0df7dc6c4ecb328387158ed8ba62969caf756a7d8,
  0x00233ed9d704c8d3a8b7391d17c1e87c89f04915924a22aa88fd62d058c6e17d,
  0x0b04e0baf8899a54c26a60b58bced12052cf0aa5792206dd0bc2c8ddc7fde4b9,
  0x7e4453cde7a594c191e3862e64b640a878bca4eb01dc71f42d05d858ea62da5b,
  0x682b41645dcdba72a73f88f243a649da95e1dbc1ad2e36d32df01c3cd05aced7,
  0x6117bc76f8e46bad1be329ee9db47674b6cc08206408e0273d0697e1ab62e73f,
  0x556fe2cc80ae9b4623280a57b4252496847237f706f4a9f3ed39808c326da01e,
  0x1b9e35ba3d351b03f008dfe6aa81f72201b3a68093167f81d4aa0fdd647837e4,
  0xdbb1e2f142d9effa8c7db5536e3d93d25a0b8a4d678a68def32bba1ef480b9eb,
  0x69b602819a35a0a56ad13c1e64e733704e824b0b7dfecabe4aa0813657caaa4d,
  0xe1bd50d8e089e58d49a67e0bf92713018342139ff9e7c4712028ad823f162527,
  0xbdc846f35ab24e5fbd5615477cb3f456f574e613f2d1393e15206394487784a9,
  0xe0ff1c242493b7ef684a4de950340f699a0cc035133b02cc415876ab9c7c1813,
  0x2739808c6e2d980a855cdf4036bd85392fe10034eabbdaee83618a1e68d9e503,
  0x31d5d73ffb70d3d36e0d3a3fe02ef8988889fec7358af56819c0996fae5164e6,
  0x6d0ad01341e31c394ba28a9159b2bd0b2f6acbfb3245d9d3c5f206d9ba9220d2,
  0x667354320c00a2c930cbca6b5e836185ce69c4711608c8879597e363a2773eb0,
  0x34eeae086b96ee3db9c2f27b29a2faee82e7381f76da6c8ff9f6cf0cee2b3d2e,
  0xafc534cfd0396c8cbf9bd7b5b55ef6245df59868f70bfcbda35f33393ab6f099,
  0x0d1e97980661535226c9a5d8fd46154ddb450ba265cb5982831edabb30f1c216,
  0x44b4b30a4b954c1ea8882ac5fb007e4b47a575abc5e0057d8b36b5fc2eecc3c1,
  0x3f4dba427a69665d4238241c03dc4cc6a5955fe6d878d95b1f2acb4a6a259aad,
  0x5dd4a763fd84150aba30148b76392046ac8ca440dbdbe17d8985033313eb3c85,
  0x61921520bda94e5a981fd3a4a98686ba505d0b9f8a7c43cff96f422c47b9430b,
  0x0a8d3026f4b938ccb53a86b78e0e90db5b586f352f1c7eed466e65ff7d874a58,
  0xdaf99262c0c5c548bccbec6b8146aca56a049aa2a35d68f9f4cec4c931c347e1,
  0x2c2553418c80a94a0c6fb894671f3a9b9e71db9a7d6c43caf5d8d3898498e7ef,
  0x505ba4357f698c217bb2e941008f3949e4adc33f7ad8883b3f6892b4969d6d59,
  0x9b41172c6b732193c38961b8d2d8803537a4cbd9e4ad8701fb816638898ecd4b,
  0xc3d17533588dc95579d165fb7d41b1195278c1ce4e454ce24b5cda3ae8a05551,
  0x3a6a040b8a54632489eab4b3775be89d6bbcb369648cd483842ab659015bc08e,
  0xaac4456583d49fb14c3aff8a8babfdc611a5e09d9cd5a9ee76c0863700e448af,
  0x00b8190dad700911a80f8e5fe822b67a96401d4096ed948150523d588c618067,
  0x3a28efcd88e196535e4dfab2514ba11a31d73320b0761cfb92d51e83f54c6ef2,
  0x04c0ad3236e39e38c4e1b6d7287fbd8d34f4c0ec86b3bff06f883d5b0d13f0c8,
  0x22a111b64314108df8293da86fe824c9e78a486c1838eb9bcede9a352ab00d36,
  0xec864d5544f83ef9f4df8cca8be31f6196aa792cf68eede87507d613ae1cd024,
  0xd224c58ff6a7079a2fce248f3d03f17ceb8e3a57ed58d12983194387b74a7795,
  0xa2c3be84b80d8c67d41bd89a627478ce42b1f65654f598b3d9ad08154e78b6e5,
  0xcdb822fd1b73c2da84ddee80879d0dfd21c922d15aeeb785e9fa8af7b33012bf,
  0xa7fe29d22b5c77562054e3f9ea127540e5f975e433fda228813269ec8df6d7b0,
  0x3f494069890e45cbbafb87c1c4e20fbede34a78b286ecc6584e66de607ad4f6a,
  0x3a655fb26f2e314b29b42f1e5736e0c54fa6d743b89ad2887c15150394fd7891,
  0xe82244b324812c958724e2d056cf31f15559eb011831a7dd9dec76dbc6c74808,
  0x14394751fcd3bd0fbc776a8f215671b7c717c38517cf50f41f0e7f9dbbe881d5,
  0x93456b6568afe3929478d232b04fbbd927fb796d2afcbb5432da1e5d33a024ed,
  0x7ccb6979d90d9600128d9b5ed4df8227a578ee240a18c923e225dc924ac42819,
  0x3d21e0aa2b078ab8c15ea54997fde548b358241b3f39623f28f17d8bd613403e,
  0xe863be681268d63775062c5e5663d8004f641b144f09980bd64be27534a545c4,
  0x24e6def87438dafa66cbb6052275c66e1d54e064d775e1729ead5dbf01831955,
  0x8a7f6211a8e91ae4cf263f4446cb8f82d5e2b38dbda1b189c1a91f19ab94dbe6,
  0xd2b52ddfe2ea7a78b695edf22286620451f07fc500c73f5e43579c78d9aab398,
  0x86682c7082752d98c1a1b465b2ead28bca5281aa8b818fdb1a8e2cb8276c0bbd,
  0xf23e8eba41e3c8f6fa2160d70047f6f92c5632d6dd8eb7b8d96c41e6ec9316f2,
  0x076483cf09fadae47ddbeee8f276f4b12c96e97999e9412cc85a854b8025ba46,
  0x5f11f2624f9057232b48a5f3ccfbbfcc79abeeba46ac4e1b51798aff173f0c8d,
  0x399ee3a363dc6aca5a407e41660db8ab37759ef98daff54ac5f9d6640e16ec8b,
  0x81c3db8e8531590a2bbaaed1ddfaff11c4ca8c8dcafbdd03268d774bebac1b6b,
  0x4ff75c1297eab95f41629feda7c41bcabf1f911d91d1035cb4271ec4a5a3b7c7,
  0x09521f3c5dbebca602065d37bd989dc762527deaedf2abfc0dddd176cdae4728,
  0xbac5634c8e252c16f701527935ab9e9a23fb971c5a971368f7412ebd8315b8ac,
  0x26e209a2f808c6f8c8881c6b589d7c23ab7fb6ce69a6df459fc29b85409aba90,
  0x36c37149dd834067f22438eae82d5de2ab045e0db24993f4ab41cda35cdab482,
  0x63e48038a8ad24ea06e62244dcd22eea2813661bd07f7d0a1f5f92f0679ae331,
  0x10d5ee25ec41c014517601e38dc4524e6c53a9c6235fd6937193910910c44410,
  0x321054713e9e19274c330448ce36f1cd95d500fff696d1c3b043cf8a16adf978,
  0x23f934ed21d2b886454b6291c20d7e67a8531a019b2a600087847a039694f3f5,
  0xe019ac5ac70d33f284c1f07814666db1c5f7be2911ff10474e622d04489cf2f5,
  0x6e234c871158e2969b04709ff04210a35f2ab230cb0c8159d2d9e04fdef93599,
  0x6abaef4610bf0d6bbc9eff19c1d928bf3fc849d31cf29315fe086be4f0ee57df,
  0x2f93f19a9cc1d3a9f3416531aad5a0ad07294715452d529c2b9c06e0a6816ba1,
  0x6721e565adc03278a01a6c2284bacc7f656812e9b02ccb96786efa8cafbf3063,
  0xd6d7c1f8b40ea5fe8eb1cb78ee133a3e1ab8e9396b822dccc7593eed97e53da0,
  0x3e60d1da93a7ca14305a9e5b134b48bf5100289e00a17086c9b332f8a14511f0,
  0xf3f7bb274ae5336c85f0275802815a0224cb3148e1057c43cd4598b09ef6b546,
  0x6c7e3a68cc871458f3c51927a1bfb2caa0bbf630747279f68a5aa7b80eb889f5,
  0x729047e1af4d27fa6d45427260fbdd49c7d90db0a1b17b31140d0927cdb2e1a5,
  0xd8463d6cd37ae5bed6eea6e821cc69c59d98be66bbc8dfe836a74b6dfd22c6f2,
  0x9281279ce2a447060594ce1aea72121eee851dedcb06cfee5b8a6c7374175ab0,
  0x8ef43daabf2c317bbdb642522d9038ad936a25d6d764fc02589564f0fea42a3d,
  0x2afd5f496d09ba2d6f92d7f3efb0e010b77c6327c6627da5559affd402f23cac,
  0x1880952ccfc6782c64fe168b96f83cd924beed3518481499f863017e5a9a0f14,
  0x74c27662055e6463b49971583579a5f3ffb9eecc78e97d3531e5c67aa9f5a026,
  0x6e0a4bd505d7463979ed837399a7512a11b347558cd7d4f67cf6fb6cdb3ba07a,
  0x4c58b3b34f3773c87d852f3ca22212e8491fbed87d2440f4b16df2ec5d6ff269,
  0x1bcc17e5b14aad673e7cdca4b213011a563bcbd4e4382052d625e2e7712fe924,
  0x1251c7e31a8f173489d581cca81699fbfa4cffad7ca4a296d01d77c81c52b9f5,
  0x83680d273e26f6d8475f4250e91409867611981214faadd79ed6fe6d89632ea9,
  0x0d0eb429e3c679ed9f8da8bb6570aefde80d4f0ecdc82438faa4f6a354f8eee1,
  0x17bf1eb575ed757f02c8d34cfad885cfc16f05536ff51a9ba1633e5961cbdf25,
  0x179edfc91603a0a40cddfeac4f7a709540f5308155f74070153e6726bbbf6967,
  0xe1ea371cd86e61187ab7a6ca3b2a1bd66da889eca1aa0d7945030577141579b7,
  0x5f36521040a6a1680955ed12835bf1e9b2c1a20601a108aa941f8edabcc65d56,
  0xa0e27a8d8e2b7d42df89e85a1f44e2dbab21674efa3b2c3bb59d51cdb44d3fe7,
  0xf5035874a073f4992714cd7b4afa3b721ec12fe3f24de24badd31894a7b30a5e,
  0x825a22d2d39d76e27f4440dc6a4d08b765767ed8b040c7dcbc8933bfc0a92ec5,
  0x7a321471191627b201a97c5afa717e2c6bdb446fcaec29a61d3952e3215c4537,
  0x3fa1da450f1b115e3316f5281d8096e337937b41b0cc67a65d01698cbc085e25,
  0x0b2914bc42c311561422bad3c159447362691ba9dbfbee72243ccb89022db84f,
  0x11a31e707b5c251de91046d1248ed9d32abe3932464c67f6335a0c829c3fa55a,
  0x0b228843866578227df87e5372170c20f3215dae71cea46206c88f02512e9df0,
  0x2ec9a9714d10974a0f6fb6f0965120d940738c55d1a5f9e0ead0ccd3fb01e15c,
  0xb61d2c8ae80268c654d5f44ed5f44230e9377bb4d511a6631560911bb14892b5,
  0x997e818798663820705f47eabe1a727bc30c10998acaac2c53f6045835b1a592,
  0x1a97d9cd27a82eab259599f2d3307e87cf0e8432fff30fd8a7de00b09a5225a5,
  0xc06e8ef13a8cd15fc2889dde4486c8c32ad6a8bfe525b2ddd0fe83fc576fcba1,
  0xeeace7dd38759765746f63babc852bce798be28c5b19ae09c5baf278fd4560e8,
  0x53f6f3fb4901601a5ac00403f9489b98adc293af0d38f73c0fddf0b073460d03,
  0xefab8f1aee0d191e13e3117402e914c28cb574f02c1650ed37a5a19ca7d22a91,
  0xe0789e93be0ae1095b76aa1b41848fe5eb394cfb7c5f18efd84bbb8e49dbe73f,
  0xa74c759206ced0e502bfb886a4455f82a8d0dfd302ec161717629df537003c09,
  0x3ec1452324e5e12a5fea82ababa3a5f642efadcc5a090a9728280a1e7deef0aa,
  0x5408d9309f4e23405455d52e784faf7e56075aca515fc65144ec063158e2b042,
  0xc4a164dedf75e22148a1783b29110263969f029100786656fd509778ca11c2a0,
  0xfff32bde6538615fdc4b529b2f7e73f6a46fd3417a806da9fcba8613d8f56e84,
  0x4865cb9dd22895805583f52b10f0f5c3719a2b4e50b12bd116e00f50ed17944a,
  0x9df259e0ebfd50c87096dd1d6c20ab1d7d22e2781d0b4b872a51b2b78aea9708,
  0x14bb648fc0ee90b72c6689a126a765d32bb16fff1755616549e19f6462c9b44c,
  0x1d2993c4301fb21cc6776ee00fe2fb98c768006b0a8922aeec26230901ff717d,
  0x32269ff24fdbe6f05d11f25be94593e2db54e5f06e151b431398293aa93bb721,
  0xa1467f7f0466903b6aca0af867d5ff64225551ea6b125f82901dd2db01f17836,
  0x1ba8243084a5401257853a5867872cdbf933da41aaa55edf75ad4ff5ee1f724a,
  0xf601d8a4cd90cc525d8434d4ebb0e334e439e8aa6d629638f51ddc456455097d,
  0xdb43f8bf722527ffb957b24d44d5b5fb788e1b409d7dbb5c25b9095063df469e,
  0x97f5a0ddb3d8279e6ebe804d5db463e254aeb6aecf6d1952cc4970a20c7171a7,
  0xea9a7e3c287f0fd9c3e6541f2b7ef700475c1b15b13b9974cc7e2638310a0490,
  0x3e7a467a4db467d8de5f889c1b3533b56e564a63fdb8beea732ea320147c7b44,
  0x8944f2a0afb3be1b8e071ea22cf370a18db8d51a9448c6553cbd652816eb2c19,
  0xce16fe77b195d9682f04f0edd8892f03cbf0574f760890678c8c38d361ba3858,
  0xccea074c188c5101e6c20ec53595e85b87717f0f44bcc386990d3e7e8bebfcbf,
  0xc70594c557fc898e14e74485684810785c8da7cca2ee906a86420aeef526cf37,
  0xf070c1e3e25029da67eaea609feef677e71f3ae1c7ea3a9aaa9c92daf8d39a55,
  0x0ed5a5df83b8f715d0b3fdcc09e22c69b2d9b6d066dd2735e13dc0a261917a52,
  0x0263f058b3f448f7a2c4aa47da38f0e0a910a4486fe527adb8d24f3ce23f3888,
  0x73a8959d102f4b3d6f4c2530bb0554932ee8dd74c2fce4e351660ca78067a569,
  0xf0ca3eee93b1755a5e24dbd54c90210644a05082fdc8bbd40eb49015143fdf86,
  0xc4ec0a2ffe9b9646bd515927714aa7b293bdacf94cb1e17357fa96cb4845ec09,
  0xead7c4f36fbcb0e97b244f5a1b38a74e36dd8c17ea1af47169bcb1f721800ce8,
  0x3378324cae814256646d838de2ae222d613ce0651e4c488df2105a866b305b1e,
  0x092e0401667e344049cb5d9da6f91fadcc1f11a0d347054fd108b9e0006bb498,
  0x9df7efdbe5ffb830b7d6f5876636565f0fedf0a58b5dd6507733501ac9472c15,
  0x8569cb9c36be4ff7431a737f4729d96376a67ed08e22346f998d3c3602864aa9,
  0xcb18fabd649df39c95f23133c18ac441ca0023c604a959ed720c6d0261a62a5b,
  0x4773936333e292234fe319ac955a4b4d4a5d839aaa600fc44e3518163f23b997,
  0x8e6bb17c7b8ac8ce4dff9bd112d002cdf33fab9433cb20ed35e48868625d750e,
  0x12fa08e1ef49cb787288968069256d11b59ea1321f274b99ed0b83df43f8a0be,
  0x2a489bd7f054a52479b113cadd20995bc8d83d68b4ac03c847e64f057b8c4d28,
  0x26a0b81302074b7fc4f888600f5526ddcceca1feca8215f1eb16eb25f05296cc,
  0x4015a98e807270e5793bc810048d9f5af403c3e750cf89c6afef6e1411bf9a19,
  0x4830fc5451a9246174e8bbe64068a189eb5dbbca908f637c7286855894781b16,
  0x35514de192409eef8dee3f8da0677cbc11f082e4bd64301f09848af4cad2ff64,
  0x3317a0ab97838f30e8eda0600927d073584443325b9091ac1c8a0ed90dfa393f,
  0xbc4ea8cd8b3584b6ec4d5ac4abcad6ec8631a06fd08c913b0d7a0ed2f41f452b,
  0xdb4bf7348155850018c6142689186a1e242e573e2072d3135edca91e10cb2433,
  0x0829e7e856a8c30203d03bd15533df2d8454b88bc4897bb4ef09cbb06c9a2b83,
  0x1ad0a89a4b606061caa96a0341aa6aac166bbc605bd37bf4adfdaafec5b16564,
  0x30925bd888b46618d34bd6f3aa7cbcc9d67a03a568dd33c3f7aaec689cb3e52b,
  0x674a2b4c5cde238e05307cb55daa5b6047cb44ce1f3571dd8d1865908d4d64f5,
  0xcc2170773e57bbccbc507b4ed15463f70215415b5335e8b33f61403cb42421c6,
  0xe434dd0576b90a2565fc278c469d96dfa998a74f6f476a1e18e4df34579a569b,
  0xb9baba35fdb50047f3bd6b26cf4a1b18643a173614318f608df38b07a84f45f8,
  0x1113e0f7aef75a9b078b8e650ece26705737976a2d465a92fcd6ec85e19e1883,
  0xfc99fc5cebf628e055b98e1ae627c2db9141b212112f739588ef4a3b93b22031,
  0x9447c930a6a9374d7ca90e864b38dfae343dedde23de5ed7a4c911a69bebbcf3,
  0x2606e60c2a22fbbf6bb5a8b6f2226a71dc1b41c4732af2c46f74ec1138b0de0d,
  0x02b285b80e4dc37d7ffec018d60b544432231723ca9fab6b413231b497e49d1f,
  0x84359723036889ae92c382ffda1f2a66d6ab7a4f70aeda5da9b8aaa387731242,
  0xafba65bbb0de019b463f402fd947bd58be8deee54dccad5f10f04fb3d3326913,
  0xcb58a587bdff35af72f479b879c4cb44d66f3d644cdf20f57bbf4ea9c371862f,
  0xf45b949ec3d13267b93260c9431590c74bd59818374bd3b77c1c41228e1481d4,
  0xb6a6bae704d4254a7ab4e242fc8f1324244262a7c9e0594e3ae03373642bdf90,
  0x608d484c0ba644783e98b5792d403b3769c2ab5188250119ba2f04bbefb61246,
  0x3157b82a18e120b2cc2ea62b310b4cfcfa1fe32aa7a2a8ee5ffd1930707b935f,
  0x99f428500a6f64866c64ce4fb30597aa1a4860d67d93541bc2aa49c34c1a7a88,
  0x14290a3b10b3b11b624647871f7ef73030d7a4ebea6272a39cfc789e521560fc,
  0x5b2f6a14ce9925a30473760d036d3147b373b7d596554ae2e8789080be840b2e,
  0x10d391395d99641717cdb1d7b1a1e059f0fb1a70d9e1ae2e5f262418dd5242d9,
  0x5d1d120e572d4979383d3100fc157495b7c7cd1e2aa1d8875da0b9edd4fb567e,
  0xf663bf49aaeb2ac448f37d2d952c3ea582a1c88c319792335d70b2b3bcdd7a12,
  0x5f9684e28ad905031c58ead8f0b34eb870fedbc728c740ae72ac000204cbb026,
  0x92e08340bc09192780812832b1908c7b3b0bf28dceadc6bacdb628b22ae7dc25,
  0xa24f4e8b50d2dfdcd2e6ccae4c655c1eb4be7b0e1fb81c6841df1cfd861d4ee9,
  0x792829c5d573dd33f065437e371c637d007d0b40e3bb22ad22145de8be6664e8,
  0xcd010c45513f2e587b841f87ed8401d05f4fb71aa6ee345296a0dbeaba817b93,
  0xf82efd1c15150eef79fa91d01ff04e64263f2b9394ade20d4a8e3d557a2adce6,
  0xfb9d1d73feca7f9c0928acc938d3c43d3f9f47e536e8605f5d540ce025756001,
  0xcd9d3503175774b1c157db83699b55d6dc013d371282aa593da704715282b5e9,
  0x464d386a65e25a0ddd6141e98ee83db82d36b41184b0f345abe2d5869b673d97,
  0x2b61d8efc631acfc9b65359fbedb74f70d33d5c006c9aabe61c0a7f3ce2e72b5,
  0xad52f06097b6311c732348bbf9b47244583dfdcc7fae2a9744e547496610f878,
  0xe9518ca7fcfebba2f5f8b54c8a51c2308908f16a4de68e6114f79f5937472640,
  0x0933806dca64b0f3614b8b6f757363147635798ea5c7f1fa04630fea22b8e563,
  0x9117854ab01cbd8a3b420437c27165554a651fc1f89380af0adee0ec29992a33,
  0x8edcc08d2fb189ee181935a88023640a6d32dbdea918dfbea1245a275fe245c8,
  0x778896489b1095ccadfbbac16403537bbee9e495eef385115179c81fb604aad7,
  0xc8aa1908bce22975d07e13bc8189331345bf638570455026c60a88893eb0b1db,
  0x105ab2bef16e5615a943b22bb26d098456ab188b83b652cee8420bd17c98e3d5,
  0xee4e4c9d71ee6f44b083a93ee679955dd20f8af8e40dd0bbad39bd8e1cc48151,
  0xfcb325e1dffbaa98b8cf868e489296160a4e044d8dc9c47ac370cc44b16067d2,
  0xee9982e04d6948c172fe0fe65bc0a7527218507d9d9072f82f779f5a7b76f3da,
  0x6eff31068f1ca03495555bcc201c762f08235089803db6f94da13858cc870e61,
  0x699025ddf808b29bef3048fb13584c42631d953ca1731a17116a2565eb5022bf,
  0x2c016e165ca4ecdc0a7bedc50de57dc4adba8df4dd214c3b798d52e07c032ac3,
  0xd0c409d5d2b98d70637562772075a117e955a67aab6d6c9318d8660109385de3,
  0x88c460eca7977a748cdac9c7fe33452cc4a52e4bc9e4ca4a781ac8339157e358,
  0x04f33a64f9b768be1a947e2cd19e2c46abe18bc922c0f4bb8b8ae60c445e2101,
  0x4df37fd75891158e5a375470eebec12815ebbf2a2ec76bbfc6d5b4d0e32925b1,
  0x9c9f102036c3d7a8b593864c3396fe40c1f85ea790cd588db4140fbd15c1beae,
  0x4aa85700f1d215bf15504bc459b4a6f654f81ca8098b5b7d085e3b0b13a226ca,
  0xe100e558229e627d4740feef4dd68cbe7f269cd71a3cf57ca0b5259eb6d958af,
  0xd81be7d55827cff9d78a05f94f23bf7fe167bb0135287c5b007b00680a1ed3b6,
  0x206beb9dbc461717c0045c8fd6579e00b9422983ee7ac3e2f836cc88473ec43e,
  0xa5ade2db1f1802c7a90331374ba1c2a067f3dfcb7a6a54844d01ec5391799372,
  0xd0ea521adbaf25005d52e001d2271dc1f9d3ced184ae08e3a00124ba731606af,
  0xf3badf8ef60f9168d094fca33811ef94756082a0cb23bf32511b0fb3da90e928,
  0xc4f1f03d59f68a12df2d3c8a35ef77748fc31dd5582096b0af3c4427507ef4ac,
  0x7388d15a2643f1666b3ed4df66bac3a937fc252a9589426196546734768fbf7b,
  0xfd1121328918326f0a261987c71e45c934f029f3123b4abed89d67a59ce73dd8,
  0x910b0f40bcda221d8d846a22c395d3d93567da4c62a029cee16c65a7f55fe71e,
  0x4b0578102bd4084385a06a86cfe1db99363b2922716f63e6979a789bdc907c97,
  0x40d1ff3115021592442bca12dc941c175ae234b784f936c10fec66c2864bbccf,
  0x1168c893f12e686b5e7b43f0cbf5a506089d729591f33960fbf3adc1acc619b2,
  0xda90419719bc04d5d066668c0b19abd2a47e5244ac7556947656a56921a09c48,
  0xffb9df09e8fee14cf62e2b3a9ec8b146bb3c8a8bb85a69050337102eacd39ce7,
  0xfa1b57827c1923a40ae32795ee74695dc58dc40cdd8c9d5add19e57873ca3e68,
  0xa1f405f8c8b39072be5d2ac2c29e1328a816c7ae9762fe843972f7c0159b2832,
  0xd50a7074c848964a9ba0f42f07965238f2d5828895065750f8e975077b4d295d,
  0x46b1461ec811a26ad707a73045ef83ca235906a2f78b2eb4e2b904ad2a413f2d,
  0x4c9e141c00311d8c3efb57e034e117f4062810fb58eb67e95ce11a16d4e05da9,
  0xdc26ee89002e1dc398747f97ae614c8c3319ab42ac690c331bb6e82e734f8518,
  0x9488a32b135b0dee1d6208753a814681326082c1e2a61786e2b263d633499a46,
  0xeea561e3c85918c6301267af9790cf05cc4fc7ed255da83a79ba9307bad41a88,
  0xe68c7fcfcd5ee34f508ce546fc02b022741b0379eb78b1cb74f68d2b4a3fad6d,
  0xf02c7c27aad1cbf6c4e7ce884954db717a9059e8753a4856462be6d62d5a8625,
  0x47139ad12e3a765e7ba312a225e27478f572ac6221a630771c75119f30006376,
  0xb5b1daa594a96660e5bc1029695b9ce2e7d148a635f2d839dd32eeda1a1e3a70,
  0x33b782f32b58f2e55093e17a7615c04f5c875f612a98b6338daae26ea0d2846b,
  0xc961aabdab7bd5b689345eea2f1de24fdd8fdb6c07417da52babbcf2a57ff80c,
  0xc8237ac3f42e94d52d9d17013cb710423f609fca6f6a6f4b45325d9595d935a3,
  0xaf4f2968265cfcaa1b8742d2184b30c32e839e1ea96d2315c3642fb6cd6eb823,
  0xae428e97da9774a6760519e3467e82fa0983b8f9323f6c803c6d0b9948e2b366,
  0x7f6dc1236f96975b29877cf234f5f57a9e913f7b4d091d24d5ccc322f4e9cb3e,
  0x0e0ec606c00bce9876c084215ac61b05531c1fc18a1654c28416e3b9d290f86e,
  0xdf493915fc55beef251809ba6488b81b193ba98a0d700d229b31af3cdd3c86e3,
  0x2b6a9ca943e81b087d032ac9d74d796d4c3f58db2d1e91ca98f1ccf878c2f6e5,
  0x7e81d30e3ebf6e202057c39b4b079b72352792e8f0a9c5c12a4b875160d1e7de,
  0x09d9a6dbcd04b2b6244e3cb1c5276c7b7f886d3634e9dcd0960aad4ff8beb93d,
  0x75dcb1b39d3ff1a90b42e627ace06b1c473aea59aa82207eba21005b05a3e731,
  0x22488b8a40fe1d2a287ea6945f808540749fabf15284bb9ffcb51d2fa478dbcd,
  0xb358a10813d2c7b38ee431079ccdf02d8447f6518a0d2675c63ac044d5c0bb18,
  0x6c9b90a436c25df576ffff53a81afa2c7da86a51e0d092430faa38d936683e7b,
  0xe785b587fb126ffbbba99c07fc5b1cd8f457f120d7bd291b5aae90202591464b,
  0xade13d42497057d3f9b7a5562fa951a0a1d2200a93874e5dacf8f6b34485f1e8,
  0x01e7d9bb69cbfdcc1a5277a125a57126fafb0a016e007357f466e7eeb55af496,
  0x9ad7ccaf9cd4bd9dae818c1353c95a2ecf3de4d41da5845ca6a7dfea9902e1dc,
  0x42c07fa57052bf370cd1d34b238644add76dffe5644b3f891d8bae7810b53825,
  0x48a07608e65bb598ace7c2f85b9521d50cbe4a670923bff5839c5d4a7e391bb5,
  0xfda79f277cce73edc0e71d7878388e640e1135af03a741c3cc7ae52c46761485,
  0x42015d9a7304c371990dcedca3c70c65778c1185497432a974c71189333569a7,
  0xe4ff023de4e913b5ec50671642d4163d307f3f09f127d1291d35e20a6c192a00,
  0xb1b732a7f3f620b732aac2245add306944f1680ac17bbcad4b4020d4e65475ba,
  0x7a2042aa22ba62941ccba56ce57456514fd5230d8e0dad1cdb4352c3f61cd1a8,
  0x4d513caa9bb4a218294a87fb91b54275c41245c1a89fa8c555e9bfcfc21811ca,
  0x73c4316c03610cc9e9e4783adcc039bf1afce5ac10927b90e513cf8e0737ad2f,
  0x7c906fd4edc4118998fd98c7c3383c5bfd33c90e33ef8dc6f3ac37d33ac99d3c,
  0xa835d6fa8e1ebbd01f509e6efe7a68c45a307a06fc024b31cb6ebc0bddf0d317,
  0x39a1ddab6eab2411c665ab5988c8d39adffba49f18a128ceb57767b1b9ab4712,
  0x3e54d043091eab2489125328aa7dff23daba2fb83a927023118b30886c55ed5a,
  0x9475aaa7d24650613088f3715ab2491f79b10ed16a273af3c518996cc9e44a22,
  0x704c1accf1a5b8a0ca472542ad763700823cfd590a48ed7ea331e675633ddf07,
  0x4c9950a1b75f6ee4f9b86c43790956bddfdbd60a341619a5343087b27626480d,
  0x9da4ae72f561a87a31b7c5456811a012df0fb3b35defc32ff861649e0974c0d7,
  0xe7b61f145ac39fe2d24a2712e0c0f0a40270f86e9e86fd61dc593a1efbbed519,
  0xc4e9e13d15b2278c6b6055312aacf28beab14d3b8aeae6ed5488bfd45e5245ab,
  0x188f73b288e58025d7b96b10f2446550a7b27675ec23a7fbb3f0481c551cdb5f,
  0x5ea5f8ad3d6181fc71b15f344524e86f2b3b3b220c3f62dd3978048facae84c0,
  0x92e1dba4fbfb213f2d72372ecf65bb0fee70b725eb13ed989f9062007287a548,
  0x10fbbd4e1da0f582eb87b388278236172ca44a49a2cfda62bdb67a288bd9e999,
  0xebc7d83e44619c0da1ac4bc85316a2214346d6b6d3087599c1af692a25c2f07a,
  0x667fcb51a0d235aeb948272b96fe824d96720e32fb09e984b853dddbf95bfc06,
  0xf523ce834ddeec03b9520754fa200f02084e83926826812302bee93b735dc5d3,
  0xaca88be6e537bed4b49ea48d39ca4bfb056e6c88814d44e153dc3e519470029e,
  0x463ae1dd7b6dde8feca4a06d69f1e2c2f0425da0c66c586fde339f0025de2558,
  0x0a43be8bc4f0ea7d92d6dc39be2086bf38c22af2971c07204ebaf006c371f62c,
  0x3c97545ddd471f9323272cc790f4ee696fa788c3b325fa0daf7b2ef58bd82a03,
  0x69c7ecdb1b542d8981dac6c66c8e07d90b7d658874a1f7e582c42905be39caff,
  0x3a3e1bad51ecf65c6d7c6de425e1fcc7f4e0b4bbbde394fee98ffda2f6c03128,
  0x0c8b0c58df25bd72a35ebb1d3c8580fc460e90b17616dff36b37efa8962626d9,
  0x069d23dae2d75813edc271077bb8792d39cae65d19684276e68fec9c80d97267,
  0x71164a541affccf8ff388bfe9bcecf4e8b23c21fdb83ce8c642e92c47e176569,
  0xace2b990dad3ad591d79dc176ac122756e52140880bc449a7fd0a5a98c2977a1,
  0x1a966d0266a54d10e823bcb36a3d8655e3359cd9d48dac07007a6d062632ce14,
  0x007cd1e5b77ad19de2b655f4755146597eee0d3811e0921a640f2aa9bda8cb11,
  0xe6e6f953afb79bb4506c67731b4eadab91511832a82a58cd44db0603ebaef8e2,
  0x7d7f0026b10026defa48d8a986e9b6a294d860190624cd49fe23ba0d391af760,
  0xbf2dc519bad2c094a72253919d7eaa66fe371e18210d857e8f306b6e13d5fad0,
  0xe4a8fa1b0185b3e57ceed461a96e86283d1b874c35fe9c7710dc1cbe71a7a441,
  0xf98509aeb650c61049501dc1e2f242fc627ccff20a4f57b718489d1fc2e58fd2,
  0xe87cbcbe717172f83054801578445b4c8945b3d888d7fa3c6c87576e40b85d09,
  0x2aa8f4782abb80d0ce4f8ebe24ed306bca1b7aa384fe253b288fc981b7b69034,
  0x7fd1d957443f00008e0735a93d59e489729d4bf1dae536df160fca1864354ee5,
  0x7ca3e2fb6d5b37cfd7cc0939ee9213a697edc61babae639c2ebbc33b1ce7766b,
  0xf056aa1ff1f4977d1afb01521bfb70b44f6f9c11b58a6c7f1dc9d4d43c4fa9ae,
  0x46f797efdfd51b277f535fcd65c42305e420c9461c9809027daeb0c69a1fe72c,
  0x74336937b7d79d461870a66d2f4a45029fc7a0342801e8b1ea3a20108ae256e1,
  0x5c8529a67cc74ab04c1e450c5f017a7d6e95969f766fd8b2d8ce4c829df9520e,
  0xd65561d71169810505520c783ca13908a7b8a42eeb209934e2c8dabeca8cd856,
  0x0425d9e9c1ae05f1d7cf6867f9a2045738bda5dacb28c2a2d56208e54e278e42,
  0x73b2d28c4261be5a0e21cfe64371e893cf9c34b216293fa3bc0ff3fb85ac3090,
  0x5796d38076b911118b204a454ff8643c34d04ae9a4de99d3cccc52543aad27e5,
  0xf909a066de0abea9065963b1866d827f8d42f97d76e94d363ceca1ed55d553af,
  0xb97fe2c4b34e4f428bb1b1355671796b2db897e9f5242d81ae7de44f09f996c7,
  0xb2249fe7f524cfe3ffb61a5d32070f992f07a483b66f0bfcf6a8bf3a7af62c5e,
  0xf791a365e97b21865c27fcef73b41058ff02ff2d9a1620459098b3d53ae262b7,
  0x0f09cf5e3717f07c2610565f709e20ed296a361c7d1b88d5b47127585d981da0,
  0x35b0c8a9612da02cb3f06ea524f82ba9c0c5f92c0f11f194b3c5bf4df048980e,
  0xa493a07b469893a49dc798d26931e994b536ce0612638b25aa0a789d857e710e,
  0x7be809e0e5fe426016fd1f4e68543526f449406dda5404d127981cd2a06fbd65,
  0x62da569b2415c70ebbba23352f0365a5f1a5df698a356b806cad17799d02b036,
  0x2e1fc07532fbdf631b89fe116023a80c5a120f95ce1e09f567b5d5f6b8e47166,
  0xcd7db9c620044c3b2777af317ca14f687df2dc9bc72def6e2cfd9ececfdb9caa,
  0x2e234d49b999fea05384dd3ff5bafa851a45bcb12b7e6e2cf42f9cb446e52b45,
  0xdcaf78b0998709c5ceb279fb79671d8a04076ceabd81e0a84f3bd5802db72f53,
  0xefe5c269cb3bd632319dc257b88724f6294135c901391ab254535e6a6d5ffe35,
  0x6ad15c0b4be17cea9b3e1c8c778de14bbc988e0bea51bee1cbab5fd3dedf44ea,
  0x2b5ce90e215d93af4af3686ddbe82fe1f141d2268891bb4ba87594643f13a7da,
  0x4c9e591369cd1e4ee94a3236a3794f7165984f843635ecd3fb72d3acb46d76ec,
  0x302d3f47bf954c2888845e8f3729a3563d4e150742e73e697164861643bd0c94,
  0x0e1a5a4188795d425506b449a3e9d6c2cdfc367ef1180d7d7fa21cc2831b815c,
  0x364610746552df66f4e26c0c64fd97d4bbe490491125e7518b7703afa4f091ba,
  0x7e6a54609db99eaf84de194d9823c8fa91ea757d2fc55ccf641b1d8cf33bbde2,
  0xb1af38ffb6b9199223c6b22bc5ab35f30592aee8212ad357993c0c8508f82380,
  0xe7efec5f430095461aaa485a68badf2854bb51cae9b07ed7a4c960711180aa15,
  0xf0367aef0599178c9ed93b037c11114c2933807e54e82e3ccc9a3c5720e69a69,
  0xfc8b429a12001ed38c2ef13098c98706ec15184f44dcc1fc5dfe1b7817999c0c,
  0x2f899ad3188adbf53174848136ca2a6a04e4eaa8e12ec5d338188426512b3673,
  0xe9f1ba53383a6ef1adaefda7b855ff2f26b3118c84f886b50feb7a53c807f7b5,
  0xa359a02925eb3ef9c2362e55aca17524c7b24d6754cf21028e78c750f8a09c67,
  0xe216972687cb53859a1d33cea7dbdd482a99a83eeef35a1819ad245f2c725983,
  0x3a072aeb38d92c9834af109cf3587fb6ad480b5fd5eb32597d70f5872000bf4c,
  0x479397c9e6413181c82c49aeadfaffabdc0c97126ac6c7ff2af44f23c8a3dad3,
  0x82da31d802fcd95c878492d792e060e442dd1ed17606546914361d1822217101,
  0xf11b6b02291de4d833b24344257e7f8c0cc6b5cedac68c809c50ba7a1da806ee,
  0x91efff6ca910b930d3a80c669a9c9d52cb0b6a79f09fedf7e4910e59e282e898,
  0x31858e23582b49d7fdd98f07f915af8ee0d8b1b90b67d12341acdf3520231eaa,
  0x6a4ffbdc227ac32d38322b17ab140d947113a9610b4a0ff0e691d9c80714d747,
  0x0cfcd87110c7a127d52fc52201ca900d1ba4f3304f3561bbaa04a2c7e24b92c5,
  0xfb3d8806c6644d9d58fd50885252a1d5567c524eceef3254639f3d769d571329,
  0x45a70f94698d4f935f5c05647cd26915b995f3d8712382b8836711e4aa6d9ec4,
  0x80ca787348ed04e9de5c8c1efd49e1cc3d8252bc4434427d389ceb0a2a52bd67,
  0x36899ac4e32d7d35b1fd94bff891fe37e3c425fd515263b8a5116cabe12aff0a,
  0x6e2a176e684651a1a556480a628d660f4942cb95c87b35b7f9771dc563546186,
  0xff9ee56f5acc1db4da9e056a7549ac78d9152eb216a6d33a29599650e7505b3d,
  0xc3837fa183eb82eff2581bc005659459d21aaa274e976cd01fac444278043a27,
  0x9091e1f345b283a30b09be9bdc4ebe8cab9e0851fc8cc308a58efe68733ab5ac,
  0xcb6f97b20fc91b58be407fafdfe0704ba7d6d4886a6eae0b4000a48f2eee62ed,
  0x407441afeed14b601bc1ecf69b3aa5bdf562628c7d2c43c4d5e33db2812141b5,
  0xc962b7ded44be1a34f387728964bcb4ee864f40857a5a7db0ef82b7ed0298b54,
  0xe2b0e1f2a4cf701f962cd85299010f746fb7cfa6f70e266f162ab0b9c5968449,
  0xedcf74bb42e09229bb2a30001ee7cca462a4b3f7673f739d7ef21c1ff29828da,
  0xe16be6fe1a92bd1cb9862ba196e4baabecd46d4f7c776207a368c0b87c1d1a02,
  0x38f7699bec6f5ad4e82560b563ee7db4508659b89c3e7d8db5ac8dfa83a36be8,
  0x480e25af4b4767297c3db81b85d7d083b90d1c38b1d0e444dd2be1c2a092b405,
  0xecb75ddb31fc7aae66cfa21bea311ebca7b737e93296cf2258dba7807852d1af,
  0x6d5cfc42fb7e1a4fd8d11c047a982004e9dbdc83165f9775003da093c5c45bd5,
  0x088809bc147199b59b90b2b1a70b970526d0d156366f87e522bff3e6c2a6dc04,
  0x293be8785427ec9b67556168ad42f27a6ea02ef640c8d0bc00047d77e28fffdb,
  0x5575bc7a697751f4ecbabcb94ce189150cdc8015dc18e56c425b107d28b49143,
  0xd2def52815e2a7d16c64b97198c07b3f34d3481d656210b0ff257d80ca9aca6f,
  0x85447e7edfe536b5621cf177f9aab709c245020bd10393abdcd3c66693c0c045,
  0x4e8ff8650ea6608ceb1ab16ef7c2bf147b2aac10940d16e71dd1dadf222d90f6,
  0xb488c7728626e164836fe2673dbc9f8d7410bea9611633ce72f6d3ad12bbfa25,
  0xd3be9e17078bf4038c3044eb3d14765170cc0511940711e736797a3d851c8ef8,
  0x7398075835b39997a7ed9e1c5e118cb3b0759d1921d5be89ada6a6facc5da617,
  0x8ae6cedead91ca15414f339e6fe4c587786b775319974a83accfbb75ea674c41,
  0x3943325971501428b53c28735dac77331b5b50e56af28f6cb81ae8a042649a70,
  0xd44538b7f360c2f3c349a10d9d7dd6afdd4d2ff40a4deaf72423bb1c572be102,
  0x1b6701a4ace2c1eb190933e948a0d73f678887a9114ad5159fd0d89c2f93b227,
  0x68113800380724a1f39516b69feed2359ce117941545bf7b6db99e1d9ad764b3,
  0x7d2597a880c1e45a261080e0d02ae7275090748c3a7746cb1bde1a6c4d89a46c,
  0xe35270f5317d1d9e479eb2c5ef58bc21903a6991d708e3c11f80ae16e4d5fa83,
  0xcfcf9eb444a07abe5f0f997106b5e154487eff382902d836c7780e14766ad796,
  0x9c0c720a10c681913e8da7260211e5b4a9d2ecb60a5791a6e005d360130674f6,
  0x694c37e298e70b79b30f6f7ecffd17f941663c2a1d70323990152ea112cfc570,
  0x577cee767a10f452d3b889c872c09e50c548c503ceb831462ab9aab8f0efcfb1,
  0xea264a6f2666037279c5f69da1804c0d1efa6033b26ac7c31557da21aa9957d7,
  0x00dc48a538ce29c137bf924fd40da8effd974591bf05f0535fd253d77273bb07,
  0xe121f90223d7ddf2162b6bc05c55095aaec3c498e05e6cc751160bf647cfe418,
  0x581eb384e616fe5f38d82bb2cc2ffd862a203b96a858741d3564223e4c4a03b3,
  0xdb6ef60ff8771d87576cb6067a7c6e2c7ddf2fcb91fb2c9a01d6b29ce2d5d4e6,
  0xdb5fc32f74cb103c273b7dc1569069efcc32146fbd4820a92d56196a02195a20,
  0xb1a1a97858304e967fc6b20fd949f4e31f2618550102dc3cac97ffc334633b20,
  0x5ed63cd30b95f67b65f2752f19a0398d6c6ee47d425145038ba6e6e92540944f,
  0xdd3924bfbe0d8767646ca0c4b4e6d6324304a148f0f205640da7771f88c9d4b5,
  0xefde25218a1d647e286bbc3159ba18999c48f9235f23801effd0d989bb5249b1,
  0xb93ab5d4bd6ca935ba7e03f74d5dfac9e1779d2e1d7252e4d92f37ae47ab034c,
  0x3204b99127d86be3a483d9bd56b8e81c0864e5ec01dcafe98da02dd84e02b7cb,
  0xeaaa7a17b89c0ab7d33c47b2a88ebe1dc377e54765018ec08d4a4890c0258ec3,
  0xe00f6612e7a8d5bd68ff3123c0b69515aa6c02e1af0d1e840b8c8a6d60ab9187,
  0x746d2e057670c3e7e1175f0b23b3bf49a623ff05a45fbe03abbf70b7b5368922,
  0x1f4d402af00953b482d81b5ceb646895f20c4fa7e6b60248ee04e4cc54124f52,
  0xf669a2cc9b56005e63ccf6f363bb5a8140f5728b00a52e120c32c5be81f65d80,
  0x66ca210c5f87bcd970a159cb78eef22fc235723dbaf57d83cb091336240b66d5,
  0x4fab9fffce711f94a3c3596d416f025c5dde3a5ccb4a0292cd6d0c2c45b5c96a,
  0xe3896bd86afcc8dfc89aa642331aa2617bf40cfaf2bf0e3b40b16367c1b8e957,
  0x8eb4685df9a4e95829bec960f431f8d677219f1646306f40ed761df46e0aae74,
  0xd3e920c6e74099164a6cbca2c4a323b5ab3857c503f94e5a2247f87e9571e969,
  0xd440dc77c3181d68c45bf777c52ebb856f8bd163c4c5375881d7c30147bbbdff,
  0xc51e57c7df730819ac7eaad1326f12058422d80b97cda9731ec3f7aab4e8d4de,
  0xe536ace719a1024d7b05758dffdd7be2645cb214265dc8d72c58125da3295500,
  0x2631201ffa645a2f3878f901b66da9c0cbc335a2792b90d584e1c25b9c2c237f,
  0xf92139132153bbebf188d274907d409cf88f2094c0b4c4cb77097fd475094dd4,
  0x5e632e0da37c5d7f3df237d819a1863164c4d00c280f0f2e703709bc99b2b275,
  0x83f0eb1d98a3f714df76f01ec29ae81c5ce490ca89eef23b33142c049d830194,
  0x06e68a38bf299e7609bf48893be1f1119e25523330bed0f66b37814182552d80,
  0xc4fed19204ca5bd4fefd1ee224a42209124e0f67137a3175b59d2c0e10e8af28,
  0xdc2cb4b8079f0a737f2d92c897cfd96157da900acd5d64c65bd76bab50342619,
  0x46a0dc6945f339022f4ef11b71079655cb9f615ca9d4b32299b8030bf1cd4164,
  0x9cf1ba1b20c6fb995557e1fd6b80bd9f0f41b766ac75ef53b1a1500c88fea3bc,
  0xfffa3881c622f7c89d06de66fbb3a15f8c8228c82571755279cc9ffb4a0e9b0e,
  0x42ef83947e73ac63c2c65744a7d72ae98dcb8039a1119c3640ed133465de3ebb,
  0x25d71c9b4a473904a44949d76b9d97994f34890e8cfc7c4652ab100a3db3a2b9,
  0xb107e593585cad4b995262123dbeb0e1f8b3a1b771f83be396e4fd70b888c3ec,
  0xdc0647d16e7edc87ac56e217ee186025890f67cfa1061249b310a77bd87cd42a,
  0xd422ceef867db15e770256fa95ca4b30901cce3632953f11876f66f4841222ef,
  0xe403206da6be31dc6324c280cc41831f87a0c9b315749bbc1cdeccf5a522890e,
  0x89e107f60c47ebaa2bb88724d32863be2aa1cf4939e29255deb680fcb55a51ab,
  0x1bfd4cb013bf7b4df65de711c6466df351f607a17d2bc630c4d4574287303f6d,
  0xd0a03029fa7c7b3a21a6dfcc9a475bc4e6d0cf6a5b0b2fad20f32924f9cf3b4b,
  0xcde9942a16df5e918f4bb46545187a7c7824771c0db7b609f4f78e8d221bf167,
  0xa7434cca3a3448bd20182ffce34daa0cd838a881e647197c88ebb44e8e575a26,
  0xfb18b230e26f60db8aafdaaee26dbc14f10155ffcfb8677ea6d233901671671f,
  0x78f598d1aedadb1924ca05ccb88d1607ee4302a58cb5c1a56840b97a246a434c,
  0x43bc4b129da3c35c7e875eef3c3745bb45122550e80c8de7d54afc6420133336,
  0xab15db4c7412a279b1ba1fb5535f53d1a4310fa178811518c1f88304f43afc19,
  0x8a42474c71e6ff495bc54b7c2af373c46ad75931f28b54f13bff38ac4e84484b,
  0x762a9503366e7719e143e0c02e92f506e696c20dd159c587cb86267b693c9182,
  0x31153a1eaddcdf330b8d66f8167835f9907e910cdeb0ae83e168defdd877e748,
  0xa105d938e1b38290fac097358e6bf82f7fc9d05f95b998626ec3310181d19b53,
  0xdaba34c72155d0ee3d0af29f1023d07b0bb36afd6d27c68cede15f25dd2380d1,
  0x6c46d0c450bd469bf36927959b408682bb4129bf5061201465fad5d6624e7e64,
  0xeb6cf0a7a85891ec03fc0713250562ef503240e588976af99f8ffd6d2d397332,
  0x1e89a342b78f710e6fae7aec78a446d2165982de9ddbcf6f9395b38276aeae21,
  0x90e8ae44eb646d816c8c6466950e9dc32c59d2ec032c34e49979597998c2981c,
  0xad52e27106f70d8d934e74a9a4b6cfb6ff1c5ca6db0da60e6d136a64e7c3c94a,
  0x51a5fa5097170f6803a863fe76741f2c2de5fa947aa75c82153cb8ce2709b535,
  0x28ed2a6af0d7c347dd2c9834a5b442a1fb0a5cb191ffd390c8f9cc93a45899bd,
  0x4b5ff2099a16fe71d8d8c0df57c221ecd845f5f53f6590814b9c521b3039619f,
  0x778c70b99d32c38da1c9f5f416b53bca6e73588e3b784404d5c972e7181e3de3,
  0x6b9863d5ca8068b0d28651d956c2147f23d295d2d625690817ea749dccb5c516,
  0x3b90ca5ba02ce233bca921bb11e41f568b47dbaed94b962e448c7a6c5d447a6e,
  0x319e4ea0596568b4c7cba4d9629f962160a4bc783d3a5dfda8ee30184d3c8eb3,
  0x0a83ace1a9decd6acf7a988e8f053b572cbaca6690a0a78a60d3a9111ccb0eda,
  0x7d8cad1397833273b25d991754697520eceae177e58729ad1fbbc2943acfc21a,
  0x2d70df319a66784193fc5788bc84a8e208ae309b999dcc4d1668de9d9e73b7dd,
  0x81f60575fd6ad95241a8b91a25cb9622393d120266a9ebfd5087b1a0009dcf23,
  0x2e6429eb27762879c7b5471707f2d916cc352a00426905ec155c2929a063d4fa,
  0xed569ddbaaffa0fc84def531e8eec98b592fbfbdfa3f5d351eb0aad9b31216c5,
  0xe437150335118288351d5b491277ba9a7f6d5a958cd70bb9a97a82e42c989f5b,
  0x2ed43f31ef5d219bb50d2b45e9ea217e2ab801fe25401fe3c60c5872483cc2e3,
  0x37dcd9441e65d60c5d5895924faaf1369082681a00e295fbe3ad1ed3563cb9e4,
  0x40007fa91b98d9a55686315a1e89ab5b0c8fa1942e7174b929457c277112d972,
  0xb4aa4ca46b9a96a8bb1a64981d4e64450e09868ab9a7101187ebab84f7f8c67d,
  0x7f57c2491369eb948e68e28eb300ad9ebc09b52d6c779d3d884ab32a2546dd39,
  0x5f836ab364b799b52325b996c95327cd3132ca21710ef1259ab6ca0005fe04f1,
  0x1e4c9f75a7bcb8eb4df8588dc86f1b8b8640dac9578dac2c5eab8ee1564db9bd,
  0x202044e03fd99de2fd38452c9ad4582070eafaaebb32271dc9382a410ec7d363,
  0x0719fcfa979fb5a6e9dd8c465f3ff4a6471224900a6d1c65b9557cf2c8d3e9bd,
  0x82c57017013c117afb0dcaff455633decdaad4ce09b04da34aa16cc476dcf9be,
  0x25e4ba5f710b0cac1a98195c06a1e6a288995717038e6ece8b74fefd64fdb87c,
  0xc3c020d859de3861378b3e81eaf99245498262d59a6c455a87c4f76e5b67986e,
  0x0968040939363c477b1ede8f5e47a844fe9ab7ae3f9bbc5f6d7c45695014fadd,
  0x89836b3cc24bbbd3df65b8fcba40acb5aa74c7eddc82a854e3c704d6e4b7f006,
  0x8de910e0db56928b8d843ea1f5b284864a97babe2c2f3053edaffa340f41789e,
  0xe777e8c520e2866d8ea118c9a4f87960d146a31c72cba5b2ea0b140b3f36e699,
  0x0fddfec695c543e6a2cdcd167b6984f934a7bb7eb401d8089128b63f88ac9ba9,
  0x28658d2917e5b27e603f701478f3cac2eaeebae4783de2d9f7706b2775db7fd9,
  0xbfcd7d09ed5205dc506c46f925f6402316940c3f8ea8d0965008447a0f7be7af,
  0xfb653d5c60311da6c4118e5a79b3dddf0da099ac404e206d7491c9cb38fbbf40,
  0x0aa55a9cb7d1f0b36eb5e227e57e26914fa19296d114c0c9d277ad932b90f55d,
  0xb08a8d1165e6f1a5f1434938499512e5587bf6bf96467424b27159ff17bf2c33,
  0x256dffa4d49123df32d07a7ab7f8462b370848e87d1f0e9e5e898a8d3ff4e7d7,
  0xa8dd94094476f4ed0c8e440bf46cca7476a8fd19b0475f277e3294d80d7be1d9,
  0x79df3ee0a10130314243635c67f8af67d261f6cc2c7ebbd38171d2800aec0a89,
  0xfa7263257111ea36a787268757c0dc22b762dcb06dac3d338c7c768c20d9f4e3,
  0x5e4d9365bcfd995b26583a5cafff05c351d56cdb76a238f261e2f6156735e170,
  0xfd2d601d268e792ebf40143919cadb2bec021b9a703538890d46cccc79b71fcd,
  0x1459fb2ff13fe407870e47750d3c751cb4dec77ee8d997b451bada603e85072f,
  0xaa576cd1ef2cb145afd57d84c575965efc63471933d738e85b407fc786f3b9b8,
  0x20bf7a582a38c95d0555b279607043d8ad74771c70ef61672dd2de1d0fd6a1d3,
  0x8ac9b65785e6be266d9a96940caf3b88dcc64107c8e17bf74cda83e891827ad1,
  0x4cbe96913d84ced0f43cf20b46b2cebf67978745de9e23d6d78be1cf0c4119fa,
  0xd763748bf157cb723e1e68dbb7119f3bcd62a7749a3b9bf9c465c64ac86e231c,
  0x6d4b3d7563dfff4a42c78b40f312a61fbb0972d58748ee11f058ea13b1248b82,
  0xefb43f1ff7aeab8eb0cd5d6a18b0b0cf77a1470b509bcda96559de599e284113,
  0xf3f55f4d19aca23653bf0589a423a04875637f95d7fa2d1663d1a2578c24aedc,
  0xaf3bceb3dd256c35cf8ca95c3badf894ff639ba8e6cac96e4bfb65ba44c9cee6,
  0xbd17d28a3ed32adf1f0993e4ddb76d1cf5d19578bd41f94611e21a49afb05b85,
  0x9b3983c2972f6d9daf8277b96aeadaade7d2f78a66486f5fba7aabad0081da72,
  0x709912199e98adc4447db87b6bf3a3a924872f3165cf9f8dd4463241bd1e6cab,
  0x39a90df112be3f621487b1f240bdcfa8bcb51cd656ccc6b912b8e7bc1aeae79c,
  0xd9cceb0c856cd386126458e24b0fa8c90edaddc1fe0537f58669221787e5231d,
  0x51eac69a678601229263516e5d0d0a8fc32a9a738a825655fa778b0fc311104f,
  0x1ea38c6ac54d834bb8528b612b57bc236785ea641a1dc199ede2a9685b7b939f,
  0x0b3b15a7bd37a192e345da4243f64a3e0ad43677b493085bffea45e7e037959c,
  0x741bcdc3a8ab03a8bb15b8f145567fadc423b3fb93cae51c029f59bd93853513,
  0xf760a6d2b712c7cb4f6bb87031bd88f4e7e2a8c17a86661b690a6c3d0d0a4228,
  0x359019c967acd06376e5a549d5791a4140d6ba54c5e335f988d3946325e89463,
  0x81a65bb66b3dae8f5f733be3aa37db37132f3b968a62fea250fe1241b849c3d0,
  0xaa763afa0dda4e66c2f369d2cabc855509150065638454d6812f257bb0b443f4,
  0x7531c21a699e27d3b6108157d8c2268f9eedfdf93b062635b2d032adf4796127,
  0x74f9ba9192d20120d7c5c2f826e2bcd19cbaa2e2b269f7a111f501a1928c3e74
]

/-! ### 2b. `769`-Point Affine Doubling Chain Verification -/

private def checkChain769Start : Bool :=
  match chain769 with
  | [] => false
  | (ax, ay) :: _ =>
      let J := jacSMul 256 chain769Start (Secp256k1.Gx, Secp256k1.Gy, 1)
      decide (ax < Secp256k1.p) && decide (ay < Secp256k1.p) &&
      decide (J.2.2 % Secp256k1.p ≠ 0) &&
      decide (J.1 % Secp256k1.p = (ax * J.2.2 ^ 2) % Secp256k1.p) &&
      decide (J.2.1 % Secp256k1.p = (ay * J.2.2 ^ 3) % Secp256k1.p)

private def checkAffDblP3 (P₁ P₂ : ℕ × ℕ) : Bool :=
  let (x₁, y₁) := P₁
  let (x₂, y₂) := P₂
  let s := (3 * ((x₁ * x₁) % Secp256k1.p)) % Secp256k1.p
  let d := (2 * y₁) % Secp256k1.p
  decide (x₂ < Secp256k1.p) && decide (y₂ < Secp256k1.p) && decide (y₁ ≠ 0) &&
  decide ((s * s) % Secp256k1.p = (((d * d) % Secp256k1.p) * ((x₂ + 2 * x₁) % Secp256k1.p)) % Secp256k1.p) &&
  decide ((d * ((y₂ + y₁) % Secp256k1.p)) % Secp256k1.p = (s * msub x₁ x₂) % Secp256k1.p)

private def checkChain769 : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, [(x₁, y₁)] =>
      decide (2 ^ 256 - Secp256k1.n ≤ k) && decide (k < Secp256k1.n) &&
      decide (x₁ < Secp256k1.p) && decide (y₁ < Secp256k1.p)
  | k, (x₁, y₁) :: (x₂, y₂) :: rest =>
      decide (2 ^ 256 - Secp256k1.n ≤ k) && decide (k < Secp256k1.n) &&
      checkAffDblP3 (x₁, y₁) (x₂, y₂) &&
      checkChain769 ((2 * k) % Secp256k1.n) ((x₂, y₂) :: rest)

private def chain769WithK : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | k, (ax, ay) :: rest => (k, ax, ay) :: chain769WithK ((2 * k) % Secp256k1.n) rest

private def chain769K : List (ℕ × ℕ × ℕ) := chain769WithK chain769Start chain769

private theorem chain769_len : chain769.length = 769 := by decide
private theorem colMasks769_len : colMasks769.length = 769 := by decide
private theorem chain769Start_ok : checkChain769Start = true := by decide +kernel
private theorem chain769_ok : checkChain769 chain769Start chain769 = true := by decide +kernel

private theorem chain769WithK_length : ∀ (k : ℕ) (L : List (ℕ × ℕ)),
    (chain769WithK k L).length = L.length
  | _, [] => rfl
  | k, _ :: rest => by simp [chain769WithK, chain769WithK_length ((2 * k) % Secp256k1.n) rest]

private theorem chain769K_len : chain769K.length = 769 := by
  rw [chain769K, chain769WithK_length, chain769_len]

private theorem msub_cast_p3 (a b : ℕ) :
    ((msub a b : ℕ) : ZMod Secp256k1.p) = (a : ZMod Secp256k1.p) - (b : ZMod Secp256k1.p) := by
  unfold msub
  have hbp : b % Secp256k1.p ≤ Secp256k1.p := le_of_lt (Nat.mod_lt b Secp256k1.p_prime.pos)
  have hle : b % Secp256k1.p ≤ a % Secp256k1.p + Secp256k1.p :=
    le_trans hbp (Nat.le_add_left Secp256k1.p (a % Secp256k1.p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private theorem zmod_eq_of_mod_eq_p3 {a b : ℕ} (h : a % Secp256k1.p = b % Secp256k1.p) :
    (a : ZMod Secp256k1.p) = (b : ZMod Secp256k1.p) := by
  rw [← ZMod.natCast_mod a Secp256k1.p, ← ZMod.natCast_mod b Secp256k1.p, h]

private theorem two_ne_zero_zmod_p3 : (2 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h0
  have hle : Secp256k1.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < Secp256k1.p := by decide
  omega

private theorem affDblP3_sound {P₁ P₂ : ℕ × ℕ}
    (hy₁ : P₁.2 < Secp256k1.p)
    (hns₁ : affCurve.Nonsingular (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p))
    (hstep : checkAffDblP3 P₁ P₂ = true) :
    P₂.1 < Secp256k1.p ∧ P₂.2 < Secp256k1.p ∧
    ∃ hns₂ : affCurve.Nonsingular (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p),
      (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p) hns₁) +
        (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p) hns₁) =
        WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p) hns₂ := by
  rcases P₁ with ⟨x₁, y₁⟩; rcases P₂ with ⟨x₂, y₂⟩
  dsimp only at hy₁ hns₁ ⊢
  unfold checkAffDblP3 at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hx₂, hy₂⟩, hy₁_ne0⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hx₂, hy₂, ?_⟩
  have hy₁_z_ne : (y₁ : ZMod Secp256k1.p) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hy₁, ZMod.val_zero] at hv; exact hy₁_ne0 hv
  have h2y₁_ne : (2 : ZMod Secp256k1.p) * (y₁ : ZMod Secp256k1.p) ≠ 0 :=
    mul_ne_zero two_ne_zero_zmod_p3 hy₁_z_ne
  have hnegY : affCurve.negY (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) = -(y₁ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.negY]; have ha1 : affCurve.a₁ = 0 := rfl; have ha3 : affCurve.a₃ = 0 := rfl
    rw [ha1, ha3]; ring
  have hyneg : (y₁ : ZMod Secp256k1.p) ≠ affCurve.negY (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) := by
    rw [hnegY]; intro heq; apply h2y₁_ne; linear_combination heq
  have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns₁) (h₂ := hns₁)
  have hsl : affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) =
      3 * (x₁ : ZMod Secp256k1.p) ^ 2 / (2 * (y₁ : ZMod Secp256k1.p)) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, hnegY]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha2 : affCurve.a₂ = 0 := rfl; have ha4 : affCurve.a₄ = 0 := rfl
    rw [ha1, ha2, ha4]; congr 1 <;> ring
  have hX_z : (3 * ((x₁ : ZMod Secp256k1.p) * (x₁ : ZMod Secp256k1.p))) * (3 * ((x₁ : ZMod Secp256k1.p) * (x₁ : ZMod Secp256k1.p))) =
      ((2 * (y₁ : ZMod Secp256k1.p)) * (2 * (y₁ : ZMod Secp256k1.p))) * ((x₂ : ZMod Secp256k1.p) + 2 * (x₁ : ZMod Secp256k1.p)) := by
    have hz := zmod_eq_of_mod_eq_p3 hX_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat] using hz
  have hY_z : (2 * (y₁ : ZMod Secp256k1.p)) * ((y₂ : ZMod Secp256k1.p) + (y₁ : ZMod Secp256k1.p)) =
      (3 * ((x₁ : ZMod Secp256k1.p) * (x₁ : ZMod Secp256k1.p))) * ((x₁ : ZMod Secp256k1.p) - (x₂ : ZMod Secp256k1.p)) := by
    have hz := zmod_eq_of_mod_eq_p3 hY_mod
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat, msub_cast_p3] using hz
  have haddX_eq : affCurve.addX (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p)
      (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)) = (x₂ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha2 : affCurve.a₂ = 0 := rfl; rw [ha1, ha2]
    field_simp [two_ne_zero_zmod_p3, hy₁_z_ne]; linear_combination hX_z
  have haddY_eq : affCurve.addY (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)
      (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)) = (y₂ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, haddX_eq, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha3 : affCurve.a₃ = 0 := rfl; rw [ha1, ha3]
    field_simp [two_ne_zero_zmod_p3, hy₁_z_ne]; linear_combination -hY_z
  have hns_add : affCurve.Nonsingular
      (affCurve.addX (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p)
        (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)))
      (affCurve.addY (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)
        (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p))) :=
    WeierstrassCurve.Affine.nonsingular_add hns₁ hns₁ (fun ⟨_, h⟩ => hyneg h)
  have hns₂ : affCurve.Nonsingular (x₂ : ZMod Secp256k1.p) (y₂ : ZMod Secp256k1.p) := by
    rw [← haddX_eq, ← haddY_eq]; exact hns_add
  refine ⟨hns₂, ?_⟩
  rw [hadd]
  have hsome_eq : ∀ {a₁ a₂ b₁ b₂ : ZMod Secp256k1.p} {ha : affCurve.Nonsingular a₁ b₁} {hb : affCurve.Nonsingular a₂ b₂},
      a₁ = a₂ → b₁ = b₂ → WeierstrassCurve.Affine.Point.some a₁ b₁ ha = WeierstrassCurve.Affine.Point.some a₂ b₂ hb := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hsome_eq haddX_eq haddY_eq

private theorem chain769WithK_represents_aux :
    ∀ (l : List (ℕ × ℕ)) (k : ℕ),
      checkChain769 k l = true →
      (match l with
       | [] => True
       | (x₁, y₁) :: _ =>
           x₁ < Secp256k1.p ∧ y₁ < Secp256k1.p ∧
           ∃ hns : affCurve.Nonsingular (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p),
             ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 =
               WeierstrassCurve.Affine.Point.some (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) hns) →
      ∀ entry ∈ chain769WithK k l,
        2 ^ 256 - Secp256k1.n ≤ entry.1 ∧ entry.1 < Secp256k1.n ∧
        entry.2.1 < Secp256k1.p ∧ entry.2.2 < Secp256k1.p ∧
        ∃ hns : affCurve.Nonsingular (entry.2.1 : ZMod Secp256k1.p) (entry.2.2 : ZMod Secp256k1.p),
          ((entry.1 : ZMod Secp256k1.n) • Secp256k1.gen).1 =
            WeierstrassCurve.Affine.Point.some (entry.2.1 : ZMod Secp256k1.p) (entry.2.2 : ZMod Secp256k1.p) hns
  | [], _, _, _, _, hmem => by simp [chain769WithK] at hmem
  | [(x₁, y₁)], k, hchk, hhead, entry, hmem => by
      simp only [chain769WithK, List.mem_singleton] at hmem
      subst hmem
      simp only [checkChain769, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hlo, hhi⟩, _⟩, _⟩
      exact ⟨hlo, hhi, hhead⟩
  | (x₁, y₁) :: (x₂, y₂) :: rest, k, hchk, hhead, entry, hmem => by
      rw [chain769WithK, List.mem_cons] at hmem
      simp only [checkChain769, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨hlo, hhi⟩, hstep⟩, hrest⟩
      rcases hmem with rfl | hmem_rest
      · exact ⟨hlo, hhi, hhead⟩
      · rcases hhead with ⟨_, hy₁, hns₁, hpt₁⟩
        obtain ⟨hx₂, hy₂, hns₂, hdbl⟩ := affDblP3_sound hy₁ hns₁ hstep
        have hpt₂ : ((((2 * k) % Secp256k1.n : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
            WeierstrassCurve.Affine.Point.some (x₂ : ZMod Secp256k1.p) (y₂ : ZMod Secp256k1.p) hns₂ := by
          have hk_eq : (((2 * k) % Secp256k1.n : ℕ) : ZMod Secp256k1.n) =
              (k : ZMod Secp256k1.n) + (k : ZMod Secp256k1.n) := by
            rw [ZMod.natCast_mod, two_mul, Nat.cast_add]
          rw [hk_eq, add_smul]
          change ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 + ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 = _
          rw [hpt₁, hdbl]
        exact chain769WithK_represents_aux ((x₂, y₂) :: rest) ((2 * k) % Secp256k1.n) hrest
          ⟨hx₂, hy₂, hns₂, hpt₂⟩ entry hmem_rest

private theorem chain769K_mem_represents :
    ∀ entry ∈ chain769K,
      2 ^ 256 - Secp256k1.n ≤ entry.1 ∧ entry.1 < Secp256k1.n ∧
      entry.2.1 < Secp256k1.p ∧ entry.2.2 < Secp256k1.p ∧
      ∃ hns : affCurve.Nonsingular (entry.2.1 : ZMod Secp256k1.p) (entry.2.2 : ZMod Secp256k1.p),
        ((entry.1 : ZMod Secp256k1.n) • Secp256k1.gen).1 =
          WeierstrassCurve.Affine.Point.some (entry.2.1 : ZMod Secp256k1.p) (entry.2.2 : ZMod Secp256k1.p) hns := by
  apply chain769WithK_represents_aux chain769 chain769Start chain769_ok
  cases hch : chain769 with
  | nil => trivial
  | cons hd tl =>
      rcases hd with ⟨ax, ay⟩
      have hchk := chain769Start_ok
      unfold checkChain769Start at hchk
      rw [hch] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨haxp, hayp⟩, hZne_m⟩, hX_m⟩, hY_m⟩
      refine ⟨haxp, hayp, ?_⟩
      have hhi : chain769Start < Secp256k1.n := by decide
      have hrep := jacRep_smul_G 256 chain769Start (lt_trans hhi Secp256k1.n_bit_bounds.2)
      set J := jacSMul 256 chain769Start (Secp256k1.Gx, Secp256k1.Gy, 1)
      have hZne : (J.2.2 : ZMod Secp256k1.p) ≠ 0 := by
        intro h0
        exact hZne_m (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ Secp256k1.p).mp h0))
      rcases hrep with ⟨hZ0, _⟩ | ⟨px, py, hns, _, hpt, hX, hY⟩
      · exact absurd hZ0 hZne
      · have hXc : (J.1 : ZMod Secp256k1.p) = (ax : ZMod Secp256k1.p) * (J.2.2 : ZMod Secp256k1.p) ^ 2 := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq_p3 hX_m
        have hYc : (J.2.1 : ZMod Secp256k1.p) = (ay : ZMod Secp256k1.p) * (J.2.2 : ZMod Secp256k1.p) ^ 3 := by
          simpa only [Nat.cast_mul, Nat.cast_pow] using zmod_eq_of_mod_eq_p3 hY_m
        have hpx : px = (ax : ZMod Secp256k1.p) :=
          mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc)
        have hpy : py = (ay : ZMod Secp256k1.p) :=
          mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc)
        subst hpx; subst hpy
        refine ⟨hns, ?_⟩
        rw [zmod_smul_gen_val, ZMod.val_natCast_of_lt hhi, hpt]

private theorem encodeSecpPoint_entry_p3 {k ax ay : ℕ}
    (hax : ax < Secp256k1.p) (hay : ay < Secp256k1.p)
    {hns : affCurve.Nonsingular (ax : ZMod Secp256k1.p) (ay : ZMod Secp256k1.p)}
    (hpt : ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 =
      WeierstrassCurve.Affine.Point.some (ax : ZMod Secp256k1.p) (ay : ZMod Secp256k1.p) hns) :
    encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨0, by decide⟩ = true ∧
    (∀ i : Fin 256,
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨i.val + 1, by omega⟩ = ax.testBit i.val) ∧
    (∀ i : Fin 256,
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨i.val + 257, by omega⟩ = ay.testBit i.val) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold encodeSecpPoint encodeAffinePoint; rw [hpt]; rfl
  · intro i
    unfold encodeSecpPoint encodeAffinePoint
    rw [hpt]
    dsimp only
    have h1 : i.val + 1 ≠ 0 := by omega
    have h2 : i.val + 1 ≤ 256 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, ZMod.val_natCast_of_lt hax]
  · intro i
    unfold encodeSecpPoint encodeAffinePoint
    rw [hpt]
    dsimp only
    have h1 : i.val + 257 ≠ 0 := by omega
    have h2 : ¬ i.val + 257 ≤ 256 := by omega
    have hsub : i.val + 257 - 1 - 256 = i.val := by omega
    simp only [h1, h2, ↓reduceIte, hsub, ZMod.val_natCast_of_lt hay]

private theorem decodeNat_lt_p3 : ∀ {w : ℕ} (bits : Fin w → Bool), decodeNat bits < 2 ^ w
  | 0, _ => by simp [decodeNat]
  | w + 1, bits => by
      have h : decodeNat bits = ∑ i : Fin (w + 1), if bits i then 2 ^ i.val else 0 := rfl
      rw [h, Fin.sum_univ_castSucc]
      have hlo : (∑ i : Fin w, if bits i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ w := by
        simpa [decodeNat] using decodeNat_lt_p3 (fun i : Fin w => bits i.castSucc)
      have hhi : (if bits (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
        simp only [Fin.val_last]; split_ifs <;> omega
      rw [pow_succ]; omega

private theorem encodeNat_decodeNat_p3 : ∀ {w : ℕ} (bits : Fin w → Bool),
    encodeNat w (decodeNat bits) = bits
  | 0, bits => funext fun i => Fin.elim0 i
  | w + 1, bits => by
      have hsum : decodeNat bits =
          decodeNat (fun i : Fin w => bits i.castSucc) + (if bits (Fin.last w) then 2 ^ w else 0) := by
        unfold decodeNat
        rw [Fin.sum_univ_castSucc]; rfl
      have hlo_lt : decodeNat (fun i : Fin w => bits i.castSucc) < 2 ^ w := decodeNat_lt_p3 _
      funext i
      unfold encodeNat
      rw [hsum]
      cases i using Fin.lastCases with
      | last =>
          simp only [Fin.val_last]
          cases hb : bits (Fin.last w)
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlo_lt]; rfl
          · simp only [↓reduceIte]
            rw [Nat.testBit_eq_decide_div_mod_eq,
              Nat.add_div_right _ (Nat.pow_pos (by decide : 0 < 2)),
              Nat.div_eq_of_lt hlo_lt]; rfl
      | cast j =>
          simp only [Fin.val_castSucc]
          have hbit : (decodeNat (fun k : Fin w => bits k.castSucc) +
              (if bits (Fin.last w) then 2 ^ w else 0)).testBit j.val =
              (decodeNat (fun k : Fin w => bits k.castSucc)).testBit j.val := by
            cases bits (Fin.last w)
            · simp
            · simp only [↓reduceIte]
              have hsplit : 2 ^ w = 2 ^ j.val * 2 ^ (w - j.val) := by
                rw [← pow_add, Nat.add_sub_cancel' (le_of_lt j.isLt)]
              have hpos : 0 < w - j.val := Nat.sub_pos_of_lt j.isLt
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hsplit,
                mul_comm (2 ^ j.val), Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
              have heven : 2 ∣ 2 ^ (w - j.val) := dvd_pow_self 2 (by omega)
              rcases heven with ⟨q, hq⟩
              rw [hq, Nat.add_mul_mod_self_left]
          rw [hbit]
          exact congrFun (encodeNat_decodeNat_p3 (fun k : Fin w => bits k.castSucc)) j

private theorem exact_b2_eval_at_unique_p3 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    {k : ℕ} (hlo : 2 ^ 256 - Secp256k1.n ≤ k) (hhi : k < Secp256k1.n) (j : Fin 256) :
    C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j = k.testBit j.val := by
  have hsol := hC (k : ZMod Secp256k1.n)
  unfold solvesSecpAtB2 at hsol
  set d := decodeNat (C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)))
  have hd_lt : d < 2 ^ 256 := decodeNat_lt_p3 _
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
    have he := encodeNat_decodeNat_p3 (C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)))
    change encodeNat 256 d = _ at he
    rw [hd_eq] at he
    exact he.symm
  rw [hbits]; rfl

/-! ### 2c. Unified `spread` & `sparseSum` Bit-Spreading Engine (Shared by Parts 2 & 3) -/

private def spread4 (s x : ℕ) : ℕ :=
  (x &&& 1) ||| (((x >>> 1) &&& 1) <<< s) |||
  (((x >>> 2) &&& 1) <<< (2 * s)) ||| (((x >>> 3) &&& 1) <<< (3 * s))

private def spread16 (s x : ℕ) : ℕ :=
  spread4 s x ||| (spread4 s (x >>> 4) <<< (4 * s)) |||
  (spread4 s (x >>> 8) <<< (8 * s)) ||| (spread4 s (x >>> 12) <<< (12 * s))

private def spread64 (s x : ℕ) : ℕ :=
  spread16 s x ||| (spread16 s (x >>> 16) <<< (16 * s)) |||
  (spread16 s (x >>> 32) <<< (32 * s)) ||| (spread16 s (x >>> 48) <<< (48 * s))

private def spread256 (s x : ℕ) : ℕ :=
  spread64 s x ||| (spread64 s (x >>> 64) <<< (64 * s)) |||
  (spread64 s (x >>> 128) <<< (128 * s)) ||| (spread64 s (x >>> 192) <<< (192 * s))

private def spread512 (s x : ℕ) : ℕ :=
  spread256 s x ||| (spread256 s (x >>> 256) <<< (256 * s))

private theorem testBit_one_succ (n : ℕ) : (1 : ℕ).testBit (n + 1) = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : 1 < 2 ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (by decide)
  rw [Nat.div_eq_of_lt hlt]
  rfl

private theorem testBit_and_one (x k : ℕ) :
    (x &&& 1).testBit k = (decide (k = 0) && x.testBit 0) := by
  rw [Nat.testBit_and]
  cases k with
  | zero => simp
  | succ k' => simp [testBit_one_succ]

private theorem testBit_shiftLeft_p3 (a sh k : ℕ) :
    (a <<< sh).testBit k = (decide (sh ≤ k) && a.testBit (k - sh)) :=
  Nat.testBit_shiftLeft a

private theorem testBit_spread_block {s w : ℕ} (hs : 1 ≤ s)
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ x k, (f s x).testBit k = (decide (k / s < w) && decide (k % s = 0) && x.testBit (k / s)))
    (m x k : ℕ) :
    (f s (x >>> (m * w)) <<< (m * w * s)).testBit k =
      (decide (m * w ≤ k / s) && decide (k / s < m * w + w) &&
        decide (k % s = 0) && x.testBit (k / s)) := by
  rw [testBit_shiftLeft_p3, hf]
  have hs0 : 0 < s := by omega
  have hle_iff : m * w * s ≤ k ↔ m * w ≤ k / s := by
    rw [Nat.le_div_iff_mul_le hs0]
  by_cases hle : m * w * s ≤ k
  · have hq : m * w ≤ k / s := hle_iff.mp hle
    have hdiv : (k - m * w * s) / s = k / s - m * w := by
      have h1 : k = (k - m * w * s) + (m * w) * s := (Nat.sub_add_cancel hle).symm
      conv_rhs => rw [h1, Nat.add_mul_div_right _ _ hs0]
      exact (Nat.add_sub_cancel _ _).symm
    have hmod : (k - m * w * s) % s = k % s := by
      have h1 : k = (k - m * w * s) + (m * w) * s := (Nat.sub_add_cancel hle).symm
      conv_rhs => rw [h1, Nat.add_mul_mod_self_right]
    rw [decide_eq_true hle, decide_eq_true hq, hdiv, hmod, Nat.testBit_shiftRight]
    have hadd : m * w + (k / s - m * w) = k / s := Nat.add_sub_cancel' hq
    rw [hadd]
    have hlt_iff : (k / s - m * w < w) ↔ (k / s < m * w + w) := by omega
    simp only [Bool.true_and, hlt_iff]
  · have hnq : ¬ m * w ≤ k / s := fun h => hle (hle_iff.mpr h)
    simp [hle, hnq]

private theorem testBit_spread_quad {s w : ℕ} (hs : 1 ≤ s)
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ x k, (f s x).testBit k = (decide (k / s < w) && decide (k % s = 0) && x.testBit (k / s)))
    (x k : ℕ) :
    (f s x ||| (f s (x >>> w) <<< (w * s)) |||
      (f s (x >>> (2 * w)) <<< (2 * w * s)) |||
      (f s (x >>> (3 * w)) <<< (3 * w * s))).testBit k =
      (decide (k / s < 4 * w) && decide (k % s = 0) && x.testBit (k / s)) := by
  simp only [Nat.testBit_or]
  have hb0 := hf x k
  have hb1 := testBit_spread_block hs f hf 1 x k
  have hb2 := testBit_spread_block hs f hf 2 x k
  have hb3 := testBit_spread_block hs f hf 3 x k
  simp only [one_mul] at hb1
  rw [hb0, hb1, hb2, hb3]
  by_cases hr : k % s = 0
  · simp only [hr, decide_true, Bool.and_true]
    cases hx : x.testBit (k / s)
    · simp
    · simp only [Bool.and_true]
      by_cases h1 : k / s < w
      · have h4 : k / s < 4 * w := by omega
        simp [h1, h4]
      · by_cases h2 : k / s < 2 * w
        · have h4 : k / s < 4 * w := by omega
          have hge1 : w ≤ k / s := by omega
          have h12 : k / s < w + w := by omega
          simp [h1, hge1, h12, h4]
        · by_cases h3 : k / s < 3 * w
          · have h4 : k / s < 4 * w := by omega
            have hge2 : 2 * w ≤ k / s := by omega
            have h23 : k / s < 2 * w + w := by omega
            simp [h1, hge2, h23, h4]
          · by_cases h4 : k / s < 4 * w
            · have hge3 : 3 * w ≤ k / s := by omega
              have h34 : k / s < 3 * w + w := by omega
              simp [h1, hge3, h34, h4]
            · have hna : ¬ k / s < w + w := by omega
              have hnb : ¬ k / s < 2 * w + w := by omega
              have hnc : ¬ k / s < 3 * w + w := by omega
              simp [h1, hna, hnb, hnc, h4]
  · simp [hr]

private theorem testBit_spread4 {s : ℕ} (hs : 1 ≤ s) (x k : ℕ) :
    (spread4 s x).testBit k = (decide (k / s < 4) && decide (k % s = 0) && x.testBit (k / s)) := by
  have h1 : ∀ y m, (y &&& 1).testBit m =
      (decide (m / s < 1) && decide (m % s = 0) && y.testBit (m / s)) := by
    intro y m
    rw [testBit_and_one]
    by_cases hm : m = 0
    · subst hm; simp
    · have hnot : ¬ (m / s < 1 ∧ m % s = 0) := by
        intro ⟨hd, hr⟩
        have hdm := Nat.div_add_mod m s
        have hq0 : m / s = 0 := Nat.lt_one_iff.mp hd
        rw [hq0, hr, mul_zero, zero_add] at hdm
        exact hm hdm.symm
      rw [decide_eq_false hm, Bool.false_and]
      by_cases hd : m / s < 1
      · have hr : m % s ≠ 0 := fun h => hnot ⟨hd, h⟩
        simp [hd, hr]
      · simp [hd]
  have hq := testBit_spread_quad hs (fun _ y => y &&& 1) h1 x k
  simpa only [spread4, one_mul, mul_one] using hq

private theorem testBit_spread16 {s : ℕ} (hs : 1 ≤ s) (x k : ℕ) :
    (spread16 s x).testBit k = (decide (k / s < 16) && decide (k % s = 0) && x.testBit (k / s)) := by
  have hq := testBit_spread_quad hs spread4 (testBit_spread4 hs) x k
  have h2 : 2 * 4 = 8 := rfl
  have h3 : 3 * 4 = 12 := rfl
  have h4 : 4 * 4 = 16 := rfl
  rw [h2, h3, h4] at hq
  exact hq

private theorem testBit_spread64 {s : ℕ} (hs : 1 ≤ s) (x k : ℕ) :
    (spread64 s x).testBit k = (decide (k / s < 64) && decide (k % s = 0) && x.testBit (k / s)) := by
  have hq := testBit_spread_quad hs spread16 (testBit_spread16 hs) x k
  have h2 : 2 * 16 = 32 := rfl
  have h3 : 3 * 16 = 48 := rfl
  have h4 : 4 * 16 = 64 := rfl
  rw [h2, h3, h4] at hq
  exact hq

private theorem testBit_spread256 {s : ℕ} (hs : 1 ≤ s) (x k : ℕ) :
    (spread256 s x).testBit k = (decide (k / s < 256) && decide (k % s = 0) && x.testBit (k / s)) := by
  have hq := testBit_spread_quad hs spread64 (testBit_spread64 hs) x k
  have h2 : 2 * 64 = 128 := rfl
  have h3 : 3 * 64 = 192 := rfl
  have h4 : 4 * 64 = 256 := rfl
  rw [h2, h3, h4] at hq
  exact hq

private theorem testBit_spread512 {s : ℕ} (hs : 1 ≤ s) (x k : ℕ) :
    (spread512 s x).testBit k = (decide (k / s < 512) && decide (k % s = 0) && x.testBit (k / s)) := by
  unfold spread512
  rw [Nat.testBit_or, testBit_spread256 hs]
  have hb1 := testBit_spread_block hs spread256 (testBit_spread256 hs) 1 x k
  simp only [one_mul] at hb1
  rw [hb1]
  by_cases hr : k % s = 0
  · simp only [hr, decide_true, Bool.and_true]
    cases x.testBit (k / s)
    · simp
    · simp only [Bool.and_true]
      by_cases h1 : k / s < 256
      · have h2 : k / s < 512 := by omega
        simp [h1, h2]
      · have hge : 256 ≤ k / s := by omega
        simp [h1, hge]
  · simp [hr]

private def sparseSum (N s x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, if x.testBit i then 2 ^ (i * s) else 0

private theorem testBit_add_mul_two_pow {a b k m : ℕ} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit m = if m < k then a.testBit m else b.testBit (m - k) := by
  by_cases hmk : m < k
  · simp only [hmk, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmk)]
    rw [hsplit, ← mul_assoc, mul_comm b (2 ^ m), mul_assoc, mul_comm (2 ^ m),
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    have heven : 2 ∣ 2 ^ (k - m) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hq, mul_comm b (2 * q), mul_assoc 2 q b, Nat.add_mul_mod_self_left]
  · simp only [hmk, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hkm : k ≤ m := by omega
    have hsplit : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    rw [hsplit, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt ha, zero_add]

private theorem sparseSum_mul_lt (s x y : ℕ) (hy : y < 2 ^ s) :
    ∀ N : ℕ, sparseSum N s x * y < 2 ^ (N * s)
  | 0 => by simp [sparseSum]
  | N + 1 => by
      have ih := sparseSum_mul_lt s x y hy N
      have hstep : sparseSum (N + 1) s x * y =
          sparseSum N s x * y + (if x.testBit N then y * 2 ^ (N * s) else 0) := by
        unfold sparseSum
        rw [Finset.sum_range_succ, add_mul]
        split_ifs <;> ring
      rw [hstep]
      have hpow : 2 ^ ((N + 1) * s) = 2 ^ (N * s) * 2 ^ s := by
        rw [Nat.succ_mul, pow_add]
      rw [hpow]
      cases x.testBit N
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
      · simp only [↓reduceIte]
        have hy1 : y + 1 ≤ 2 ^ s := hy
        have hmul : 2 ^ (N * s) * (y + 1) ≤ 2 ^ (N * s) * 2 ^ s :=
          Nat.mul_le_mul_left _ hy1
        have hsum : sparseSum N s x * y + y * 2 ^ (N * s) < 2 ^ (N * s) * (y + 1) := by
          have : 2 ^ (N * s) * (y + 1) = 2 ^ (N * s) + y * 2 ^ (N * s) := by ring
          omega
        exact lt_of_lt_of_le hsum hmul

private theorem testBit_sparseSum_mul (s x y : ℕ) (hy : y < 2 ^ s) :
    ∀ (N i r : ℕ), i < N → r < s →
      (sparseSum N s x * y).testBit (i * s + r) = (x.testBit i && y.testBit r)
  | 0, _, _, hi, _ => by omega
  | N + 1, i, r, hi, hr => by
      have hstep : sparseSum (N + 1) s x * y =
          sparseSum N s x * y + (if x.testBit N then y else 0) * 2 ^ (N * s) := by
        unfold sparseSum
        rw [Finset.sum_range_succ, add_mul]
        split_ifs <;> ring
      rw [hstep, testBit_add_mul_two_pow (sparseSum_mul_lt s x y hy N)]
      by_cases hiN : i < N
      · have hlt : i * s + r < N * s := by
          have h1 : (i + 1) * s ≤ N * s := Nat.mul_le_mul_right s hiN
          rw [Nat.succ_mul] at h1; omega
        simp only [hlt, ↓reduceIte]
        exact testBit_sparseSum_mul s x y hy N i r hiN hr
      · have hieq : i = N := by omega
        rw [hieq]
        have hge : ¬ (N * s + r < N * s) := by omega
        simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
        cases x.testBit N <;> simp

private theorem sparseSum_eq_of_testBit {N s A x : ℕ} (hs : 1 ≤ s)
    (hA : ∀ k, A.testBit k = (decide (k / s < N) && decide (k % s = 0) && x.testBit (k / s))) :
    A = sparseSum N s x := by
  have h1lt : 1 < 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    omega
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [hA k]
  by_cases hlt : k / s < N
  · have hdecomp : k = (k / s) * s + k % s := by
      have h := (Nat.div_add_mod k s).symm
      rw [mul_comm] at h; exact h
    have hrm : k % s < s := Nat.mod_lt k (by omega)
    have hsp := testBit_sparseSum_mul s x 1 h1lt N (k / s) (k % s) hlt hrm
    rw [mul_one, ← hdecomp] at hsp
    rw [hsp, decide_eq_true hlt, Bool.true_and]
    cases hr : k % s with
    | zero => simp
    | succ r' => simp [testBit_one_succ]
  · have hge : N * s ≤ k := by
      have : N ≤ k / s := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mp this
    have hsp_lt : sparseSum N s x < 2 ^ k := by
      have h1 : sparseSum N s x < 2 ^ (N * s) := by
        simpa using sparseSum_mul_lt s x 1 h1lt N
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    rw [decide_eq_false hlt, Bool.false_and, Bool.false_and,
      Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hsp_lt]
    rfl

private theorem spread256_eq_sparseSum {s : ℕ} (hs : 1 ≤ s) (x : ℕ) :
    spread256 s x = sparseSum 256 s x :=
  sparseSum_eq_of_testBit hs (testBit_spread256 hs x)

private theorem spread512_eq_sparseSum {s : ℕ} (hs : 1 ≤ s) (x : ℕ) :
    spread512 s x = sparseSum 512 s x :=
  sparseSum_eq_of_testBit hs (testBit_spread512 hs x)

private theorem testBit_spread256_mul {s x y i r : ℕ} (hs : 1 ≤ s) (hy : y < 2 ^ s)
    (hi : i < 256) (hr : r < s) :
    (spread256 s x * y).testBit (i * s + r) = (x.testBit i && y.testBit r) := by
  rw [spread256_eq_sparseSum hs]
  exact testBit_sparseSum_mul s x y hy 256 i r hi hr

private theorem testBit_spread512_mul {s x y i r : ℕ} (hs : 1 ≤ s) (hy : y < 2 ^ s)
    (hi : i < 512) (hr : r < s) :
    (spread512 s x * y).testBit (i * s + r) = (x.testBit i && y.testBit r) := by
  rw [spread512_eq_sparseSum hs]
  exact testBit_sparseSum_mul s x y hy 512 i r hi hr

private theorem testBit_fullMask {m i : ℕ} (hi : i < m) :
    ((1 <<< m) - 1).testBit i = true := by
  have h1 : (1 <<< m) - 1 = 2 ^ m - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem fullMask_xor_lt {m x : ℕ} (hx : x < 2 ^ m) :
    (((1 <<< m) - 1) ^^^ x) < 2 ^ m := by
  have hmask : (1 <<< m) - 1 < 2 ^ m := by
    have : (1 <<< m) = 2 ^ m := by simp [Nat.shiftLeft_eq]
    rw [this]; exact Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide)
  exact Nat.xor_lt_two_pow hmask hx

private theorem spread512_sub_eq {s pv : ℕ} (hs : 1 ≤ s) :
    spread512 s ((1 <<< 512) - 1) - spread512 s pv =
      spread512 s (((1 <<< 512) - 1) ^^^ pv) := by
  rw [spread512_eq_sparseSum hs, spread512_eq_sparseSum hs, spread512_eq_sparseSum hs]
  have hsum : sparseSum 512 s pv + sparseSum 512 s (((1 <<< 512) - 1) ^^^ pv) =
      sparseSum 512 s ((1 <<< 512) - 1) := by
    unfold sparseSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi512 : i < 512 := Finset.mem_range.mp hi
    rw [Nat.testBit_xor, testBit_fullMask hi512]
    cases pv.testBit i <;> simp
  omega

/-! ### 2d. `769`-Point `256`-Bit Dual-Basis Kernel Verifier & Soundness -/

private def packRow769 (k ax ay : ℕ) : ℕ :=
  1 ||| (ax <<< 1) ||| (ay <<< 257) ||| (k <<< 513)

private theorem packRow769_lt {k ax ay : ℕ}
    (hk : k < 2 ^ 256) (hax : ax < 2 ^ 256) (hay : ay < 2 ^ 256) :
    packRow769 k ax ay < 2 ^ 769 := by
  unfold packRow769
  have h1 : (1 : ℕ) < 2 ^ 769 := Nat.one_lt_pow (by decide) (by decide)
  have h2 : ax <<< 1 < 2 ^ 769 := by
    rw [Nat.shiftLeft_eq]
    calc ax * 2 ^ 1 < 2 ^ 256 * 2 ^ 1 := Nat.mul_lt_mul_of_pos_right hax (by decide)
      _ = 2 ^ 257 := by rw [← pow_add]
      _ ≤ 2 ^ 769 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
  have h3 : ay <<< 257 < 2 ^ 769 := by
    rw [Nat.shiftLeft_eq]
    calc ay * 2 ^ 257 < 2 ^ 256 * 2 ^ 257 := Nat.mul_lt_mul_of_pos_right hay (Nat.pow_pos (by decide))
      _ = 2 ^ 513 := by rw [← pow_add]
      _ ≤ 2 ^ 769 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
  have h4 : k <<< 513 < 2 ^ 769 := by
    rw [Nat.shiftLeft_eq]
    calc k * 2 ^ 513 < 2 ^ 256 * 2 ^ 513 := Nat.mul_lt_mul_of_pos_right hk (Nat.pow_pos (by decide))
      _ = 2 ^ 769 := by rw [← pow_add]
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2) h3) h4

private theorem testBit_eq_false_of_lt_two_pow_p3 {a k i : ℕ} (ha : a < 2 ^ k) (hki : k ≤ i) :
    a.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq,
    Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hki))]
  rfl

private theorem testBit_packRow769 {k ax ay : ℕ}
    (hax : ax < 2 ^ 256) (hay : ay < 2 ^ 256) :
    (packRow769 k ax ay).testBit 0 = true ∧
    (∀ i : Fin 256, (packRow769 k ax ay).testBit (i.val + 1) = ax.testBit i.val) ∧
    (∀ i : Fin 256, (packRow769 k ax ay).testBit (i.val + 257) = ay.testBit i.val) ∧
    (∀ j : Fin 256, (packRow769 k ax ay).testBit (j.val + 513) = k.testBit j.val) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold packRow769; simp
  · intro i
    unfold packRow769
    simp only [Nat.testBit_or, testBit_shiftLeft_p3]
    have h0 : (1 : ℕ).testBit (i.val + 1) = false := testBit_one_succ i.val
    have h1 : 1 ≤ i.val + 1 := by omega
    have h2 : ¬ 257 ≤ i.val + 1 := by omega
    have h3 : ¬ 513 ≤ i.val + 1 := by omega
    simp [h0, h1, h2, h3]
  · intro i
    unfold packRow769
    simp only [Nat.testBit_or, testBit_shiftLeft_p3]
    have h0 : (1 : ℕ).testBit (i.val + 257) = false := testBit_one_succ (i.val + 256)
    have h1 : ax.testBit (i.val + 256) = false :=
      testBit_eq_false_of_lt_two_pow_p3 hax (by omega)
    have h2 : 257 ≤ i.val + 257 := by omega
    have h3 : ¬ 513 ≤ i.val + 257 := by omega
    simp [h0, h1, h2, h3]
  · intro j
    unfold packRow769
    simp only [Nat.testBit_or, testBit_shiftLeft_p3]
    have h0 : (1 : ℕ).testBit (j.val + 513) = false := testBit_one_succ (j.val + 512)
    have h1 : ax.testBit (j.val + 512) = false :=
      testBit_eq_false_of_lt_two_pow_p3 hax (by omega)
    have h2 : ay.testBit (j.val + 256) = false :=
      testBit_eq_false_of_lt_two_pow_p3 hay (by omega)
    have h3 : 513 ≤ j.val + 513 := by omega
    simp [h0, h1, h2, h3]

private def dualXorLoop : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → ℕ
  | [], _, acc => acc
  | _, [], acc => acc
  | (k, ax, ay) :: rest, cm :: cms, acc =>
      dualXorLoop rest cms (acc ^^^ (spread256 769 cm * packRow769 k ax ay))

private def targetDual769 : ℕ :=
  spread256 770 ((1 <<< 256) - 1) <<< 513

private theorem dualBasis769_ok :
    dualXorLoop chain769K colMasks769 0 = targetDual769 := by decide +kernel

private theorem testBit_targetDual769 {j r : ℕ} (hj : j < 256) (hr : r < 769) :
    targetDual769.testBit (j * 769 + r) = decide (r = j + 513) := by
  unfold targetDual769
  rw [testBit_shiftLeft_p3, testBit_spread256 (by decide : 1 ≤ 770)]
  by_cases h513 : 513 ≤ j * 769 + r
  · rw [decide_eq_true h513, Bool.true_and]
    by_cases heq : r = j + 513
    · subst heq
      have hsub : j * 769 + (j + 513) - 513 = j * 770 := by omega
      rw [hsub, Nat.mul_div_cancel j (by decide : 0 < 770), Nat.mul_mod_left, testBit_fullMask hj]
      simp [hj]
    · rw [decide_eq_false heq]
      by_cases hdiv : (j * 769 + r - 513) / 770 < 256
      · by_cases hmod : (j * 769 + r - 513) % 770 = 0
        · exfalso
          set q := (j * 769 + r - 513) / 770
          have hdm := Nat.div_add_mod (j * 769 + r - 513) 770
          have hmul : 770 * q = j * 769 + r - 513 := by omega
          omega
        · simp [hdiv, hmod]
      · simp [hdiv]
  · have hne : r ≠ j + 513 := by omega
    simp [h513, hne]

/-- Canonical embedding `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

private theorem b2z_dualXorLoop (j r : ℕ) (hj : j < 256) (hr : r < 769) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (M : List ℕ) (hlen : L.length = M.length) (init : ℕ),
      (∀ e ∈ L, e.1 < 2 ^ 256 ∧ e.2.1 < 2 ^ 256 ∧ e.2.2 < 2 ^ 256) →
      b2z ((dualXorLoop L M init).testBit (j * 769 + r)) =
        b2z (init.testBit (j * 769 + r)) +
          ∑ t : Fin L.length,
            b2z ((M[t.val]'(hlen ▸ t.isLt)).testBit j) *
              b2z ((packRow769 L[t.val].1 L[t.val].2.1 L[t.val].2.2).testBit r)
  | [], [], _, init, _ => by simp [dualXorLoop]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | (k, ax, ay) :: rest, cm :: cms, hlen, init, hlt => by
      have hlen' : rest.length = cms.length := by simpa using hlen
      have hhead := hlt (k, ax, ay) (by simp)
      have hrest : ∀ e ∈ rest, e.1 < 2 ^ 256 ∧ e.2.1 < 2 ^ 256 ∧ e.2.2 < 2 ^ 256 :=
        fun e he => hlt e (by simp [he])
      have hrow_lt : packRow769 k ax ay < 2 ^ 769 := packRow769_lt hhead.1 hhead.2.1 hhead.2.2
      unfold dualXorLoop
      rw [b2z_dualXorLoop j r hj hr rest cms hlen' _ hrest]
      rw [Nat.testBit_xor, b2z_xor, testBit_spread256_mul (by decide : 1 ≤ 769) hrow_lt hj hr, b2z_and]
      have hsum_cons :
          (∑ t : Fin ((k, ax, ay) :: rest).length,
            b2z (((cm :: cms)[t.val]'(hlen ▸ t.isLt)).testBit j) *
              b2z ((packRow769 ((k, ax, ay) :: rest)[t.val].1
                ((k, ax, ay) :: rest)[t.val].2.1 ((k, ax, ay) :: rest)[t.val].2.2).testBit r)) =
          b2z (cm.testBit j) * b2z ((packRow769 k ax ay).testBit r) +
          ∑ t : Fin rest.length,
            b2z ((cms[t.val]'(hlen' ▸ t.isLt)).testBit j) *
              b2z ((packRow769 rest[t.val].1 rest[t.val].2.1 rest[t.val].2.2).testBit r) := by
        let f : Fin (rest.length + 1) → ZMod 2 := fun t =>
          b2z (((cm :: cms)[t.val]'(by have := t.isLt; simp only [List.length_cons] at hlen ⊢; omega)).testBit j) *
            b2z ((packRow769 ((k, ax, ay) :: rest)[t.val].1
              ((k, ax, ay) :: rest)[t.val].2.1 ((k, ax, ay) :: rest)[t.val].2.2).testBit r)
        change ∑ t : Fin (rest.length + 1), f t = _
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsum_cons]
      ring

private def dualWeight (j : Fin 256) (t : Fin 769) : ZMod 2 :=
  b2z ((colMasks769[t.val]'(by rw [colMasks769_len]; exact t.isLt)).testBit j.val)

private def chainPt769 (t : Fin 769) : ZMod Secp256k1.n :=
  ((chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).1 : ZMod Secp256k1.n)

private theorem chainPt769_ne_zero (t : Fin 769) : chainPt769 t ≠ 0 := by
  have hmem := chain769K_mem_represents _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
  have hlo : 0 < (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).1 := by
    have hpos : 0 < 2 ^ 256 - Secp256k1.n := by decide
    omega
  intro h0
  have hv := congrArg ZMod.val h0
  rw [chainPt769, ZMod.val_natCast_of_lt hmem.2.1, ZMod.val_zero] at hv
  omega

private theorem dualBasis769_identities (j : Fin 256) :
    (∑ t : Fin 769, dualWeight j t = 0) ∧
    (∀ a : Fin 513,
      ∑ t : Fin 769, dualWeight j t * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) a) = 0) ∧
    (∀ (C : B2Circuit 513 256), SolvesSecpExactB2 C → ∀ j' : Fin 256,
      ∑ t : Fin 769, dualWeight j t * b2z (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j') =
        if j' = j then 1 else 0) := by
  have hlen : chain769K.length = colMasks769.length := by rw [chain769K_len, colMasks769_len]
  have hlt_all : ∀ e ∈ chain769K, e.1 < 2 ^ 256 ∧ e.2.1 < 2 ^ 256 ∧ e.2.2 < 2 ^ 256 := by
    intro e he
    have hr := chain769K_mem_represents e he
    have hnp : Secp256k1.n < 2 ^ 256 := by decide
    have hpp : Secp256k1.p < 2 ^ 256 := by decide
    exact ⟨lt_trans hr.2.1 hnp, lt_trans hr.2.2.1 hpp, lt_trans hr.2.2.2.1 hpp⟩
  have hrow_sum : ∀ (r : ℕ) (hr : r < 769),
      (∑ t : Fin 769,
        dualWeight j t *
          b2z ((packRow769
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).1
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.1
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.2).testBit r)) =
        b2z (decide (r = j.val + 513)) := by
    intro r hr
    have hloop := b2z_dualXorLoop j.val r j.isLt hr chain769K colMasks769 hlen 0 hlt_all
    rw [dualBasis769_ok, testBit_targetDual769 j.isLt hr, Nat.zero_testBit] at hloop
    have h0 : b2z false = 0 := rfl
    rw [h0, zero_add] at hloop
    rw [hloop]
    let e : Fin 769 ≃ Fin chain769K.length := finCongr chain769K_len.symm
    exact Fintype.sum_equiv e _ _ (fun t => rfl)
  have hconst : ∑ t : Fin 769, dualWeight j t = 0 := by
    have h0 := hrow_sum 0 (by decide)
    have hne : (0 : ℕ) ≠ j.val + 513 := by omega
    rw [decide_eq_false hne] at h0
    have hcongr : (∑ t : Fin 769, dualWeight j t) =
        ∑ t : Fin 769, dualWeight j t *
          b2z ((packRow769
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).1
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.1
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.2).testBit 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmem := hlt_all _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
      rw [(testBit_packRow769 hmem.2.1 hmem.2.2).1]; simp [b2z]
    rw [hcongr, h0]; rfl
  refine ⟨hconst, ?_, ?_⟩
  · intro a
    by_cases ha0 : a.val = 0
    · have ha' : a = ⟨0, by decide⟩ := Fin.ext ha0; subst ha'
      have hcongr : (∑ t : Fin 769, dualWeight j t * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) ⟨0, by decide⟩)) =
          ∑ t : Fin 769, dualWeight j t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hr := chain769K_mem_represents _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
        obtain ⟨_, _, hax, hay, hns, hpt⟩ := hr
        rw [chainPt769, (encodeSecpPoint_entry_p3 hax hay hpt).1]; simp [b2z]
      rw [hcongr, hconst]
    · by_cases ha257 : a.val < 257
      · let i : Fin 256 := ⟨a.val - 1, by omega⟩
        have ha_eq : a = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [ha_eq]
        have h0 := hrow_sum (i.val + 1) (by omega)
        have hne : i.val + 1 ≠ j.val + 513 := by omega
        rw [decide_eq_false hne] at h0
        have hcongr : (∑ t : Fin 769, dualWeight j t * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) ⟨i.val + 1, by omega⟩)) =
            ∑ t : Fin 769, dualWeight j t *
              b2z ((packRow769
                (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).1
                (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.1
                (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.2).testBit (i.val + 1)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hr := chain769K_mem_represents _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
          obtain ⟨_, _, hax, hay, hns, hpt⟩ := hr
          have hlt := hlt_all _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
          rw [chainPt769, (encodeSecpPoint_entry_p3 hax hay hpt).2.1 i,
            (testBit_packRow769 hlt.2.1 hlt.2.2).2.1 i]
        rw [hcongr, h0]; rfl
      · let i : Fin 256 := ⟨a.val - 257, by omega⟩
        have ha_eq : a = ⟨i.val + 257, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [ha_eq]
        have h0 := hrow_sum (i.val + 257) (by omega)
        have hne : i.val + 257 ≠ j.val + 513 := by omega
        rw [decide_eq_false hne] at h0
        have hcongr : (∑ t : Fin 769, dualWeight j t * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) ⟨i.val + 257, by omega⟩)) =
            ∑ t : Fin 769, dualWeight j t *
              b2z ((packRow769
                (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).1
                (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.1
                (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.2).testBit (i.val + 257)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hr := chain769K_mem_represents _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
          obtain ⟨_, _, hax, hay, hns, hpt⟩ := hr
          have hlt := hlt_all _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
          rw [chainPt769, (encodeSecpPoint_entry_p3 hax hay hpt).2.2 i,
            (testBit_packRow769 hlt.2.1 hlt.2.2).2.2.1 i]
        rw [hcongr, h0]; rfl
  · intro C hC j'
    have h0 := hrow_sum (j'.val + 513) (by omega)
    have hcongr : (∑ t : Fin 769, dualWeight j t * b2z (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j')) =
        ∑ t : Fin 769, dualWeight j t *
          b2z ((packRow769
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).1
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.1
            (chain769K[t.val]'(by rw [chain769K_len]; exact t.isLt)).2.2).testBit (j'.val + 513)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hr := chain769K_mem_represents _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
      have hlt := hlt_all _ (List.getElem_mem (by rw [chain769K_len]; exact t.isLt))
      rw [chainPt769, exact_b2_eval_at_unique_p3 C hC hr.1 hr.2.1 j',
        (testBit_packRow769 hlt.2.1 hlt.2.2).2.2.2 j']
    rw [hcongr, h0]
    by_cases hjj : j' = j
    · subst hjj; simp [b2z]
    · have hne : j'.val ≠ j.val := fun h => hjj (Fin.ext h)
      simp [hjj, hne, b2z]

/-! ### 2e. No Affine Outputs, Multiplicative Complexity `256 ≤ C.nonlinearGateCount`, & `512 ≤ C.size + |A_out|` -/

private theorem zmod2_annihilates_affine {N M : ℕ} (μ : Fin N → ZMod 2)
    (X : Fin N → Fin M → ZMod 2)
    (hconst : ∑ t : Fin N, μ t = 0)
    (hcoord : ∀ a : Fin M, ∑ t : Fin N, μ t * X t a = 0)
    (c : ZMod 2) (w : Fin M → ZMod 2) :
    ∑ t : Fin N, μ t * (c + ∑ a : Fin M, w a * X t a) = 0 := by
  have h1 : (∑ t : Fin N, μ t * (c + ∑ a : Fin M, w a * X t a)) =
      c * (∑ t : Fin N, μ t) + ∑ a : Fin M, w a * (∑ t : Fin N, μ t * X t a) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
      rw [mul_left_comm]
  rw [h1, hconst, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [hcoord a, mul_zero]

private theorem dualWeight_annihilates_affine (j : Fin 256) (c : ZMod 2) (w : Fin 513 → ZMod 2) :
    ∑ t : Fin 769, dualWeight j t *
      (c + ∑ a : Fin 513, w a * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) a)) = 0 :=
  zmod2_annihilates_affine (dualWeight j)
    (fun t a => b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) a))
    (dualBasis769_identities j).1 (dualBasis769_identities j).2.1 c w

/-- **No Output Bit Is `GF(2)`-Affine (`secp256k1_exact_b2_no_affine_output`):**
For EVERY exact full-`B_2` `secp256k1` ECDLP solver `C : B2Circuit 513 256` and EVERY output bit
`j : Fin 256`, output `j` does NOT agree with any `GF(2)`-affine function of all 513 input bits
even restricted to nonzero `secp256k1` points! -/
theorem secp256k1_exact_b2_no_affine_output (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C)
    (j : Fin 256) (c : ZMod 2) (w : Fin 513 → ZMod 2) :
    ¬ ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        b2z (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j) =
          c + ∑ a : Fin 513, w a * b2z (encodeSecpPoint (x • Secp256k1.gen) a) := by
  intro hall
  have h1 := (dualBasis769_identities j).2.2 C hC j
  simp only [↓reduceIte] at h1
  have h2 : (∑ t : Fin 769, dualWeight j t *
      b2z (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j)) = 0 := by
    calc _ = ∑ t : Fin 769, dualWeight j t *
            (c + ∑ a : Fin 513, w a * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) a)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hall (chainPt769 t) (chainPt769_ne_zero t)]
      _ = 0 := dualWeight_annihilates_affine j c w
  rw [h2] at h1
  exact absurd h1 (by decide)

private theorem secp256k1_exact_b2_no_pair_xor_affine_nonzero (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (j₁ j₂ : Fin 256) (hne : j₁ ≠ j₂)
    (c : ZMod 2) (w : Fin 513 → ZMod 2) :
    ¬ ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        b2z (xor (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁)
                 (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂)) =
          c + ∑ a : Fin 513, w a * b2z (encodeSecpPoint (x • Secp256k1.gen) a) := by
  intro hall
  have h1 := (dualBasis769_identities j₁).2.2 C hC j₁
  have h2 := (dualBasis769_identities j₁).2.2 C hC j₂
  have hne' : j₂ ≠ j₁ := hne.symm
  simp only [↓reduceIte, hne'] at h1 h2
  have hsum : (∑ t : Fin 769, dualWeight j₁ t *
      b2z (xor (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j₁)
               (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j₂))) = 1 := by
    simp_rw [b2z_xor, mul_add, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]
  have hzero : (∑ t : Fin 769, dualWeight j₁ t *
      b2z (xor (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j₁)
               (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j₂))) = 0 := by
    calc _ = ∑ t : Fin 769, dualWeight j₁ t *
            (c + ∑ a : Fin 513, w a * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) a)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hall (chainPt769 t) (chainPt769_ne_zero t)]
      _ = 0 := dualWeight_annihilates_affine j₁ c w
  rw [hzero] at hsum
  exact absurd hsum (by decide)

private theorem nonAndType_b2op_is_affine {op : B2Op} (h : isAndTypeB2Op op = false) :
    ∃ c d₁ d₂ : ZMod 2, ∀ a b : Bool, b2z (op a b) = c + d₁ * b2z a + d₂ * b2z b := by
  unfold isAndTypeB2Op isEssentialB2Op isLinearB2Op at h
  cases h00 : op false false <;> cases h01 : op false true <;>
    cases h10 : op true false <;> cases h11 : op true true <;>
    simp only [h00, h01, h10, h11] at h
  · exact ⟨0, 0, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · cases h
  · exact ⟨0, 1, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · exact ⟨0, 0, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · exact ⟨0, 1, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · cases h
  · exact ⟨1, 1, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · exact ⟨1, 0, 1, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · exact ⟨1, 1, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩
  · cases h
  · cases h
  · exact ⟨1, 0, 0, fun a b => by cases a <;> cases b <;> (simp only [h00, h01, h10, h11, b2z]; decide)⟩

private theorem b2_trace_in_affine_add_nonlinear_span {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g),
      ∃ (c : ZMod 2) (α : Fin n → ZMod 2) (β : P.nonlinearGates → ZMod 2),
        ∀ xb : Fin n → Bool,
          b2z (P.trace xb w) =
            c + (∑ a : Fin n, α a * b2z (xb a)) +
              ∑ u : P.nonlinearGates, β u * b2z (P.eval xb u.1)
  | 0, .empty, .input a =>
      ⟨0, fun a' => if a' = a then 1 else 0, fun u => Fin.elim0 u.1, fun xb => by
        simp [B2Program.trace]⟩
  | 0, .empty, .gate u => Fin.elim0 u
  | g + 1, .gate prev line, w => by
      have liftSpan : ∀ (w' : B2Wire n g),
          ∃ (c : ZMod 2) (α : Fin n → ZMod 2) (β : (prev.gate line).nonlinearGates → ZMod 2),
            ∀ xb : Fin n → Bool,
              b2z (prev.trace xb w') =
                c + (∑ a : Fin n, α a * b2z (xb a)) +
                  ∑ u : (prev.gate line).nonlinearGates, β u * b2z ((prev.gate line).eval xb u.1) := by
        intro w'
        obtain ⟨c, α, β, hsp⟩ := b2_trace_in_affine_add_nonlinear_span prev w'
        let βf : Fin (g + 1) → ZMod 2 :=
          Fin.lastCases 0 (fun u' =>
            if hu' : u' ∈ prev.nonlinearGates then β ⟨u', hu'⟩ else 0)
        refine ⟨c, α, fun u => βf u.1, fun xb => ?_⟩
        rw [hsp xb]
        congr 1
        have hnl := prev.nonlinearGates_gate line
        have hsum_eq : (∑ u : (prev.gate line).nonlinearGates,
            βf u.1 * b2z ((prev.gate line).eval xb u.1)) =
            ∑ u ∈ (prev.gate line).nonlinearGates,
              βf u * b2z ((prev.gate line).eval xb u) :=
          Finset.sum_coe_sort (prev.gate line).nonlinearGates
            (fun u => βf u * b2z ((prev.gate line).eval xb u))
        rw [hsum_eq, hnl]
        cases hand : isAndTypeB2Op line.op
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_map, Fin.coe_castSuccEmb,
            βf, Fin.lastCases_castSucc, B2Program.eval_gate_castSucc]
          rw [← Finset.sum_coe_sort prev.nonlinearGates]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [u.2]
        · simp only [↓reduceIte]
          have hnot : Fin.last g ∉ prev.nonlinearGates.map Fin.castSuccEmb := by
            intro hm; rcases Finset.mem_map.mp hm with ⟨v, _, hv⟩
            exact Fin.castSucc_ne_last v hv
          rw [Finset.sum_insert hnot, Finset.sum_map]
          simp only [βf, Fin.lastCases_last, zero_mul, zero_add,
            Fin.coe_castSuccEmb, Fin.lastCases_castSucc, B2Program.eval_gate_castSucc]
          rw [← Finset.sum_coe_sort prev.nonlinearGates]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [u.2]
      cases w with
      | input a =>
          simpa [B2Program.trace] using liftSpan (.input a)
      | gate u =>
          cases u using Fin.lastCases with
          | cast u' =>
              simpa [B2Program.trace, B2Program.eval_gate_castSucc] using liftSpan (.gate u')
          | last =>
              cases hand : isAndTypeB2Op line.op
              · obtain ⟨c₀, d₁, d₂, hop⟩ := nonAndType_b2op_is_affine hand
                obtain ⟨c₁, α₁, β₁, h₁⟩ := liftSpan line.left
                obtain ⟨c₂, α₂, β₂, h₂⟩ := liftSpan line.right
                refine ⟨c₀ + d₁ * c₁ + d₂ * c₂,
                  fun a => d₁ * α₁ a + d₂ * α₂ a,
                  fun v => d₁ * β₁ v + d₂ * β₂ v, fun xb => ?_⟩
                rw [B2Program.trace_gate, B2Program.eval_gate_last, hop, h₁ xb, h₂ xb]
                simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
                ring
              · have hmem : Fin.last g ∈ (prev.gate line).nonlinearGates := by
                  rw [prev.nonlinearGates_gate, hand]; simp
                refine ⟨0, fun _ => 0,
                  fun v => if v = ⟨Fin.last g, hmem⟩ then 1 else 0, fun xb => ?_⟩
                simp [B2Program.trace]

/-- **Multiplicative Complexity Floor on Concrete `secp256k1` (`secp256k1_exact_b2_nonlinear_ge_256`):**
Every unrestricted full-16-gate `B2Circuit 513 256` solving Bitcoin's exact `secp256k1` ECDLP
requires **at least `256` nonlinear (`AND`-type) gates** (`256 ≤ C.nonlinearGateCount`)! -/
theorem secp256k1_exact_b2_nonlinear_ge_256 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    256 ≤ C.nonlinearGateCount := by
  have hex : ∀ j' : Fin 256, ∃ (c : ZMod 2) (α : Fin 513 → ZMod 2)
      (β : C.program.nonlinearGates → ZMod 2),
      ∀ xb : Fin 513 → Bool,
        b2z (C.eval xb j') =
          c + (∑ a : Fin 513, α a * b2z (xb a)) +
            ∑ u : C.program.nonlinearGates, β u * b2z (C.program.eval xb u.1) :=
    fun j' => b2_trace_in_affine_add_nonlinear_span C.program (C.outputs j')
  choose c α β hspan using hex
  let M : Fin 256 → C.program.nonlinearGates → ZMod 2 := fun j u =>
    ∑ t : Fin 769, dualWeight j t * b2z (C.program.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) u.1)
  have hfactor : ∀ j j' : Fin 256,
      (∑ u : C.program.nonlinearGates, β j' u * M j u) = if j' = j then 1 else 0 := by
    intro j j'
    have h1 := (dualBasis769_identities j).2.2 C hC j'
    have h2 : (∑ t : Fin 769, dualWeight j t *
        b2z (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j')) =
        ∑ u : C.program.nonlinearGates, β j' u * M j u := by
      have hsp : ∀ t : Fin 769,
          dualWeight j t * b2z (C.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) j') =
          dualWeight j t *
            (c j' + ∑ a : Fin 513, α j' a * b2z (encodeSecpPoint (chainPt769 t • Secp256k1.gen) a)) +
          dualWeight j t *
            ∑ u : C.program.nonlinearGates, β j' u * b2z (C.program.eval (encodeSecpPoint (chainPt769 t • Secp256k1.gen)) u.1) := by
        intro t; rw [hspan j', mul_add]
      simp_rw [hsp, Finset.sum_add_distrib]
      rw [dualWeight_annihilates_affine j (c j') (α j'), zero_add]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [M, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [← h2, h1]
  let F : (Fin 256 → ZMod 2) → (C.program.nonlinearGates → ZMod 2) :=
    fun v u => ∑ j : Fin 256, v j * M j u
  let G : (C.program.nonlinearGates → ZMod 2) → (Fin 256 → ZMod 2) :=
    fun w j' => ∑ u : C.program.nonlinearGates, β j' u * w u
  have hGF : ∀ v : Fin 256 → ZMod 2, G (F v) = v := by
    intro v
    funext j'
    simp only [G, F, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin 256,
        (∑ u : C.program.nonlinearGates, β j' u * (v j * M j u)) =
          v j * if j' = j then 1 else 0 := by
      intro j
      rw [← hfactor j j', Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [hterm]
    simp
  have hFinj : Function.Injective F := Function.LeftInverse.injective hGF
  have hcard := Fintype.card_le_of_injective F hFinj
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe] at hcard
  change 2 ^ 256 ≤ 2 ^ C.nonlinearGateCount at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-- **Nonlinear–Output Tradeoff (`secp256k1_exact_b2_size_add_andOutputs_ge_512`):**
For EVERY exact full-`B_2` `secp256k1` ECDLP solver `C : B2Circuit 513 256`, letting `|A_out|` be
the number of `AND`-type output gates, **`512 ≤ C.size + |A_out|`**! -/
theorem secp256k1_exact_b2_size_add_andOutputs_ge_512 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) :
    512 ≤ C.size +
      (Finset.univ.filter fun j : Fin 256 =>
        (match C.outputs j with
        | .gate u => isAndTypeB2Op (C.program.lines u).op
        | .input _ => false) = true).card := by
  have hgate : ∀ j : Fin 256, ∃ u : Fin C.size, C.outputs j = .gate u := fun j => by
    cases hw : C.outputs j with
    | input k => exact absurd hw (secp256k1_exact_b2_output_ne_input C hC j k)
    | gate u => exact ⟨u, rfl⟩
  choose g hg using hgate
  have hginj : Function.Injective g := fun j₁ j₂ h =>
    secp256k1_exact_b2_outputs_injective C hC (by rw [hg j₁, hg j₂, h])
  let O : Finset (Fin C.size) := Finset.univ.image g
  have hO_card : O.card = 256 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  let A_out : Finset (Fin C.size) := O.filter fun u => isAndTypeB2Op (C.program.lines u).op = true
  let L_out : Finset (Fin C.size) := O.filter fun u => isAndTypeB2Op (C.program.lines u).op = false
  have hdisj_AL : Disjoint A_out L_out := by
    rw [Finset.disjoint_left]; intro u ha hl
    rw [Finset.mem_filter] at ha hl; rw [ha.2] at hl; cases hl.2
  have hunion_O : A_out ∪ L_out = O := by
    ext u; simp only [A_out, L_out, Finset.mem_union, Finset.mem_filter]
    cases isAndTypeB2Op (C.program.lines u).op <;> simp
  have hcard_O : A_out.card + L_out.card = 256 := by
    rw [← Finset.card_union_of_disjoint hdisj_AL, hunion_O, hO_card]
  have hdisj_NL : Disjoint C.program.nonlinearGates L_out := by
    rw [Finset.disjoint_left]; intro u hnl hl
    rw [B2Program.nonlinearGates, Finset.mem_filter] at hnl
    rw [Finset.mem_filter] at hl
    rw [hnl.2] at hl; cases hl.2
  have hle_size : C.nonlinearGateCount + L_out.card ≤ C.size := by
    change C.program.nonlinearGates.card + L_out.card ≤ C.size
    rw [← Finset.card_union_of_disjoint hdisj_NL]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hA_eq : A_out.card = (Finset.univ.filter fun j : Fin 256 =>
      (match C.outputs j with
      | .gate u => isAndTypeB2Op (C.program.lines u).op
      | .input _ => false) = true).card := by
    have heq : A_out = (Finset.univ.filter fun j : Fin 256 =>
        (match C.outputs j with
        | .gate u => isAndTypeB2Op (C.program.lines u).op
        | .input _ => false) = true).image g := by
      ext u; simp only [A_out, O, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, ha⟩; exact ⟨j, by rw [hg j]; exact ha, rfl⟩
      · rintro ⟨j, ha, rfl⟩; rw [hg j] at ha; exact ⟨⟨j, rfl⟩, ha⟩
    rw [heq, Finset.card_image_of_injective _ hginj]
  have hnl := secp256k1_exact_b2_nonlinear_ge_256 C hC
  omega

/-! ## Part 3: `140`-Point 8-Octant Verifier, `3 ≤ outputDepths` on AND Outputs, Depth-2 `512 ≤ C.size`, & Unconditional `384 ≤ C.size` on `SolvesSecpExactB2` -/

/-! ### 3a. `140`-Point Pure-Kernel 8-Octant Verifier (`pts140 = chain769K.take 140`) -/

private def fullMask512P3 : ℕ := (1 <<< 512) - 1
private def spreadFull512P3 : ℕ := spread512 512 fullMask512P3
private def allOnes262144 : ℕ := (1 <<< 262144) - 1
private def diagMask512P3 : ℕ := spread512 513 fullMask512P3
private def offDiagMask512P3 : ℕ := allOnes262144 ^^^ diagMask512P3

private def buildMats140 : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | (k, ax, ay) :: rest =>
      let pv := ax ||| (ay <<< 256)
      let zv := fullMask512P3 ^^^ pv
      let sP := spread512 512 pv
      let sZ := spreadFull512P3 - sP
      (k, sP * pv, sZ * pv, sZ * zv) :: buildMats140 rest

private def checkJ_six (j targetDiag targetOff : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], aTTT, aTFT, aTFF, aFTT, aFFT, aFFF =>
      (aTTT == targetDiag) && ((aTFT &&& targetOff) == targetOff) && (aTFF == targetDiag) &&
      (aFTT == targetDiag) && ((aFFT &&& targetOff) == targetOff) && (aFFF == targetDiag)
  | (k, mTT, mFT, mFF) :: rest, aTTT, aTFT, aTFF, aFTT, aFFT, aFFF =>
      if k.testBit j then
        checkJ_six j targetDiag targetOff rest (aTTT ||| mTT) (aTFT ||| mFT) (aTFF ||| mFF) aFTT aFFT aFFF
      else
        checkJ_six j targetDiag targetOff rest aTTT aTFT aTFF (aFTT ||| mTT) (aFFT ||| mFT) (aFFF ||| mFF)

private def checkAll6_j : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _, _, _ => true
  | j + 1, td, toff, mats =>
      checkJ_six j td toff mats 0 0 0 0 0 0 && checkAll6_j j td toff mats

private theorem octants140_ok :
    checkAll6_j 256 allOnes262144 offDiagMask512P3 (buildMats140 (chain769K.take 140)) = true := by
  decide +kernel

private theorem checkAll6_j_sound :
    ∀ (m td toff : ℕ) (mats : List (ℕ × ℕ × ℕ × ℕ)),
      checkAll6_j m td toff mats = true →
      ∀ j < m, checkJ_six j td toff mats 0 0 0 0 0 0 = true
  | 0, _, _, _, _, _, hj => by omega
  | m + 1, td, toff, mats, hok, j, hj => by
      unfold checkAll6_j at hok
      simp only [Bool.and_eq_true] at hok
      by_cases hjm : j = m
      · subst hjm; exact hok.1
      · exact checkAll6_j_sound m td toff mats hok.2 j (by omega)

private theorem checkJ_six_sound (j td toff idx : ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (aTTT aTFT aTFF aFTT aFFT aFFF : ℕ),
      checkJ_six j td toff (buildMats140 L) aTTT aTFT aTFF aFTT aFFT aFFF = true →
      (td.testBit idx = true → aTTT.testBit idx = false →
        ∃ e ∈ L, e.1.testBit j = true ∧
          let pv := e.2.1 ||| (e.2.2 <<< 256)
          (spread512 512 pv * pv).testBit idx = true) ∧
      (toff.testBit idx = true → aTFT.testBit idx = false →
        ∃ e ∈ L, e.1.testBit j = true ∧
          let pv := e.2.1 ||| (e.2.2 <<< 256)
          ((spreadFull512P3 - spread512 512 pv) * pv).testBit idx = true) ∧
      (td.testBit idx = true → aTFF.testBit idx = false →
        ∃ e ∈ L, e.1.testBit j = true ∧
          let pv := e.2.1 ||| (e.2.2 <<< 256)
          ((spreadFull512P3 - spread512 512 pv) * (fullMask512P3 ^^^ pv)).testBit idx = true) ∧
      (td.testBit idx = true → aFTT.testBit idx = false →
        ∃ e ∈ L, e.1.testBit j = false ∧
          let pv := e.2.1 ||| (e.2.2 <<< 256)
          (spread512 512 pv * pv).testBit idx = true) ∧
      (toff.testBit idx = true → aFFT.testBit idx = false →
        ∃ e ∈ L, e.1.testBit j = false ∧
          let pv := e.2.1 ||| (e.2.2 <<< 256)
          ((spreadFull512P3 - spread512 512 pv) * pv).testBit idx = true) ∧
      (td.testBit idx = true → aFFF.testBit idx = false →
        ∃ e ∈ L, e.1.testBit j = false ∧
          let pv := e.2.1 ||| (e.2.2 <<< 256)
          ((spreadFull512P3 - spread512 512 pv) * (fullMask512P3 ^^^ pv)).testBit idx = true)
  | [], aTTT, aTFT, aTFF, aFTT, aFFT, aFFF, hok => by
      simp only [buildMats140, checkJ_six, Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro htd hf; rw [h1] at hf; rw [htd] at hf; cases hf
      · intro htoff hf
        have hb := congrArg (fun z => z.testBit idx) h2
        rw [Nat.testBit_and, hf, Bool.false_and, htoff] at hb; cases hb
      · intro htd hf; rw [h3] at hf; rw [htd] at hf; cases hf
      · intro htd hf; rw [h4] at hf; rw [htd] at hf; cases hf
      · intro htoff hf
        have hb := congrArg (fun z => z.testBit idx) h5
        rw [Nat.testBit_and, hf, Bool.false_and, htoff] at hb; cases hb
      · intro htd hf; rw [h6] at hf; rw [htd] at hf; cases hf
  | (k, ax, ay) :: rest, aTTT, aTFT, aTFF, aFTT, aFFT, aFFF, hok => by
      simp only [buildMats140, checkJ_six] at hok
      set pv := ax ||| (ay <<< 256)
      set zv := fullMask512P3 ^^^ pv
      set sP := spread512 512 pv
      set sZ := spreadFull512P3 - sP
      cases hkj : k.testBit j
      · simp only [hkj, Bool.false_eq_true, ↓reduceIte] at hok
        have ih := checkJ_six_sound j td toff idx rest aTTT aTFT aTFF (aFTT ||| sP * pv)
          (aFFT ||| sZ * pv) (aFFF ||| sZ * zv) hok
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro htd hf; obtain ⟨e, he, h⟩ := ih.1 htd hf; exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · intro htoff hf; obtain ⟨e, he, h⟩ := ih.2.1 htoff hf; exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · intro htd hf; obtain ⟨e, he, h⟩ := ih.2.2.1 htd hf; exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · intro htd hf
          cases hm : (sP * pv).testBit idx
          · obtain ⟨e, he, h⟩ := ih.2.2.2.1 htd (by rw [Nat.testBit_or, hf, hm]; rfl)
            exact ⟨e, List.mem_cons_of_mem _ he, h⟩
          · exact ⟨(k, ax, ay), List.mem_cons_self, hkj, hm⟩
        · intro htoff hf
          cases hm : (sZ * pv).testBit idx
          · obtain ⟨e, he, h⟩ := ih.2.2.2.2.1 htoff (by rw [Nat.testBit_or, hf, hm]; rfl)
            exact ⟨e, List.mem_cons_of_mem _ he, h⟩
          · exact ⟨(k, ax, ay), List.mem_cons_self, hkj, hm⟩
        · intro htd hf
          cases hm : (sZ * zv).testBit idx
          · obtain ⟨e, he, h⟩ := ih.2.2.2.2.2 htd (by rw [Nat.testBit_or, hf, hm]; rfl)
            exact ⟨e, List.mem_cons_of_mem _ he, h⟩
          · exact ⟨(k, ax, ay), List.mem_cons_self, hkj, hm⟩
      · simp only [hkj, ↓reduceIte] at hok
        have ih := checkJ_six_sound j td toff idx rest (aTTT ||| sP * pv)
          (aTFT ||| sZ * pv) (aTFF ||| sZ * zv) aFTT aFFT aFFF hok
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro htd hf
          cases hm : (sP * pv).testBit idx
          · obtain ⟨e, he, h⟩ := ih.1 htd (by rw [Nat.testBit_or, hf, hm]; rfl)
            exact ⟨e, List.mem_cons_of_mem _ he, h⟩
          · exact ⟨(k, ax, ay), List.mem_cons_self, hkj, hm⟩
        · intro htoff hf
          cases hm : (sZ * pv).testBit idx
          · obtain ⟨e, he, h⟩ := ih.2.1 htoff (by rw [Nat.testBit_or, hf, hm]; rfl)
            exact ⟨e, List.mem_cons_of_mem _ he, h⟩
          · exact ⟨(k, ax, ay), List.mem_cons_self, hkj, hm⟩
        · intro htd hf
          cases hm : (sZ * zv).testBit idx
          · obtain ⟨e, he, h⟩ := ih.2.2.1 htd (by rw [Nat.testBit_or, hf, hm]; rfl)
            exact ⟨e, List.mem_cons_of_mem _ he, h⟩
          · exact ⟨(k, ax, ay), List.mem_cons_self, hkj, hm⟩
        · intro htd hf; obtain ⟨e, he, h⟩ := ih.2.2.2.1 htd hf; exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · intro htoff hf; obtain ⟨e, he, h⟩ := ih.2.2.2.2.1 htoff hf; exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · intro htd hf; obtain ⟨e, he, h⟩ := ih.2.2.2.2.2 htd hf; exact ⟨e, List.mem_cons_of_mem _ he, h⟩

private theorem packCoord512_lt_p3 {ax ay : ℕ} (hax : ax < 2 ^ 256) (hay : ay < 2 ^ 256) :
    (ax ||| (ay <<< 256)) < 2 ^ 512 := by
  have h1 : ax < 2 ^ 512 :=
    lt_trans hax (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 256 < 512))
  have h2 : ay <<< 256 < 2 ^ 512 := by
    rw [Nat.shiftLeft_eq]
    calc ay * 2 ^ 256 < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_right hay (Nat.pow_pos (by decide))
      _ = 2 ^ 512 := by rw [← pow_add]
  exact Nat.or_lt_two_pow h1 h2

private theorem testBit_packCoord512_p3 {ax ay : ℕ} (hax : ax < 2 ^ 256) (a : Fin 512) :
    (ax ||| (ay <<< 256)).testBit a.val =
      if a.val < 256 then ax.testBit a.val else ay.testBit (a.val - 256) := by
  rw [Nat.testBit_or, testBit_shiftLeft_p3]
  by_cases ha : a.val < 256
  · have hge : ¬ 256 ≤ a.val := by omega
    simp [ha, hge]
  · have hge : 256 ≤ a.val := by omega
    have hax0 : ax.testBit a.val = false := testBit_eq_false_of_lt_two_pow_p3 hax hge
    simp [ha, hge, hax0]

private theorem testBit_offDiagMask512P3 {a b : Fin 512} (hab : a ≠ b) :
    offDiagMask512P3.testBit (a.val * 512 + b.val) = true := by
  unfold offDiagMask512P3 allOnes262144 diagMask512P3
  rw [Nat.testBit_xor, testBit_fullMask (by omega : a.val * 512 + b.val < 262144),
    testBit_spread512 (by decide : 1 ≤ 513)]
  have hnot : ¬ ((a.val * 512 + b.val) / 513 < 512 ∧ (a.val * 512 + b.val) % 513 = 0) := by
    intro ⟨hdiv, hmod⟩
    set m := (a.val * 512 + b.val) / 513
    have hdm := Nat.div_add_mod (a.val * 512 + b.val) 513
    have heq : a.val * 512 + b.val = m * 512 + m := by omega
    have ha_eq : a.val = m := by omega
    have hb_eq : b.val = m := by omega
    exact hab (Fin.ext (by omega))
  by_cases hdiv : (a.val * 512 + b.val) / 513 < 512
  · have hmod : (a.val * 512 + b.val) % 513 ≠ 0 := fun h => hnot ⟨hdiv, h⟩
    simp [hdiv, hmod]
  · simp [hdiv]

private theorem coordBit_eq_packCoord512 {k ax ay : ℕ}
    (hax : ax < Secp256k1.p) (hay : ay < Secp256k1.p)
    {hns : affCurve.Nonsingular (ax : ZMod Secp256k1.p) (ay : ZMod Secp256k1.p)}
    (hpt : ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 =
      WeierstrassCurve.Affine.Point.some (ax : ZMod Secp256k1.p) (ay : ZMod Secp256k1.p) hns)
    (a : Fin 512) :
    encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ =
      (ax ||| (ay <<< 256)).testBit a.val := by
  have hpp : Secp256k1.p < 2 ^ 256 := by decide
  rw [testBit_packCoord512_p3 (lt_trans hax hpp) a]
  have he := encodeSecpPoint_entry_p3 hax hay hpt
  by_cases ha : a.val < 256
  · simp only [ha, ↓reduceIte]
    exact he.2.1 ⟨a.val, ha⟩
  · simp only [ha, ↓reduceIte]
    have hfin : (⟨a.val + 1, by omega⟩ : Fin 513) = ⟨(a.val - 256) + 257, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
    exact he.2.2 ⟨a.val - 256, by omega⟩

private theorem bool_eq_false_of_true_xor {b : Bool} (h : (xor true b) = true) : b = false := by
  cases b <;> simp_all

/-- **All 8 Octants Covered Across Every `(j, a, b)` Triple (`secp256k1_exact_all_octants`):**
For EVERY scalar output bit `j : Fin 256`, EVERY pair of distinct coordinate bit indices
`a ≠ b : Fin 512` (corresponding to input wires `a + 1` and `b + 1` of `encodeSecpPoint`), and
EVERY triple of target bits `(sj, sa, sb) ∈ Bool³`, there exists a concrete scalar
`k ∈ [2^256 - n, n)` (witnessed inside the first `140` points of our verified `secp256k1`
doubling chain) with `k.testBit j = sj`, `x_{a+1} = sa`, and `x_{b+1} = sb`! -/
theorem secp256k1_exact_all_octants (j : Fin 256) (a b : Fin 512) (hab : a ≠ b)
    (sj sa sb : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j.val = sj ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ = sa ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨b.val + 1, by omega⟩ = sb := by
  have hok_j := checkAll6_j_sound 256 allOnes262144 offDiagMask512P3
    (buildMats140 (chain769K.take 140)) octants140_ok j.val j.isLt
  have hpp : Secp256k1.p < 2 ^ 256 := by decide
  have decodeEntry : ∀ (e : ℕ × ℕ × ℕ), e ∈ chain769K.take 140 →
      2 ^ 256 - Secp256k1.n ≤ e.1 ∧ e.1 < Secp256k1.n ∧
      (e.2.1 ||| (e.2.2 <<< 256)) < 2 ^ 512 ∧
      (∀ c : Fin 512,
        encodeSecpPoint ((e.1 : ZMod Secp256k1.n) • Secp256k1.gen) ⟨c.val + 1, by omega⟩ =
          (e.2.1 ||| (e.2.2 <<< 256)).testBit c.val) := by
    intro e he
    have hrep := chain769K_mem_represents e (List.mem_of_mem_take he)
    obtain ⟨hlo, hhi, hax, hay, hns, hpt⟩ := hrep
    exact ⟨hlo, hhi, packCoord512_lt_p3 (lt_trans hax hpp) (lt_trans hay hpp),
      fun c => coordBit_eq_packCoord512 hax hay hpt c⟩
  have htd_ab : allOnes262144.testBit (a.val * 512 + b.val) = true :=
    testBit_fullMask (by omega : a.val * 512 + b.val < 262144)
  have htoff_ab : offDiagMask512P3.testBit (a.val * 512 + b.val) = true :=
    testBit_offDiagMask512P3 hab
  have htoff_ba : offDiagMask512P3.testBit (b.val * 512 + a.val) = true :=
    testBit_offDiagMask512P3 hab.symm
  cases sj <;> cases sa <;> cases sb
  · -- (F, F, F)
    have h6 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (a.val * 512 + b.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).2.2.2.2.2 htd_ab (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h6
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [spreadFull512P3, fullMask512P3, spread512_sub_eq (by decide : 1 ≤ 512),
      testBit_spread512_mul (by decide : 1 ≤ 512) (fullMask_xor_lt hpv) a.isLt b.isLt,
      Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_xor,
      testBit_fullMask a.isLt, testBit_fullMask b.isLt] at hbit
    exact ⟨e.1, hlo, hhi, hkj,
      (hcoord a).trans (bool_eq_false_of_true_xor hbit.1),
      (hcoord b).trans (bool_eq_false_of_true_xor hbit.2)⟩
  · -- (F, F, T)
    have h5 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (a.val * 512 + b.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).2.2.2.2.1 htoff_ab (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h5
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [spreadFull512P3, fullMask512P3, spread512_sub_eq (by decide : 1 ≤ 512),
      testBit_spread512_mul (by decide : 1 ≤ 512) hpv a.isLt b.isLt,
      Bool.and_eq_true, Nat.testBit_xor, testBit_fullMask a.isLt] at hbit
    exact ⟨e.1, hlo, hhi, hkj,
      (hcoord a).trans (bool_eq_false_of_true_xor hbit.1),
      (hcoord b).trans hbit.2⟩
  · -- (F, T, F): swap a ↔ b in (F, F, T)
    have h5 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (b.val * 512 + a.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).2.2.2.2.1 htoff_ba (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h5
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [spreadFull512P3, fullMask512P3, spread512_sub_eq (by decide : 1 ≤ 512),
      testBit_spread512_mul (by decide : 1 ≤ 512) hpv b.isLt a.isLt,
      Bool.and_eq_true, Nat.testBit_xor, testBit_fullMask b.isLt] at hbit
    exact ⟨e.1, hlo, hhi, hkj,
      (hcoord a).trans hbit.2,
      (hcoord b).trans (bool_eq_false_of_true_xor hbit.1)⟩
  · -- (F, T, T)
    have h4 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (a.val * 512 + b.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).2.2.2.1 htd_ab (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h4
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [testBit_spread512_mul (by decide : 1 ≤ 512) hpv a.isLt b.isLt, Bool.and_eq_true] at hbit
    exact ⟨e.1, hlo, hhi, hkj, (hcoord a).trans hbit.1, (hcoord b).trans hbit.2⟩
  · -- (T, F, F)
    have h3 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (a.val * 512 + b.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).2.2.1 htd_ab (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h3
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [spreadFull512P3, fullMask512P3, spread512_sub_eq (by decide : 1 ≤ 512),
      testBit_spread512_mul (by decide : 1 ≤ 512) (fullMask_xor_lt hpv) a.isLt b.isLt,
      Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_xor,
      testBit_fullMask a.isLt, testBit_fullMask b.isLt] at hbit
    exact ⟨e.1, hlo, hhi, hkj,
      (hcoord a).trans (bool_eq_false_of_true_xor hbit.1),
      (hcoord b).trans (bool_eq_false_of_true_xor hbit.2)⟩
  · -- (T, F, T)
    have h2 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (a.val * 512 + b.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).2.1 htoff_ab (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h2
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [spreadFull512P3, fullMask512P3, spread512_sub_eq (by decide : 1 ≤ 512),
      testBit_spread512_mul (by decide : 1 ≤ 512) hpv a.isLt b.isLt,
      Bool.and_eq_true, Nat.testBit_xor, testBit_fullMask a.isLt] at hbit
    exact ⟨e.1, hlo, hhi, hkj,
      (hcoord a).trans (bool_eq_false_of_true_xor hbit.1),
      (hcoord b).trans hbit.2⟩
  · -- (T, T, F): swap a ↔ b in (T, F, T)
    have h2 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (b.val * 512 + a.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).2.1 htoff_ba (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h2
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [spreadFull512P3, fullMask512P3, spread512_sub_eq (by decide : 1 ≤ 512),
      testBit_spread512_mul (by decide : 1 ≤ 512) hpv b.isLt a.isLt,
      Bool.and_eq_true, Nat.testBit_xor, testBit_fullMask b.isLt] at hbit
    exact ⟨e.1, hlo, hhi, hkj,
      (hcoord a).trans hbit.2,
      (hcoord b).trans (bool_eq_false_of_true_xor hbit.1)⟩
  · -- (T, T, T)
    have h1 := (checkJ_six_sound j.val allOnes262144 offDiagMask512P3 (a.val * 512 + b.val)
      (chain769K.take 140) 0 0 0 0 0 0 hok_j).1 htd_ab (by simp)
    obtain ⟨e, he, hkj, hbit⟩ := h1
    obtain ⟨hlo, hhi, hpv, hcoord⟩ := decodeEntry e he
    dsimp only at hbit
    rw [testBit_spread512_mul (by decide : 1 ≤ 512) hpv a.isLt b.isLt, Bool.and_eq_true] at hbit
    exact ⟨e.1, hlo, hhi, hkj, (hcoord a).trans hbit.1, (hcoord b).trans hbit.2⟩

/-! ### 3b. `3 ≤ C.outputDepths j` on AND Outputs & Depth-2 `512 ≤ C.size` -/

private theorem finset_le_two_cover_pair (S : Finset (Fin 513)) (hcard : S.card ≤ 2) :
    ∃ (a b : Fin 512), a ≠ b ∧
      ∀ i ∈ S, i = ⟨0, by decide⟩ ∨ i = ⟨a.val + 1, by omega⟩ ∨ i = ⟨b.val + 1, by omega⟩ := by
  let T : Finset (Fin 513) := S.erase ⟨0, by decide⟩
  have hTcard : T.card ≤ 2 := le_trans (Finset.card_erase_le) hcard
  have hTne0 : ∀ i ∈ T, 1 ≤ i.val := fun i hi => by
    have hne : i ≠ ⟨0, by decide⟩ := Finset.ne_of_mem_erase hi
    have : i.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  interval_cases htc : T.card
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, fun i hi => ?_⟩
    by_cases h0 : i = ⟨0, by decide⟩
    · exact Or.inl h0
    · exfalso
      have hmem : i ∈ T := Finset.mem_erase.mpr ⟨h0, hi⟩
      rw [Finset.card_eq_zero.mp htc] at hmem
      exact Finset.notMem_empty i hmem
  · obtain ⟨i₁, hTeq⟩ := Finset.card_eq_one.mp htc
    have hi₁ : 1 ≤ i₁.val := hTne0 i₁ (by rw [hTeq]; exact Finset.mem_singleton_self i₁)
    let a : Fin 512 := ⟨i₁.val - 1, by omega⟩
    let b : Fin 512 := if a.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      by_cases h0 : a.val = 0
      · simp only [b, h0, ↓reduceIte] at hv; omega
      · simp only [b, h0, ↓reduceIte] at hv
    refine ⟨a, b, hab, fun i hi => ?_⟩
    by_cases h0 : i = ⟨0, by decide⟩
    · exact Or.inl h0
    · have hmem : i ∈ T := Finset.mem_erase.mpr ⟨h0, hi⟩
      rw [hTeq, Finset.mem_singleton] at hmem
      subst hmem
      exact Or.inr (Or.inl (Fin.ext (by dsimp [a]; omega)))
  · obtain ⟨i₁, i₂, hne12, hTeq⟩ := Finset.card_eq_two.mp htc
    have hi₁ : 1 ≤ i₁.val := hTne0 i₁ (by rw [hTeq]; simp)
    have hi₂ : 1 ≤ i₂.val := hTne0 i₂ (by rw [hTeq]; simp)
    let a : Fin 512 := ⟨i₁.val - 1, by omega⟩
    let b : Fin 512 := ⟨i₂.val - 1, by omega⟩
    have hab : a ≠ b := fun h => hne12 (Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega))
    refine ⟨a, b, hab, fun i hi => ?_⟩
    by_cases h0 : i = ⟨0, by decide⟩
    · exact Or.inl h0
    · have hmem : i ∈ T := Finset.mem_erase.mpr ⟨h0, hi⟩
      rw [hTeq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr (Or.inl (Fin.ext (by dsimp [a]; omega)))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp [b]; omega)))

private theorem zmod_ne_zero_of_unique_range {k : ℕ}
    (hlo : 2 ^ 256 - Secp256k1.n ≤ k) (hhi : k < Secp256k1.n) :
    (k : ZMod Secp256k1.n) ≠ 0 := by
  have hpos : 0 < 2 ^ 256 - Secp256k1.n := by decide
  intro h0
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt hhi, ZMod.val_zero] at hv
  omega

/-- **AND-Output Depth-1 Child Collapse (`secp256k1_exact_b2_andOutput_no_depth1_child`):**
For EVERY exact full-`B_2` `secp256k1` ECDLP solver `C : B2Circuit 513 256` and EVERY `AND`-type
output gate `C.outputs j = .gate u`, any child wire of `u` having depth `≤ 1` MUST be constant
(stuck at its non-controlling value!) across all uniquely-recovered scalars `k ∈ [2^256 - n, n)`. -/
theorem secp256k1_exact_b2_andOutput_no_depth1_child (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (j : Fin 256) (u : Fin C.size) (hu : C.outputs j = .gate u)
    (hand : isAndTypeB2Op (C.program.lines u).op = true) :
    (C.program.wireDepths (C.program.lines u).left ≤ 1 →
      ∃ c : Bool, ∀ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k → k < Secp256k1.n →
        C.program.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen))
          (C.program.lines u).left = c) ∧
    (C.program.wireDepths (C.program.lines u).right ≤ 1 →
      ∃ c : Bool, ∀ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k → k < Secp256k1.n →
        C.program.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen))
          (C.program.lines u).right = c) := by
  constructor
  · intro hd
    obtain ⟨cin, cout, hctrl⟩ := andType_exists_controlling_left hand
    refine ⟨!cin, fun k hlo hhi => ?_⟩
    by_contra hne
    have hval : C.program.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen))
        (C.program.lines u).left = cin := by
      cases h : C.program.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen))
          (C.program.lines u).left <;> cases cin <;> simp_all
    have hcard : (C.program.wireSupport (C.program.lines u).left).card ≤ 2 :=
      le_trans (C.program.wireSupport_card_le_pow_depth _)
        (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd) (by decide))
    obtain ⟨a, b, hab, hcov⟩ := finset_le_two_cover_pair _ hcard
    set xb0 := encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)
    obtain ⟨k₁, hlo₁, hhi₁, hkj₁, ha₁, hb₁⟩ :=
      secp256k1_exact_all_octants j a b hab (!cout)
        (xb0 ⟨a.val + 1, by omega⟩) (xb0 ⟨b.val + 1, by omega⟩)
    set xb1 := encodeSecpPoint ((k₁ : ZMod Secp256k1.n) • Secp256k1.gen)
    have htr_eq : C.program.trace xb1 (C.program.lines u).left =
        C.program.trace xb0 (C.program.lines u).left := by
      refine C.program.dependsOn_trace _ fun i hi => ?_
      rcases hcov i hi with rfl | rfl | rfl
      · change encodeSecpPoint ((k₁ : ZMod Secp256k1.n) • Secp256k1.gen) ⟨0, by decide⟩ =
            encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨0, by decide⟩
        rw [b2_encodeSecpPoint_bit0_true_of_ne_zero (zmod_ne_zero_of_unique_range hlo₁ hhi₁),
            b2_encodeSecpPoint_bit0_true_of_ne_zero (zmod_ne_zero_of_unique_range hlo hhi)]
      · exact ha₁
      · exact hb₁
    have hev : C.eval xb1 j = cout := by
      unfold B2Circuit.eval
      rw [hu, B2Program.trace_gate, C.program.eval_eq_lines, htr_eq, hval]
      exact hctrl.1 _
    have hev' : C.eval xb1 j = !cout := by
      rw [exact_b2_eval_at_unique_p3 C hC hlo₁ hhi₁ j, hkj₁]
    rw [hev] at hev'
    cases cout <;> cases hev'
  · intro hd
    obtain ⟨cin, cout, hctrl⟩ := andType_exists_controlling_right hand
    refine ⟨!cin, fun k hlo hhi => ?_⟩
    by_contra hne
    have hval : C.program.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen))
        (C.program.lines u).right = cin := by
      cases h : C.program.trace (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen))
          (C.program.lines u).right <;> cases cin <;> simp_all
    have hcard : (C.program.wireSupport (C.program.lines u).right).card ≤ 2 :=
      le_trans (C.program.wireSupport_card_le_pow_depth _)
        (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd) (by decide))
    obtain ⟨a, b, hab, hcov⟩ := finset_le_two_cover_pair _ hcard
    set xb0 := encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)
    obtain ⟨k₁, hlo₁, hhi₁, hkj₁, ha₁, hb₁⟩ :=
      secp256k1_exact_all_octants j a b hab (!cout)
        (xb0 ⟨a.val + 1, by omega⟩) (xb0 ⟨b.val + 1, by omega⟩)
    set xb1 := encodeSecpPoint ((k₁ : ZMod Secp256k1.n) • Secp256k1.gen)
    have htr_eq : C.program.trace xb1 (C.program.lines u).right =
        C.program.trace xb0 (C.program.lines u).right := by
      refine C.program.dependsOn_trace _ fun i hi => ?_
      rcases hcov i hi with rfl | rfl | rfl
      · change encodeSecpPoint ((k₁ : ZMod Secp256k1.n) • Secp256k1.gen) ⟨0, by decide⟩ =
            encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨0, by decide⟩
        rw [b2_encodeSecpPoint_bit0_true_of_ne_zero (zmod_ne_zero_of_unique_range hlo₁ hhi₁),
            b2_encodeSecpPoint_bit0_true_of_ne_zero (zmod_ne_zero_of_unique_range hlo hhi)]
      · exact ha₁
      · exact hb₁
    have hev : C.eval xb1 j = cout := by
      unfold B2Circuit.eval
      rw [hu, B2Program.trace_gate, C.program.eval_eq_lines, htr_eq, hval]
      exact hctrl.1 _
    have hev' : C.eval xb1 j = !cout := by
      rw [exact_b2_eval_at_unique_p3 C hC hlo₁ hhi₁ j, hkj₁]
    rw [hev] at hev'
    cases cout <;> cases hev'

/-- **Every `AND`-Type Output Gate Has Depth `≥ 3` (`secp256k1_exact_b2_andOutput_depth_ge_3`):**
For EVERY raw (unsimplified) full-`B_2` exact `secp256k1` ECDLP solver `C : B2Circuit 513 256` and
EVERY `AND`-type output gate `C.outputs j = .gate u`, **`3 ≤ C.outputDepths j`**! -/
theorem secp256k1_exact_b2_andOutput_depth_ge_3 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (j : Fin 256) (u : Fin C.size) (hu : C.outputs j = .gate u)
    (hand : isAndTypeB2Op (C.program.lines u).op = true) :
    3 ≤ C.outputDepths j := by
  by_contra hlt
  have hle2 : C.outputDepths j ≤ 2 := by omega
  unfold B2Circuit.outputDepths at hle2
  rw [hu, B2Program.wireDepths, C.program.depths_eq_lines u] at hle2
  have hdL : C.program.wireDepths (C.program.lines u).left ≤ 1 := by omega
  have hdR : C.program.wireDepths (C.program.lines u).right ≤ 1 := by omega
  obtain ⟨hL, hR⟩ := secp256k1_exact_b2_andOutput_no_depth1_child C hC j u hu hand
  obtain ⟨cL, hcL⟩ := hL hdL
  obtain ⟨cR, hcR⟩ := hR hdR
  let v : Bool := (C.program.lines u).op cL cR
  obtain ⟨k, hlo, hhi, hkj, _, _⟩ :=
    secp256k1_exact_all_octants j ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (!v) false false
  have hev1 : C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j = v := by
    unfold B2Circuit.eval
    rw [hu, B2Program.trace_gate, C.program.eval_eq_lines, hcL k hlo hhi, hcR k hlo hhi]
  have hev2 : C.eval (encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen)) j = !v := by
    rw [exact_b2_eval_at_unique_p3 C hC hlo hhi j, hkj]
  rw [hev1] at hev2
  have hne : (!v) ≠ v := by cases v <;> decide
  exact hne hev2.symm

/-- **Depth-`≤ 2` Full-`B_2` Size Floor `512 ≤ C.size` (`secp256k1_exact_b2_depth2_size_ge_512`):**
Every depth-`≤ 2` full-16-gate `B2Circuit 513 256` solving Bitcoin's exact `secp256k1` ECDLP has
**at least `512` gates**! -/
theorem secp256k1_exact_b2_depth2_size_ge_512 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) (hd : C.depth ≤ 2) :
    512 ≤ C.size := by
  have htr := secp256k1_exact_b2_size_add_andOutputs_ge_512 C hC
  have hzero : (Finset.univ.filter fun j : Fin 256 =>
      (match C.outputs j with
      | .gate u => isAndTypeB2Op (C.program.lines u).op
      | .input _ => false) = true) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    cases hu : C.outputs j with
    | input _ => simp
    | gate u =>
        intro hand
        have h3 := secp256k1_exact_b2_andOutput_depth_ge_3 C hC j u hu hand
        have hle := C.outputDepths_le_depth j
        omega
  rw [hzero, Finset.card_empty, add_zero] at htr
  exact htr

/-- **Full-`B_2` Depth–Size Dichotomy (`secp256k1_exact_b2_depth_ge_3_or_size_ge_512`):**
Every full-16-gate `B2Circuit 513 256` solving exact `secp256k1` ECDLP EITHER has depth `≥ 3` OR
has size `≥ 512`! -/
theorem secp256k1_exact_b2_depth_ge_3_or_size_ge_512 (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) :
    3 ≤ C.depth ∨ 512 ≤ C.size := by
  by_cases hd : 3 ≤ C.depth
  · exact Or.inl hd
  · exact Or.inr (secp256k1_exact_b2_depth2_size_ge_512 C hC (by omega))

/-! ### 3c. Mixed-XOR Child Prohibition & Unconditional `384 ≤ C.size` on `SolvesSecpExactB2` -/

/-- **Mixed-XOR Output Child Prohibition (`secp256k1_exact_b2_lmix_child_forbidden`):**
Whenever an output bit `j` agrees on all nonzero `secp256k1` points with `c ⊕ v ⊕ x_a`
(`1 ≤ a.val`) for a gate `v` in a `B2Program 513 s`:
1. `v` CANNOT be an essential gate whose two children are distinct coordinate inputs `b ≠ d`
   (`I_coord2` is forbidden);
2. `v` CANNOT be an `AND`-type gate reading any direct coordinate input `b` (`1 ≤ b.val`)
   (`I_coord1_AND` is forbidden). -/
theorem secp256k1_exact_b2_lmix_child_forbidden (C : B2Circuit 513 256)
    (hC : SolvesSecpExactB2 C) {s : ℕ} (P : B2Program 513 s) (v : Fin s)
    (j : Fin 256) (a : Fin 513) (ha : 1 ≤ a.val) (c : Bool)
    (hev : ∀ x : ZMod Secp256k1.n, x ≠ 0 →
      C.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
        xor c (xor (P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                   (encodeSecpPoint (x • Secp256k1.gen) a))) :
    (∀ (b d : Fin 513), 1 ≤ b.val → 1 ≤ d.val → b ≠ d →
      isEssentialB2Op (P.lines v).op = true →
      (P.lines v).left = .input b → (P.lines v).right = .input d → False) ∧
    (isAndTypeB2Op (P.lines v).op = true →
      ∀ (b : Fin 513), 1 ≤ b.val →
        (P.lines v).left = .input b ∨ (P.lines v).right = .input b → False) := by
  have kill_and_coord :
      isAndTypeB2Op (P.lines v).op = true →
      ∀ (b : Fin 513), 1 ≤ b.val →
        (P.lines v).left = .input b ∨ (P.lines v).right = .input b → False := by
    intro hand b hb hlr
    have hctrl_ex : ∃ cin cout : Bool, ∀ x : ZMod Secp256k1.n,
        encodeSecpPoint (x • Secp256k1.gen) b = cin →
        P.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) = cout := by
      rcases hlr with hl | hr
      · obtain ⟨cin, cout, hctrl⟩ := andType_exists_controlling_left hand
        refine ⟨cin, cout, fun x hxb => ?_⟩
        rw [B2Program.trace_gate, P.eval_eq_lines, hl, B2Program.trace_input, hxb]
        exact hctrl.1 _
      · obtain ⟨cin, cout, hctrl⟩ := andType_exists_controlling_right hand
        refine ⟨cin, cout, fun x hxb => ?_⟩
        rw [B2Program.trace_gate, P.eval_eq_lines, hr, B2Program.trace_input, hxb]
        exact hctrl.1 _
    obtain ⟨cin, cout, hctrl⟩ := hctrl_ex
    let a' : Fin 512 := ⟨a.val - 1, by omega⟩
    let b' : Fin 512 := ⟨b.val - 1, by omega⟩
    have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
    have hb_eq : (⟨b'.val + 1, by omega⟩ : Fin 513) = b := Fin.ext (by dsimp [b']; omega)
    by_cases hab : a' = b'
    · have hab' : a = b := Fin.ext (by have := congrArg Fin.val hab; dsimp [a', b'] at this; omega)
      subst hab'
      let d' : Fin 512 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
      have had : a' ≠ d' := by
        intro h; have hv := congrArg Fin.val h
        by_cases h0 : a'.val = 0
        · simp only [d', h0, ↓reduceIte] at hv; omega
        · simp only [d', h0, ↓reduceIte] at hv
      let target : Bool := xor c (xor cout cin)
      obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ :=
        secp256k1_exact_all_octants j a' d' had (!target) cin false
      rw [ha_eq] at hxa
      have hne0 := zmod_ne_zero_of_unique_range hlo hhi
      have h1 := hev (k : ZMod Secp256k1.n) hne0
      rw [hctrl _ hxa, hxa, exact_b2_eval_at_unique_p3 C hC hlo hhi j, hkj] at h1
      have hne : (!target) ≠ target := by cases target <;> decide
      exact hne h1
    · let target : Bool := xor c (xor cout false)
      obtain ⟨k, hlo, hhi, hkj, hxa, hxb⟩ :=
        secp256k1_exact_all_octants j a' b' hab (!target) false cin
      rw [ha_eq] at hxa
      rw [hb_eq] at hxb
      have hne0 := zmod_ne_zero_of_unique_range hlo hhi
      have h1 := hev (k : ZMod Secp256k1.n) hne0
      rw [hctrl _ hxb, hxa, exact_b2_eval_at_unique_p3 C hC hlo hhi j, hkj] at h1
      have hne : (!target) ≠ target := by cases target <;> decide
      exact hne h1
  refine ⟨?_, kill_and_coord⟩
  intro b d hb hd hbd hess hl hr
  rcases (isEssentialB2Op_iff_linear_or_andType _).mp hess with hlin | hand
  · obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hlin
    let w : Fin 513 → ZMod 2 := fun i =>
      (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = d then 1 else 0)
    apply secp256k1_exact_b2_no_affine_output C hC j (b2z (xor c c₀)) w
    intro x hx
    rw [hev x hx, B2Program.trace_gate, P.eval_eq_lines, hl, hr,
      B2Program.trace_input, B2Program.trace_input, hc₀]
    simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [b2z_xor]
    ring
  · exact kill_and_coord hand b hb (Or.inl hl)

private def inMapTrue0 : Fin 513 → B2SymWire 513 0 :=
  fun i => if i.val = 0 then .const true else .wire false (.input i)

private theorem b2SymUnary_no_input0 {k : ℕ} (f : Bool → Bool) (w : B2Wire 513 k)
    (hw : ∀ a : Fin 513, w = .input a → 1 ≤ a.val) :
    ∀ neg a, b2SymUnary f w = .wire neg (.input a) → 1 ≤ a.val := by
  unfold b2SymUnary
  cases f false <;> cases f true <;> intro neg a heq <;> simp at heq
  · exact hw a heq.2
  · exact hw a heq.2

private theorem b2SimplifyProgramOv_no_input0_aux :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program 513 g),
      (∀ w neg a, (b2SimplifyProgramOv inMapTrue0 gateOv P).env w = .wire neg (.input a) → 1 ≤ a.val) ∧
      (∀ u : Fin (b2SimplifyProgramOv inMapTrue0 gateOv P).size,
        (∀ a, ((b2SimplifyProgramOv inMapTrue0 gateOv P).program.lines u).left = .input a → 1 ≤ a.val) ∧
        (∀ a, ((b2SimplifyProgramOv inMapTrue0 gateOv P).program.lines u).right = .input a → 1 ≤ a.val))
  | 0, _, .empty => by
      refine ⟨fun w neg a h => ?_, fun u => Fin.elim0 u⟩
      cases w with
      | gate u => exact Fin.elim0 u
      | input i =>
          simp only [b2SimplifyProgramOv, inMapTrue0] at h
          by_cases hi : i.val = 0
          · simp [hi] at h
          · simp only [hi, ↓reduceIte, B2SymWire.wire.injEq, B2Wire.input.injEq] at h
            omega
  | g + 1, gateOv, .gate prev line => by
      obtain ⟨ih_env, ih_lines⟩ := b2SimplifyProgramOv_no_input0_aux (fun v => gateOv v.castSucc) prev
      rw [b2SimplifyProgramOv]
      set prevS := b2SimplifyProgramOv inMapTrue0 (fun v => gateOv v.castSucc) prev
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
                        exact b2SymUnary_no_input0 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
                | wire neg₁ w₁ =>
                    cases hr : prevS.env line.right with
                    | const c₂ =>
                        simp [hl, hr] at hsim; subst hsim
                        exact b2SymUnary_no_input0 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                    | wire neg₂ w₂ =>
                        simp only [hl, hr] at hsim
                        split_ifs at hsim
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0 _ w₁ (fun a ha => ih_env line.left neg₁ a (by rw [hl, ha]))
                        · injection hsim with hval; subst hval
                          exact b2SymUnary_no_input0 _ w₂ (fun a ha => ih_env line.right neg₂ a (by rw [hr, ha]))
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

private theorem b2SimplifyProgramOv_no_input0 {g : ℕ} (P : B2Program 513 g) :
    (∀ w neg a, (b2SimplifyProgramOv inMapTrue0 (fun _ => none) P).env w = .wire neg (.input a) → 1 ≤ a.val) ∧
    (∀ u : Fin (b2SimplifyProgramOv inMapTrue0 (fun _ => none) P).size,
      (∀ a, ((b2SimplifyProgramOv inMapTrue0 (fun _ => none) P).program.lines u).left = .input a → 1 ≤ a.val) ∧
      (∀ a, ((b2SimplifyProgramOv inMapTrue0 (fun _ => none) P).program.lines u).right = .input a → 1 ≤ a.val)) :=
  b2SimplifyProgramOv_no_input0_aux (fun _ => none) P

private def gateDirectInputsP3 {g : ℕ} (P : B2Program 513 g) (u : Fin g) : Finset (Fin 513) :=
  (match (P.lines u).left with | .input a => {a} | .gate _ => ∅) ∪
  (match (P.lines u).right with | .input b => {b} | .gate _ => ∅)

private theorem wireSupport_gate_subset_directInputsP3 :
    ∀ {g : ℕ} (P : B2Program 513 g) (u : Fin g),
      P.wireSupport (.gate u) ⊆ Finset.univ.biUnion (gateDirectInputsP3 P)
  | 0, .empty, u => Fin.elim0 u
  | g + 1, .gate prev line, u => by
      have hcast_sub : ∀ u' : Fin g, gateDirectInputsP3 prev u' ⊆ gateDirectInputsP3 (prev.gate line) u'.castSucc := by
        intro u' x hx
        unfold gateDirectInputsP3 at hx ⊢
        simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
        cases hl : (prev.lines u').left <;> cases hr : (prev.lines u').right <;>
          simp [hl, hr, B2Wire.castSucc] at hx ⊢ <;> exact hx
      cases u using Fin.lastCases with
      | last =>
          intro x hx
          rw [B2Program.wireSupport, B2Program.gateSupport_gate_last] at hx
          rcases Finset.mem_union.mp hx with hL | hR
          · cases hl : line.left with
            | input a =>
                rw [hl, B2Program.wireSupport, Finset.mem_singleton] at hL; subst hL
                refine Finset.mem_biUnion.mpr ⟨Fin.last g, Finset.mem_univ _, ?_⟩
                unfold gateDirectInputsP3
                simp [B2Program.lines_gate_last, B2Gate.mapWires, hl, B2Wire.castSucc]
            | gate v =>
                rw [hl] at hL
                rcases Finset.mem_biUnion.mp (wireSupport_gate_subset_directInputsP3 prev v hL) with ⟨u', _, hu'⟩
                exact Finset.mem_biUnion.mpr ⟨u'.castSucc, Finset.mem_univ _, hcast_sub u' hu'⟩
          · cases hr : line.right with
            | input b =>
                rw [hr, B2Program.wireSupport, Finset.mem_singleton] at hR; subst hR
                refine Finset.mem_biUnion.mpr ⟨Fin.last g, Finset.mem_univ _, ?_⟩
                unfold gateDirectInputsP3
                simp [B2Program.lines_gate_last, B2Gate.mapWires, hr, B2Wire.castSucc]
            | gate v =>
                rw [hr] at hR
                rcases Finset.mem_biUnion.mp (wireSupport_gate_subset_directInputsP3 prev v hR) with ⟨u', _, hu'⟩
                exact Finset.mem_biUnion.mpr ⟨u'.castSucc, Finset.mem_univ _, hcast_sub u' hu'⟩
      | cast u' =>
          intro x hx
          rw [B2Program.wireSupport_gate_gate_castSucc] at hx
          rcases Finset.mem_biUnion.mp (wireSupport_gate_subset_directInputsP3 prev u' hx) with ⟨v', _, hv'⟩
          exact Finset.mem_biUnion.mpr ⟨v'.castSucc, Finset.mem_univ _, hcast_sub v' hv'⟩

private theorem bool_xor_eq_iff_p3 (a b c : Bool) : xor a b = c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem bool_xor_inj_p3 {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- **UNCONDITIONAL `384 ≤ C.size` on Exact Bitcoin `secp256k1` ECDLP in Full 16-Gate `B_2` (`secp256k1_exact_b2_size_ge_384`):**
Every unrestricted full-16-gate `B2Circuit 513 256` (unit-cost `XOR`/`XNOR`, arbitrary depth)
solving Bitcoin's concrete `secp256k1` ECDLP has **at least `384` gates** (`+42` gates past
`ConcreteHardnessPush2`'s `342`, and matching the exact `256 + 128` threshold unconditionally)! -/
theorem secp256k1_exact_b2_size_ge_384 (C : B2Circuit 513 256) (hC : SolvesSecpExactB2 C) :
    384 ≤ C.size := by
  classical
  let SN := b2SimplifyProgram inMapTrue0 C.program
  have hsz_le : SN.size ≤ C.size := by
    have h := b2SimplifyProgramOv_size_add_eliminated inMapTrue0 (fun _ => none) C.program
    change SN.size + _ = C.size at h; omega
  have hnorm : ∀ u : Fin SN.size,
      (SN.program.lines u).left ≠ (SN.program.lines u).right ∧
      isEssentialB2Op (SN.program.lines u).op = true :=
    b2SimplifyProgramOv_normalized inMapTrue0 (fun _ => none) C.program
  have hno0 := b2SimplifyProgramOv_no_input0 C.program
  have hsound_nz : ∀ (xb : Fin 513 → Bool), xb ⟨0, by decide⟩ = true → ∀ j : Fin 256,
      (SN.env (C.outputs j)).eval SN.program xb = C.eval xb j := by
    intro xb hxb0 j
    have h := b2SimplifyProgramOv_sound inMapTrue0 (fun _ => none) C.program xb
      (fun _ _ h => by cases h) (C.outputs j)
    have hmap : (fun i => (inMapTrue0 i).eval .empty xb) = xb := by
      funext i
      unfold inMapTrue0
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, by decide⟩ := Fin.ext hi
        subst hi'; simpa [B2SymWire.eval] using hxb0.symm
      · simp [hi, B2SymWire.eval, B2Program.trace]
    rw [hmap] at h; exact h
  have hsound_x : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      (SN.env (C.outputs j)).eval SN.program (encodeSecpPoint (x • Secp256k1.gen)) =
        C.eval (encodeSecpPoint (x • Secp256k1.gen)) j :=
    fun x hx j => hsound_nz _ (b2_encodeSecpPoint_bit0_true_of_ne_zero hx) j
  -- Every output maps in `SN` to a negated/unnegated `.gate u` (never `.const` and never `.input`)!
  have hout_gate : ∀ j : Fin 256, ∃ (neg : Bool) (u : Fin SN.size),
      SN.env (C.outputs j) = .wire neg (.gate u) := by
    intro j
    cases h : SN.env (C.outputs j) with
    | const c =>
        exfalso
        apply secp256k1_exact_b2_no_affine_output C hC j (b2z c) (fun _ => 0)
        intro x hx
        have hs := hsound_x x hx j
        rw [h, B2SymWire.eval] at hs
        rw [← hs]; simp
    | wire neg w =>
        cases w with
        | gate u => exact ⟨neg, u, rfl⟩
        | input a =>
            exfalso
            apply secp256k1_exact_b2_no_affine_output C hC j (b2z neg) (fun i => if i = a then 1 else 0)
            intro x hx
            have hs := hsound_x x hx j
            rw [h, B2SymWire.eval, B2Program.trace_input] at hs
            rw [← hs, b2z_xor]
            simp
  choose neg gOut hgOut using hout_gate
  have htrace_out : ∀ (x : ZMod Secp256k1.n), x ≠ 0 → ∀ j : Fin 256,
      SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate (gOut j)) =
        xor (neg j) (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j) := by
    intro x hx j
    have h := hsound_x x hx j
    rw [hgOut j, B2SymWire.eval] at h
    exact (bool_xor_eq_iff_p3 (neg j) _ _).mp h
  -- `gOut` is injective!
  have hginj : Function.Injective gOut := by
    intro j₁ j₂ heq
    by_contra hne
    apply secp256k1_exact_b2_no_pair_xor_affine_nonzero C hC j₁ j₂ hne
      (b2z (xor (neg j₁) (neg j₂))) (fun _ => 0)
    intro x hx
    have h1 := htrace_out x hx j₁
    have h2 := htrace_out x hx j₂
    rw [heq] at h1
    have h3 : xor (neg j₁) (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁) =
        xor (neg j₂) (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂) := h1.symm.trans h2
    have h4 : xor (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁)
        (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂) = xor (neg j₁) (neg j₂) := by
      generalize neg j₁ = n1 at h3 ⊢
      generalize neg j₂ = n2 at h3 ⊢
      generalize C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ = e1 at h3 ⊢
      generalize C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂ = e2 at h3 ⊢
      cases n1 <;> cases n2 <;> cases e1 <;> cases e2 <;> simp_all
    rw [h4]; simp
  let O : Finset (Fin SN.size) := Finset.univ.image gOut
  have hO_card : O.card = 256 := by
    rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
  have hsz256 : 256 ≤ SN.size := by
    have := Finset.card_le_univ O; rw [hO_card, Fintype.card_fin] at this; exact this
  let I : Finset (Fin SN.size) := Finset.univ \ O
  have hI_card : I.card = SN.size - 256 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hO_card]
  -- Support of all `256` output gates in `SN` has cardinality `≥ 256`!
  let coordSup : Finset (Fin 513) :=
    Finset.univ.biUnion fun j : Fin 256 => SN.program.wireSupport (.gate (gOut j))
  have hcoord_ge256 : 256 ≤ coordSup.card := by
    let nz : Finset (ZMod Secp256k1.n) := Finset.univ.erase 0
    let f : {x : ZMod Secp256k1.n // x ∈ nz} → (coordSup → Bool) :=
      fun x a => encodeSecpPoint (x.1 • Secp256k1.gen) a.1
    have hfinj : Function.Injective f := by
      intro x₁ x₂ hfeq
      apply Subtype.ext
      have hx₁ : x₁.1 ≠ 0 := Finset.ne_of_mem_erase x₁.2
      have hx₂ : x₂.1 ≠ 0 := Finset.ne_of_mem_erase x₂.2
      have heval_eq : C.eval (encodeSecpPoint (x₁.1 • Secp256k1.gen)) =
          C.eval (encodeSecpPoint (x₂.1 • Secp256k1.gen)) := by
        funext j
        have htr : SN.program.trace (encodeSecpPoint (x₁.1 • Secp256k1.gen)) (.gate (gOut j)) =
            SN.program.trace (encodeSecpPoint (x₂.1 • Secp256k1.gen)) (.gate (gOut j)) := by
          refine SN.program.dependsOn_trace (.gate (gOut j)) fun a ha => ?_
          have hmem : a ∈ coordSup := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩
          exact congrFun hfeq ⟨a, hmem⟩
        rw [htrace_out x₁.1 hx₁ j, htrace_out x₂.1 hx₂ j] at htr
        exact bool_xor_inj_p3 htr
      have h1 := hC x₁.1; have h2 := hC x₂.1
      unfold solvesSecpAtB2 at h1 h2
      rw [heval_eq] at h1
      exact h1.symm.trans h2
    have hcard_le : Fintype.card {x : ZMod Secp256k1.n // x ∈ nz} ≤ Fintype.card (coordSup → Bool) :=
      Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at hcard_le
    by_contra hlt
    have hle255 : coordSup.card ≤ 255 := by omega
    have hpow : 2 ^ coordSup.card ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) hle255
    have hn_gt : 2 ^ 255 < Secp256k1.n - 1 := by decide
    omega
  have hcoord_sub : coordSup ⊆ Finset.univ.biUnion (gateDirectInputsP3 SN.program) := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨j, _, hj⟩
    exact wireSupport_gate_subset_directInputsP3 SN.program (gOut j) hj
  -- Every AND-type output gate in `SN` has `0` direct inputs!
  have hAnd_zero : ∀ j : Fin 256, isAndTypeB2Op (SN.program.lines (gOut j)).op = true →
      (gateDirectInputsP3 SN.program (gOut j)).card = 0 := by
    intro j hand
    have hno_in : ∀ (a : Fin 513),
        (SN.program.lines (gOut j)).left ≠ .input a ∧ (SN.program.lines (gOut j)).right ≠ .input a := by
      intro a
      constructor
      · intro hl
        have ha1 : 1 ≤ a.val := (hno0.2 (gOut j)).1 a hl
        obtain ⟨cin, cout, hctrl⟩ := andType_exists_controlling_left hand
        let a' : Fin 512 := ⟨a.val - 1, by omega⟩
        let d' : Fin 512 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
        have had : a' ≠ d' := by
          intro h; have hv := congrArg Fin.val h
          by_cases h0 : a'.val = 0
          · simp only [d', h0, ↓reduceIte] at hv; omega
          · simp only [d', h0, ↓reduceIte] at hv
        have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
        obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ :=
          secp256k1_exact_all_octants j a' d' had (!(xor (neg j) cout)) cin false
        rw [ha_eq] at hxa
        have htr := htrace_out (k : ZMod Secp256k1.n) (zmod_ne_zero_of_unique_range hlo hhi) j
        rw [B2Program.trace_gate, SN.program.eval_eq_lines, hl, B2Program.trace_input, hxa,
          hctrl.1, exact_b2_eval_at_unique_p3 C hC hlo hhi j, hkj] at htr
        cases neg j <;> cases cout <;> simp at htr
      · intro hr
        have ha1 : 1 ≤ a.val := (hno0.2 (gOut j)).2 a hr
        obtain ⟨cin, cout, hctrl⟩ := andType_exists_controlling_right hand
        let a' : Fin 512 := ⟨a.val - 1, by omega⟩
        let d' : Fin 512 := if a'.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
        have had : a' ≠ d' := by
          intro h; have hv := congrArg Fin.val h
          by_cases h0 : a'.val = 0
          · simp only [d', h0, ↓reduceIte] at hv; omega
          · simp only [d', h0, ↓reduceIte] at hv
        have ha_eq : (⟨a'.val + 1, by omega⟩ : Fin 513) = a := Fin.ext (by dsimp [a']; omega)
        obtain ⟨k, hlo, hhi, hkj, hxa, _⟩ :=
          secp256k1_exact_all_octants j a' d' had (!(xor (neg j) cout)) cin false
        rw [ha_eq] at hxa
        have htr := htrace_out (k : ZMod Secp256k1.n) (zmod_ne_zero_of_unique_range hlo hhi) j
        rw [B2Program.trace_gate, SN.program.eval_eq_lines, hr, B2Program.trace_input, hxa,
          hctrl.1, exact_b2_eval_at_unique_p3 C hC hlo hhi j, hkj] at htr
        cases neg j <;> cases cout <;> simp at htr
    rw [Finset.card_eq_zero]; ext a
    simp only [gateDirectInputsP3, Finset.mem_union, Finset.notMem_empty, iff_false, not_or]
    constructor
    · cases hl : (SN.program.lines (gOut j)).left with
      | gate _ => simp
      | input k => simp only [Finset.mem_singleton]; rintro rfl; exact (hno_in a).1 hl
    · cases hr : (SN.program.lines (gOut j)).right with
      | gate _ => simp
      | input k => simp only [Finset.mem_singleton]; rintro rfl; exact (hno_in a).2 hr
  -- Every linear output gate in `SN` cannot have BOTH children equal to `.input _`!
  have hLin_not_both_in : ∀ j : Fin 256, isLinearB2Op (SN.program.lines (gOut j)).op = true →
      ∀ a b : Fin 513, (SN.program.lines (gOut j)).left = .input a →
        (SN.program.lines (gOut j)).right = .input b → False := by
    intro j hlin a b hl hr
    obtain ⟨c₀, hc₀⟩ := linear_eq_xor_const hlin
    let w : Fin 513 → ZMod 2 := fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0)
    apply secp256k1_exact_b2_no_affine_output C hC j (b2z (xor (neg j) c₀)) w
    intro x hx
    have htr := htrace_out x hx j
    rw [B2Program.trace_gate, SN.program.eval_eq_lines, hl, hr,
      B2Program.trace_input, B2Program.trace_input, hc₀] at htr
    have h2 := (bool_xor_eq_iff_p3 (neg j) (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j) _).mp htr.symm
    rw [h2]
    simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b2z_xor]
    ring
  -- Partition `O` into `L_mix` (directInputs card ≠ 0, hence = 1) and `O_zero` (card = 0)!
  let L_mix : Finset (Fin SN.size) := O.filter fun u => (gateDirectInputsP3 SN.program u).card ≠ 0
  have hO_card_le1 : ∀ u ∈ O, (gateDirectInputsP3 SN.program u).card ≤ 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm (gOut j)).2 with hlin | hand
    · unfold gateDirectInputsP3
      cases hl : (SN.program.lines (gOut j)).left with
      | gate _ =>
          simp only [Finset.empty_union]
          cases hr : (SN.program.lines (gOut j)).right <;> simp
      | input a =>
          cases hr : (SN.program.lines (gOut j)).right with
          | input b => exact absurd hr (hLin_not_both_in j hlin a b hl)
          | gate _ => simp
    · rw [hAnd_zero j hand]; omega
  -- Structure of `u ∈ L_mix`: `u = gOut j`, linear, one `.gate v` and one `.input a` (`1 ≤ a.val`)!
  have hLmix_struct : ∀ u ∈ L_mix, ∃ (j : Fin 256) (v : Fin SN.size) (a : Fin 513) (c : Bool),
      u = gOut j ∧ 1 ≤ a.val ∧
      ((SN.program.lines u).left = .gate v ∧ (SN.program.lines u).right = .input a ∨
       (SN.program.lines u).left = .input a ∧ (SN.program.lines u).right = .gate v) ∧
      ∀ x : ZMod Secp256k1.n, x ≠ 0 →
        C.eval (encodeSecpPoint (x • Secp256k1.gen)) j =
          xor c (xor (SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v))
                     (encodeSecpPoint (x • Secp256k1.gen) a)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases Finset.mem_image.mp hu.1 with ⟨j, _, rfl⟩
    have hlin : isLinearB2Op (SN.program.lines (gOut j)).op = true := by
      rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm (gOut j)).2 with hl | ha
      · exact hl
      · exact absurd (hAnd_zero j ha) hu.2
    obtain ⟨c0, hc0⟩ := linear_eq_xor_const hlin
    cases hl : (SN.program.lines (gOut j)).left with
    | gate v =>
        cases hr : (SN.program.lines (gOut j)).right with
        | gate _ => exfalso; apply hu.2; simp [gateDirectInputsP3, hl, hr]
        | input a =>
            have ha1 : 1 ≤ a.val := (hno0.2 (gOut j)).2 a hr
            refine ⟨j, v, a, xor (neg j) c0, rfl, ha1, Or.inl ⟨rfl, rfl⟩, fun x hx => ?_⟩
            have htr := htrace_out x hx j
            rw [B2Program.trace_gate, SN.program.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
            have h2 := (bool_xor_eq_iff_p3 (neg j) (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j) _).mp htr.symm
            rw [h2]
            cases neg j <;> cases c0 <;>
              cases SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) <;>
              cases encodeSecpPoint (x • Secp256k1.gen) a <;> rfl
    | input a =>
        cases hr : (SN.program.lines (gOut j)).right with
        | input b => exact absurd hr (hLin_not_both_in j hlin a b hl)
        | gate v =>
            have ha1 : 1 ≤ a.val := (hno0.2 (gOut j)).1 a hl
            refine ⟨j, v, a, xor (neg j) c0, rfl, ha1, Or.inr ⟨rfl, rfl⟩, fun x hx => ?_⟩
            have htr := htrace_out x hx j
            rw [B2Program.trace_gate, SN.program.eval_eq_lines, hl, hr, B2Program.trace_input, hc0] at htr
            have h2 := (bool_xor_eq_iff_p3 (neg j) (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j) _).mp htr.symm
            rw [h2]
            cases neg j <;> cases c0 <;>
              cases SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v) <;>
              cases encodeSecpPoint (x • Secp256k1.gen) a <;> rfl
  -- Partition `I` into `I_good` (`I_coord0 ∪ I_coord1_XOR`) and `I_bad` (`I_coord2 ∪ I_coord1_AND`)!
  let I_good : Finset (Fin SN.size) := I.filter fun v =>
    (gateDirectInputsP3 SN.program v).card = 0 ∨
    ((gateDirectInputsP3 SN.program v).card = 1 ∧ isLinearB2Op (SN.program.lines v).op = true)
  let I_bad : Finset (Fin SN.size) := I \ I_good
  let gateChild : Fin SN.size → Fin SN.size := fun u =>
    match (SN.program.lines u).left, (SN.program.lines u).right with
    | .gate v, .input _ => v
    | .input _, .gate v => v
    | _, _ => u
  -- `gateChild` maps `L_mix` into `I_good` (NEVER `O`, NEVER `I_coord2`, NEVER `I_coord1_AND`)!
  have hLmix_maps_to_Igood : ∀ u ∈ L_mix, gateChild u ∈ I_good := by
    intro u hu
    obtain ⟨j₂, v, a, c, rfl, ha1, hlr, hev⟩ := hLmix_struct u hu
    have hgc : gateChild (gOut j₂) = v := by
      dsimp only [gateChild]; rcases hlr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
    rw [hgc]
    -- First show `v ∈ I` (`v ∉ O`)!
    have hvI : v ∈ I := by
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
      intro hvO
      rcases Finset.mem_image.mp hvO with ⟨j₁, _, hv_eq⟩
      subst hv_eq
      have hjne : j₁ ≠ j₂ := by
        rintro rfl
        rcases hlr with ⟨hl, _⟩ | ⟨_, hr⟩
        · have hlt := SN.program.lines_left_lt (gOut j₁); rw [hl] at hlt; simp [b2WireLt] at hlt
        · have hlt := SN.program.lines_right_lt (gOut j₁); rw [hr] at hlt; simp [b2WireLt] at hlt
      apply secp256k1_exact_b2_no_pair_xor_affine_nonzero C hC j₁ j₂ hjne
        (b2z (xor c (neg j₁))) (fun i => if i = a then 1 else 0)
      intro x hx
      have h1 := htrace_out x hx j₁
      have h2 := hev x hx
      rw [h1] at h2
      have h3 : xor (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁)
          (C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₂) =
          xor (xor c (neg j₁)) (encodeSecpPoint (x • Secp256k1.gen) a) := by
        rw [h2]
        cases C.eval (encodeSecpPoint (x • Secp256k1.gen)) j₁ <;>
          cases c <;> cases neg j₁ <;> cases encodeSecpPoint (x • Secp256k1.gen) a <;> rfl
      rw [h3, b2z_xor]; simp
    -- Now apply `secp256k1_exact_b2_lmix_child_forbidden` to rule out `I_coord2` and `I_coord1_AND`!
    have hforb := secp256k1_exact_b2_lmix_child_forbidden C hC SN.program v j₂ a ha1 c hev
    rw [Finset.mem_filter]; refine ⟨hvI, ?_⟩
    cases hL : (SN.program.lines v).left with
    | gate _ =>
        cases hR : (SN.program.lines v).right with
        | gate _ => left; simp [gateDirectInputsP3, hL, hR]
        | input b =>
            right
            refine ⟨by simp [gateDirectInputsP3, hL, hR], ?_⟩
            rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm v).2 with hlin | hand
            · exact hlin
            · exact absurd (hforb.2 hand b ((hno0.2 v).2 b hR) (Or.inr hR)) id
    | input b =>
        cases hR : (SN.program.lines v).right with
        | gate _ =>
            right
            refine ⟨by simp [gateDirectInputsP3, hL, hR], ?_⟩
            rcases (isEssentialB2Op_iff_linear_or_andType _).mp (hnorm v).2 with hlin | hand
            · exact hlin
            · exact absurd (hforb.2 hand b ((hno0.2 v).1 b hL) (Or.inl hL)) id
        | input d =>
            exfalso
            have hbd : b ≠ d := fun h => (hnorm v).1 (by rw [hL, hR, h])
            exact hforb.1 b d ((hno0.2 v).1 b hL) ((hno0.2 v).2 d hR) hbd (hnorm v).2 hL hR
  -- `gateChild` is injective on `L_mix`!
  have hLmix_inj : Set.InjOn gateChild (L_mix : Set (Fin SN.size)) := by
    intro u₁ hu₁ u₂ hu₂ hgc_eq
    obtain ⟨j₁, v₁, a₁, c₁, rfl, _, hlr₁, hev₁⟩ := hLmix_struct u₁ hu₁
    obtain ⟨j₂, v₂, a₂, c₂, rfl, _, hlr₂, hev₂⟩ := hLmix_struct u₂ hu₂
    have hv1 : gateChild (gOut j₁) = v₁ := by
      dsimp only [gateChild]; rcases hlr₁ with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
    have hv2 : gateChild (gOut j₂) = v₂ := by
      dsimp only [gateChild]; rcases hlr₂ with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]
    rw [hv1, hv2] at hgc_eq
    subst hgc_eq
    by_contra hne_u
    have hjne : j₁ ≠ j₂ := fun h => hne_u (by rw [h])
    let w : Fin 513 → ZMod 2 := fun i => (if i = a₁ then 1 else 0) + (if i = a₂ then 1 else 0)
    apply secp256k1_exact_b2_no_pair_xor_affine_nonzero C hC j₁ j₂ hjne (b2z (xor c₁ c₂)) w
    intro x hx
    rw [hev₁ x hx, hev₂ x hx]
    simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b2z_xor]
    have h2v : b2z (SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) +
        b2z (SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁)) = 0 := by
      cases SN.program.trace (encodeSecpPoint (x • Secp256k1.gen)) (.gate v₁) <;> decide
    linear_combination h2v
  have hLmix_le_Igood : L_mix.card ≤ I_good.card :=
    Finset.card_le_card_of_injOn gateChild hLmix_maps_to_Igood hLmix_inj
  -- Sum direct inputs across `I_good`, `I_bad`, `L_mix`, and `O \ L_mix`:
  -- Every `v ∈ I_good` has `card ≤ 1`, every `v ∈ I_bad` has `card ≤ 2`, every `u ∈ L_mix` has `card ≤ 1`, every `u ∈ O \ L_mix` has `card = 0`!
  have h256_sum : 256 ≤ ∑ u : Fin SN.size, (gateDirectInputsP3 SN.program u).card :=
    le_trans hcoord_ge256 (le_trans (Finset.card_le_card hcoord_sub) Finset.card_biUnion_le)
  have hsplit_univ : (Finset.univ : Finset (Fin SN.size)) = I ∪ O := by ext u; simp [I]
  have hdisj_IO : Disjoint I O := disjoint_sdiff_self_left
  have hIgood_sub : I_good ⊆ I := Finset.filter_subset _ I
  have hsplit_I : I = I_good ∪ I_bad := (Finset.union_sdiff_of_subset hIgood_sub).symm
  have hdisj_I : Disjoint I_good I_bad := disjoint_sdiff_self_right
  have hIcard_split : I_good.card + I_bad.card = I.card := by
    rw [← Finset.card_union_of_disjoint hdisj_I, ← hsplit_I]
  let O_zero : Finset (Fin SN.size) := O.filter fun u => (gateDirectInputsP3 SN.program u).card = 0
  have hsplit_O : O = L_mix ∪ O_zero := by
    ext u; simp only [L_mix, O_zero, Finset.mem_union, Finset.mem_filter]
    by_cases h0 : (gateDirectInputsP3 SN.program u).card = 0 <;> simp [h0]
  have hdisj_OZ : Disjoint L_mix O_zero := by
    rw [Finset.disjoint_left]; intro u h1 h2; rw [Finset.mem_filter] at h1 h2; exact h1.2 h2.2
  rw [hsplit_univ, Finset.sum_union hdisj_IO, hsplit_I, Finset.sum_union hdisj_I,
      hsplit_O, Finset.sum_union hdisj_OZ] at h256_sum
  have hsum_Igood : ∑ v ∈ I_good, (gateDirectInputsP3 SN.program v).card ≤ I_good.card := by
    calc ∑ v ∈ I_good, (gateDirectInputsP3 SN.program v).card ≤ ∑ _v ∈ I_good, 1 := by
          refine Finset.sum_le_sum fun v hv => ?_
          rcases (Finset.mem_filter.mp hv).2 with h0 | ⟨h1, _⟩ <;> omega
      _ = I_good.card := by simp
  have hsum_Ibad : ∑ v ∈ I_bad, (gateDirectInputsP3 SN.program v).card ≤ 2 * I_bad.card := by
    calc ∑ v ∈ I_bad, (gateDirectInputsP3 SN.program v).card ≤ ∑ _v ∈ I_bad, 2 := by
          refine Finset.sum_le_sum fun v _ => ?_
          unfold gateDirectInputsP3
          refine le_trans (Finset.card_union_le _ _) ?_
          cases (SN.program.lines v).left <;> cases (SN.program.lines v).right <;> simp
      _ = 2 * I_bad.card := by simp [mul_comm]
  have hsum_Lmix : ∑ u ∈ L_mix, (gateDirectInputsP3 SN.program u).card ≤ L_mix.card := by
    calc ∑ u ∈ L_mix, (gateDirectInputsP3 SN.program u).card ≤ ∑ _u ∈ L_mix, 1 :=
          Finset.sum_le_sum fun u hu => hO_card_le1 u (Finset.mem_filter.mp hu).1
      _ = L_mix.card := by simp
  have hsum_Ozero : ∑ u ∈ O_zero, (gateDirectInputsP3 SN.program u).card = 0 :=
    Finset.sum_eq_zero fun u hu => (Finset.mem_filter.mp hu).2
  -- `256 ≤ I_good.card + 2 * I_bad.card + L_mix.card ≤ 2 * I_good.card + 2 * I_bad.card = 2 * I.card`!
  omega

end RhoFloor.ConcreteCircuitPush3
