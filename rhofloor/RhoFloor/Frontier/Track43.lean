module

public import RhoFloor.Frontier.Track43.MixedDiffEngine
public import RhoFloor.Frontier.Track43.PureBladeFamilies
public import RhoFloor.Frontier.Track43.SpareGateDichotomy
public import RhoFloor.Frontier.Track43.GaloisHodgeDet3

/-!
# Track 43 — Master Umbrella Module (`RhoFloor.Frontier.Track43`)
**Non-Natural Arbitrary-Depth Boolean Circuit Lower Bounds Beyond Pure Blades & Beyond `D + r - 1`**

100% pure-Mathlib4 Lean 4 formalization (`0` Era-2 imports, default heartbeats, strict
`autoImplicit = false`, every public declaration depending strictly on
`[propext, Classical.choice, Quot.sound]`).

## Summary of Formally Proved Results (`track43_master_capstone`)
1. **Flagship 1 (`mcCircuit_mixed_diff_bivector`, `b2Circuit_mixed_diff_bivector`):**
   Universal degree-limit mixed-difference & bivector-contraction theorem for ANY `(D - 1)`-AND
   (or `(D - 1)`-nonlinear-gate `B₂`) circuit reaching algebraic degree `D`, including the exact
   degree-`(D - 2)` single-contraction identity, the degree-`(D - 4)` double-contraction identity,
   and the finite spanning-set bound `∃ S, S.card ≤ D - 2` (`D ≥ 3`, bounding `dim span ≤ D - 2`).
2. **Flagship 2 (`pureBladeTarget_mc_ge`, `_b2_nl_ge`, `_mc_le`, `_b2_nl_le`):**
   For EVERY `D ≥ 4`, an explicit single-output pure-`D`-blade family on `D + 2` variables with
   **EXACT `MC = B₂ NL = D`** (breaking Track 38's top-degree blade blindness via degree-`(D - 4)`
   double contractions, with matching `MCCircuit` and `B2Circuit` witnesses via
   `mcCircuit_to_b2Circuit`).
3. **Flagship 3 (`bivDimTarget_mc_ge`, `_b2_nl_ge`, `bivDimTarget3_mc_le`, `_b2_nl_le`):**
   For EVERY `D ≥ 3`, an explicit single-output pure-`D`-blade family on `2D - 1` variables whose
   projected bivectors violate the `≤ D - 2` spanning-set bound, forcing **`MC, B₂ NL ≥ D`**,
   with exact `3`-gate `MCCircuit` and `B2Circuit` witnesses at `D = 3, N = 5`
   (`MC = B₂ NL = 3`).
4. **Flagship 4 (`mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy`):**
   Universal `s = 1` spare-gate exterior dichotomy: ANY `D`-AND (`B₂` `≤ D` nonlinear-gate)
   circuit computing a degree-`≤ D` function `H` EITHER has a nonzero linear divisor modulo
   `PolyLe N D` OR has essential dimension `≤ D + 2` (subspace `W` of codimension `≤ D + 2`
   whose Boolean derivatives drop into `PolyLe N (D - 2)`).
5. **Flagship 5 (`mc_ge_add_of_s1_obstruction`, `b2_nl_ge_add_of_s1_obstruction`):**
   Universal multi-output lower bound **`MC, B₂ NL ≥ D + m`** (`+2` strictly past Boyar–Find's
   `D + m - 2` filtration generalization, `+1` strictly past Track 38's `D + m - 1`).
6. **Flagship 6 (`s1SingleTarget_mc_ge`, `_b2_nl_ge`, `s1SingleTarget3_mc_le`, `_b2_nl_le`):**
   For EVERY `D ≥ 3`, an explicit single-output degree-`D` family on `N = D + 3` variables
   (minimal for this `s = 1` dichotomy obstruction) with **`MC, B₂ NL ≥ D + 1`** (`+2` past
   Schnorr's `D - 1`), and exact `MC = B₂ NL = 4` witnesses at `D = 3, N = 6`
   (`x_0 x_1 x_2 + x_3 x_4 x_5`).
7. **Flagship 7 (`s1MultiDisjointTarget_mc_ge`, `_b2_nl_ge`):**
   For EVERY `D ≥ 3` and `r ≥ 1`, an explicit `r`-output degree-`D` family on `r * (D + 3)`
   variables with **`MC, B₂ NL ≥ D + r`**.
8. **Flagship 8 (`galoisHodgeDet3Target_mc_ge`, `_b2_nl_ge`):**
   For EVERY `m ≥ 2`, the `m`-output degree-`(3m - 3)` Hodge dual of `GF(2^m)` 3-fold
   multiplication on shared `N = 3m = D + 3` variables (minimal for this `s = 1` dichotomy
   obstruction) requires **`MC, B₂ NL ≥ 4m - 3 = D + m`**.
9. **Sharpness Rim Walls 43A–43C (`rimWall43A_lambda_N_sub_2_full_rank`,
   `rimWall43B_deg_n_top3_layers_full_rank`, `rimWall43C_bivector_dim_3_at_D5`):**
   Explicit constructive witnesses showing (A) in every even dimension `N = 2k` (`k ≥ 2`), an
   `(N - 2)`-AND (`s = 1`) circuit attains the full-rank symplectic pattern `∑ e_{2j} ∧ e_{2j+1}`
   in `Λ^{N-2}`, (B) in every even dimension `N = 2k` (`k ≥ 1`), an `(N - 1)`-AND circuit attains
   `(top_{2k} = monom univ, top_{2k-1} = 0, full-rank-2k symplectic pattern at deg 2k - 2)`, and
   (C) at `D = 5, N = 8`, a `4`-AND non-tree circuit attains pure `5`-blade `x_0⋯x_4` and a `3 × 3`
   identity matrix of annihilated derivatives (`dim ℬ ≥ 3 = D - 2 > ⌊5/2⌋`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track43

open RhoFloor.Frontier.Track38

/-! ## Reverse Compilation `MCCircuit → B2Circuit` (Exact `B₂` Upper Bounds for `0 < n`) -/

section MCtoB2

private lemma b2_const_isAndType_false (c : Bool) :
    isAndTypeB2Op (fun _ _ => c) = false := by
  cases c <;> decide

private lemma b2_xorMask_isAndType_false (b : Bool) :
    isAndTypeB2Op (fun u v => xor u (b && v)) = false := by
  cases b <;> decide

private lemma b2_and_isAndType_true :
    isAndTypeB2Op (fun u v => u && v) = true := by
  decide

private lemma b2Program_nonlinearGateCount_gate {n g : ℕ}
    (prev : B2Program n g) (line : B2Gate n g) :
    (B2Program.gate prev line).nonlinearGateCount =
      prev.nonlinearGateCount + if isAndTypeB2Op line.op then 1 else 0 := by
  unfold B2Program.nonlinearGateCount
  let p : Fin (g + 1) → Prop := fun u => isAndTypeB2Op ((B2Program.gate prev line).lines u).op = true
  have hcard :
      (Finset.univ.filter p).card =
        (Finset.univ.filter fun u : Fin g => p u.castSucc).card +
          if p (Fin.last g) then 1 else 0 := by
    have hsplit : Finset.univ.filter p =
        (Finset.univ.filter (fun u : Fin g => p u.castSucc)).map
          ⟨Fin.castSucc, Fin.castSucc_injective g⟩ ∪
        (if p (Fin.last g) then {Fin.last g} else ∅) := by
      ext u
      refine Fin.lastCases ?_ ?_ u
      · by_cases hlast : p (Fin.last g)
        · simp [hlast]
        · simp [hlast]
      · intro i
        by_cases hlast : p (Fin.last g)
        · simp [hlast, Fin.castSucc_ne_last]
        · simp [hlast]
    have hdisj : Disjoint
        ((Finset.univ.filter (fun u : Fin g => p u.castSucc)).map
          ⟨Fin.castSucc, Fin.castSucc_injective g⟩)
        (if p (Fin.last g) then {Fin.last g} else ∅) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_map.mp hu1 with ⟨i, _, rfl⟩
      by_cases hlast : p (Fin.last g)
      · simp only [hlast, ↓reduceIte, Finset.mem_singleton] at hu2
        exact Fin.castSucc_ne_last i hu2
      · simp [hlast] at hu2
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hlast : p (Fin.last g) <;> simp [hlast]
  have hp_cast : ∀ u : Fin g, p u.castSucc ↔ isAndTypeB2Op (prev.lines u).op = true := by
    intro u
    simp [p, B2Program.lines, B2Gate.mapWires]
  have hp_last : p (Fin.last g) ↔ isAndTypeB2Op line.op = true := by
    simp [p, B2Program.lines, B2Gate.mapWires]
  change (Finset.univ.filter p).card = _
  rw [hcard]
  congr 1
  · congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp_cast u
  · by_cases h : isAndTypeB2Op line.op = true
    · simp [hp_last, h]
    · simp [hp_last, h]

private lemma b2Program_trace_gate_castSucc {n g : ℕ}
    (prev : B2Program n g) (line : B2Gate n g) (x : Fin n → Bool) (w : B2Wire n g) :
    (B2Program.gate prev line).trace x w.castSucc = prev.trace x w := by
  cases w with
  | input i => rfl
  | gate u =>
      simp only [B2Wire.castSucc, B2Program.trace, B2Program.eval, Fin.lastCases_castSucc]

private lemma b2Program_trace_gate_last {n g : ℕ}
    (prev : B2Program n g) (line : B2Gate n g) (x : Fin n → Bool) :
    (B2Program.gate prev line).trace x (.gate (Fin.last g)) =
      line.op (prev.trace x line.left) (prev.trace x line.right) := by
  simp only [B2Program.trace, B2Program.eval, Fin.lastCases_last]

private lemma b2CompileAffineAux {n : ℕ} (hn : 0 < n) (c : Bool) :
    ∀ {r : ℕ} (mask : Fin r → Bool) {g : ℕ} (P : B2Program n g) (map : Fin r → B2Wire n g),
      ∃ (g' : ℕ) (P' : B2Program n g') (lift : B2Wire n g → B2Wire n g') (w : B2Wire n g'),
        P'.nonlinearGateCount = P.nonlinearGateCount ∧
        (∀ x u, P'.trace x (lift u) = P.trace x u) ∧
        (∀ x, boolToZ2 (P'.trace x w) =
          boolToZ2 c + ∑ i : Fin r, boolToZ2 (mask i) * boolToZ2 (P.trace x (map i)))
  | 0, _, g, P, _ => by
      let dummy : B2Wire n g := .input ⟨0, hn⟩
      let line : B2Gate n g := ⟨fun _ _ => c, dummy, dummy⟩
      let P' : B2Program n (g + 1) := .gate P line
      refine ⟨g + 1, P', B2Wire.castSucc, .gate (Fin.last g), ?_, ?_, ?_⟩
      · rw [b2Program_nonlinearGateCount_gate]
        simp [line, b2_const_isAndType_false]
      · intro x u
        exact b2Program_trace_gate_castSucc P line x u
      · intro x
        rw [b2Program_trace_gate_last]
        simp [line]
  | r + 1, mask, g, P, map => by
      rcases b2CompileAffineAux hn c (fun i : Fin r => mask i.castSucc) P
          (fun i : Fin r => map i.castSucc) with ⟨g1, P1, lift1, w1, hnl1, hlift1, hw1⟩
      let b := mask (Fin.last r)
      let line : B2Gate n g1 := ⟨fun u v => xor u (b && v), w1, lift1 (map (Fin.last r))⟩
      let P2 : B2Program n (g1 + 1) := .gate P1 line
      refine ⟨g1 + 1, P2, fun u => (lift1 u).castSucc, .gate (Fin.last g1), ?_, ?_, ?_⟩
      · rw [b2Program_nonlinearGateCount_gate, hnl1]
        simp [line, b2_xorMask_isAndType_false]
      · intro x u
        rw [b2Program_trace_gate_castSucc, hlift1]
      · intro x
        rw [b2Program_trace_gate_last]
        change boolToZ2 (xor (P1.trace x w1) (b && P1.trace x (lift1 (map (Fin.last r))))) =
          boolToZ2 c + ∑ i : Fin (r + 1), boolToZ2 (mask i) * boolToZ2 (P.trace x (map i))
        rw [boolToZ2_xor, boolToZ2_and, hw1, hlift1, Fin.sum_univ_castSucc, add_assoc]

private lemma mcProgram_to_b2Program {n : ℕ} (hn : 0 < n) :
    ∀ {k : ℕ} (P : MCProgram n k),
      ∃ (g : ℕ) (Q : B2Program n g) (map : Fin (n + k) → B2Wire n g),
        Q.nonlinearGateCount = k ∧
        ∀ x i, Q.trace x (map i) = P.evalWires x i
  | 0, .nil =>
      ⟨0, .empty, fun i => .input (Fin.cast (Nat.add_zero n) i),
        by simp [B2Program.nonlinearGateCount], fun x i => by
          simp only [B2Program.trace, MCProgram.evalWires]⟩
  | k + 1, .snoc prev gate => by
      rcases mcProgram_to_b2Program hn prev with ⟨g1, Q1, map1, hnl1, hmap1⟩
      rcases b2CompileAffineAux hn gate.left.const gate.left.mask Q1 map1 with
        ⟨g2, Q2, lift2, wL, hnl2, hlift2, hwL⟩
      rcases b2CompileAffineAux hn gate.right.const gate.right.mask Q2 (fun i => lift2 (map1 i)) with
        ⟨g3, Q3, lift3, wR, hnl3, hlift3, hwR⟩
      let andLine : B2Gate n g3 := ⟨fun u v => u && v, lift3 wL, wR⟩
      let Q4 : B2Program n (g3 + 1) := .gate Q3 andLine
      let map4 : Fin (n + (k + 1)) → B2Wire n (g3 + 1) :=
        Fin.snoc (fun i => (lift3 (lift2 (map1 i))).castSucc) (.gate (Fin.last g3))
      refine ⟨g3 + 1, Q4, map4, ?_, fun x i => ?_⟩
      · rw [b2Program_nonlinearGateCount_gate, hnl3, hnl2, hnl1]
        simp [andLine, b2_and_isAndType_true]
      · refine Fin.lastCases ?_ ?_ i
        · simp only [map4, Fin.snoc_last, MCProgram.evalWires]
          rw [b2Program_trace_gate_last]
          change (Q3.trace x (lift3 wL) && Q3.trace x wR) =
            (gate.left.eval (prev.evalWires x) && gate.right.eval (prev.evalWires x))
          have hL : Q3.trace x (lift3 wL) = gate.left.eval (prev.evalWires x) := by
            apply boolToZ2_injective
            rw [hlift3, hwL, mcAffine_eval_z2]
            congr 1
            exact Finset.sum_congr rfl fun u _ => by rw [hmap1]
          have hR : Q3.trace x wR = gate.right.eval (prev.evalWires x) := by
            apply boolToZ2_injective
            rw [hwR, mcAffine_eval_z2]
            congr 1
            exact Finset.sum_congr rfl fun u _ => by rw [hlift2, hmap1]
          rw [hL, hR]
        · intro u
          simp only [map4, Fin.snoc_castSucc, MCProgram.evalWires]
          rw [b2Program_trace_gate_castSucc, hlift3, hlift2, hmap1]

private lemma b2CompileOutputs {n k : ℕ} (hn : 0 < n) :
    ∀ {m : ℕ} (outs : Fin m → MCAffine (n + k)) {g : ℕ} (Q : B2Program n g)
      (map : Fin (n + k) → B2Wire n g),
      ∃ (g' : ℕ) (Q' : B2Program n g') (lift : B2Wire n g → B2Wire n g')
        (outWires : Fin m → B2Wire n g'),
        Q'.nonlinearGateCount = Q.nonlinearGateCount ∧
        (∀ x u, Q'.trace x (lift u) = Q.trace x u) ∧
        (∀ x j, Q'.trace x (outWires j) = (outs j).eval (fun i => Q.trace x (map i)))
  | 0, _, g, Q, _ => ⟨g, Q, id, Fin.elim0, rfl, fun _ _ => rfl, fun _ j => Fin.elim0 j⟩
  | m + 1, outs, g, Q, map => by
      rcases b2CompileOutputs hn (fun j : Fin m => outs j.castSucc) Q map with
        ⟨g1, Q1, lift1, wires1, hnl1, hlift1, hwires1⟩
      rcases b2CompileAffineAux hn (outs (Fin.last m)).const (outs (Fin.last m)).mask Q1
          (fun i => lift1 (map i)) with ⟨g2, Q2, lift2, wLast, hnl2, hlift2, hwLast⟩
      refine ⟨g2, Q2, fun u => lift2 (lift1 u), Fin.snoc (fun j => lift2 (wires1 j)) wLast,
        hnl2.trans hnl1, fun x u => by rw [hlift2, hlift1], fun x j => ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]
        apply boolToZ2_injective
        rw [hwLast, mcAffine_eval_z2]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hlift1]
      · intro u
        simp only [Fin.snoc_castSucc]
        rw [hlift2, hwires1]

/-- **Reverse Compilation (`MCCircuit → B2Circuit` for `0 < n`):**
    Every `{AND, XOR, 1}` circuit on `n ≥ 1` inputs compiles into a full 16-gate `B₂` circuit
    computing the exact same function with identical nonlinear gate count
    `B.nonlinearGateCount = C.mcSize`. -/
theorem mcCircuit_to_b2Circuit {n m : ℕ} (hn : 0 < n)
    {F : (Fin n → Bool) → Fin m → Bool} (C : MCCircuit n m) (hC : C.computes F) :
    ∃ B : B2Circuit n m, B.nonlinearGateCount = C.mcSize ∧ B.computes F := by
  rcases mcProgram_to_b2Program hn C.prog with ⟨g1, Q1, map1, hnl1, hmap1⟩
  rcases b2CompileOutputs hn C.outputs Q1 map1 with ⟨g2, Q2, _, outWires, hnl2, _, hout⟩
  refine ⟨⟨g2, Q2, outWires⟩, by simpa [B2Circuit.nonlinearGateCount, hnl1] using hnl2, fun x => ?_⟩
  funext j
  change Q2.trace x (outWires j) = F x j
  rw [hout x j]
  have hfun : (fun i => Q1.trace x (map1 i)) = C.prog.evalWires x := funext (hmap1 x)
  rw [hfun]
  exact congrFun (hC x) j

/-- Exact `B₂` nonlinear-gate upper bound for Flagship 2 (`∀ D ≥ 4`, `B₂ NL ≤ D`). -/
theorem pureBladeTarget_b2_nl_le (D : ℕ) (hD : 4 ≤ D) :
    ∃ B : B2Circuit (D + 2) 1, B.nonlinearGateCount = D ∧ B.computes (pureBladeTarget D hD) := by
  obtain ⟨C, hsz, hcomp⟩ := pureBladeTarget_mc_le D hD
  obtain ⟨B, hnl, hB⟩ := mcCircuit_to_b2Circuit (by omega : 0 < D + 2) C hcomp
  exact ⟨B, hnl.trans hsz, hB⟩

/-- Exact `B₂` nonlinear-gate upper bound for Flagship 3 at `D = 3` (`B₂ NL ≤ 3`). -/
theorem bivDimTarget3_b2_nl_le :
    ∃ B : B2Circuit (3 + (3 - 1)) 1, B.nonlinearGateCount = 3 ∧
      B.computes (bivDimTarget 3 (le_refl 3)) := by
  obtain ⟨C, hsz, hcomp⟩ := bivDimTarget3_mc_le
  obtain ⟨B, hnl, hB⟩ := mcCircuit_to_b2Circuit (by omega : 0 < 3 + (3 - 1)) C hcomp
  exact ⟨B, hnl.trans hsz, hB⟩

/-- Exact `B₂` nonlinear-gate upper bound for Flagship 6 at `D = 3` (`B₂ NL ≤ 4`). -/
theorem s1SingleTarget3_b2_nl_le :
    ∃ B : B2Circuit (3 + 3) 1, B.nonlinearGateCount = 4 ∧
      B.computes (s1SingleTarget 3 (le_refl 3)) := by
  obtain ⟨C, hsz, hcomp⟩ := s1SingleTarget3_mc_le
  obtain ⟨B, hnl, hB⟩ := mcCircuit_to_b2Circuit (by omega : 0 < 3 + 3) C hcomp
  exact ⟨B, hnl.trans hsz, hB⟩

end MCtoB2

/-- **TRACK 43 ZERO-HYPOTHESIS MASTER CAPSTONE:**
    Bundles ALL 8 Flagships (1: universal mixed-difference & bivector-contraction theorem,
    2: exact pure-blade `MC = B₂ NL = D`, 3: zero-double-contraction bivector-dimension `MC, B₂ NL ≥ D`
    with exact `3` at `D = 3`, 4: universal `s = 1` spare-gate exterior dichotomy, 5: universal
    multi-output `MC, B₂ NL ≥ D + m`, 6: single-output `N = D + 3` `MC, B₂ NL ≥ D + 1` with exact `4`
    at `D = 3`, 7: multi-output `MC, B₂ NL ≥ D + r`, 8: minimal-shared-variable `GF(2^m)` Hodge-dual
    `MC, B₂ NL ≥ 4m - 3 = D + m`, all for both `MCCircuit` and full-`B₂` `nonlinearGateCount`, with
    matching `MC` and `B₂` witnesses where exact) together with Sharpness Rim Walls 43A–43C. -/
theorem track43_master_capstone :
    -- Flagship 1: Universal degree-limit mixed-difference & bivector-contraction theorem (MC & B₂)
    ((∀ {N D : ℕ}, 1 ≤ D → ∀ C : MCCircuit N 1, C.mcSize ≤ D - 1 →
        (fun x => boolToZ2 (C.eval x 0)) ∉ PolyLe N (D - 1) →
        ∃ (L : Fin D → Fin N → ZMod 2) (β : (Fin N → Bool) → Biv D),
          let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
          (H + linProd L) ∈ PolyLe N (D - 1) ∧
          (∀ u, Annihilates L u → (boolDiff u H + contractBiv2 L (β u)) ∈ PolyLt N (D - 2)) ∧
          (∀ u v, Annihilates L u → Annihilates L v →
            (boolDiff u (boolDiff v H) + contractBiv4 L (β u) (β v)) ∈ PolyLt N (D - 4)) ∧
          (3 ≤ D → ∃ S : Finset (Biv D), S.card ≤ D - 2 ∧
            ∀ u, Annihilates L u → β u ∈ Submodule.span (ZMod 2) (S : Set _))) ∧
      (∀ {N D : ℕ}, 1 ≤ D → ∀ B : B2Circuit N 1, B.nonlinearGateCount ≤ D - 1 →
        (fun x => boolToZ2 (B.eval x 0)) ∉ PolyLe N (D - 1) →
        ∃ (L : Fin D → Fin N → ZMod 2) (β : (Fin N → Bool) → Biv D),
          let H : F2Fun N := fun x => boolToZ2 (B.eval x 0)
          (H + linProd L) ∈ PolyLe N (D - 1) ∧
          (∀ u, Annihilates L u → (boolDiff u H + contractBiv2 L (β u)) ∈ PolyLt N (D - 2)) ∧
          (∀ u v, Annihilates L u → Annihilates L v →
            (boolDiff u (boolDiff v H) + contractBiv4 L (β u) (β v)) ∈ PolyLt N (D - 4)) ∧
          (3 ≤ D → ∃ S : Finset (Biv D), S.card ≤ D - 2 ∧
            ∀ u, Annihilates L u → β u ∈ Submodule.span (ZMod 2) (S : Set _)))) ∧
    -- Flagship 2: Exact pure-blade single-output MC = B₂ NL = D (∀ D ≥ 4, N = D + 2)
    (∀ (D : ℕ) (hD : 4 ≤ D),
      (∀ C : MCCircuit (D + 2) 1, C.computes (pureBladeTarget D hD) → D ≤ C.mcSize) ∧
      (∀ B : B2Circuit (D + 2) 1, B.computes (pureBladeTarget D hD) → D ≤ B.nonlinearGateCount) ∧
      (∃ C : MCCircuit (D + 2) 1, C.mcSize = D ∧ C.computes (pureBladeTarget D hD)) ∧
      (∃ B : B2Circuit (D + 2) 1, B.nonlinearGateCount = D ∧ B.computes (pureBladeTarget D hD))) ∧
    -- Flagship 3: Pure-blade bivector-dimension MC, B₂ NL ≥ D (∀ D ≥ 3, exact MC = B₂ NL = 3 at D = 3)
    ((∀ (D : ℕ) (hD : 3 ≤ D),
      (∀ C : MCCircuit (D + (D - 1)) 1, C.computes (bivDimTarget D hD) → D ≤ C.mcSize) ∧
      (∀ B : B2Circuit (D + (D - 1)) 1, B.computes (bivDimTarget D hD) → D ≤ B.nonlinearGateCount)) ∧
      (∃ C : MCCircuit (3 + (3 - 1)) 1, C.mcSize = 3 ∧ C.computes (bivDimTarget 3 (le_refl 3))) ∧
      (∃ B : B2Circuit (3 + (3 - 1)) 1, B.nonlinearGateCount = 3 ∧
        B.computes (bivDimTarget 3 (le_refl 3)))) ∧
    -- Flagship 4: Universal s = 1 spare-gate exterior dichotomy (MC & B₂)
    ((∀ {N D : ℕ}, 1 ≤ N → 2 ≤ D → ∀ C : MCCircuit N 1, C.mcSize ≤ D →
        (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe N D →
        let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
        (∃ ℓ : Fin N → ZMod 2, ℓ ≠ 0 ∧ evalLin ℓ * H ∈ PolyLe N D) ∨
        (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
          N ≤ Module.finrank (ZMod 2) W + (D + 2) ∧
          ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W → boolDiff u H ∈ PolyLe N (D - 2))) ∧
      (∀ {N D : ℕ}, 1 ≤ N → 2 ≤ D → ∀ B : B2Circuit N 1, B.nonlinearGateCount ≤ D →
        (fun x => boolToZ2 (B.eval x 0)) ∈ PolyLe N D →
        let H : F2Fun N := fun x => boolToZ2 (B.eval x 0)
        (∃ ℓ : Fin N → ZMod 2, ℓ ≠ 0 ∧ evalLin ℓ * H ∈ PolyLe N D) ∨
        (∃ W : Submodule (ZMod 2) (Fin N → ZMod 2),
          N ≤ Module.finrank (ZMod 2) W + (D + 2) ∧
          ∀ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W → boolDiff u H ∈ PolyLe N (D - 2)))) ∧
    -- Flagship 5: Universal multi-output MC, B₂ NL ≥ D + m (MC & B₂)
    ((∀ {N m D : ℕ}, 1 ≤ N → 2 ≤ D → 1 ≤ m →
        ∀ func : (Fin N → Bool) → Fin m → Bool,
        (∀ j : Fin m, (fun x => boolToZ2 (func x j)) ∈ PolyLe N D) →
        (∀ c : Fin m → ZMod 2, c ≠ 0 →
          ∀ ℓ : Fin N → ZMod 2, ℓ ≠ 0 →
            evalLin ℓ * (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N D) →
        (∀ c : Fin m → ZMod 2, c ≠ 0 →
          ∀ W : Submodule (ZMod 2) (Fin N → ZMod 2),
            N ≤ Module.finrank (ZMod 2) W + (D + 2) →
            ∃ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W ∧
              boolDiff u (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N (D - 2)) →
        ∀ C : MCCircuit N m, C.computes func → D + m ≤ C.mcSize) ∧
      (∀ {N m D : ℕ}, 1 ≤ N → 2 ≤ D → 1 ≤ m →
        ∀ func : (Fin N → Bool) → Fin m → Bool,
        (∀ j : Fin m, (fun x => boolToZ2 (func x j)) ∈ PolyLe N D) →
        (∀ c : Fin m → ZMod 2, c ≠ 0 →
          ∀ ℓ : Fin N → ZMod 2, ℓ ≠ 0 →
            evalLin ℓ * (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N D) →
        (∀ c : Fin m → ZMod 2, c ≠ 0 →
          ∀ W : Submodule (ZMod 2) (Fin N → ZMod 2),
            N ≤ Module.finrank (ZMod 2) W + (D + 2) →
            ∃ u : Fin N → Bool, (fun i => boolToZ2 (u i)) ∈ W ∧
              boolDiff u (fun x => ∑ j : Fin m, c j * boolToZ2 (func x j)) ∉ PolyLe N (D - 2)) →
        ∀ B : B2Circuit N m, B.computes func → D + m ≤ B.nonlinearGateCount)) ∧
    -- Flagship 6: Single-output N = D + 3 MC, B₂ NL ≥ D + 1 (∀ D ≥ 3, exact MC = B₂ NL = 4 at D = 3)
    ((∀ (D : ℕ) (hD : 3 ≤ D),
      (∀ C : MCCircuit (D + 3) 1, C.computes (s1SingleTarget D hD) → D + 1 ≤ C.mcSize) ∧
      (∀ B : B2Circuit (D + 3) 1, B.computes (s1SingleTarget D hD) → D + 1 ≤ B.nonlinearGateCount)) ∧
      (∃ C : MCCircuit (3 + 3) 1, C.mcSize = 4 ∧ C.computes (s1SingleTarget 3 (le_refl 3))) ∧
      (∃ B : B2Circuit (3 + 3) 1, B.nonlinearGateCount = 4 ∧
        B.computes (s1SingleTarget 3 (le_refl 3)))) ∧
    -- Flagship 7: Multi-output ∀ D ≥ 3, r ≥ 1, MC, B₂ NL ≥ D + r
    (∀ (D r : ℕ) (hD : 3 ≤ D), 1 ≤ r →
      (∀ C : MCCircuit (r * (D + 3)) r, C.computes (s1MultiDisjointTarget D r hD) → D + r ≤ C.mcSize) ∧
      (∀ B : B2Circuit (r * (D + 3)) r, B.computes (s1MultiDisjointTarget D r hD) → D + r ≤ B.nonlinearGateCount)) ∧
    -- Flagship 8: Shared-variable N = 3m = D + 3 GF(2^m) Hodge-dual MC, B₂ NL ≥ 4m - 3 = D + m (∀ m ≥ 2)
    (∀ (m : ℕ) (hm : 2 ≤ m),
      (∀ C : MCCircuit (3 * m) m, C.computes (galoisHodgeDet3Target m hm) → 4 * m - 3 ≤ C.mcSize) ∧
      (∀ B : B2Circuit (3 * m) m, B.computes (galoisHodgeDet3Target m hm) → 4 * m - 3 ≤ B.nonlinearGateCount)) ∧
    -- Rim Wall 43A: ∀ k ≥ 2, (2k - 2)-AND circuit reaches full symplectic rank 2k in Λ^{N-2}
    (∀ (k : ℕ), 2 ≤ k →
      ∃ C : MCCircuit (2 * k) 1,
        C.mcSize = 2 * k - 2 ∧
        (fun x => boolToZ2 (C.eval x 0)) ∈ PolyLe (2 * k) (2 * k - 2) ∧
        ∀ a b : Fin (2 * k), a < b →
          faceSum (zeroFace ((Finset.univ.erase a).erase b)) (fun x => boolToZ2 (C.eval x 0)) =
            if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then 1 else 0) ∧
    -- Rim Wall 43B: ∀ k ≥ 1, (2k - 1)-AND circuit achieves deg 2k, zero deg 2k - 1, full rank 2k at deg 2k - 2
    (∀ (k : ℕ), 1 ≤ k →
      ∃ C : MCCircuit (2 * k) 1,
        C.mcSize = 2 * k - 1 ∧
        faceSum (zeroFace Finset.univ) (fun x => boolToZ2 (C.eval x 0)) = 1 ∧
        (∀ a : Fin (2 * k), faceSum (zeroFace (Finset.univ.erase a)) (fun x => boolToZ2 (C.eval x 0)) = 0) ∧
        (∀ a b : Fin (2 * k), a < b →
          faceSum (zeroFace ((Finset.univ.erase a).erase b)) (fun x => boolToZ2 (C.eval x 0)) =
            if a.1 % 2 = 0 ∧ b.1 = a.1 + 1 then 1 else 0)) ∧
    -- Rim Wall 43C: 4-AND circuit at D = 5, N = 8 realizes pure 5-blade and 3 × 3 identity derivative block
    (∃ C : MCCircuit 8 1,
      C.mcSize = 4 ∧
      (∀ S : Finset (Fin 8), S.card = 5 →
        faceSum (zeroFace S) (fun x => boolToZ2 (C.eval x 0)) =
          if S = ({0, 1, 2, 3, 4} : Finset (Fin 8)) then 1 else 0) ∧
      (let H : F2Fun 8 := fun x => boolToZ2 (C.eval x 0)
       let dirs : Fin 3 → (Fin 8 → Bool) := fun a =>
         match a with | 0 => unitDir 5 | 1 => unitDir 6 | 2 => unitDir 7
       let faces3 : Fin 3 → Finset (Fin 8) := fun b =>
         match b with | 0 => {2, 3, 4} | 1 => {0, 1, 2} | 2 => {0, 1, 3}
       ∀ a b : Fin 3, faceSum (zeroFace (faces3 b)) (boolDiff (dirs a) H) = if a = b then 1 else 0)) :=
  ⟨⟨fun hD C hsize hdeg => mcCircuit_mixed_diff_bivector hD C hsize hdeg,
    fun hD B hsize hdeg => b2Circuit_mixed_diff_bivector hD B hsize hdeg⟩,
   fun D hD =>
     ⟨pureBladeTarget_mc_ge D hD, pureBladeTarget_b2_nl_ge D hD,
      pureBladeTarget_mc_le D hD, pureBladeTarget_b2_nl_le D hD⟩,
   ⟨fun D hD => ⟨bivDimTarget_mc_ge D hD, bivDimTarget_b2_nl_ge D hD⟩,
    bivDimTarget3_mc_le, bivDimTarget3_b2_nl_le⟩,
   ⟨fun hN hD C hsize hdeg => mcCircuit_s1_exterior_dichotomy hN hD C hsize hdeg,
    fun hN hD B hsize hdeg => b2Circuit_s1_exterior_dichotomy hN hD B hsize hdeg⟩,
   ⟨fun hN hD hm func hdeg hNoDiv hHighEss C hC =>
      mc_ge_add_of_s1_obstruction hN hD hm func hdeg hNoDiv hHighEss C hC,
    fun hN hD hm func hdeg hNoDiv hHighEss B hB =>
      b2_nl_ge_add_of_s1_obstruction hN hD hm func hdeg hNoDiv hHighEss B hB⟩,
   ⟨fun D hD => ⟨s1SingleTarget_mc_ge D hD, s1SingleTarget_b2_nl_ge D hD⟩,
    s1SingleTarget3_mc_le, s1SingleTarget3_b2_nl_le⟩,
   fun D r hD hr => ⟨s1MultiDisjointTarget_mc_ge D r hD hr, s1MultiDisjointTarget_b2_nl_ge D r hD hr⟩,
   fun m hm => ⟨galoisHodgeDet3Target_mc_ge m hm, galoisHodgeDet3Target_b2_nl_ge m hm⟩,
   rimWall43A_lambda_N_sub_2_full_rank,
   rimWall43B_deg_n_top3_layers_full_rank,
   rimWall43C_bivector_dim_3_at_D5⟩

end RhoFloor.Frontier.Track43
