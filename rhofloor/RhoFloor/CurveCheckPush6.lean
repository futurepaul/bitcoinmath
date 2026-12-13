module

public import RhoFloor.ConcreteCircuitPush6
public import RhoFloor.NearP16Cert

/-!
# Concrete 256-Bit `secp256k1` Curve-Check Silicon Push #6: Full-`B_2` `268 ≤ C.size` & `U_2` `275 ≤ binaryGateCount C` / `283 ≤ C.size`

Imports the cached `64,559`-point near-`p` certificate (`RhoFloor.NearP16Cert`) and all-AND
simplification invariants (`RhoFloor.ConcreteCircuitPush6`) to establish:
* `b2_restrict_top_const_eliminates_ge` — generalized top-`k` arbitrary-constant wire-port elimination
* `secp256k1_isValidSecpX_b2_size_ge_268` — **`268 ≤ C.size`** in full `B_2` (`+1` past Push #5)
* `HasQ23.u2_allAnd_size_ge_n_add_one` & `u2_allAnd_size_ge_of_hasU2ElimTo` — all-AND `3n - 2r - 1`
* `secp256k1_isValidSecpX_u2_binaryGateCount_ge_275` — **`275 ≤ binaryGateCount C`** (`+8` binary gates!)
* `secp256k1_isValidSecpX_u2_size_ge_283` — **`283 ≤ C.size`** in raw `U_2` (`+8` total gates!)
* `secp256k1_isValidSecpX_b2_full_profile_v3` — `268 ≤ C.size ∧ 8 ≤ C.depth ∧ 16 ≤ C.nonlinearGateCount`
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.CurveCheckPush6

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.AC0Floor
open RhoFloor.PTFSensitivityFloor
open RhoFloor.MAJ3SpectralPush
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.ConcreteHardnessPush2
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.ConcreteCircuitPush3
open RhoFloor.ConcreteCircuitPush4
open RhoFloor.ConcreteCircuitPush5
open RhoFloor.ConcreteCircuitPush6
open RhoFloor.NearP16Cert
open RhoFloor.DecisionTreeSpectralFloor

private def bad5ListP6 : List (List ℕ) := [
  [0, 1, 2, 4, 9],
  [0, 1, 2, 7, 15],
  [0, 1, 2, 8, 11],
  [0, 1, 3, 9, 12],
  [0, 1, 6, 11, 14],
  [0, 1, 7, 11, 14],
  [0, 1, 11, 13, 14],
  [0, 2, 4, 6, 8],
  [0, 2, 4, 8, 11],
  [0, 2, 4, 9, 13],
  [0, 2, 4, 13, 14],
  [0, 2, 6, 10, 15],
  [0, 2, 7, 13, 15],
  [0, 2, 8, 13, 14],
  [0, 2, 10, 13, 15],
  [0, 2, 11, 12, 15],
  [0, 2, 11, 13, 15],
  [0, 3, 5, 14, 15],
  [0, 3, 6, 7, 12],
  [0, 3, 6, 10, 15],
  [0, 3, 8, 10, 13],
  [0, 3, 9, 10, 11],
  [0, 3, 9, 10, 15],
  [0, 4, 5, 12, 14],
  [0, 4, 7, 12, 14],
  [0, 4, 9, 12, 14],
  [0, 5, 6, 8, 9],
  [0, 5, 6, 8, 14],
  [0, 5, 6, 9, 14],
  [0, 5, 6, 13, 14],
  [0, 5, 7, 11, 12],
  [0, 5, 9, 14, 15],
  [0, 5, 10, 13, 15],
  [0, 5, 11, 12, 14],
  [0, 6, 7, 8, 12],
  [0, 6, 8, 13, 14],
  [0, 7, 8, 10, 13],
  [0, 7, 12, 13, 14],
  [0, 11, 12, 14, 15],
  [1, 2, 3, 4, 6],
  [1, 2, 3, 5, 6],
  [1, 2, 4, 6, 8],
  [1, 2, 4, 6, 13],
  [1, 2, 7, 13, 15],
  [1, 2, 10, 13, 15],
  [1, 3, 4, 6, 8],
  [1, 3, 5, 11, 14],
  [1, 3, 5, 13, 14],
  [1, 3, 6, 7, 8],
  [1, 3, 6, 8, 13],
  [1, 3, 7, 9, 12],
  [1, 5, 7, 11, 14],
  [1, 5, 9, 11, 12],
  [2, 3, 5, 8, 10],
  [2, 3, 5, 8, 12],
  [2, 3, 5, 11, 14],
  [2, 3, 6, 13, 14],
  [2, 3, 7, 10, 13],
  [2, 3, 7, 11, 12],
  [2, 3, 9, 10, 13],
  [2, 4, 5, 7, 8],
  [2, 4, 5, 8, 12],
  [2, 4, 8, 9, 15],
  [2, 4, 10, 13, 15],
  [2, 5, 7, 13, 14],
  [2, 6, 8, 9, 15],
  [2, 6, 11, 13, 15],
  [2, 7, 9, 13, 15],
  [2, 7, 10, 13, 14],
  [2, 7, 12, 13, 14],
  [2, 9, 10, 11, 15],
  [2, 9, 10, 13, 14],
  [2, 10, 13, 14, 15],
  [3, 4, 5, 8, 12],
  [3, 4, 5, 10, 15],
  [3, 4, 7, 9, 10],
  [3, 5, 6, 11, 14],
  [3, 5, 10, 12, 15],
  [3, 6, 8, 9, 13],
  [3, 6, 8, 10, 13],
  [3, 7, 9, 13, 15],
  [3, 9, 10, 11, 14],
  [3, 9, 11, 13, 15],
  [4, 5, 7, 13, 14],
  [4, 6, 7, 9, 15],
  [4, 6, 9, 14, 15],
  [5, 6, 8, 10, 13],
  [5, 6, 9, 14, 15],
  [5, 9, 10, 14, 15],
  [6, 7, 9, 13, 15],
  [6, 10, 11, 12, 15]
]

private def bad6ListP6 : List (List ℕ) := [
  [0, 1, 3, 5, 13, 14],
  [0, 2, 4, 6, 8, 11],
  [0, 2, 4, 9, 13, 14],
  [0, 2, 8, 9, 13, 14],
  [0, 3, 5, 6, 7, 12],
  [0, 3, 9, 10, 11, 15],
  [0, 5, 6, 8, 9, 14],
  [0, 5, 6, 8, 9, 15],
  [0, 5, 6, 9, 14, 15],
  [0, 9, 11, 12, 14, 15],
  [1, 2, 3, 5, 11, 14],
  [1, 2, 5, 10, 13, 15],
  [1, 2, 6, 8, 9, 15],
  [1, 2, 7, 9, 13, 15],
  [1, 2, 7, 11, 13, 15],
  [1, 3, 5, 6, 8, 13],
  [2, 3, 7, 12, 13, 14],
  [2, 3, 9, 10, 13, 15],
  [2, 6, 10, 11, 13, 15],
  [2, 7, 10, 12, 13, 14],
  [2, 9, 10, 13, 14, 15]
]


/-! ## Curve-Check Silicon Push #6: Full-`B_2` `268 ≤ C.size` & `U_2` `275 ≤ binaryGateCount C` / `283 ≤ C.size` on `isValidSecpXBool` -/

/-! ### 3a. Generalized Top-Constant Elimination (`b2_restrict_top_const_eliminates_ge`) -/

/-- Input map fixing the top `k` variables `{m, ..., m+k-1}` to arbitrary constants `topVal` while
passing the low `m` variables `{0, ..., m-1}` through unchanged. -/
def inMapTopConst (m k : ℕ) (topVal : Fin k → Bool) : Fin (m + k) → B2SymWire m 0 :=
  fun i => if h : i.val < m then .wire false (.input ⟨i.val, h⟩) else .const (topVal ⟨i.val - m, by omega⟩)

/-- Pad a low-`m`-bit input vector with `k` high constants `topVal`. -/
private def padTopConst {m k : ℕ} (topVal : Fin k → Bool) (x : Fin m → Bool) : Fin (m + k) → Bool :=
  fun i => if h : i.val < m then x ⟨i.val, h⟩ else topVal ⟨i.val - m, by omega⟩

private theorem inMapTopConst_eval (m k : ℕ) (topVal : Fin k → Bool) (x : Fin m → Bool) :
    (fun i => (inMapTopConst m k topVal i).eval .empty x) = padTopConst topVal x := by
  funext i
  unfold inMapTopConst padTopConst
  split_ifs with h
  · simp [B2SymWire.eval, B2Program.trace]
  · simp [B2SymWire.eval]

private theorem decodeNat_padTopConst {m k : ℕ} (topVal : Fin k → Bool) (x : Fin m → Bool) :
    decodeNat (padTopConst topVal x) = decodeNat x + 2 ^ m * decodeNat topVal := by
  unfold decodeNat padTopConst
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hge : ¬ (m + j.val < m) := by omega
    have hsub : m + j.val - m = j.val := by omega
    simp only [Fin.val_natAdd, hge, ↓reduceDIte, hsub, Fin.eta]
    split_ifs
    · rw [pow_add]
    · simp

private theorem b2SimplifyProgramOv_elim_of_env_const_p6 {n n' : ℕ}
    (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (gateOv : Fin g → Option Bool) (P : B2Program n g) (u : Fin g) (c : Bool),
      (b2SimplifyProgramOv inMap gateOv P).env (.gate u) = .const c →
      u ∈ (b2SimplifyProgramOv inMap gateOv P).eliminated
  | 0, _, .empty, u, _, _ => Fin.elim0 u
  | g + 1, gateOv, .gate prev line, u, c, h => by
      cases u using Fin.lastCases with
      | last =>
          rw [b2SimplifyProgramOv] at h ⊢
          cases hOv : gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_self _ _
          | none =>
              rw [hOv] at h
              cases hsg : b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim _ => exact Finset.mem_insert_self _ _
              | keep _ => rw [hsg] at h; simp at h
      | cast u' =>
          have h' := (b2SimplifyProgramOv_env_const_gate inMap gateOv prev line (.gate u') c).mp h
          have ih := b2SimplifyProgramOv_elim_of_env_const_p6 inMap (fun v => gateOv v.castSucc) prev u' c h'
          rw [b2SimplifyProgramOv]
          cases gateOv (Fin.last g) with
          | some _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', ih, rfl⟩)
          | none =>
              cases b2SimplifyGate (b2SimplifyProgramOv inMap (fun v => gateOv v.castSucc) prev).env line with
              | elim _ => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', ih, rfl⟩)
              | keep _ => exact Finset.mem_map.mpr ⟨u', ih, rfl⟩

private def wireReachableGatesP6 {n : ℕ} : ∀ {g : ℕ}, B2Program n g → B2Wire n g → Finset (Fin g)
  | 0, .empty, _ => ∅
  | g + 1, .gate prev line, w =>
      match w with
      | .input _ => ∅
      | .gate u =>
          Fin.lastCases
            (insert (Fin.last g)
              ((wireReachableGatesP6 prev line.left ∪ wireReachableGatesP6 prev line.right).map Fin.castSuccEmb))
            (fun u' => (wireReachableGatesP6 prev (.gate u')).map Fin.castSuccEmb)
            u

private theorem mem_wireSupport_exists_reader_in_reachable_p6 {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g) (i : Fin n),
      i ∈ P.wireSupport w → w ≠ .input i →
      ∃ u ∈ wireReachableGatesP6 P w, (P.lines u).left = .input i ∨ (P.lines u).right = .input i
  | 0, .empty, w, i, hi, hne => by
      cases w with
      | input a =>
          simp only [B2Program.wireSupport, Finset.mem_singleton] at hi
          exact absurd (congrArg B2Wire.input hi.symm) hne
      | gate u => exact Fin.elim0 u
  | g + 1, .gate prev line, w, i, hi, hne => by
      cases w with
      | input a =>
          simp only [B2Program.wireSupport, Finset.mem_singleton] at hi
          exact absurd (congrArg B2Wire.input hi.symm) hne
      | gate u =>
          cases u using Fin.lastCases with
          | last =>
              rw [B2Program.wireSupport, B2Program.gateSupport_gate_last] at hi
              rcases Finset.mem_union.mp hi with hL | hR
              · by_cases hl : line.left = .input i
                · refine ⟨Fin.last g, by simp [wireReachableGatesP6], Or.inl ?_⟩
                  simp [B2Program.lines_gate_last, B2Gate.mapWires, hl, B2Wire.castSucc]
                · obtain ⟨u', hu'_mem, hu'_read⟩ :=
                    mem_wireSupport_exists_reader_in_reachable_p6 prev line.left i hL hl
                  refine ⟨u'.castSucc, ?_, ?_⟩
                  · simp only [wireReachableGatesP6, Fin.lastCases_last]
                    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', Finset.mem_union_left _ hu'_mem, rfl⟩)
                  · simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                    rcases hu'_read with h1 | h1
                    · left; rw [h1]; rfl
                    · right; rw [h1]; rfl
              · by_cases hr : line.right = .input i
                · refine ⟨Fin.last g, by simp [wireReachableGatesP6], Or.inr ?_⟩
                  simp [B2Program.lines_gate_last, B2Gate.mapWires, hr, B2Wire.castSucc]
                · obtain ⟨u', hu'_mem, hu'_read⟩ :=
                    mem_wireSupport_exists_reader_in_reachable_p6 prev line.right i hR hr
                  refine ⟨u'.castSucc, ?_, ?_⟩
                  · simp only [wireReachableGatesP6, Fin.lastCases_last]
                    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨u', Finset.mem_union_right _ hu'_mem, rfl⟩)
                  · simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                    rcases hu'_read with h1 | h1
                    · left; rw [h1]; rfl
                    · right; rw [h1]; rfl
          | cast u' =>
              rw [B2Program.wireSupport_gate_gate_castSucc] at hi
              obtain ⟨v', hv'_mem, hv'_read⟩ :=
                mem_wireSupport_exists_reader_in_reachable_p6 prev (.gate u') i hi (by intro h; cases h)
              refine ⟨v'.castSucc, ?_, ?_⟩
              · simp only [wireReachableGatesP6, Fin.lastCases_castSucc]
                exact Finset.mem_map.mpr ⟨v', hv'_mem, rfl⟩
              · simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                rcases hv'_read with h1 | h1
                · left; rw [h1]; rfl
                · right; rw [h1]; rfl

private theorem mem_reachable_exists_reader_in_reachable_p6 {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g) (w : B2Wire n g) (v : Fin g),
      v ∈ wireReachableGatesP6 P w → w ≠ .gate v →
      ∃ u ∈ wireReachableGatesP6 P w, (P.lines u).left = .gate v ∨ (P.lines u).right = .gate v
  | 0, .empty, _, v, _, _ => Fin.elim0 v
  | g + 1, .gate prev line, w, v, hv, hne => by
      cases w with
      | input _ => simp [wireReachableGatesP6] at hv
      | gate u =>
          cases u using Fin.lastCases with
          | last =>
              simp only [wireReachableGatesP6, Fin.lastCases_last, Finset.mem_insert] at hv
              have hv_ne_last : v ≠ Fin.last g := fun h => hne (congrArg B2Wire.gate h.symm)
              rcases hv with rfl | hv_map
              · exact absurd rfl hv_ne_last
              · rcases Finset.mem_map.mp hv_map with ⟨v', hv'_u, rfl⟩
                rcases Finset.mem_union.mp hv'_u with hL | hR
                · by_cases hl : line.left = .gate v'
                  · refine ⟨Fin.last g, by simp [wireReachableGatesP6], Or.inl ?_⟩
                    simp [B2Program.lines_gate_last, B2Gate.mapWires, hl, B2Wire.castSucc]
                  · obtain ⟨r', hr'_mem, hr'_read⟩ :=
                      mem_reachable_exists_reader_in_reachable_p6 prev line.left v' hL hl
                    refine ⟨r'.castSucc, ?_, ?_⟩
                    · simp only [wireReachableGatesP6, Fin.lastCases_last]
                      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r', Finset.mem_union_left _ hr'_mem, rfl⟩)
                    · simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                      rcases hr'_read with h1 | h1
                      · left; rw [h1]; rfl
                      · right; rw [h1]; rfl
                · by_cases hr : line.right = .gate v'
                  · refine ⟨Fin.last g, by simp [wireReachableGatesP6], Or.inr ?_⟩
                    simp [B2Program.lines_gate_last, B2Gate.mapWires, hr, B2Wire.castSucc]
                  · obtain ⟨r', hr'_mem, hr'_read⟩ :=
                      mem_reachable_exists_reader_in_reachable_p6 prev line.right v' hR hr
                    refine ⟨r'.castSucc, ?_, ?_⟩
                    · simp only [wireReachableGatesP6, Fin.lastCases_last]
                      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r', Finset.mem_union_right _ hr'_mem, rfl⟩)
                    · simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                      rcases hr'_read with h1 | h1
                      · left; rw [h1]; rfl
                      · right; rw [h1]; rfl
          | cast u' =>
              simp only [wireReachableGatesP6, Fin.lastCases_castSucc] at hv
              rcases Finset.mem_map.mp hv with ⟨v', hv'_mem, rfl⟩
              have hne' : (.gate u' : B2Wire n g) ≠ .gate v' := fun h =>
                hne (by injection h with h'; subst h'; rfl)
              obtain ⟨r', hr'_mem, hr'_read⟩ :=
                mem_reachable_exists_reader_in_reachable_p6 prev (.gate u') v' hv'_mem hne'
              refine ⟨r'.castSucc, ?_, ?_⟩
              · simp only [wireReachableGatesP6, Fin.lastCases_castSucc]
                exact Finset.mem_map.mpr ⟨r', hr'_mem, rfl⟩
              · simp only [B2Program.lines_gate_castSucc, B2Gate.mapWires]
                rcases hr'_read with h1 | h1
                · left; rw [h1]; rfl
                · right; rw [h1]; rfl

/-- **Generalized Wire-Port Top-Constant Elimination (`b2_restrict_top_const_eliminates_ge`):**
Fixing `k` top inputs `{m, ..., m+k-1}` in `P.wireSupport w_out` to ANY constants `topVal`
eliminates **at least `k` gates** (`k + S.size ≤ g`) whenever the output remains non-constant! -/
theorem b2_restrict_top_const_eliminates_ge {m k g : ℕ} (topVal : Fin k → Bool)
    (P : B2Program (m + k) g) (w_out : B2Wire (m + k) g)
    (hsupp : ∀ t : Fin k, (⟨m + t.val, by omega⟩ : Fin (m + k)) ∈ P.wireSupport w_out)
    {neg_out : Bool} {w_out' : B2Wire m (b2SimplifyProgram (inMapTopConst m k topVal) P).size}
    (hout_nc : (b2SimplifyProgram (inMapTopConst m k topVal) P).env w_out = .wire neg_out w_out') :
    k + (b2SimplifyProgram (inMapTopConst m k topVal) P).size ≤ g := by
  let S := b2SimplifyProgram (inMapTopConst m k topVal) P
  let Act : Finset (Fin g) := wireReachableGatesP6 P w_out
  let K_in : Finset (B2Wire (m + k) g) :=
    Finset.univ.image fun t : Fin k => .input ⟨m + t.val, by omega⟩
  let K_g : Finset (Fin g) :=
    Act.filter fun v => S.env (.gate v) = .const false ∨ S.env (.gate v) = .const true
  let K_w : Finset (B2Wire (m + k) g) := K_in ∪ K_g.image .gate
  let E_act : Finset (Fin g) := Act ∩ S.eliminated
  have hKin_card : K_in.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro t₁ t₂ heq; injection heq with h1
    exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
  have hKg_img_card : (K_g.image (B2Wire.gate (n := m + k))).card = K_g.card := by
    rw [Finset.card_image_of_injective]; intro v₁ v₂ heq; injection heq
  have hKw_disj : Disjoint K_in (K_g.image .gate) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨_, _, h⟩; cases h
  have hKw_card : K_w.card = k + K_g.card := by
    rw [Finset.card_union_of_disjoint hKw_disj, hKin_card, hKg_img_card]
  have hKw_const : ∀ w ∈ K_w, ∃ c : Bool, S.env w = .const c := by
    intro w hw
    rcases Finset.mem_union.mp hw with hin | hgate
    · rcases Finset.mem_image.mp hin with ⟨t, _, rfl⟩
      refine ⟨topVal t, b2SimplifyProgramOv_env_input_const (inMapTopConst m k topVal) ⟨m + t.val, by omega⟩ (topVal t) ?_ _ P⟩
      unfold inMapTopConst
      have hge : ¬ (m + t.val < m) := by omega
      have hsub : m + t.val - m = t.val := by omega
      simp [hge, hsub]
    · rcases Finset.mem_image.mp hgate with ⟨v, hv, rfl⟩
      rcases (Finset.mem_filter.mp hv).2 with h0 | h1
      · exact ⟨false, h0⟩
      · exact ⟨true, h1⟩
  have hKg_sub : K_g ⊆ E_act := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvAct, h0 | h1⟩
    · exact Finset.mem_inter.mpr ⟨hvAct, b2SimplifyProgramOv_elim_of_env_const_p6 _ _ P v false h0⟩
    · exact Finset.mem_inter.mpr ⟨hvAct, b2SimplifyProgramOv_elim_of_env_const_p6 _ _ P v true h1⟩
  have hKw_sub : K_w ⊆ E_act.biUnion fun u => ({(P.lines u).left, (P.lines u).right} : Finset _) ∩ K_w := by
    intro w hw
    obtain ⟨c, hc⟩ := hKw_const w hw
    have hne_out : w_out ≠ w := by intro heq; subst heq; rw [hout_nc] at hc; cases hc
    have hex_reader : ∃ u ∈ Act, (P.lines u).left = w ∨ (P.lines u).right = w := by
      rcases Finset.mem_union.mp hw with hin | hgate
      · rcases Finset.mem_image.mp hin with ⟨t, _, rfl⟩
        exact mem_wireSupport_exists_reader_in_reachable_p6 P w_out ⟨m + t.val, by omega⟩ (hsupp t) hne_out
      · rcases Finset.mem_image.mp hgate with ⟨v, hv, rfl⟩
        exact mem_reachable_exists_reader_in_reachable_p6 P w_out v (Finset.mem_filter.mp hv).1 hne_out
    obtain ⟨u, huAct, huRead⟩ := hex_reader
    have huElim : u ∈ S.eliminated := by
      refine b2SimplifyProgramOv_elim_of_const_arg (inMapTopConst m k topVal) (fun _ => none) P u c ?_
      rcases huRead with hl | hr
      · left; rw [hl]; exact hc
      · right; rw [hr]; exact hc
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_inter.mpr ⟨huAct, huElim⟩, Finset.mem_inter.mpr ⟨?_, hw⟩⟩
    rcases huRead with hl | hr
    · rw [← hl]; exact Finset.mem_insert_self _ _
    · rw [← hr]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hbound : K_w.card ≤ ∑ u ∈ E_act, (({(P.lines u).left, (P.lines u).right} : Finset _) ∩ K_w).card :=
    le_trans (Finset.card_le_card hKw_sub) Finset.card_biUnion_le
  have hE_split : E_act = K_g ∪ (E_act \ K_g) := (Finset.union_sdiff_of_subset hKg_sub).symm
  have hE_disj : Disjoint K_g (E_act \ K_g) := Finset.disjoint_sdiff
  rw [hE_split, Finset.sum_union hE_disj] at hbound
  have hsum_Kg : ∑ u ∈ K_g, (({(P.lines u).left, (P.lines u).right} : Finset _) ∩ K_w).card ≤ 2 * K_g.card := by
    calc _ ≤ ∑ _u ∈ K_g, 2 := Finset.sum_le_sum fun u _ =>
          le_trans (Finset.card_le_card Finset.inter_subset_left) (Finset.card_le_two)
      _ = 2 * K_g.card := by simp [mul_comm]
  have hsum_diff : ∑ u ∈ E_act \ K_g, (({(P.lines u).left, (P.lines u).right} : Finset _) ∩ K_w).card ≤ (E_act \ K_g).card := by
    calc _ ≤ ∑ _u ∈ E_act \ K_g, 1 := Finset.sum_le_sum fun u hu => by
          rcases Finset.mem_sdiff.mp hu with ⟨huE, huNotKg⟩
          have huAct : u ∈ Act := (Finset.mem_inter.mp huE).1
          by_cases hL : (P.lines u).left ∈ K_w
          · have hR_not : (P.lines u).right ∉ K_w := by
              intro hR
              obtain ⟨c₁, hc₁⟩ := hKw_const _ hL
              obtain ⟨c₂, hc₂⟩ := hKw_const _ hR
              obtain ⟨c, _, hc⟩ := b2SimplifyProgramOv_const_of_both_const (inMapTopConst m k topVal)
                (fun _ => none) P u c₁ c₂ hc₁ hc₂
              apply huNotKg; refine Finset.mem_filter.mpr ⟨huAct, ?_⟩
              cases c
              · exact Or.inl hc
              · exact Or.inr hc
            have hsub1 : ({(P.lines u).left, (P.lines u).right} : Finset _) ∩ K_w ⊆ {(P.lines u).left} := by
              intro w hw
              rcases Finset.mem_inter.mp hw with ⟨hlr, hwK⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hlr ⊢
              rcases hlr with rfl | rfl
              · rfl
              · exact absurd hwK hR_not
            exact le_trans (Finset.card_le_card hsub1) (by simp)
          · have hsub1 : ({(P.lines u).left, (P.lines u).right} : Finset _) ∩ K_w ⊆ {(P.lines u).right} := by
              intro w hw
              rcases Finset.mem_inter.mp hw with ⟨hlr, hwK⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hlr ⊢
              rcases hlr with rfl | rfl
              · exact absurd hwK hL
              · rfl
            exact le_trans (Finset.card_le_card hsub1) (by simp)
      _ = (E_act \ K_g).card := by simp
  have hdiff_card : (E_act \ K_g).card = E_act.card - K_g.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKg_sub]
  have hKg_le : K_g.card ≤ E_act.card := Finset.card_le_card hKg_sub
  have hEact_le : E_act.card ≤ S.eliminated.card := Finset.card_le_card Finset.inter_subset_right
  have hsz_add : S.size + S.eliminated.card = g :=
    b2SimplifyProgramOv_size_add_eliminated (inMapTopConst m k topVal) (fun _ => none) P
  change k + S.size ≤ g
  omega

/-! ### 3b. Fast `base = 4` `HasExQ23DownTo 4` on `16`-Bit `tt16NearPValP6` → Full-`B_2` `268 ≤ C.size` -/

private theorem HasQ23.of_restrict_p6 {n : ℕ} (hn : 2 ≤ n) {f : (Fin (n + 1) → Bool) → Bool}
    (h : ∀ k : Fin (n + 1), ∃ b : Bool, HasQ23 (restrictFn f k b)) :
    HasQ23 f := by
  intro i j hij
  have hex_k : ∃ k : Fin (n + 1), k ≠ i ∧ k ≠ j := by
    have hcard : (Finset.univ \ ({i, j} : Finset (Fin (n + 1)))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hempty
      have hle : (Finset.univ : Finset (Fin (n + 1))).card ≤ ({i, j} : Finset (Fin (n + 1))).card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      have h2 : ({i, j} : Finset (Fin (n + 1))).card ≤ 2 := Finset.card_le_two
      simp at hle; omega
    obtain ⟨k, hk⟩ := hcard
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk
    exact ⟨k, hk⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  obtain ⟨b, hb⟩ := h k
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hkj.symm
  have hij' : i' ≠ j' := fun heq => hij (by rw [← hi', ← hj', heq])
  obtain ⟨p₁, p₂, p₃, ⟨x₁₂, h₁₂⟩, ⟨x₁₃, h₁₃⟩, ⟨x₂₃, h₂₃⟩⟩ := hb i' j' hij'
  have hlift : ∀ (x : Fin n → Bool) (a c : Bool),
      Function.update (Function.update (k.insertNth (α := fun _ => Bool) b x) i a) j c =
        k.insertNth (α := fun _ => Bool) b (Function.update (Function.update x i' a) j' c) := by
    intro x a c; funext t; rw [← hi', ← hj']
    induction t using Fin.succAboveCases k with
    | x => simp [Fin.insertNth_apply_same]
    | p t' =>
        rw [Fin.insertNth_apply_succAbove]
        by_cases htj : t' = j'
        · subst htj; simp
        · have htj_sa : k.succAbove t' ≠ k.succAbove j' := Fin.succAbove_right_injective.ne htj
          rw [Function.update_of_ne htj_sa, Function.update_of_ne htj]
          by_cases hti : t' = i'
          · subst hti; simp
          · have hti_sa : k.succAbove t' ≠ k.succAbove i' := Fin.succAbove_right_injective.ne hti
            rw [Function.update_of_ne hti_sa, Function.update_of_ne hti, Fin.insertNth_apply_succAbove]
  refine ⟨p₁, p₂, p₃, ?_, ?_, ?_⟩
  · exact ⟨k.insertNth (α := fun _ => Bool) b x₁₂, by rw [hlift, hlift]; exact h₁₂⟩
  · exact ⟨k.insertNth (α := fun _ => Bool) b x₁₃, by rw [hlift, hlift]; exact h₁₃⟩
  · exact ⟨k.insertNth (α := fun _ => Bool) b x₂₃, by rw [hlift, hlift]; exact h₂₃⟩

private def has3DistinctNat (a b c d : ℕ) : Bool :=
  (a != b && a != c && b != c) ||
  (a != b && a != d && b != d) ||
  (a != c && a != d && c != d) ||
  (b != c && b != d && c != d)

/-- Fast O(1) bitmask exact cofactor `HasQ23` checker for 4-variable truth tables `f < 65536`. -/
private def hasQ23_4_fast (f : ℕ) : Bool :=
  has3DistinctNat (f &&& 0x1111) ((f >>> 1) &&& 0x1111) ((f >>> 2) &&& 0x1111) ((f >>> 3) &&& 0x1111) &&
  has3DistinctNat (f &&& 0x0505) ((f >>> 1) &&& 0x0505) ((f >>> 4) &&& 0x0505) ((f >>> 5) &&& 0x0505) &&
  has3DistinctNat (f &&& 0x0055) ((f >>> 1) &&& 0x0055) ((f >>> 8) &&& 0x0055) ((f >>> 9) &&& 0x0055) &&
  has3DistinctNat (f &&& 0x0303) ((f >>> 2) &&& 0x0303) ((f >>> 4) &&& 0x0303) ((f >>> 6) &&& 0x0303) &&
  has3DistinctNat (f &&& 0x0033) ((f >>> 2) &&& 0x0033) ((f >>> 8) &&& 0x0033) ((f >>> 10) &&& 0x0033) &&
  has3DistinctNat (f &&& 0x000F) ((f >>> 4) &&& 0x000F) ((f >>> 8) &&& 0x000F) ((f >>> 12) &&& 0x000F)

private theorem hasQ23_4_fast_pair_sound {fn : (Fin 4 → Bool) → Bool} {f : ℕ}
    (hmatch : ∀ k < 16, f.testBit k = fn (encodeNat 4 k))
    (i j : Fin 4) (hij : i.val < j.val) (mask : ℕ)
    (hmask_spec : ∀ k : ℕ, mask.testBit k = true → k < 16 ∧ k.testBit i.val = false ∧ k.testBit j.val = false)
    (h3 : has3DistinctNat ((f >>> 0) &&& mask) ((f >>> 2 ^ i.val) &&& mask)
            ((f >>> 2 ^ j.val) &&& mask) ((f >>> (2 ^ i.val + 2 ^ j.val)) &&& mask) = true) :
    ∃ (p₁ p₂ p₃ : Bool × Bool),
      (∃ x, fn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
            fn (Function.update (Function.update x i p₂.1) j p₂.2)) ∧
      (∃ x, fn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
            fn (Function.update (Function.update x i p₃.1) j p₃.2)) ∧
      (∃ x, fn (Function.update (Function.update x i p₂.1) j p₂.2) ≠
            fn (Function.update (Function.update x i p₃.1) j p₃.2)) := by
  have hcol : ∀ (p q : Bool × Bool),
      ((f >>> ((if p.1 then 2 ^ i.val else 0) + (if p.2 then 2 ^ j.val else 0))) &&& mask) ≠
      ((f >>> ((if q.1 then 2 ^ i.val else 0) + (if q.2 then 2 ^ j.val else 0))) &&& mask) →
      ∃ x : Fin 4 → Bool,
        fn (Function.update (Function.update x i p.1) j p.2) ≠
          fn (Function.update (Function.update x i q.1) j q.2) := by
    intro p q hne
    have hex : ∃ k : ℕ,
        (((f >>> ((if p.1 then 2 ^ i.val else 0) + (if p.2 then 2 ^ j.val else 0))) &&& mask).testBit k) ≠
        (((f >>> ((if q.1 then 2 ^ i.val else 0) + (if q.2 then 2 ^ j.val else 0))) &&& mask).testBit k) := by
      by_contra hall; push Not at hall
      exact hne (Nat.eq_of_testBit_eq hall)
    obtain ⟨k, hk⟩ := hex
    simp only [Nat.testBit_and, Nat.testBit_shiftRight] at hk
    have hmk : mask.testBit k = true := by
      cases h : mask.testBit k
      · simp [h] at hk
      · rfl
    obtain ⟨hk16, hki, hkj⟩ := hmask_spec k hmk
    simp only [hmk, Bool.and_true] at hk
    have hne_ij : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    have hval (a b : Bool) : decodeNat (Function.update (Function.update (encodeNat 4 k) i a) j b) =
        k + (if a then 2 ^ i.val else 0) + (if b then 2 ^ j.val else 0) := by
      have hdk : decodeNat (encodeNat 4 k) = k := decodeNat_encodeNat 4 k hk16
      have hupd1 : ∀ (u : Fin 4 → Bool) (idx : Fin 4) (c : Bool), u idx = false →
          decodeNat (Function.update u idx c) = decodeNat u + (if c then 2 ^ idx.val else 0) := by
        intro u idx c huf
        unfold decodeNat
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        have hsame : ∑ t ∈ Finset.univ.erase idx, (if Function.update u idx c t = true then 2 ^ t.val else 0) =
            ∑ t ∈ Finset.univ.erase idx, (if u t = true then 2 ^ t.val else 0) :=
          Finset.sum_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        rw [hsame, Function.update_self, huf]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; omega
      rw [hupd1 _ j b (by rw [Function.update_of_ne hne_ij.symm]; simpa [encodeNat] using hkj),
          hupd1 _ i a (by simpa [encodeNat] using hki), hdk]
    have hdec_upd : ∀ (a b : Bool),
        Function.update (Function.update (encodeNat 4 k) i a) j b =
          encodeNat 4 (k + (if a then 2 ^ i.val else 0) + (if b then 2 ^ j.val else 0)) := by
      intro a b
      rw [← hval a b, encodeNat_decodeNat_p6]
    refine ⟨encodeNat 4 k, ?_⟩
    rw [hdec_upd p.1 p.2, hdec_upd q.1 q.2]
    have hlt (r : Bool × Bool) :
        k + (if r.1 then 2 ^ i.val else 0) + (if r.2 then 2 ^ j.val else 0) < 16 := by
      rw [← hval r.1 r.2]
      exact decodeNat_lt_p6 _
    rw [← hmatch _ (hlt p), ← hmatch _ (hlt q)]
    have hp_add : (if p.1 then 2 ^ i.val else 0) + (if p.2 then 2 ^ j.val else 0) + k =
        k + (if p.1 then 2 ^ i.val else 0) + (if p.2 then 2 ^ j.val else 0) := by omega
    have hq_add : (if q.1 then 2 ^ i.val else 0) + (if q.2 then 2 ^ j.val else 0) + k =
        k + (if q.1 then 2 ^ i.val else 0) + (if q.2 then 2 ^ j.val else 0) := by omega
    rw [← hp_add, ← hq_add]; exact hk
  unfold has3DistinctNat at h3
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h3
  rcases h3 with (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
  · exact ⟨(false, false), (true, false), (false, true),
      hcol (false, false) (true, false) (by simpa using h1),
      hcol (false, false) (false, true) (by simpa using h2),
      hcol (true, false) (false, true) (by simpa using h3)⟩
  · exact ⟨(false, false), (true, false), (true, true),
      hcol (false, false) (true, false) (by simpa using h1),
      hcol (false, false) (true, true) (by simpa using h2),
      hcol (true, false) (true, true) (by simpa using h3)⟩
  · exact ⟨(false, false), (false, true), (true, true),
      hcol (false, false) (false, true) (by simpa using h1),
      hcol (false, false) (true, true) (by simpa using h2),
      hcol (false, true) (true, true) (by simpa using h3)⟩
  · exact ⟨(true, false), (false, true), (true, true),
      hcol (true, false) (false, true) (by simpa using h1),
      hcol (true, false) (true, true) (by simpa using h2),
      hcol (false, true) (true, true) (by simpa using h3)⟩

private theorem hasQ23_4_fast_sound {fn : (Fin 4 → Bool) → Bool} {f : ℕ}
    (hmatch : ∀ k < 16, f.testBit k = fn (encodeNat 4 k))
    (hfast : hasQ23_4_fast f = true) :
    HasQ23 fn := by
  have hlt_case : ∀ (i j : Fin 4), i.val < j.val →
      ∃ (p₁ p₂ p₃ : Bool × Bool),
        (∃ x, fn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
              fn (Function.update (Function.update x i p₂.1) j p₂.2)) ∧
        (∃ x, fn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
              fn (Function.update (Function.update x i p₃.1) j p₃.2)) ∧
        (∃ x, fn (Function.update (Function.update x i p₂.1) j p₂.2) ≠
              fn (Function.update (Function.update x i p₃.1) j p₃.2)) := by
    unfold hasQ23_4_fast at hfast
    simp only [Bool.and_eq_true] at hfast
    rcases hfast with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
    have hmask_lt : ∀ (m : ℕ), m < 2 ^ 16 → ∀ k, m.testBit k = true → k < 16 := by
      intro m hm k hk
      by_contra hge
      have h0 : m.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0] at hk; cases hk
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hasQ23_4_fast_pair_sound hmatch 0 1 (by decide) 0x1111
        (fun k hk => by
          have hk16 := hmask_lt 0x1111 (by decide) k hk
          have hbits : ∀ t : Fin 16, (0x1111 : ℕ).testBit t.val = true →
              t.val.testBit 0 = false ∧ t.val.testBit 1 = false := by decide
          exact ⟨hk16, hbits ⟨k, hk16⟩ hk⟩)
        (by simpa using h01)
    · exact hasQ23_4_fast_pair_sound hmatch 0 2 (by decide) 0x0505
        (fun k hk => by
          have hk16 := hmask_lt 0x0505 (by decide) k hk
          have hbits : ∀ t : Fin 16, (0x0505 : ℕ).testBit t.val = true →
              t.val.testBit 0 = false ∧ t.val.testBit 2 = false := by decide
          exact ⟨hk16, hbits ⟨k, hk16⟩ hk⟩)
        (by simpa using h02)
    · exact hasQ23_4_fast_pair_sound hmatch 0 3 (by decide) 0x0055
        (fun k hk => by
          have hk16 := hmask_lt 0x0055 (by decide) k hk
          have hbits : ∀ t : Fin 16, (0x0055 : ℕ).testBit t.val = true →
              t.val.testBit 0 = false ∧ t.val.testBit 3 = false := by decide
          exact ⟨hk16, hbits ⟨k, hk16⟩ hk⟩)
        (by simpa using h03)
    · exact hasQ23_4_fast_pair_sound hmatch 1 2 (by decide) 0x0303
        (fun k hk => by
          have hk16 := hmask_lt 0x0303 (by decide) k hk
          have hbits : ∀ t : Fin 16, (0x0303 : ℕ).testBit t.val = true →
              t.val.testBit 1 = false ∧ t.val.testBit 2 = false := by decide
          exact ⟨hk16, hbits ⟨k, hk16⟩ hk⟩)
        (by simpa using h12)
    · exact hasQ23_4_fast_pair_sound hmatch 1 3 (by decide) 0x0033
        (fun k hk => by
          have hk16 := hmask_lt 0x0033 (by decide) k hk
          have hbits : ∀ t : Fin 16, (0x0033 : ℕ).testBit t.val = true →
              t.val.testBit 1 = false ∧ t.val.testBit 3 = false := by decide
          exact ⟨hk16, hbits ⟨k, hk16⟩ hk⟩)
        (by simpa using h13)
    · exact hasQ23_4_fast_pair_sound hmatch 2 3 (by decide) 0x000F
        (fun k hk => by
          have hk16 := hmask_lt 0x000F (by decide) k hk
          have hbits : ∀ t : Fin 16, (0x000F : ℕ).testBit t.val = true →
              t.val.testBit 2 = false ∧ t.val.testBit 3 = false := by decide
          exact ⟨hk16, hbits ⟨k, hk16⟩ hk⟩)
        (by simpa using h23)
  intro i j hij
  by_cases hlt : i.val < j.val
  · exact hlt_case i j hlt
  · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne hij; omega
    obtain ⟨p₁, p₂, p₃, h12, h13, h23⟩ := hlt_case j i hgt
    have hswap : ∀ (x : Fin 4 → Bool) (a b : Bool),
        Function.update (Function.update x i b) j a = Function.update (Function.update x j a) i b :=
      fun x a b => Function.update_comm hij b a x
    refine ⟨(p₁.2, p₁.1), (p₂.2, p₂.1), (p₃.2, p₃.1), ?_, ?_, ?_⟩
    · rcases h12 with ⟨x, hx⟩; exact ⟨x, by rw [hswap, hswap]; exact hx⟩
    · rcases h13 with ⟨x, hx⟩; exact ⟨x, by rw [hswap, hswap]; exact hx⟩
    · rcases h23 with ⟨x, hx⟩; exact ⟨x, by rw [hswap, hswap]; exact hx⟩

private def bitPackLoopP6 (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
      let acc' := if f k then acc ||| (1 <<< k) else acc
      bitPackLoopP6 f k acc'

private def bitPackP6 (f : ℕ → Bool) (n : ℕ) : ℕ :=
  bitPackLoopP6 f n 0

private theorem bitPackLoopP6_testBit (f : ℕ → Bool) :
    ∀ (n acc k : ℕ), (∀ j < n, acc.testBit j = false) →
      (bitPackLoopP6 f n acc).testBit k = if k < n then f k else acc.testBit k
  | 0, acc, k, _ => by simp [bitPackLoopP6]
  | n + 1, acc, k, hacc => by
      unfold bitPackLoopP6
      have hpow : (1 <<< n) = 2 ^ n := by simp [Nat.shiftLeft_eq]
      have hacc' : ∀ j < n, (if f n then acc ||| (1 <<< n) else acc).testBit j = false := by
        intro j hjn
        have h0 := hacc j (by omega)
        cases f n
        · exact h0
        · have hne : n ≠ j := by omega
          simp [Nat.testBit_or, hpow, h0, hne]
      rw [bitPackLoopP6_testBit f n _ k hacc']
      by_cases hkn : k < n
      · have hkn1 : k < n + 1 := by omega
        simp [hkn, hkn1]
      · by_cases hkeq : k = n
        · subst hkeq
          have h1 : k < k + 1 := Nat.lt_succ_self k
          have h0 := hacc k h1
          simp only [hkn, h1, ↓reduceIte]
          cases hfn : f k
          · simp [h0]
          · simp [Nat.testBit_or, hpow]
        · have hkn1 : ¬ (k < n + 1) := by omega
          simp only [hkn, hkn1, ↓reduceIte]
          cases f n
          · rfl
          · have hne : n ≠ k := fun h => hkeq h.symm
            simp [Nat.testBit_or, hpow, hne]

private theorem bitPackP6_testBit (f : ℕ → Bool) (n k : ℕ) :
    (bitPackP6 f n).testBit k = if k < n then f k else false := by
  have h := bitPackLoopP6_testBit f n 0 k (fun _ _ => by simp)
  simpa [bitPackP6] using h

private def insertBitP6 (pos : ℕ) (bit : Bool) (u : ℕ) : ℕ :=
  (u &&& ((1 <<< pos) - 1)) ||| (if bit then 1 <<< pos else 0) ||| ((u >>> pos) <<< (pos + 1))

private theorem testBit_insertBitP6 (pos : ℕ) (bit : Bool) (u j : ℕ) :
    (insertBitP6 pos bit u).testBit j =
      if j < pos then u.testBit j
      else if j = pos then bit
      else u.testBit (j - 1) := by
  unfold insertBitP6
  have h1 : (1 <<< pos) = 2 ^ pos := by simp [Nat.shiftLeft_eq]
  have h2 : (u >>> pos) <<< (pos + 1) = (u >>> pos) * 2 ^ (pos + 1) := by rw [Nat.shiftLeft_eq]
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, h1, Nat.testBit_two_pow_sub_one]
  by_cases hlt : j < pos
  · have hne : pos ≠ j := by omega
    have hgt : ¬ (pos + 1 ≤ j) := by omega
    have hbit2 : (if bit then 2 ^ pos else 0).testBit j = false := by
      cases bit <;> simp [hne]
    have hbit3 : ((u >>> pos) <<< (pos + 1)).testBit j = false := by
      rw [Nat.testBit_shiftLeft]; simp [hgt]
    simp [hlt, hbit2, hbit3]
  · by_cases heq : j = pos
    · subst heq
      have hgt : ¬ (j + 1 ≤ j) := by omega
      have hbit3 : ((u >>> j) <<< (j + 1)).testBit j = false := by
        rw [Nat.testBit_shiftLeft]; simp [hgt]
      cases bit <;> simp [hbit3]
    · have hge : pos + 1 ≤ j := by omega
      have hne : pos ≠ j := by omega
      have hbit2 : (if bit then 2 ^ pos else 0).testBit j = false := by
        cases bit <;> simp [hne]
      have hbit3 : ((u >>> pos) <<< (pos + 1)).testBit j = u.testBit (j - 1) := by
        rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        simp only [hge, decide_true, Bool.true_and]
        congr 1; omega
      simp [hlt, heq, hbit2, hbit3]

private theorem insertBitP6_lt {n pos : ℕ} (hpos : pos ≤ n) (bit : Bool) {u : ℕ} (hu : u < 2 ^ n) :
    insertBitP6 pos bit u < 2 ^ (n + 1) := by
  have h1 : u &&& ((1 <<< pos) - 1) < 2 ^ pos := by
    have hpow : (1 <<< pos) = 2 ^ pos := by simp [Nat.shiftLeft_eq]
    rw [hpow]
    exact lt_of_le_of_lt (Nat.and_le_right) (Nat.sub_lt (Nat.two_pow_pos pos) (by decide))
  have hlow : (u &&& ((1 <<< pos) - 1)) ||| (if bit then 1 <<< pos else 0) < 2 ^ (pos + 1) := by
    have hpow : (1 <<< pos) = 2 ^ pos := by simp [Nat.shiftLeft_eq]
    rw [hpow] at h1 ⊢
    refine Nat.or_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.le_succ pos))) ?_
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.two_pow_pos _
    · simp only [↓reduceIte]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self pos)
  have hhi : (u >>> pos) <<< (pos + 1) < 2 ^ (n + 1) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hdiv : u / 2 ^ pos < 2 ^ (n - pos) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos pos), ← pow_add, Nat.sub_add_cancel hpos]; exact hu
    have hmul : u / 2 ^ pos * 2 ^ (pos + 1) < 2 ^ (n - pos) * 2 ^ (pos + 1) :=
      Nat.mul_lt_mul_of_pos_right hdiv (Nat.two_pow_pos _)
    rw [← pow_add] at hmul
    have hexp : n - pos + (pos + 1) = n + 1 := by omega
    rwa [hexp] at hmul
  exact Nat.or_lt_two_pow (lt_of_lt_of_le hlow (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hpos))) hhi

private theorem encodeNat_insertBitP6 {n : ℕ} (i : Fin (n + 1)) (bit : Bool) (u : ℕ) :
    encodeNat (n + 1) (insertBitP6 i.val bit u) = i.insertNth (α := fun _ => Bool) bit (encodeNat n u) := by
  funext j
  induction j using Fin.succAboveCases i with
  | x =>
      rw [Fin.insertNth_apply_same (α := fun _ => Bool)]
      unfold encodeNat; rw [testBit_insertBitP6]; simp
  | p k =>
      rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
      unfold encodeNat; rw [testBit_insertBitP6]
      unfold Fin.succAbove
      by_cases hlt : k.castSucc < i
      · have hval : k.val < i.val := hlt
        simp [hlt, hval]
      · have hval : ¬ (k.val + 1 < i.val) := by
          have : i.val ≤ k.val := Nat.le_of_not_lt hlt; omega
        have hne : k.val + 1 ≠ i.val := by
          have : i.val ≤ k.val := Nat.le_of_not_lt hlt; omega
        simp [hlt, hval, hne]

private def restrictTTP6 (n : ℕ) (tt : ℕ) (i : ℕ) (bit : Bool) : ℕ :=
  bitPackP6 (fun u => tt.testBit (insertBitP6 i bit u)) (1 <<< (n - 1))

private theorem restrictTTP6_match {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} {tt : ℕ}
    (hmatch : ∀ idx < 2 ^ (n + 1), tt.testBit idx = f (encodeNat (n + 1) idx))
    (i : Fin (n + 1)) (bit : Bool) :
    ∀ idx < 2 ^ n, (restrictTTP6 (n + 1) tt i.val bit).testBit idx =
      restrictFn f i bit (encodeNat n idx) := by
  intro idx hidx
  unfold restrictTTP6
  rw [bitPackP6_testBit]
  have hpow : (1 <<< (n + 1 - 1)) = 2 ^ n := by simp [Nat.shiftLeft_eq]
  rw [hpow]; simp only [hidx, ↓reduceIte]
  rw [hmatch _ (insertBitP6_lt (by omega) bit hidx), encodeNat_insertBitP6]; rfl

-- Pack the selected cofactor by moving blocks of 1, 2, 4 and 8 bits.
private def compressTTP6 (shift mask word : ℕ) : ℕ :=
  (word ||| (word >>> shift)) &&& mask

private def restrictTT5P6 (tt i : ℕ) (bit : Bool) : ℕ :=
  let word := if bit then tt >>> (1 <<< i) else tt
  let word := match i with
    | 0 => compressTTP6 1 0x33333333 (word &&& 0x55555555)
    | 1 => word &&& 0x33333333
    | _ => word
  let word := if i ≤ 1 then compressTTP6 2 0x0f0f0f0f word else if i = 2 then word &&& 0x0f0f0f0f else word
  let word := if i ≤ 2 then compressTTP6 4 0x00ff00ff word else if i = 3 then word &&& 0x00ff00ff else word
  if i ≤ 3 then compressTTP6 8 0xffff word else word &&& 0xffff

private theorem restrictTT5P6_testBit (tt : ℕ) (i : Fin 5) (bit : Bool) (j : Fin 16) :
    (restrictTT5P6 tt i.val bit).testBit j.val = tt.testBit (insertBitP6 i.val bit j.val) := by
  fin_cases i <;> fin_cases j <;> cases bit <;>
    simp (config := { decide := true }) [restrictTT5P6, compressTTP6, Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_shiftRight, insertBitP6] <;>
    simp (config := {ground := true}) [Nat.testBit_eq_decide_div_mod_eq]

private def win5TTP6 (tt : ℕ) : Bool :=
  (List.range 5).all fun i =>
    hasQ23_4_fast (restrictTT5P6 tt i false) || hasQ23_4_fast (restrictTT5P6 tt i true)

private def win6TTP6 (tt : ℕ) : Bool :=
  (List.range 6).all fun i =>
    win5TTP6 (restrictTTP6 6 tt i false) || win5TTP6 (restrictTTP6 6 tt i true)

private theorem win5TTP6_sound (f : (Fin 5 → Bool) → Bool) (tt : ℕ)
    (hmatch : ∀ idx < 2 ^ 5, tt.testBit idx = f (encodeNat 5 idx))
    (hwin : win5TTP6 tt = true) :
    HasExQ23DownTo 4 f := by
  have hmatch' (i : Fin 5) (b : Bool) (idx : ℕ) (hidx : idx < 2 ^ 4) :
      (restrictTT5P6 tt i.val b).testBit idx = restrictFn f i b (encodeNat 4 idx) := by
    calc
      _ = tt.testBit (insertBitP6 i.val b idx) :=
        restrictTT5P6_testBit tt i b ⟨idx, hidx⟩
      _ = _ := hmatch _ (insertBitP6_lt (by omega) b hidx)
      _ = _ := congrArg f (encodeNat_insertBitP6 i b idx)
  have hall : ∀ i : Fin 5, ∃ b : Bool, HasExQ23DownTo 4 (restrictFn f i b) := by
    intro i
    have hi := List.all_eq_true.mp hwin i.val (List.mem_range.mpr i.isLt)
    rcases Bool.or_eq_true_iff.mp hi with h0 | h1
    · exact ⟨false, .base (hasQ23_4_fast_sound (hmatch' i false) h0)⟩
    · exact ⟨true, .base (hasQ23_4_fast_sound (hmatch' i true) h1)⟩
  choose choice hchoice using hall
  exact .step choice (by decide)
    (HasQ23.of_restrict_p6 (by decide) fun i => ⟨choice i, (hchoice i).hasQ23⟩) hchoice

private theorem win6TTP6_sound (f : (Fin 6 → Bool) → Bool) (tt : ℕ)
    (hmatch : ∀ idx < 2 ^ 6, tt.testBit idx = f (encodeNat 6 idx))
    (hwin : win6TTP6 tt = true) :
    HasExQ23DownTo 4 f := by
  have hall : ∀ i : Fin 6, ∃ b : Bool, HasExQ23DownTo 4 (restrictFn f i b) := by
    intro i
    have hi := List.all_eq_true.mp hwin i.val (List.mem_range.mpr i.isLt)
    rcases Bool.or_eq_true_iff.mp hi with h0 | h1
    · exact ⟨false, win5TTP6_sound _ _ (restrictTTP6_match hmatch i false) h0⟩
    · exact ⟨true, win5TTP6_sound _ _ (restrictTTP6_match hmatch i true) h1⟩
  choose choice hchoice using hall
  exact .step choice (by decide)
    (HasQ23.of_restrict_p6 (by decide) fun i => ⟨choice i, (hchoice i).hasQ23⟩) hchoice

private def assignNatListP6 : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, acc => acc
  | a :: rest, idx, pos, acc =>
      let bit := idx.testBit pos
      let acc' := if bit then acc ||| (1 <<< a) else acc &&& (((1 <<< 16) - 1) ^^^ (1 <<< a))
      assignNatListP6 rest idx (pos + 1) acc'

-- Each leaf contains one 256-bit block of the packed table.
private inductive BitTreeP6
  | leaf (word : ℕ)
  | node (left right : BitTreeP6)

private def buildBitTreeP6 : ℕ → ℕ → BitTreeP6
  | 0, x => .leaf x
  | d + 1, x =>
      let width := 256 <<< d
      .node (buildBitTreeP6 d (x % 2 ^ width)) (buildBitTreeP6 d (x >>> width))

private def bitTreeTestBit : BitTreeP6 → ℕ → ℕ → Bool
  | .leaf word, _, i => word.testBit i
  | .node left right, d, i =>
      let width := 256 <<< (d - 1)
      if i < width then bitTreeTestBit left (d - 1) i
      else bitTreeTestBit right (d - 1) (i - width)

private theorem bitTreeTestBit_buildBitTreeP6 (d x i : ℕ) :
    bitTreeTestBit (buildBitTreeP6 d x) d i = x.testBit i := by
  induction d generalizing x i with
  | zero => rfl
  | succ d ih =>
      simp only [buildBitTreeP6, bitTreeTestBit, Nat.add_sub_cancel]
      split_ifs with hi
      · rw [ih, Nat.testBit_mod_two_pow]
        simp [hi]
      · rw [ih, Nat.testBit_shiftRight, Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

private def tt16TreeP6 : BitTreeP6 := buildBitTreeP6 8 tt16NearPValP6

private theorem tt16TreeP6_testBit (i : ℕ) :
    bitTreeTestBit tt16TreeP6 8 i = tt16NearPValP6.testBit i :=
  bitTreeTestBit_buildBitTreeP6 8 tt16NearPValP6 i

private def extractTTP6 (S : List ℕ) (base : ℕ) : ℕ :=
  bitPackP6 (fun idx => bitTreeTestBit tt16TreeP6 8 (assignNatListP6 S idx 0 base)) (1 <<< S.length)

private def assignListP6 : ∀ (S : List ℕ), (Fin S.length → Bool) → (Fin 16 → Bool) → (Fin 16 → Bool)
  | [], _, baseFn => baseFn
  | a :: rest, vals, baseFn =>
      let base' := if h : a < 16 then Function.update baseFn ⟨a, h⟩ (vals 0) else baseFn
      assignListP6 rest (fun j => vals j.succ) base'

private theorem assignListP6_eq_of_eq {S₁ S₂ : List ℕ} (hS : S₁ = S₂)
    (v₁ : Fin S₁.length → Bool) (v₂ : Fin S₂.length → Bool)
    (hv : ∀ (i : ℕ) (h1 : i < S₁.length) (h2 : i < S₂.length), v₁ ⟨i, h1⟩ = v₂ ⟨i, h2⟩)
    (baseFn : Fin 16 → Bool) :
    assignListP6 S₁ v₁ baseFn = assignListP6 S₂ v₂ baseFn := by
  subst hS
  have heqv : v₁ = v₂ := funext fun j => hv j.val j.isLt j.isLt
  rw [heqv]

private theorem assignListP6_update_of_not_mem : ∀ (S : List ℕ) (vals : Fin S.length → Bool)
    (baseFn : Fin 16 → Bool) (a : ℕ) (ha : a < 16) (b : Bool),
    a ∉ S →
    assignListP6 S vals (Function.update baseFn ⟨a, ha⟩ b) =
      Function.update (assignListP6 S vals baseFn) ⟨a, ha⟩ b
  | [], _, _, _, _, _, _ => rfl
  | c :: rest, vals, baseFn, a, ha, b, hnot => by
      have hac : a ≠ c := fun h => hnot (h ▸ List.mem_cons_self ..)
      have ha_rest : a ∉ rest := fun h => hnot (List.mem_cons_of_mem c h)
      unfold assignListP6; dsimp only
      split_ifs with hc
      · have hne : (⟨a, ha⟩ : Fin 16) ≠ ⟨c, hc⟩ := fun h => hac (congrArg Fin.val h)
        rw [Function.update_comm hne]
        exact assignListP6_update_of_not_mem rest _ _ a ha b ha_rest
      · exact assignListP6_update_of_not_mem rest _ _ a ha b ha_rest

private theorem assignNatListP6_lt : ∀ (S : List ℕ) (idx pos acc : ℕ),
    (∀ a ∈ S, a < 16) → acc < 65536 → assignNatListP6 S idx pos acc < 65536
  | [], _, _, acc, _, hacc => hacc
  | a :: rest, idx, pos, acc, hlt, hacc => by
      have ha : a < 16 := hlt a (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, c < 16 := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      unfold assignNatListP6; dsimp only
      refine assignNatListP6_lt rest idx (pos + 1) _ hrest ?_
      split_ifs
      · change acc ||| (1 <<< a) < 2 ^ 16
        refine Nat.or_lt_two_pow hacc ?_
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) ha
      · exact lt_of_le_of_lt Nat.and_le_left hacc

private theorem assignNatListP6_encodeNat : ∀ (S : List ℕ) (idx pos acc : ℕ),
    (∀ a ∈ S, a < 16) → acc < 65536 →
    encodeNat 16 (assignNatListP6 S idx pos acc) =
      assignListP6 S (fun j => idx.testBit (pos + j.val)) (encodeNat 16 acc)
  | [], _, _, acc, _, _ => rfl
  | a :: rest, idx, pos, acc, hlt, hacc => by
      have ha : a < 16 := hlt a (List.mem_cons_self ..)
      have hrest : ∀ c ∈ rest, c < 16 := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      unfold assignNatListP6 assignListP6; dsimp only
      simp only [ha, ↓reduceDIte, Fin.val_zero, add_zero]
      have hacc'_lt : (if idx.testBit pos = true then acc ||| (1 <<< a)
          else acc &&& (((1 <<< 16) - 1) ^^^ (1 <<< a))) < 65536 := by
        split_ifs
        · change acc ||| (1 <<< a) < 2 ^ 16
          refine Nat.or_lt_two_pow hacc ?_
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) ha
        · exact lt_of_le_of_lt Nat.and_le_left hacc
      have hupd : encodeNat 16 (if idx.testBit pos = true then acc ||| (1 <<< a)
          else acc &&& (((1 <<< 16) - 1) ^^^ (1 <<< a))) =
          Function.update (encodeNat 16 acc) ⟨a, ha⟩ (idx.testBit pos) := by
        funext j
        have hpow : (1 <<< a) = 2 ^ a := by simp [Nat.shiftLeft_eq]
        have hpow16 : (1 <<< 16) = 2 ^ 16 := by decide
        by_cases hja : j = ⟨a, ha⟩
        · subst hja
          cases hbit : idx.testBit pos
          · simp [encodeNat, Nat.testBit_and, Nat.testBit_xor, hpow, hpow16,
              show (65535 : ℕ).testBit a = true from by rw [show (65535 : ℕ) = 2 ^ 16 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [ha]]
          · simp [encodeNat, Nat.testBit_or, hpow]
        · have hne : a ≠ j.val := fun h => hja (Fin.ext h.symm)
          rw [Function.update_of_ne hja]
          cases hbit : idx.testBit pos
          · simp [encodeNat, Nat.testBit_and, Nat.testBit_xor, hpow, hpow16,
              show (65535 : ℕ).testBit j.val = true from by rw [show (65535 : ℕ) = 2 ^ 16 - 1 by decide, Nat.testBit_two_pow_sub_one]; simp [j.isLt], hne]
          · simp [encodeNat, Nat.testBit_or, hpow, hne]
      rw [assignNatListP6_encodeNat rest idx (pos + 1) _ hrest hacc'_lt, hupd]
      refine assignListP6_eq_of_eq rfl _ _ (fun i h1 h2 => ?_) _
      simp only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 i]

private def subFn16SizedP6 {m : ℕ} (S : List ℕ) (hlen : S.length = m) (baseFn : Fin 16 → Bool) :
    (Fin m → Bool) → Bool :=
  fun y => isValidSecpXNat (baseNat17P6 + decodeNat (assignListP6 S (y ∘ Fin.cast hlen) baseFn))

private theorem extractTTP6_match {m : ℕ} (S : List ℕ) (hlen : S.length = m)
    (hlt : ∀ a ∈ S, a < 16) (base : ℕ) (hbase : base < 65536) :
    ∀ idx < 2 ^ m, (extractTTP6 S base).testBit idx =
      subFn16SizedP6 S hlen (encodeNat 16 base) (encodeNat m idx) := by
  intro idx hidx
  let value := assignNatListP6 S idx 0 base
  have hvalue : value < 65536 := assignNatListP6_lt S idx 0 base hlt hbase
  have hindex : idx < (1 <<< S.length) := by simpa [hlen, Nat.shiftLeft_eq] using hidx
  have hpack : (extractTTP6 S base).testBit idx = bitTreeTestBit tt16TreeP6 8 value := by
    unfold extractTTP6
    rw [bitPackP6_testBit, ite_eq_left hindex]
  have hbits : bitTreeTestBit tt16TreeP6 8 value = tt16NearPValP6.testBit value :=
    tt16TreeP6_testBit value
  have henc := assignNatListP6_encodeNat S idx 0 base hlt hbase
  have hvals : (fun j : Fin S.length => idx.testBit (0 + j.val)) = encodeNat m idx ∘ Fin.cast hlen := by
    funext j
    simp [encodeNat]
  rw [hvals] at henc
  have hdec := (decodeNat_encodeNat 16 value hvalue).symm.trans (congrArg decodeNat henc)
  exact hpack.trans (hbits.trans ((tt16NearPValP6_testBit_eq value hvalue).trans
    (congrArg (fun t => isValidSecpXNat (baseNat17P6 + t)) hdec)))

private theorem assignListP6_eraseIdx : ∀ {m : ℕ} (S : List ℕ) (hlen : S.length = m + 1),
    S.Nodup → ∀ (hlt : ∀ a ∈ S, a < 16) (baseFn : Fin 16 → Bool)
    (i : Fin (m + 1)) (b : Bool) (y : Fin m → Bool),
    assignListP6 S ((i.insertNth b y) ∘ Fin.cast hlen) baseFn =
      assignListP6 (S.eraseIdx i.val)
        (y ∘ Fin.cast (by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega))
        (Function.update baseFn ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ b)
  | _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | m, a :: rest, hlen, hnodup, hlt, baseFn, i, b, y => by
      have ha_not : a ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have ha_lt : a < 16 := hlt a (List.mem_cons_self ..)
      have hrest_lt : ∀ c ∈ rest, c < 16 := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, List.getElem_cons_zero]
          conv_lhs => unfold assignListP6
          dsimp only; simp only [ha_lt, ↓reduceDIte]
          have h0 : ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) 0 = b := by
            change ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y) 0 = b
            exact Fin.insertNth_apply_same (α := fun _ => Bool) (0 : Fin (m + 1)) b y
          have hsucc : (fun j : Fin rest.length => ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) j.succ) =
              y ∘ Fin.cast (by simp at hlen; omega) := by
            funext j
            change ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y)
              ((0 : Fin (m + 1)).succAbove (Fin.cast (by simp at hlen; omega) j)) = _
            rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool)]; rfl
          rw [h0, hsucc]
          rfl
      | succ i' =>
          cases m with
          | zero => exact Fin.elim0 i'
          | succ m' =>
              have hlen_rest : rest.length = m' + 1 := by simp at hlen; omega
              simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.getElem_cons_succ]
              unfold assignListP6; dsimp only; simp only [ha_lt, ↓reduceDIte]
              have h0 : (i'.succ.insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) 0 = y 0 := by
                change (i'.succ.insertNth (α := fun _ => Bool) b y) 0 = y 0
                have hzero : (0 : Fin (m' + 2)) = i'.succ.succAbove 0 := by simp [Fin.succAbove]
                rw [hzero, Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
              have hsucc : (fun j : Fin rest.length => (i'.succ.insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) j.succ) =
                  (i'.insertNth (α := fun _ => Bool) b (fun t => y t.succ)) ∘ Fin.cast hlen_rest := by
                funext j
                change (i'.succ.insertNth (α := fun _ => Bool) b y) (Fin.cast hlen_rest j).succ =
                  (i'.insertNth (α := fun _ => Bool) b (fun t => y t.succ)) (Fin.cast hlen_rest j)
                generalize Fin.cast hlen_rest j = k
                induction k using Fin.succAboveCases i' with
                | x =>
                    rw [Fin.insertNth_apply_same (α := fun _ => Bool),
                      Fin.insertNth_apply_same (α := fun _ => Bool)]
                | p t =>
                    rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
                    have hsa : (i'.succAbove t).succ = i'.succ.succAbove t.succ := by
                      unfold Fin.succAbove; by_cases h : t.castSucc < i' <;> simp [h]
                    rw [hsa, Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
              rw [h0, hsucc]
              have ha_ne : (⟨a, ha_lt⟩ : Fin 16) ≠
                  ⟨rest[i'.val]'(by omega), hrest_lt _ (List.getElem_mem _)⟩ :=
                fun h => ha_not (by
                  have heq : a = rest[i'.val]'(by omega) := congrArg Fin.val h
                  rw [heq]
                  exact List.getElem_mem _)
              have hrec := assignListP6_eraseIdx rest hlen_rest hrest_nd hrest_lt
                (Function.update baseFn ⟨a, ha_lt⟩ (y 0)) i' b (fun t => y t.succ)
              rw [Function.update_comm ha_ne] at hrec
              exact hrec

private theorem subFn16SizedP6_restrict {m : ℕ} (S : List ℕ) (hlen : S.length = m + 1)
    (hnodup : S.Nodup) (hlt : ∀ a ∈ S, a < 16) (baseFn : Fin 16 → Bool)
    (i : Fin (m + 1)) (b : Bool) :
    restrictFn (subFn16SizedP6 S hlen baseFn) i b =
      subFn16SizedP6 (S.eraseIdx i.val)
        (by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega)
        (Function.update baseFn ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ b) := by
  funext y; unfold restrictFn subFn16SizedP6
  rw [assignListP6_eraseIdx S hlen hnodup hlt baseFn i b y]

private theorem encodeNat16_update (n : ℕ) (k : ℕ) (hk : k < 16) :
    Function.update (encodeNat 16 n) ⟨k, hk⟩ (n.testBit k) = encodeNat 16 n ∧
    Function.update (encodeNat 16 n) ⟨k, hk⟩ (!(n.testBit k)) = encodeNat 16 (n ^^^ (1 <<< k)) := by
  constructor
  · funext j
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp [encodeNat]
    · simp [Function.update_of_ne hjk]
  · funext j
    have hpow : (1 <<< k) = 2 ^ k := by simp [Nat.shiftLeft_eq]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp [encodeNat, Nat.testBit_xor, hpow]
    · have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
      simp [Function.update_of_ne hjk, encodeNat, Nat.testBit_xor, hpow, hne]

private def insertSortedP6 (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: rest =>
      if x < a then x :: a :: rest
      else if x == a then a :: rest
      else a :: insertSortedP6 x rest

private theorem insertSortedP6_eraseIdx : ∀ (U : List ℕ), U.Pairwise (· < ·) →
    ∀ (i : ℕ) (hi : i < U.length), insertSortedP6 (U[i]'hi) (U.eraseIdx i) = U
  | [], _, i, hi => by simp at hi
  | a :: rest, hpw, i, hi => by
      have ha_lt : ∀ b ∈ rest, a < b := (List.pairwise_cons.mp hpw).1
      have hpw_rest : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      cases i with
      | zero =>
          simp only [List.getElem_cons_zero, List.eraseIdx_zero]
          cases rest with
          | nil => rfl
          | cons b rest' =>
              have hab : a < b := ha_lt b (List.mem_cons_self ..)
              simp [insertSortedP6, hab]
      | succ i' =>
          simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
          have hmem : rest[i']'(by simp at hi; omega) ∈ rest := List.getElem_mem _
          have hab : a < rest[i']'(by simp at hi; omega) := ha_lt _ hmem
          have hnot_lt : ¬ (rest[i']'(by simp at hi; omega) < a) := by omega
          have hne : (rest[i']'(by simp at hi; omega) == a) = false := beq_false_of_ne (by omega)
          unfold insertSortedP6
          simp only [hnot_lt, hne, Bool.false_eq_true, ↓reduceIte]
          rw [insertSortedP6_eraseIdx rest hpw_rest i' (by simp at hi; omega)]

private def allIncListsAuxP6 : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | rem + 1, k + 1, start =>
      (allIncListsAuxP6 rem k (start + 1)).map (start :: ·) ++
        allIncListsAuxP6 rem (k + 1) (start + 1)

private theorem mem_allIncListsAuxP6 : ∀ (rem k start : ℕ) (S : List ℕ),
    S.length = k → S.Pairwise (· < ·) →
    (∀ a ∈ S, start ≤ a ∧ a < start + rem) →
    S ∈ allIncListsAuxP6 rem k start
  | _, 0, _, S, hlen, _, _ => by
      cases S with | nil => simp [allIncListsAuxP6] | cons _ _ => simp at hlen
  | 0, k + 1, start, S, hlen, _, hrange => by
      cases S with | nil => simp at hlen | cons a _ => have := hrange a (List.mem_cons_self ..); omega
  | rem + 1, k + 1, start, S, hlen, hpw, hrange => by
      cases S with
      | nil => simp at hlen
      | cons a rest =>
          unfold allIncListsAuxP6
          simp only [List.mem_append, List.mem_map]
          have ha_range := hrange a (List.mem_cons_self ..)
          by_cases heq : a = start
          · left; subst heq
            refine ⟨rest, mem_allIncListsAuxP6 rem k (a + 1) rest
              (by simp at hlen; omega) (List.pairwise_cons.mp hpw).2 fun b hb => ?_, rfl⟩
            have hab := (List.pairwise_cons.mp hpw).1 b hb
            have hbr := hrange b (List.mem_cons_of_mem _ hb)
            omega
          · right
            refine mem_allIncListsAuxP6 rem (k + 1) (start + 1) (a :: rest) hlen hpw fun b hb => ?_
            have hbr := hrange b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · omega
            · have hab := (List.pairwise_cons.mp hpw).1 b hb'; omega

private def checkPred5P6 (S : List ℕ) : Bool :=
  win5TTP6 (extractTTP6 S 4) || bad5ListP6.contains S

private def checkAll5P6 : Bool :=
  (allIncListsAuxP6 16 5 0).all checkPred5P6

private theorem checkAll5P6_01 : (allIncListsAuxP6 14 3 2).all (fun T => checkPred5P6 (0 :: 1 :: T)) = true := by decide +kernel
private theorem checkAll5P6_02 : (allIncListsAuxP6 13 3 3).all (fun T => checkPred5P6 (0 :: 2 :: T)) = true := by decide +kernel
private theorem checkAll5P6_03 : (allIncListsAuxP6 12 3 4).all (fun T => checkPred5P6 (0 :: 3 :: T)) = true := by decide +kernel
private theorem checkAll5P6_04 : (allIncListsAuxP6 12 4 4).all (fun T => checkPred5P6 (0 :: T)) = true := by decide +kernel
private theorem checkAll5P6_12 : (allIncListsAuxP6 13 3 3).all (fun T => checkPred5P6 (1 :: 2 :: T)) = true := by decide +kernel
private theorem checkAll5P6_13 : (allIncListsAuxP6 12 3 4).all (fun T => checkPred5P6 (1 :: 3 :: T)) = true := by decide +kernel
private theorem checkAll5P6_14 : (allIncListsAuxP6 12 4 4).all (fun T => checkPred5P6 (1 :: T)) = true := by decide +kernel
private theorem checkAll5P6_23 : (allIncListsAuxP6 12 3 4).all (fun T => checkPred5P6 (2 :: 3 :: T)) = true := by decide +kernel
private theorem checkAll5P6_24 : (allIncListsAuxP6 12 4 4).all (fun T => checkPred5P6 (2 :: T)) = true := by decide +kernel
private theorem checkAll5P6_34 : (allIncListsAuxP6 12 4 4).all (fun T => checkPred5P6 (3 :: T)) = true := by decide +kernel
private theorem checkAll5P6_4  : (allIncListsAuxP6 11 4 5).all (fun T => checkPred5P6 (4 :: T)) = true := by decide +kernel
private theorem checkAll5P6_5  : (allIncListsAuxP6 11 5 5).all checkPred5P6 = true := by decide +kernel

private theorem checkAll5P6_ok : checkAll5P6 = true := by
  have h16 : allIncListsAuxP6 16 5 0 =
      (allIncListsAuxP6 15 4 1).map (0 :: ·) ++ allIncListsAuxP6 15 5 1 := rfl
  have h15_4 : allIncListsAuxP6 15 4 1 =
      (allIncListsAuxP6 14 3 2).map (1 :: ·) ++
      ((allIncListsAuxP6 13 3 3).map (2 :: ·) ++
      ((allIncListsAuxP6 12 3 4).map (3 :: ·) ++ allIncListsAuxP6 12 4 4)) := rfl
  have h15_5 : allIncListsAuxP6 15 5 1 =
      (allIncListsAuxP6 14 4 2).map (1 :: ·) ++
      ((allIncListsAuxP6 13 4 3).map (2 :: ·) ++
      ((allIncListsAuxP6 12 4 4).map (3 :: ·) ++
      ((allIncListsAuxP6 11 4 5).map (4 :: ·) ++ allIncListsAuxP6 11 5 5))) := rfl
  have h14_4 : allIncListsAuxP6 14 4 2 =
      (allIncListsAuxP6 13 3 3).map (2 :: ·) ++
      ((allIncListsAuxP6 12 3 4).map (3 :: ·) ++ allIncListsAuxP6 12 4 4) := rfl
  have h13_4 : allIncListsAuxP6 13 4 3 =
      (allIncListsAuxP6 12 3 4).map (3 :: ·) ++ allIncListsAuxP6 12 4 4 := rfl
  unfold checkAll5P6
  rw [h16, h15_4, h15_5, h14_4, h13_4]
  simp only [List.map_append, List.map_map, List.all_append, List.all_map, Function.comp_def, Bool.and_eq_true]
  exact ⟨⟨checkAll5P6_01, checkAll5P6_02, checkAll5P6_03, checkAll5P6_04⟩,
    ⟨checkAll5P6_12, checkAll5P6_13, checkAll5P6_14⟩,
    ⟨checkAll5P6_23, checkAll5P6_24⟩,
    checkAll5P6_34, checkAll5P6_4, checkAll5P6_5⟩

private def checkBad5To6P6 : Bool :=
  bad5ListP6.all fun S =>
    (List.range 16).all fun k =>
      S.contains k || bad6ListP6.contains (insertSortedP6 k S) ||
        win5TTP6 (extractTTP6 S (4 ^^^ (1 <<< k)))

private def checkBad6OppP6 : Bool :=
  bad6ListP6.all fun U =>
    (List.range 16).all fun k =>
      U.contains k || win6TTP6 (extractTTP6 U (4 ^^^ (1 <<< k)))

private theorem checkBad5To6P6_ok : checkBad5To6P6 = true := by decide +kernel
private theorem checkBad6OppP6_ok : checkBad6OppP6 = true := by decide +kernel

private theorem secp256k1_level5_base4_p6 (S : List ℕ) (hlen : S.length = 5)
    (hpw : S.Pairwise (· < ·)) (hlt : ∀ a ∈ S, a < 16) (hnot : S ∉ bad5ListP6) :
    HasExQ23DownTo 4 (subFn16SizedP6 S hlen (encodeNat 16 4)) := by
  have hmem : S ∈ allIncListsAuxP6 16 5 0 :=
    mem_allIncListsAuxP6 16 5 0 S hlen hpw fun a ha => ⟨Nat.zero_le _, by have := hlt a ha; omega⟩
  have hchk := List.all_eq_true.mp checkAll5P6_ok S hmem
  unfold checkPred5P6 at hchk
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
  rcases hchk with hwin | hbad
  · exact win5TTP6_sound _ _ (extractTTP6_match S hlen hlt 4 (by decide)) hwin
  · exact absurd hbad hnot

private theorem secp256k1_level6_base4_p6 (U : List ℕ) (hlen : U.length = 6)
    (hpw : U.Pairwise (· < ·)) (hlt : ∀ a ∈ U, a < 16) (hnot : U ∉ bad6ListP6) :
    HasExQ23DownTo 4 (subFn16SizedP6 U hlen (encodeNat 16 4)) := by
  have hnd : U.Nodup := hpw.imp ne_of_lt
  let choice : Fin 6 → Bool := fun i =>
    let k := U[i.val]'(by omega)
    if bad5ListP6.contains (U.eraseIdx i.val) then !((4 : ℕ).testBit k) else (4 : ℕ).testBit k
  have hrec : ∀ i : Fin 6, HasExQ23DownTo 4 (restrictFn (subFn16SizedP6 U hlen (encodeNat 16 4)) i (choice i)) := by
    intro i
    let S := U.eraseIdx i.val
    have hS_len : S.length = 5 := by simp [S, List.length_eraseIdx_of_lt (by omega : i.val < U.length), hlen]
    have hS_pw : S.Pairwise (· < ·) := hpw.sublist (List.eraseIdx_sublist U i.val)
    have hS_lt : ∀ a ∈ S, a < 16 := fun a ha => hlt a ((List.eraseIdx_sublist U i.val).subset ha)
    let k := U[i.val]'(by omega)
    have hk_lt : k < 16 := hlt k (List.getElem_mem _)
    have hk_not : k ∉ S := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjeq⟩
      rw [List.getElem_eraseIdx] at hjeq
      split_ifs at hjeq with hji
      · have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
    dsimp only [choice]
    by_cases hSbad : S ∈ bad5ListP6
    · have hcont : bad5ListP6.contains S = true := List.contains_iff_mem.mpr hSbad
      simp only [show U.eraseIdx i.val = S from rfl, hcont, ↓reduceIte]
      rw [subFn16SizedP6_restrict U hlen hnd hlt (encodeNat 16 4) i (!((4 : ℕ).testBit k))]
      rw [(encodeNat16_update 4 k hk_lt).2]
      have hchk1 := List.all_eq_true.mp checkBad5To6P6_ok S hSbad
      have hchk2 := List.all_eq_true.mp hchk1 k (List.mem_range.mpr hk_lt)
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk2
      have hins : insertSortedP6 k S = U := insertSortedP6_eraseIdx U hpw i.val (by omega)
      rcases hchk2 with (hmem_k | hmem_U) | hwin
      · exact absurd hmem_k hk_not
      · rw [hins] at hmem_U; exact absurd hmem_U hnot
      · have h4xor : 4 ^^^ (1 <<< k) < 65536 := by
          change 4 ^^^ (1 <<< k) < 2 ^ 16
          refine Nat.xor_lt_two_pow (n := 16) (by decide) ?_
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) hk_lt
        exact win5TTP6_sound _ _ (extractTTP6_match S hS_len hS_lt _ h4xor) hwin
    · have hcont : bad5ListP6.contains S = false := by
        cases h : bad5ListP6.contains S
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hSbad
      simp only [show U.eraseIdx i.val = S from rfl, hcont, Bool.false_eq_true, ↓reduceIte]
      rw [subFn16SizedP6_restrict U hlen hnd hlt (encodeNat 16 4) i ((4 : ℕ).testBit k)]
      rw [(encodeNat16_update 4 k hk_lt).1]
      exact secp256k1_level5_base4_p6 S hS_len hS_pw hS_lt hSbad
  exact .step choice (by decide)
    (HasQ23.of_restrict_p6 (by decide) fun i => ⟨choice i, (hrec i).hasQ23⟩) hrec

private theorem secp256k1_level7_base4_p6 (W : List ℕ) (hlen : W.length = 7)
    (hpw : W.Pairwise (· < ·)) (hlt : ∀ a ∈ W, a < 16) :
    HasExQ23DownTo 4 (subFn16SizedP6 W hlen (encodeNat 16 4)) := by
  have hnd : W.Nodup := hpw.imp ne_of_lt
  let choice : Fin 7 → Bool := fun i =>
    let k := W[i.val]'(by omega)
    if bad6ListP6.contains (W.eraseIdx i.val) then !((4 : ℕ).testBit k) else (4 : ℕ).testBit k
  have hrec : ∀ i : Fin 7, HasExQ23DownTo 4 (restrictFn (subFn16SizedP6 W hlen (encodeNat 16 4)) i (choice i)) := by
    intro i
    let U := W.eraseIdx i.val
    have hU_len : U.length = 6 := by simp [U, List.length_eraseIdx_of_lt (by omega : i.val < W.length), hlen]
    have hU_pw : U.Pairwise (· < ·) := hpw.sublist (List.eraseIdx_sublist W i.val)
    have hU_lt : ∀ a ∈ U, a < 16 := fun a ha => hlt a ((List.eraseIdx_sublist W i.val).subset ha)
    let k := W[i.val]'(by omega)
    have hk_lt : k < 16 := hlt k (List.getElem_mem _)
    have hk_not : k ∉ U := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjeq⟩
      rw [List.getElem_eraseIdx] at hjeq
      split_ifs at hjeq with hji
      · have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
      · have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
    dsimp only [choice]
    by_cases hUbad : U ∈ bad6ListP6
    · have hcont : bad6ListP6.contains U = true := List.contains_iff_mem.mpr hUbad
      simp only [show W.eraseIdx i.val = U from rfl, hcont, ↓reduceIte]
      rw [subFn16SizedP6_restrict W hlen hnd hlt (encodeNat 16 4) i (!((4 : ℕ).testBit k))]
      rw [(encodeNat16_update 4 k hk_lt).2]
      have hchk1 := List.all_eq_true.mp checkBad6OppP6_ok U hUbad
      have hchk2 := List.all_eq_true.mp hchk1 k (List.mem_range.mpr hk_lt)
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk2
      rcases hchk2 with hmem_k | hwin
      · exact absurd hmem_k hk_not
      · have h4xor : 4 ^^^ (1 <<< k) < 65536 := by
          change 4 ^^^ (1 <<< k) < 2 ^ 16
          refine Nat.xor_lt_two_pow (n := 16) (by decide) ?_
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) hk_lt
        exact win6TTP6_sound _ _ (extractTTP6_match U hU_len hU_lt _ h4xor) hwin
    · have hcont : bad6ListP6.contains U = false := by
        cases h : bad6ListP6.contains U
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hUbad
      simp only [show W.eraseIdx i.val = U from rfl, hcont, Bool.false_eq_true, ↓reduceIte]
      rw [subFn16SizedP6_restrict W hlen hnd hlt (encodeNat 16 4) i ((4 : ℕ).testBit k)]
      rw [(encodeNat16_update 4 k hk_lt).1]
      exact secp256k1_level6_base4_p6 U hU_len hU_pw hU_lt hUbad
  exact .step choice (by decide)
    (HasQ23.of_restrict_p6 (by decide) fun i => ⟨choice i, (hrec i).hasQ23⟩) hrec

private theorem secp256k1_level_ge7_base4_p6 : ∀ (d : ℕ) (L : List ℕ) (hlen : L.length = 7 + d),
    L.Pairwise (· < ·) → (∀ a ∈ L, a < 16) →
    HasExQ23DownTo 4 (subFn16SizedP6 L hlen (encodeNat 16 4))
  | 0, L, hlen, hpw, hlt => secp256k1_level7_base4_p6 L hlen hpw hlt
  | d + 1, L, hlen, hpw, hlt => by
      have hnd : L.Nodup := hpw.imp ne_of_lt
      let choice : Fin (7 + d + 1) → Bool := fun i => (4 : ℕ).testBit (L[i.val]'(by omega))
      have hrec : ∀ i : Fin (7 + d + 1),
          HasExQ23DownTo 4 (restrictFn (subFn16SizedP6 L hlen (encodeNat 16 4)) i (choice i)) := by
        intro i
        let L' := L.eraseIdx i.val
        have hL'_len : L'.length = 7 + d := by
          simp [L', List.length_eraseIdx_of_lt (by omega : i.val < L.length), hlen]
        have hL'_pw : L'.Pairwise (· < ·) := hpw.sublist (List.eraseIdx_sublist L i.val)
        have hL'_lt : ∀ a ∈ L', a < 16 := fun a ha => hlt a ((List.eraseIdx_sublist L i.val).subset ha)
        let k := L[i.val]'(by omega)
        have hk_lt : k < 16 := hlt k (List.getElem_mem _)
        dsimp only [choice]
        rw [subFn16SizedP6_restrict L hlen hnd hlt (encodeNat 16 4) i ((4 : ℕ).testBit k)]
        rw [(encodeNat16_update 4 k hk_lt).1]
        exact secp256k1_level_ge7_base4_p6 d L' hL'_len hL'_pw hL'_lt
      exact .step choice (Nat.le_trans (by decide) (Nat.le_add_right 7 d))
        (HasQ23.of_restrict_p6 (Nat.le_trans (by decide) (Nat.le_add_right 7 d))
          fun i => ⟨choice i, (hrec i).hasQ23⟩) hrec

private theorem assignListP6_range16 (x baseFn : Fin 16 → Bool) :
    assignListP6 (List.range 16) (x ∘ Fin.cast (List.length_range (n := 16))) baseFn = x := by
  have hgen : ∀ (r k : ℕ) (_hkr : k + r = 16) (f : Fin r → Bool) (bf : Fin 16 → Bool) (j : Fin 16)
      (_hkj : k ≤ j.val),
      assignListP6 (List.range' k r) (f ∘ Fin.cast (List.length_range' ..)) bf j =
        f ⟨j.val - k, by have := j.isLt; omega⟩ := by
    intro r
    induction r with
    | zero => intro k hkr _ _ j hkj; have := j.isLt; omega
    | succ r ih =>
        intro k hkr f bf j hkj
        have hk16 : k < 16 := by omega
        have hstep : assignListP6 (List.range' k (r + 1)) (f ∘ Fin.cast (List.length_range' ..)) bf =
            assignListP6 (k :: List.range' (k + 1) r)
              (f ∘ Fin.cast (by simp [List.length_range'])) bf :=
          assignListP6_eq_of_eq List.range'_succ _ _ (fun _ _ _ => rfl) bf
        rw [hstep]; unfold assignListP6; dsimp only; simp only [hk16, ↓reduceDIte]
        have hk_not : k ∉ List.range' (k + 1) r := by
          simp only [List.mem_range']; omega
        rw [assignListP6_update_of_not_mem (List.range' (k + 1) r) _ bf k hk16 _ hk_not]
        by_cases hjk : j.val = k
        · have hj_eq : j = ⟨k, hk16⟩ := Fin.ext hjk; subst hj_eq
          rw [Function.update_self]; simp
        · have hj_ne : j ≠ ⟨k, hk16⟩ := fun h => hjk (congrArg Fin.val h)
          rw [Function.update_of_ne hj_ne]
          have htail : assignListP6 (List.range' (k + 1) r)
              (fun t => (f ∘ Fin.cast (by simp [List.length_range'])) t.succ) bf =
              assignListP6 (List.range' (k + 1) r)
                ((fun t : Fin r => f ⟨t.val + 1, by omega⟩) ∘ Fin.cast (List.length_range' ..)) bf :=
            assignListP6_eq_of_eq rfl _ _ (fun _ _ _ => rfl) bf
          rw [htail]
          have hih := ih (k + 1) (by omega) (fun t : Fin r => f ⟨t.val + 1, by omega⟩) bf j (by omega)
          rw [hih]; congr 1; apply Fin.ext; dsimp; omega
  have heq_list : assignListP6 (List.range 16) (x ∘ Fin.cast (List.length_range (n := 16))) baseFn =
      assignListP6 (List.range' 0 16) (x ∘ Fin.cast (List.length_range' ..)) baseFn :=
    assignListP6_eq_of_eq (List.range_eq_range' (n := 16)) _ _ (fun _ _ _ => rfl) baseFn
  rw [heq_list]; funext j; exact hgen 16 0 rfl x baseFn j (Nat.zero_le _)

/-- **Verified `16`-Bit Near-`p` Existential Bounded-Depth Schnorr `Q_{2,3}` Certificate:**
`x ↦ isValidSecpXNat (baseNat17P6 + decodeNat x)` satisfies `HasExQ23DownTo 4`! -/
theorem secp256k1_isValidSecpX_nearP16_hasExQ23DownTo_4 :
    HasExQ23DownTo 4 (fun x : Fin 16 → Bool => isValidSecpXNat (baseNat17P6 + decodeNat x)) := by
  have h := secp256k1_level_ge7_base4_p6 9 (List.range 16) (by simp)
    (List.pairwise_lt_range) (fun a ha => List.mem_range.mp ha)
  have hfun : subFn16SizedP6 (List.range 16) (by simp) (encodeNat 16 4) =
      fun x : Fin 16 → Bool => isValidSecpXNat (baseNat17P6 + decodeNat x) := by
    funext x; unfold subFn16SizedP6; rw [assignListP6_range16]
  rwa [hfun] at h

private def topVal16P6 : Fin 240 → Bool := encodeNat 240 (baseNat17P6 >>> 16)

private theorem topVal16P6_eq : 2 ^ 16 * decodeNat topVal16P6 = baseNat17P6 := by
  have hbound : baseNat17P6 >>> 16 < 2 ^ 240 := by decide
  rw [topVal16P6, decodeNat_encodeNat _ _ hbound]
  decide

/-- **NEW FULL-`B_2` SIZE BREAKTHROUGH ON `isValidSecpXBool` (`268 ≤ C.size`, `+1` Past Push #5's `267`!):**
Every unrestricted full-16-gate `B2Circuit 256 1` computing Bitcoin's concrete `secp256k1`
curve-membership predicate `isValidSecpXBool` (or its negation) has **at least `268` gates**! -/
theorem secp256k1_isValidSecpX_b2_size_ge_268 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    268 ≤ C.size := by
  have hsupp_univ : C.program.wireSupport (C.outputs 0) = Finset.univ := by
    have h := secp256k1_isValidSecpX_b2_inputSupport_eq_univ b C hcomp
    simpa [B2Circuit.inputSupport] using h
  have hsupp_top : ∀ t : Fin 240, (⟨16 + t.val, by omega⟩ : Fin (16 + 240)) ∈
      C.program.wireSupport (C.outputs 0) := fun t => by
    rw [hsupp_univ]; exact Finset.mem_univ _
  let S := b2SimplifyProgram (inMapTopConst 16 240 topVal16P6) C.program
  have hS_sound : ∀ x : Fin 16 → Bool,
      (S.env (C.outputs 0)).eval S.program x = xor b (isValidSecpXNat (baseNat17P6 + decodeNat x)) := by
    intro x
    have h1 := b2SimplifyProgramOv_sound (inMapTopConst 16 240 topVal16P6) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    rw [inMapTopConst_eval] at h1
    have h2 := hcomp (padTopConst topVal16P6 x)
    unfold B2Circuit.eval isValidSecpXBool at h2
    rw [decodeNat_padTopConst, topVal16P6_eq, Nat.add_comm] at h2
    exact h1.trans h2
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨x, y, hxy⟩ := secp256k1_isValidSecpX_nearP16_hasExQ23DownTo_4.nonconst (by decide)
      have hx := hS_sound x; rw [hout] at hx
      have hy := hS_sound y; rw [hout] at hy
      simp only [B2SymWire.eval] at hx hy
      exact hxy (bool_xor_inj (hx.symm.trans hy))
  | wire neg w' =>
      have helim : 240 + S.size ≤ C.size :=
        b2_restrict_top_const_eliminates_ge (m := 16) (k := 240) topVal16P6 C.program (C.outputs 0) hsupp_top hout
      let C16 : B2Circuit 16 1 := ⟨S.size, S.program, fun _ => w'⟩
      have hC16_comp : ∀ x : Fin 16 → Bool,
          C16.eval x 0 = xor (xor b neg) (isValidSecpXNat (baseNat17P6 + decodeNat x)) := by
        intro x
        have h1 := hS_sound x; rw [hout] at h1
        simp only [B2SymWire.eval] at h1
        change S.program.trace x w' = _
        have h2 := (bool_xor_eq_iff neg (S.program.trace x w') _).mp h1
        rw [h2]; cases b <;> cases neg <;> cases isValidSecpXNat (baseNat17P6 + decodeNat x) <;> rfl
      have h28 : 2 * 16 - 4 ≤ C16.size :=
        schnorr_b2_of_hasExQ23DownTo (by decide) secp256k1_isValidSecpX_nearP16_hasExQ23DownTo_4
          (xor b neg) C16 hC16_comp
      change 2 * 16 - 4 ≤ S.size at h28
      omega

/-! ### 3c. General `U_2` `3`-Gate-Per-Step Elimination (`u2_allAnd_step_eliminates_3`) & `n + 1` Base Floor -/

private theorem b2SimplifyProgramOv_env_gate_const_of_ctrl_left {n n' : ℕ}
    (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g) (cL maj : Bool),
      (∀ b : Bool, (P.lines u).op cL b = maj) →
      (b2SimplifyProgram inMap P).env (P.lines u).left = .const cL →
      (b2SimplifyProgram inMap P).env (.gate u) = .const maj
  | 0, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, cL, maj, hctrl, hL => by
      cases u using Fin.lastCases with
      | last =>
          have hctrl' : ∀ b : Bool, line.op cL b = maj := by
            intro b; have h := hctrl b; simpa [B2Program.lines_gate_last, B2Gate.mapWires_op] using h
          have hL_prev : (b2SimplifyProgram inMap prev).env line.left = .const cL := by
            have h1 : (b2SimplifyProgramOv inMap (fun _ => none) (prev.gate line)).env line.left.castSucc = .const cL := by
              simpa [b2SimplifyProgram, B2Program.lines_gate_last, B2Gate.mapWires] using hL
            exact (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line line.left cL).mp h1
          change (b2SimplifyProgramOv inMap (fun _ => none) (prev.gate line)).env (.gate (Fin.last g)) = .const maj
          rw [b2SimplifyProgramOv]
          dsimp only
          have hsg : b2SimplifyGate (b2SimplifyProgram inMap prev).env line = .elim (.const maj) := by
            unfold b2SimplifyGate
            rw [hL_prev]
            cases hr : (b2SimplifyProgram inMap prev).env line.right with
            | const c₂ => simp [hctrl' c₂]
            | wire neg₂ w₂ =>
                simp [b2SymUnary, hctrl']
          have hsg' : b2SimplifyGate
              (b2SimplifyProgramOv inMap (fun _ => none) prev).env line = .elim (.const maj) := hsg
          rw [hsg']; simp [b2WireLastCases]
      | cast u' =>
          have hctrl' : ∀ b : Bool, (prev.lines u').op cL b = maj := by
            intro b; have h := hctrl b; simpa [B2Program.lines_gate_castSucc, B2Gate.mapWires_op] using h
          have hL_prev : (b2SimplifyProgram inMap prev).env (prev.lines u').left = .const cL := by
            have h1 : (b2SimplifyProgramOv inMap (fun _ => none) (prev.gate line)).env (prev.lines u').left.castSucc = .const cL := by
              simpa [b2SimplifyProgram, B2Program.lines_gate_castSucc, B2Gate.mapWires] using hL
            exact (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line _ cL).mp h1
          have ih := b2SimplifyProgramOv_env_gate_const_of_ctrl_left inMap prev u' cL maj hctrl' hL_prev
          exact (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (.gate u') maj).mpr ih

private theorem b2SimplifyProgramOv_env_gate_const_of_ctrl_right {n n' : ℕ}
    (inMap : Fin n → B2SymWire n' 0) :
    ∀ {g : ℕ} (P : B2Program n g) (u : Fin g) (cR maj : Bool),
      (∀ a : Bool, (P.lines u).op a cR = maj) →
      (b2SimplifyProgram inMap P).env (P.lines u).right = .const cR →
      (b2SimplifyProgram inMap P).env (.gate u) = .const maj
  | 0, .empty, u, _, _, _, _ => Fin.elim0 u
  | g + 1, .gate prev line, u, cR, maj, hctrl, hR => by
      cases u using Fin.lastCases with
      | last =>
          have hctrl' : ∀ a : Bool, line.op a cR = maj := by
            intro a; have h := hctrl a; simpa [B2Program.lines_gate_last, B2Gate.mapWires_op] using h
          have hR_prev : (b2SimplifyProgram inMap prev).env line.right = .const cR := by
            have h1 : (b2SimplifyProgramOv inMap (fun _ => none) (prev.gate line)).env line.right.castSucc = .const cR := by
              simpa [b2SimplifyProgram, B2Program.lines_gate_last, B2Gate.mapWires] using hR
            exact (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line line.right cR).mp h1
          change (b2SimplifyProgramOv inMap (fun _ => none) (prev.gate line)).env (.gate (Fin.last g)) = .const maj
          rw [b2SimplifyProgramOv]
          dsimp only
          have hsg : b2SimplifyGate (b2SimplifyProgram inMap prev).env line = .elim (.const maj) := by
            unfold b2SimplifyGate
            rw [hR_prev]
            cases hl : (b2SimplifyProgram inMap prev).env line.left with
            | const c₁ => simp [hctrl' c₁]
            | wire neg₁ w₁ =>
                simp [b2SymUnary, hctrl']
          have hsg' : b2SimplifyGate
              (b2SimplifyProgramOv inMap (fun _ => none) prev).env line = .elim (.const maj) := hsg
          rw [hsg']; simp [b2WireLastCases]
      | cast u' =>
          have hctrl' : ∀ a : Bool, (prev.lines u').op a cR = maj := by
            intro a; have h := hctrl a; simpa [B2Program.lines_gate_castSucc, B2Gate.mapWires_op] using h
          have hR_prev : (b2SimplifyProgram inMap prev).env (prev.lines u').right = .const cR := by
            have h1 : (b2SimplifyProgramOv inMap (fun _ => none) (prev.gate line)).env (prev.lines u').right.castSucc = .const cR := by
              simpa [b2SimplifyProgram, B2Program.lines_gate_castSucc, B2Gate.mapWires] using hR
            exact (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line _ cR).mp h1
          have ih := b2SimplifyProgramOv_env_gate_const_of_ctrl_right inMap prev u' cR maj hctrl' hR_prev
          exact (b2SimplifyProgramOv_env_const_gate inMap (fun _ => none) prev line (.gate u') maj).mpr ih

private theorem allAnd_of_deleteDeadGate {n g k : ℕ} {P : B2Program n g} {Q : B2Program n k}
    {v : Fin g} (hk : k + 1 = g)
    (hall : ∀ u : Fin g, isAndTypeB2Op (P.lines u).op = true)
    (hnl : Q.nonlinearGateCount + (if isAndTypeB2Op (P.lines v).op = true then 1 else 0) = P.nonlinearGateCount) :
    ∀ u : Fin k, isAndTypeB2Op (Q.lines u).op = true := by
  have hPnl : P.nonlinearGateCount = g := by
    unfold B2Program.nonlinearGateCount B2Program.nonlinearGates
    rw [Finset.filter_true_of_mem (fun u _ => hall u), Finset.card_univ, Fintype.card_fin]
  have hQnl : Q.nonlinearGateCount = k := by
    simp only [hall v, ↓reduceIte, hPnl] at hnl; omega
  have hsub_eq : Q.nonlinearGates = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; exact le_of_eq hQnl.symm)
  intro u
  have hu : u ∈ Q.nonlinearGates := by rw [hsub_eq]; exact Finset.mem_univ u
  exact (Finset.mem_filter.mp hu).2

/-- `IndepOf f a`: Boolean function `f` does not depend on coordinate `a`. -/
def IndepOf {n : ℕ} (f : (Fin n → Bool) → Bool) (a : Fin n) : Prop :=
  ∀ x : Fin n → Bool, f (Function.update x a (!(x a))) = f x

/-- `NoTwoDrops f`: no variable `i` has two distinct `(c, a)` pairs where `restrictFn f i c`
becomes independent of variable `a`. -/
def NoTwoDrops {m : ℕ} (f : (Fin (m + 1) → Bool) → Bool) : Prop :=
  ∀ (i : Fin (m + 1)) (c₁ c₂ : Bool) (a₁ a₂ : Fin m),
    (c₁, a₁) ≠ (c₂, a₂) →
    ¬ (IndepOf (restrictFn f i c₁) a₁ ∧ IndepOf (restrictFn f i c₂) a₂)

private theorem b2_program_eval_indep_of_no_reader_p6 {n g : ℕ} (P : B2Program n g) (i : Fin n)
    (hno : ∀ u : Fin g, (P.lines u).left ≠ .input i ∧ (P.lines u).right ≠ .input i)
    (x : Fin n → Bool) (b : Bool) :
    ∀ u : Fin g, P.eval (Function.update x i b) u = P.eval x u := by
  have hall : ∀ (idx : ℕ) (hidx : idx < g),
      P.eval (Function.update x i b) ⟨idx, hidx⟩ = P.eval x ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx
        let u : Fin g := ⟨idx, hidx⟩
        rw [P.eval_eq_lines _ u, P.eval_eq_lines _ u]
        have htr : ∀ w : B2Wire n g, b2WireLt w u → w ≠ .input i →
            P.trace (Function.update x i b) w = P.trace x w := by
          intro w hwlt hwi
          cases w with
          | input k =>
              have hki : k ≠ i := fun h => hwi (congrArg B2Wire.input h)
              simp [B2Program.trace_input, Function.update_of_ne hki]
          | gate v => exact ih v.val hwlt v.isLt
        rw [htr _ (P.lines_left_lt u) (hno u).1, htr _ (P.lines_right_lt u) (hno u).2]
  exact fun u => hall u.val u.isLt

private theorem HasQ23.dependsOnAll_p6 {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → Bool) → Bool}
    (hf : HasQ23 f) : DependsOnAll f := by
  intro i
  have hex_j : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hi0]; intro h; cases h⟩
    · exact ⟨⟨0, by omega⟩, fun h => hi0 h.symm⟩
  obtain ⟨j, hji⟩ := hex_j
  obtain ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩, ⟨a₃, c₃⟩, ⟨x₁₂, h₁₂⟩, ⟨x₁₃, h₁₃⟩, ⟨x₂₃, h₂₃⟩⟩ := hf i j hji.symm
  have hpair : ∀ (a b c : Bool) (x : Fin n → Bool),
      f (Function.update (Function.update x i a) j c) ≠
        f (Function.update (Function.update x i b) j c) →
      ∃ y : Fin n → Bool, f y ≠ f (Function.update y i (!(y i))) := by
    intro a b c x hne
    have hab : b = !a := by cases a <;> cases b <;> simp_all
    subst hab
    let y := Function.update (Function.update x i a) j c
    refine ⟨y, ?_⟩
    have hyi : y i = a := by simp [y, Function.update_of_ne hji.symm]
    have hupd : Function.update y i (!(y i)) = Function.update (Function.update x i (!a)) j c := by
      funext t
      by_cases hti : t = i
      · subst hti; simp [y, hyi, Function.update_of_ne hji.symm]
      · by_cases htj : t = j
        · subst htj; simp [y, Function.update_of_ne hti]
        · simp [y, Function.update_of_ne hti, Function.update_of_ne htj]
    rw [hupd]; exact hne
  cases c₁ <;> cases c₂ <;> cases c₃
  · exact hpair a₁ a₂ false x₁₂ h₁₂
  · exact hpair a₁ a₂ false x₁₂ h₁₂
  · exact hpair a₁ a₃ false x₁₃ h₁₃
  · exact hpair a₂ a₃ true x₂₃ h₂₃
  · exact hpair a₂ a₃ false x₂₃ h₂₃
  · exact hpair a₁ a₃ true x₁₃ h₁₃
  · exact hpair a₁ a₂ true x₁₂ h₁₂
  · exact hpair a₁ a₂ true x₁₂ h₁₂

/-- **All-AND-Type (`U_2`) `n + 1` Base Floor (`HasQ23.u2_allAnd_size_ge_n_add_one`):**
For every `3 ≤ m`, every `f : (Fin (m + 1) → Bool) → Bool` satisfying `HasQ23 f` and
`NoTwoDrops f`, every polarity `b`, and every **all-AND-type** `B2Circuit (m + 1) 1` computing
`x ↦ xor b (f x)`: **`m + 2 ≤ C.size`** (`n + 1` gates)! -/
theorem HasQ23.u2_allAnd_size_ge_n_add_one {m : ℕ} (hm : 3 ≤ m)
    {f : (Fin (m + 1) → Bool) → Bool} (hf : HasQ23 f) (hno2 : NoTwoDrops f)
    (b : Bool) (C : B2Circuit (m + 1) 1)
    (hall : ∀ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true)
    (hcomp : ∀ x : Fin (m + 1) → Bool, C.eval x 0 = xor b (f x)) :
    m + 2 ≤ C.size := by
  suffices h : ∀ (s : ℕ) (b : Bool) (C : B2Circuit (m + 1) 1),
      C.size = s →
      (∀ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true) →
      (∀ x : Fin (m + 1) → Bool, C.eval x 0 = xor b (f x)) →
      m + 2 ≤ s from h C.size b C rfl hall hcomp
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
      intro b C hsz hall hcomp
      have hge_n : m + 1 ≤ s := by
        rw [← hsz]; exact HasQ23.b2_size_ge_n (by omega) hf b C hcomp
      let S₀ := b2SimplifyProgram (idSymInMap (m + 1)) C.program
      have hS₀_le : S₀.size ≤ s := by
        have h1 := b2SimplifyProgramOv_size_add_eliminated (idSymInMap (m + 1)) (fun _ => none) C.program
        change S₀.size + S₀.eliminated.card = C.size at h1; omega
      have hS₀_all : ∀ u : Fin S₀.size, isAndTypeB2Op (S₀.program.lines u).op = true :=
        b2SimplifyProgramOv_allAndType (idSymInMap (m + 1)) (fun _ => none) C.program hall
      have hS₀_norm (u : Fin S₀.size) :
          (S₀.program.lines u).left ≠ (S₀.program.lines u).right ∧
          isEssentialB2Op (S₀.program.lines u).op = true :=
        b2SimplifyProgramOv_normalized (idSymInMap (m + 1)) (fun _ => none) C.program u
      have hS₀_sound : ∀ x, (S₀.env (C.outputs 0)).eval S₀.program x = xor b (f x) := by
        intro x
        have h1 := b2SimplifyProgramOv_sound (idSymInMap (m + 1)) (fun _ => none) C.program x
          (fun _ _ h => by cases h) (C.outputs 0)
        have hin : (fun i => (idSymInMap (m + 1) i).eval .empty x) = x := by
          funext i; simp [idSymInMap, B2SymWire.eval]
        rw [hin] at h1; exact h1.trans (hcomp x)
      cases hout₀ : S₀.env (C.outputs 0) with
      | const c =>
          exfalso
          obtain ⟨x, y, hxy⟩ := hf.nonconst (by omega)
          have hx := hS₀_sound x; rw [hout₀] at hx
          have hy := hS₀_sound y; rw [hout₀] at hy
          simp only [B2SymWire.eval] at hx hy
          exact hxy (bool_xor_inj (hx.symm.trans hy))
      | wire neg₀ w₀ =>
          let C₀ : B2Circuit (m + 1) 1 := ⟨S₀.size, S₀.program, fun _ => w₀⟩
          have hC₀_comp : ∀ x, C₀.eval x 0 = xor (xor b neg₀) (f x) := by
            intro x
            have h1 := hS₀_sound x; rw [hout₀] at h1
            simp only [B2SymWire.eval] at h1
            change S₀.program.trace x w₀ = _
            have h2 := (bool_xor_eq_iff neg₀ (S₀.program.trace x w₀) (xor b (f x))).mp h1
            rw [h2]; cases b <;> cases neg₀ <;> cases f x <;> rfl
          cases hw₀ : w₀ with
          | input k => exact absurd hw₀ (hf.output_ne_input (by omega) hC₀_comp k)
          | gate u_out =>
              by_cases hdead : ∃ v : Fin S₀.size, v ≠ u_out ∧ S₀.program.wireFanout (.gate v) = 0
              · obtain ⟨v, hv_ne, hv_fan0⟩ := hdead
                have hno_read : ∀ u : Fin S₀.size,
                    (S₀.program.lines u).left ≠ .gate v ∧ (S₀.program.lines u).right ≠ .gate v := by
                  intro u
                  have hempty : S₀.program.wireReaders (.gate v) = ∅ := Finset.card_eq_zero.mp hv_fan0
                  have hnot : u ∉ S₀.program.wireReaders (.gate v) := by rw [hempty]; simp
                  unfold B2Program.wireReaders at hnot
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
                  exact hnot
                obtain ⟨k, hk, Q, ρ, hρ_ev, _, _, hnl⟩ :=
                  b2_exists_deleteDeadGate S₀.program v (by omega) hno_read
                let C₁ : B2Circuit (m + 1) 1 := ⟨k, Q, fun _ => ρ (.gate u_out)⟩
                have hC₁_comp : ∀ x, C₁.eval x 0 = xor (xor b neg₀) (f x) := by
                  intro x
                  change Q.trace x (ρ (.gate u_out)) = _
                  rw [hρ_ev x (.gate u_out) (fun h => hv_ne (by injection h with h'; exact h'.symm))]
                  simpa [C₀, B2Circuit.eval, hw₀] using hC₀_comp x
                have hQ_all := allAnd_of_deleteDeadGate hk hS₀_all hnl
                have hih := ih k (by omega) (xor b neg₀) C₁ rfl hQ_all hC₁_comp
                omega
              · push Not at hdead
                by_contra hlt
                have hS0_ge : m + 1 ≤ S₀.size := HasQ23.b2_size_ge_n (by omega) hf (xor b neg₀) C₀ hC₀_comp
                have hS0_eq : S₀.size = m + 1 := by omega
                have hpos : 0 < S₀.size := by omega
                -- Every non-output gate has fanout ≥ 1; every input has fanout ≥ 1; some input `k*` has fanout ≥ 2!
                have hgate_pos : ∀ v : Fin S₀.size, v ≠ u_out → 1 ≤ S₀.program.wireFanout (.gate v) := fun v hv => by
                  have := hdead v hv; omega
                have hin_pos : ∀ t : Fin (m + 1), 1 ≤ S₀.program.wireFanout (.input t) := by
                  intro t; by_contra hlt1
                  have hf0 : S₀.program.wireFanout (.input t) = 0 := by omega
                  have hno : ∀ u : Fin S₀.size,
                      (S₀.program.lines u).left ≠ .input t ∧ (S₀.program.lines u).right ≠ .input t := by
                    intro u
                    have hempty : S₀.program.wireReaders (.input t) = ∅ := Finset.card_eq_zero.mp hf0
                    have hnot : u ∉ S₀.program.wireReaders (.input t) := by rw [hempty]; simp
                    unfold B2Program.wireReaders at hnot
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
                    exact hnot
                  obtain ⟨x, hx⟩ := HasQ23.dependsOnAll_p6 (by omega) hf t
                  have hev := b2_program_eval_indep_of_no_reader_p6 S₀.program t hno x (!(x t)) u_out
                  have h1 := hC₀_comp (Function.update x t (!(x t)))
                  have h2 := hC₀_comp x
                  simp only [C₀, B2Circuit.eval, hw₀, B2Program.trace_gate] at h1 h2
                  rw [hev, h2] at h1; exact hx (bool_xor_inj h1)
                let g₀ : Fin S₀.size := ⟨0, hpos⟩
                have hleft_in : ∃ i, (S₀.program.lines g₀).left = .input i := by
                  have hlt' := S₀.program.lines_left_lt g₀
                  cases hw : (S₀.program.lines g₀).left with
                  | input i => exact ⟨i, rfl⟩
                  | gate v => rw [hw] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
                have hright_in : ∃ j, (S₀.program.lines g₀).right = .input j := by
                  have hlt' := S₀.program.lines_right_lt g₀
                  cases hw : (S₀.program.lines g₀).right with
                  | input j => exact ⟨j, rfl⟩
                  | gate v => rw [hw] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
                obtain ⟨i₀, hi₀⟩ := hleft_in
                obtain ⟨j₀, hj₀⟩ := hright_in
                have hij₀ : i₀ ≠ j₀ := fun h => (hS₀_norm g₀).1 (by rw [hi₀, hj₀, h])
                obtain ⟨u₁, hu₁g₀, hu₁_read⟩ :=
                  hf.exists_other_reader_of_input_gate (by omega) hC₀_comp g₀ hij₀ hi₀ hj₀
                have hpair_ge2 : ∀ (g' u' : Fin S₀.size) (k : Fin (m + 1)), u' ≠ g' →
                    ((S₀.program.lines g').left = .input k ∨ (S₀.program.lines g').right = .input k) →
                    ((S₀.program.lines u').left = .input k ∨ (S₀.program.lines u').right = .input k) →
                    2 ≤ S₀.program.wireFanout (.input k) := by
                  intro g' u' k hne hg' hu'
                  have hsub : ({g', u'} : Finset (Fin S₀.size)) ⊆ S₀.program.wireReaders (.input k) := by
                    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                    rcases hw with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩
                  calc 2 = ({g', u'} : Finset (Fin S₀.size)).card := (Finset.card_pair hne.symm).symm
                    _ ≤ S₀.program.wireFanout (.input k) := Finset.card_le_card hsub
                have hex_kstar : ∃ k : Fin (m + 1), 2 ≤ S₀.program.wireFanout (.input k) := by
                  rcases hu₁_read with h1 | h2 | h3 | h4
                  · exact ⟨i₀, hpair_ge2 g₀ u₁ i₀ hu₁g₀ (Or.inl hi₀) (Or.inl h1)⟩
                  · exact ⟨i₀, hpair_ge2 g₀ u₁ i₀ hu₁g₀ (Or.inl hi₀) (Or.inr h2)⟩
                  · exact ⟨j₀, hpair_ge2 g₀ u₁ j₀ hu₁g₀ (Or.inr hj₀) (Or.inl h3)⟩
                  · exact ⟨j₀, hpair_ge2 g₀ u₁ j₀ hu₁g₀ (Or.inr hj₀) (Or.inr h4)⟩
                obtain ⟨kstar, hkstar2⟩ := hex_kstar
                -- Tight fanout equality: `fanout(kstar) = 2`, all other inputs `= 1`, all non-output gates `= 1`!
                have htot := B2Program.sum_wireFanout_eq_two_mul S₀.program (fun u => (hS₀_norm u).1)
                have hgate_sum : m ≤ ∑ v : Fin S₀.size, S₀.program.wireFanout (.gate v) := by
                  calc m = (Finset.univ.erase u_out).card := by
                        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
                    _ = ∑ _v ∈ Finset.univ.erase u_out, 1 := by simp
                    _ ≤ ∑ v ∈ Finset.univ.erase u_out, S₀.program.wireFanout (.gate v) :=
                        Finset.sum_le_sum fun v hv => hgate_pos v (Finset.ne_of_mem_erase hv)
                    _ ≤ ∑ v : Fin S₀.size, S₀.program.wireFanout (.gate v) :=
                        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
                have hin_rest_sum : m ≤ ∑ t ∈ Finset.univ.erase kstar, S₀.program.wireFanout (.input t) := by
                  calc m = (Finset.univ.erase kstar).card := by
                        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
                    _ = ∑ _t ∈ Finset.univ.erase kstar, 1 := by simp
                    _ ≤ ∑ t ∈ Finset.univ.erase kstar, S₀.program.wireFanout (.input t) :=
                        Finset.sum_le_sum fun t _ => hin_pos t
                have hin_split := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
                  (fun t => S₀.program.wireFanout (.input t)) (Finset.mem_univ kstar)
                have hkstar_eq2 : S₀.program.wireFanout (.input kstar) = 2 := by omega
                have hin_sum_eq : ∑ t : Fin (m + 1), S₀.program.wireFanout (.input t) = m + 2 := by omega
                have hother_fan1 : ∀ t : Fin (m + 1), t ≠ kstar → S₀.program.wireFanout (.input t) = 1 := by
                  intro t hne
                  have ht_mem : t ∈ Finset.univ.erase kstar := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
                  have hsplit2 := Finset.add_sum_erase (Finset.univ.erase kstar)
                    (fun t => S₀.program.wireFanout (.input t)) ht_mem
                  have hrest2 : m - 1 ≤ ∑ x ∈ (Finset.univ.erase kstar).erase t, S₀.program.wireFanout (.input x) := by
                    calc m - 1 = ((Finset.univ.erase kstar).erase t).card := by
                          rw [Finset.card_erase_of_mem ht_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
                            Finset.card_univ, Fintype.card_fin]; omega
                      _ = ∑ _x ∈ (Finset.univ.erase kstar).erase t, 1 := by simp
                      _ ≤ _ := Finset.sum_le_sum fun x _ => hin_pos x
                  have h1 := hin_pos t
                  omega
                -- Count `G_2, G_1, G_0` by number of direct inputs!
                let G_2 : Finset (Fin S₀.size) := Finset.univ.filter fun u => (gateDirectInputsP6 S₀.program u).card = 2
                let G_1 : Finset (Fin S₀.size) := Finset.univ.filter fun u => (gateDirectInputsP6 S₀.program u).card = 1
                let G_0 : Finset (Fin S₀.size) := Finset.univ.filter fun u => (gateDirectInputsP6 S₀.program u).card = 0
                have hdir_sum : ∑ u : Fin S₀.size, (gateDirectInputsP6 S₀.program u).card =
                    ∑ t : Fin (m + 1), S₀.program.wireFanout (.input t) := by
                  have hL : ∀ u : Fin S₀.size, (gateDirectInputsP6 S₀.program u).card =
                      ∑ t : Fin (m + 1), if (S₀.program.lines u).left = .input t ∨ (S₀.program.lines u).right = .input t then 1 else 0 := by
                    intro u
                    have hflt : Finset.univ.filter (fun t : Fin (m + 1) =>
                        (S₀.program.lines u).left = .input t ∨ (S₀.program.lines u).right = .input t) =
                        gateDirectInputsP6 S₀.program u := by
                      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gateDirectInputsP6, Finset.mem_union]
                      cases (S₀.program.lines u).left <;> cases (S₀.program.lines u).right <;> simp [eq_comm]
                    rw [← Finset.card_filter, hflt]
                  rw [Finset.sum_congr rfl fun u _ => hL u, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  rw [← Finset.card_filter]; rfl
                have hdirect_le2 : ∀ u : Fin S₀.size, (gateDirectInputsP6 S₀.program u).card ≤ 2 := by
                  intro u; unfold gateDirectInputsP6
                  cases (S₀.program.lines u).left with
                  | gate _ => cases (S₀.program.lines u).right <;> simp
                  | input a => cases (S₀.program.lines u).right with | gate _ => simp | input b => by_cases h : a = b <;> simp [h]
                have hG_part : G_2.card + G_1.card + G_0.card = m + 1 := by
                  have hd1 : Disjoint G_2 G_1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
                  have hd2 : Disjoint (G_2 ∪ G_1) G_0 := Finset.disjoint_left.mpr fun u h1 h2 => by
                    rcases Finset.mem_union.mp h1 with h | h <;>
                      [have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h).2] <;>
                      have := (Finset.mem_filter.mp h2).2 <;> omega
                  have hun : G_2 ∪ G_1 ∪ G_0 = Finset.univ := by
                    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, G_2, G_1, G_0, iff_true]
                    have := hdirect_le2 u; omega
                  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hun, Finset.card_univ, Fintype.card_fin]
                  exact hS0_eq
                have hG_weighted : 2 * G_2.card + G_1.card = m + 2 := by
                  have hd1 : Disjoint G_2 G_1 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
                  have hd2 : Disjoint (G_2 ∪ G_1) G_0 := Finset.disjoint_left.mpr fun u h1 h2 => by
                    rcases Finset.mem_union.mp h1 with h | h <;>
                      [have := (Finset.mem_filter.mp h).2; have := (Finset.mem_filter.mp h).2] <;>
                      have := (Finset.mem_filter.mp h2).2 <;> omega
                  have hun : G_2 ∪ G_1 ∪ G_0 = Finset.univ := by
                    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, G_2, G_1, G_0, iff_true]
                    have := hdirect_le2 u; omega
                  have hsum := hdir_sum.trans hin_sum_eq
                  rw [← hun, Finset.sum_union hd2, Finset.sum_union hd1] at hsum
                  have hs2 : ∑ u ∈ G_2, (gateDirectInputsP6 S₀.program u).card = 2 * G_2.card := by
                    rw [Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2]; simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
                  have hs1 : ∑ u ∈ G_1, (gateDirectInputsP6 S₀.program u).card = G_1.card := by
                    rw [Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
                  have hs0 : ∑ u ∈ G_0, (gateDirectInputsP6 S₀.program u).card = 0 := by
                    rw [Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2]; simp
                  omega
                -- Every `h ∈ G_2` MUST read `.input kstar`!
                have hG2_sub : G_2 ⊆ S₀.program.wireReaders (.input kstar) := by
                  intro h hh
                  have hc2 := (Finset.mem_filter.mp hh).2
                  cases hl : (S₀.program.lines h).left with
                  | gate _ =>
                      have : (gateDirectInputsP6 S₀.program h).card ≤ 1 := by
                        unfold gateDirectInputsP6; rw [hl]; cases (S₀.program.lines h).right <;> simp
                      omega
                  | input a =>
                      cases hr : (S₀.program.lines h).right with
                      | gate _ =>
                          have : (gateDirectInputsP6 S₀.program h).card ≤ 1 := by
                            unfold gateDirectInputsP6; rw [hl, hr]; simp
                          omega
                      | input c =>
                          have hac : a ≠ c := fun hEq => (hS₀_norm h).1 (by rw [hl, hr, hEq])
                          obtain ⟨u', hu'h, hu'_r⟩ := hf.exists_other_reader_of_input_gate (by omega) hC₀_comp h hac hl hr
                          have hor : 2 ≤ S₀.program.wireFanout (.input a) ∨ 2 ≤ S₀.program.wireFanout (.input c) := by
                            rcases hu'_r with h1 | h2 | h3 | h4
                            · exact Or.inl (hpair_ge2 h u' a hu'h (Or.inl hl) (Or.inl h1))
                            · exact Or.inl (hpair_ge2 h u' a hu'h (Or.inl hl) (Or.inr h2))
                            · exact Or.inr (hpair_ge2 h u' c hu'h (Or.inr hr) (Or.inl h3))
                            · exact Or.inr (hpair_ge2 h u' c hu'h (Or.inr hr) (Or.inr h4))
                          rcases hor with ha2 | hc2'
                          · have hak : a = kstar := by by_contra hne; have := hother_fan1 a hne; omega
                            subst hak; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hl⟩
                          · have hck : c = kstar := by by_contra hne; have := hother_fan1 c hne; omega
                            subst hck; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hr⟩
                have hG2_le2 : G_2.card ≤ 2 := by
                  calc G_2.card ≤ S₀.program.wireFanout (.input kstar) := Finset.card_le_card hG2_sub
                    _ = 2 := hkstar_eq2
                -- Two cases: `G_0.card = 0` (`u_out` reads a direct input → constant restriction!)
                -- or `G_0.card = 1` (`G_2.card = 2`, two distinct gates `h₁, h₂` on `kstar`!).
                by_cases hG0 : G_0.card = 0
                · have huout_not0 : (gateDirectInputsP6 S₀.program u_out).card ≠ 0 := fun h0 => by
                    have hm' : u_out ∈ G_0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
                    have hpos0 := Finset.card_pos.mpr ⟨u_out, hm'⟩; omega
                  obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 (hS₀_all u_out)
                  have hex_const : ∃ (a : Fin (m + 1)) (ca : Bool), ∀ x : Fin m → Bool,
                      restrictFn f a ca x = xor (xor b neg₀) maj := by
                    cases hl : (S₀.program.lines u_out).left with
                    | input a =>
                        refine ⟨a, cL, fun x => ?_⟩
                        have h1 := hC₀_comp (a.insertNth cL x)
                        simp only [C₀, B2Circuit.eval, hw₀, B2Program.trace_gate] at h1
                        rw [S₀.program.eval_eq_lines, hl, B2Program.trace_input, Fin.insertNth_apply_same,
                          andType_ctrl_left_p6 hmin] at h1
                        exact (bool_xor_eq_iff (xor b neg₀) _ _).mp h1.symm
                    | gate _ =>
                        cases hr : (S₀.program.lines u_out).right with
                        | gate _ => exfalso; apply huout_not0; unfold gateDirectInputsP6; rw [hl, hr]; simp
                        | input a =>
                            refine ⟨a, cR, fun x => ?_⟩
                            have h1 := hC₀_comp (a.insertNth cR x)
                            simp only [C₀, B2Circuit.eval, hw₀, B2Program.trace_gate] at h1
                            rw [S₀.program.eval_eq_lines, hr, B2Program.trace_input, Fin.insertNth_apply_same,
                              andType_ctrl_right_p6 hmin] at h1
                            exact (bool_xor_eq_iff (xor b neg₀) _ _).mp h1.symm
                  obtain ⟨a, ca, hconst⟩ := hex_const
                  have hind : ∀ idx : Fin m, IndepOf (restrictFn f a ca) idx := fun idx x => by
                    rw [hconst, hconst]
                  exact hno2 a ca ca ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; cases h)
                    ⟨hind ⟨0, by omega⟩, hind ⟨1, by omega⟩⟩
                · have hG2_eq2 : G_2.card = 2 := by omega
                  obtain ⟨h₁, h₂, h12_ne, hG2_pair⟩ := Finset.card_eq_two.mp hG2_eq2
                  have hh₁_mem : h₁ ∈ G_2 := by rw [hG2_pair]; simp
                  have hh₂_mem : h₂ ∈ G_2 := by rw [hG2_pair]; simp
                  have hgate_struct : ∀ h ∈ G_2, ∃ (a : Fin (m + 1)) (ck maj : Bool),
                      a ≠ kstar ∧
                      ((S₀.program.lines h).left = .input kstar ∧ (S₀.program.lines h).right = .input a ∨
                       (S₀.program.lines h).left = .input a ∧ (S₀.program.lines h).right = .input kstar) ∧
                      ∀ x : Fin (m + 1) → Bool, x kstar = ck → S₀.program.eval x h = maj := by
                    intro h hh
                    have hc2 := (Finset.mem_filter.mp hh).2
                    have hk_read := (Finset.mem_filter.mp (hG2_sub hh)).2
                    obtain ⟨cL, cR, maj, hmin⟩ := andType_unique_minority_p6 (hS₀_all h)
                    cases hl : (S₀.program.lines h).left with
                    | gate _ =>
                        have : (gateDirectInputsP6 S₀.program h).card ≤ 1 := by
                          unfold gateDirectInputsP6; rw [hl]; cases (S₀.program.lines h).right <;> simp
                        omega
                    | input xL =>
                        cases hr : (S₀.program.lines h).right with
                        | gate _ =>
                            have : (gateDirectInputsP6 S₀.program h).card ≤ 1 := by
                              unfold gateDirectInputsP6; rw [hl, hr]; simp
                            omega
                        | input xR =>
                            have hLR : xL ≠ xR := fun hEq => (hS₀_norm h).1 (by rw [hl, hr, hEq])
                            rcases hk_read with hLk | hRk
                            · rw [hl] at hLk; injection hLk with hLk'; subst hLk'
                              refine ⟨xR, cL, maj, hLR.symm, Or.inl ⟨rfl, rfl⟩, fun x hxk => ?_⟩
                              rw [S₀.program.eval_eq_lines, hl, B2Program.trace_input, hxk, andType_ctrl_left_p6 hmin]
                            · rw [hr] at hRk; injection hRk with hRk'; subst hRk'
                              refine ⟨xL, cR, maj, hLR, Or.inr ⟨rfl, rfl⟩, fun x hxk => ?_⟩
                              rw [S₀.program.eval_eq_lines, hr, B2Program.trace_input, hxk, andType_ctrl_right_p6 hmin]
                  obtain ⟨a₁, ck₁, maj₁, ha₁_ne, ha₁_lr, ha₁_ctrl⟩ := hgate_struct h₁ hh₁_mem
                  obtain ⟨a₂, ck₂, maj₂, ha₂_ne, ha₂_lr, ha₂_ctrl⟩ := hgate_struct h₂ hh₂_mem
                  have ha12_ne : a₁ ≠ a₂ := by
                    intro heq; subst heq
                    have hfan := hpair_ge2 h₁ h₂ a₁ h12_ne.symm
                      (by rcases ha₁_lr with ⟨_, hr⟩ | ⟨hl, _⟩; exact Or.inr hr; exact Or.inl hl)
                      (by rcases ha₂_lr with ⟨_, hr⟩ | ⟨hl, _⟩; exact Or.inr hr; exact Or.inl hl)
                    have h1 := hother_fan1 a₁ ha₁_ne; omega
                  -- For any `h ∈ {h₁, h₂}` with `a ≠ kstar`, setting `x kstar = ck` makes `f` independent of `a`!
                  have hind_of_ctrl : ∀ (h : Fin S₀.size) (a : Fin (m + 1)) (ck maj : Bool),
                      a ≠ kstar →
                      ((S₀.program.lines h).left = .input a ∨ (S₀.program.lines h).right = .input a) →
                      (∀ x : Fin (m + 1) → Bool, x kstar = ck → S₀.program.eval x h = maj) →
                      ∀ a' : Fin m, kstar.succAbove a' = a → IndepOf (restrictFn f kstar ck) a' := by
                    intro h a ck maj ha_ne ha_read hctrl a' ha'
                    have huniq_read : ∀ u : Fin S₀.size, u ≠ h →
                        (S₀.program.lines u).left ≠ .input a ∧ (S₀.program.lines u).right ≠ .input a := by
                      intro u huh
                      have hfan1 := hother_fan1 a ha_ne
                      have hmem_h : h ∈ S₀.program.wireReaders (.input a) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_read⟩
                      constructor <;> intro hu_r
                      · have hmem_u : u ∈ S₀.program.wireReaders (.input a) :=
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hu_r⟩
                        exact huh (Finset.card_le_one_iff.mp (le_of_eq hfan1) hmem_u hmem_h)
                      · have hmem_u : u ∈ S₀.program.wireReaders (.input a) :=
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hu_r⟩
                        exact huh (Finset.card_le_one_iff.mp (le_of_eq hfan1) hmem_u hmem_h)
                    intro x
                    set y := kstar.insertNth (α := fun _ => Bool) ck x
                    set y' := kstar.insertNth (α := fun _ => Bool) ck (Function.update x a' (!(x a')))
                    have hyk : y kstar = ck := Fin.insertNth_apply_same ..
                    have hy'k : y' kstar = ck := Fin.insertNth_apply_same ..
                    have hagree : ∀ t : Fin (m + 1), t ≠ a → y' t = y t := by
                      intro t hta
                      induction t using Fin.succAboveCases kstar with
                      | x => simp [y, y', Fin.insertNth_apply_same]
                      | p t' =>
                          simp only [y, y', Fin.insertNth_apply_succAbove]
                          have ht'ne : t' ≠ a' := fun hEq => hta (by rw [← ha', hEq])
                          rw [Function.update_of_ne ht'ne]
                    have heval_eq : ∀ (idx : ℕ) (hidx : idx < S₀.size),
                        S₀.program.eval y' ⟨idx, hidx⟩ = S₀.program.eval y ⟨idx, hidx⟩ := by
                      intro idx
                      induction idx using Nat.strong_induction_on with
                      | ind idx ih' =>
                          intro hidx
                          let u : Fin S₀.size := ⟨idx, hidx⟩
                          by_cases huh : u = h
                          · subst huh; rw [hctrl y' hy'k, hctrl y hyk]
                          · rw [S₀.program.eval_eq_lines _ u, S₀.program.eval_eq_lines _ u]
                            have hno_u := huniq_read u huh
                            have htr : ∀ w : B2Wire (m + 1) S₀.size, b2WireLt w u → w ≠ .input a →
                                S₀.program.trace y' w = S₀.program.trace y w := by
                              intro w hwlt hwa
                              cases w with
                              | input t =>
                                  have hta : t ≠ a := fun hEq => hwa (congrArg B2Wire.input hEq)
                                  exact hagree t hta
                              | gate v => exact ih' v.val hwlt v.isLt
                            rw [htr _ (S₀.program.lines_left_lt u) hno_u.1,
                                htr _ (S₀.program.lines_right_lt u) hno_u.2]
                    have h1 := hC₀_comp y'
                    have h2 := hC₀_comp y
                    simp only [C₀, B2Circuit.eval, hw₀, B2Program.trace_gate] at h1 h2
                    rw [heval_eq u_out.val u_out.isLt, h2] at h1
                    exact bool_xor_inj h1.symm
                  obtain ⟨a₁', ha₁'⟩ := Fin.exists_succAbove_eq ha₁_ne
                  obtain ⟨a₂', ha₂'⟩ := Fin.exists_succAbove_eq ha₂_ne
                  have ha12'_ne : a₁' ≠ a₂' := fun heq => ha12_ne (by rw [← ha₁', ← ha₂', heq])
                  exact hno2 kstar ck₁ ck₂ a₁' a₂' (fun h => ha12'_ne (Prod.mk.inj h).2)
                    ⟨hind_of_ctrl h₁ a₁ ck₁ maj₁ ha₁_ne
                        (by rcases ha₁_lr with ⟨_, hr⟩ | ⟨hl, _⟩; exact Or.inr hr; exact Or.inl hl)
                        ha₁_ctrl a₁' ha₁',
                     hind_of_ctrl h₂ a₂ ck₂ maj₂ ha₂_ne
                        (by rcases ha₂_lr with ⟨_, hr⟩ | ⟨hl, _⟩; exact Or.inr hr; exact Or.inl hl)
                        ha₂_ctrl a₂' ha₂'⟩

/-- **All-Restrictions `U_2` `3`-Gate-Per-Step Elimination Predicate down to Base Dimension `r + 1`:** -/
inductive HasU2ElimTo (r : ℕ) : ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → Prop where
  | base {f : (Fin (r + 1) → Bool) → Bool} :
      HasQ23 f → NoTwoDrops f → HasU2ElimTo r f
  | step {n : ℕ} {f : (Fin (n + 1) → Bool) → Bool} :
      r + 1 ≤ n → HasQ23 f →
      (∀ (i : Fin (n + 1)) (c : Bool), HasU2ElimTo r (restrictFn f i c)) →
      HasU2ElimTo r f

theorem HasU2ElimTo.hasQ23 {r : ℕ} : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
    HasU2ElimTo r f → HasQ23 f
  | _, _, .base hq _ => hq
  | _, _, .step _ hq _ => hq

theorem HasU2ElimTo.nonconst {r : ℕ} (hr : 1 ≤ r) : ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
    HasU2ElimTo r f → ∃ x y : Fin n → Bool, f x ≠ f y
  | _, _, .base hq _ => hq.nonconst (by omega)
  | _, _, .step hrm hq _ => hq.nonconst (by omega)

/-- **BRAND-NEW `U_2` `3`-GATE-PER-STEP GATE ELIMINATION THEOREM (`3 * n - 2 * r - 1 ≤ C.size`):**
For EVERY `3 ≤ r`, EVERY `f : (Fin n → Bool) → Bool` satisfying `HasU2ElimTo r f`, EVERY polarity
`b`, and EVERY **all-AND-type** `B2Circuit n 1` computing `x ↦ xor b (f x)`:
**`3 * n - 2 * r - 1 ≤ C.size`** (eliminating **at least `3` binary gates per variable** from `n`
down to `r + 1`, then closing with `r + 2` gates at `r + 1`)! -/
theorem u2_allAnd_size_ge_of_hasU2ElimTo {r : ℕ} (hr : 3 ≤ r) :
    ∀ {n : ℕ} {f : (Fin n → Bool) → Bool},
      HasU2ElimTo r f →
      ∀ (b : Bool) (C : B2Circuit n 1),
        (∀ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true) →
        (∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) →
        3 * n - 2 * r - 1 ≤ C.size
  | _, _, .base hq hno2, b, C, hall, hcomp => by
      have h := HasQ23.u2_allAnd_size_ge_n_add_one hr hq hno2 b C hall hcomp
      omega
  | m + 1, f, .step hrm hq hrec, b, C, hall, hcomp => by
      suffices hmain : ∀ (s : ℕ) (b : Bool) (C : B2Circuit (m + 1) 1),
          C.size = s →
          (∀ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true) →
          (∀ x : Fin (m + 1) → Bool, C.eval x 0 = xor b (f x)) →
          3 * (m + 1) - 2 * r - 1 ≤ s from hmain C.size b C rfl hall hcomp
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih_s =>
          intro b C hsz hall hcomp
          let S₀ := b2SimplifyProgram (idSymInMap (m + 1)) C.program
          have hS₀_le : S₀.size ≤ s := by
            have h1 := b2SimplifyProgramOv_size_add_eliminated (idSymInMap (m + 1)) (fun _ => none) C.program
            change S₀.size + S₀.eliminated.card = C.size at h1; omega
          have hS₀_all : ∀ u : Fin S₀.size, isAndTypeB2Op (S₀.program.lines u).op = true :=
            b2SimplifyProgramOv_allAndType (idSymInMap (m + 1)) (fun _ => none) C.program hall
          have hS₀_norm (u : Fin S₀.size) :
              (S₀.program.lines u).left ≠ (S₀.program.lines u).right ∧
              isEssentialB2Op (S₀.program.lines u).op = true :=
            b2SimplifyProgramOv_normalized (idSymInMap (m + 1)) (fun _ => none) C.program u
          have hS₀_sound : ∀ x, (S₀.env (C.outputs 0)).eval S₀.program x = xor b (f x) := by
            intro x
            have h1 := b2SimplifyProgramOv_sound (idSymInMap (m + 1)) (fun _ => none) C.program x
              (fun _ _ h => by cases h) (C.outputs 0)
            have hin : (fun i => (idSymInMap (m + 1) i).eval .empty x) = x := by
              funext i; simp [idSymInMap, B2SymWire.eval]
            rw [hin] at h1; exact h1.trans (hcomp x)
          cases hout₀ : S₀.env (C.outputs 0) with
          | const c =>
              exfalso
              obtain ⟨x, y, hxy⟩ := hq.nonconst (by omega)
              have hx := hS₀_sound x; rw [hout₀] at hx
              have hy := hS₀_sound y; rw [hout₀] at hy
              simp only [B2SymWire.eval] at hx hy
              exact hxy (bool_xor_inj (hx.symm.trans hy))
          | wire neg₀ w₀ =>
              let C₀ : B2Circuit (m + 1) 1 := ⟨S₀.size, S₀.program, fun _ => w₀⟩
              have hC₀_comp : ∀ x, C₀.eval x 0 = xor (xor b neg₀) (f x) := by
                intro x
                have h1 := hS₀_sound x; rw [hout₀] at h1
                simp only [B2SymWire.eval] at h1
                change S₀.program.trace x w₀ = _
                have h2 := (bool_xor_eq_iff neg₀ (S₀.program.trace x w₀) (xor b (f x))).mp h1
                rw [h2]; cases b <;> cases neg₀ <;> cases f x <;> rfl
              cases hw₀ : w₀ with
              | input k => exact absurd hw₀ (hq.output_ne_input (by omega) hC₀_comp k)
              | gate u_out =>
                  by_cases hdead : ∃ v : Fin S₀.size, v ≠ u_out ∧ S₀.program.wireFanout (.gate v) = 0
                  · obtain ⟨v, hv_ne, hv_fan0⟩ := hdead
                    have hno_read : ∀ u : Fin S₀.size,
                        (S₀.program.lines u).left ≠ .gate v ∧ (S₀.program.lines u).right ≠ .gate v := by
                      intro u
                      have hempty : S₀.program.wireReaders (.gate v) = ∅ := Finset.card_eq_zero.mp hv_fan0
                      have hnot : u ∉ S₀.program.wireReaders (.gate v) := by rw [hempty]; simp
                      unfold B2Program.wireReaders at hnot
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
                      exact hnot
                    obtain ⟨k, hk, Q, ρ, hρ_ev, _, _, hnl⟩ :=
                      b2_exists_deleteDeadGate S₀.program v (by omega) hno_read
                    let C₁ : B2Circuit (m + 1) 1 := ⟨k, Q, fun _ => ρ (.gate u_out)⟩
                    have hC₁_comp : ∀ x, C₁.eval x 0 = xor (xor b neg₀) (f x) := by
                      intro x
                      change Q.trace x (ρ (.gate u_out)) = _
                      rw [hρ_ev x (.gate u_out) (fun h => hv_ne (by injection h with h'; exact h'.symm))]
                      simpa [C₀, B2Circuit.eval, hw₀] using hC₀_comp x
                    have hQ_all := allAnd_of_deleteDeadGate hk hS₀_all hnl
                    have hih := ih_s k (by omega) (xor b neg₀) C₁ rfl hQ_all hC₁_comp
                    omega
                  · push Not at hdead
                    have hpos : 0 < S₀.size := lt_of_le_of_lt (Nat.zero_le _) u_out.isLt
                    let g₀ : Fin S₀.size := ⟨0, hpos⟩
                    have hleft_in : ∃ i, (S₀.program.lines g₀).left = .input i := by
                      have hlt' := S₀.program.lines_left_lt g₀
                      cases hw : (S₀.program.lines g₀).left with
                      | input i => exact ⟨i, rfl⟩
                      | gate v => rw [hw] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
                    have hright_in : ∃ j, (S₀.program.lines g₀).right = .input j := by
                      have hlt' := S₀.program.lines_right_lt g₀
                      cases hw : (S₀.program.lines g₀).right with
                      | input j => exact ⟨j, rfl⟩
                      | gate v => rw [hw] at hlt'; exact absurd hlt' (Nat.not_lt_zero _)
                    obtain ⟨i, hi⟩ := hleft_in
                    obtain ⟨j, hj⟩ := hright_in
                    have hij : i ≠ j := fun h => (hS₀_norm g₀).1 (by rw [hi, hj, h])
                    obtain ⟨cL, cR, maj₀, hmin₀⟩ := andType_unique_minority_p6 (hS₀_all g₀)
                    -- `g₀ ≠ u_out` (else `f` only depends on `{i, j}`, contradicting `HasQ23` on `m + 1 ≥ 3` vars!)
                    have hg₀_ne_out : g₀ ≠ u_out := by
                      intro heq; subst heq
                      obtain ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩, ⟨a₃, d₃⟩, ⟨x₁₂, h₁₂⟩, ⟨x₁₃, h₁₃⟩, ⟨x₂₃, h₂₃⟩⟩ := hq i j hij
                      have hev_g0 : ∀ (x : Fin (m + 1) → Bool) (a d : Bool),
                          f (Function.update (Function.update x i a) j d) =
                            xor (xor b neg₀) ((S₀.program.lines g₀).op a d) := by
                        intro x a d
                        have h1 := hC₀_comp (Function.update (Function.update x i a) j d)
                        simp only [C₀, B2Circuit.eval, hw₀, B2Program.trace_gate] at h1
                        rw [S₀.program.eval_eq_lines, hi, hj, B2Program.trace_input, B2Program.trace_input,
                          Function.update_of_ne hij, Function.update_self, Function.update_self] at h1
                        exact (bool_xor_eq_iff (xor b neg₀) _ _).mp h1.symm
                      rw [hev_g0, hev_g0] at h₁₂; rw [hev_g0, hev_g0] at h₁₃; rw [hev_g0, hev_g0] at h₂₃
                      cases h1 : (S₀.program.lines g₀).op a₁ d₁ <;>
                        cases h2 : (S₀.program.lines g₀).op a₂ d₂ <;>
                        cases h3 : (S₀.program.lines g₀).op a₃ d₃ <;>
                        simp only [h1, h2, h3, ne_self_iff_false] at h₁₂ h₁₃ h₂₃
                    -- Helper: if setting `k := bk` eliminates `≥ 3` gates from `S₀.program`, close by `hrec k bk`!
                    have hfinish3 : ∀ (k : Fin (m + 1)) (bk : Bool) (u v : Fin S₀.size),
                        u ≠ g₀ → v ≠ g₀ → u ≠ v →
                        g₀ ∈ (b2SimplifyProgram (b2RestrictInMap k bk) S₀.program).eliminated →
                        u ∈ (b2SimplifyProgram (b2RestrictInMap k bk) S₀.program).eliminated →
                        v ∈ (b2SimplifyProgram (b2RestrictInMap k bk) S₀.program).eliminated →
                        3 * (m + 1) - 2 * r - 1 ≤ s := by
                      intro k bk u v hug hvg huv hgE huE hvE
                      let S₁ := b2SimplifyProgram (b2RestrictInMap k bk) S₀.program
                      have hcard3 : 3 ≤ S₁.eliminated.card := by
                        have hsub : ({g₀, u, v} : Finset (Fin S₀.size)) ⊆ S₁.eliminated := by
                          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                          rcases hw with rfl | rfl | rfl <;> assumption
                        have h3 : ({g₀, u, v} : Finset (Fin S₀.size)).card = 3 := by
                          rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
                          simp [hug.symm, hvg.symm]
                        rw [← h3]; exact Finset.card_le_card hsub
                      have hS₁_sound : ∀ x, (S₁.env w₀).eval S₁.program x =
                          xor (xor b neg₀) (restrictFn f k bk x) := by
                        intro x
                        have h1 := b2SimplifyProgramOv_sound (b2RestrictInMap k bk) (fun _ => none)
                          S₀.program x (fun _ _ h => by cases h) w₀
                        rw [b2RestrictInMap_eval] at h1
                        exact h1.trans (hC₀_comp (k.insertNth bk x))
                      cases hout₁ : S₁.env w₀ with
                      | const c =>
                          exfalso
                          obtain ⟨x, y, hxy⟩ := (hrec k bk).nonconst (by omega)
                          have hx := hS₁_sound x; rw [hout₁] at hx
                          have hy := hS₁_sound y; rw [hout₁] at hy
                          simp only [B2SymWire.eval] at hx hy
                          exact hxy (bool_xor_inj (hx.symm.trans hy))
                      | wire neg₁ w₁ =>
                          let C₁ : B2Circuit m 1 := ⟨S₁.size, S₁.program, fun _ => w₁⟩
                          have hC₁_all : ∀ w : Fin C₁.size, isAndTypeB2Op (C₁.program.lines w).op = true :=
                            b2SimplifyProgramOv_allAndType (b2RestrictInMap k bk) (fun _ => none) S₀.program hS₀_all
                          have hC₁_comp : ∀ x, C₁.eval x 0 = xor (xor (xor b neg₀) neg₁) (restrictFn f k bk x) := by
                            intro x
                            have h1 := hS₁_sound x; rw [hout₁] at h1
                            simp only [B2SymWire.eval] at h1
                            change S₁.program.trace x w₁ = _
                            have h2 := (bool_xor_eq_iff neg₁ (S₁.program.trace x w₁) _).mp h1
                            rw [h2]; cases xor b neg₀ <;> cases neg₁ <;> cases restrictFn f k bk x <;> rfl
                          have hih := u2_allAnd_size_ge_of_hasU2ElimTo hr (hrec k bk)
                            (xor (xor b neg₀) neg₁) C₁ hC₁_all hC₁_comp
                          have hacc := b2SimplifyProgramOv_size_add_eliminated (b2RestrictInMap k bk)
                            (fun _ => none) S₀.program
                          change S₁.size + S₁.eliminated.card = S₀.size at hacc
                          change 3 * m - 2 * r - 1 ≤ S₁.size at hih
                          omega
                    -- Facts for restricting `i := cL` or `j := cR`: both kill `g₀` to `.const maj₀`!
                    have hkill_i_in : (b2SimplifyProgram (b2RestrictInMap i cL) S₀.program).env (.input i) = .const cL :=
                      b2SimplifyProgramOv_env_input_const _ i cL (b2RestrictInMap_self i cL) _ S₀.program
                    have hkill_i_g0_const : (b2SimplifyProgram (b2RestrictInMap i cL) S₀.program).env (.gate g₀) = .const maj₀ :=
                      b2SimplifyProgramOv_env_gate_const_of_ctrl_left _ S₀.program g₀ cL maj₀
                        (andType_ctrl_left_p6 hmin₀) (by rw [hi]; exact hkill_i_in)
                    have hkill_i_g0 : g₀ ∈ (b2SimplifyProgram (b2RestrictInMap i cL) S₀.program).eliminated :=
                      b2SimplifyProgramOv_elim_of_env_const_p6 _ _ S₀.program g₀ maj₀ hkill_i_g0_const
                    have hkill_j_in : (b2SimplifyProgram (b2RestrictInMap j cR) S₀.program).env (.input j) = .const cR :=
                      b2SimplifyProgramOv_env_input_const _ j cR (b2RestrictInMap_self j cR) _ S₀.program
                    have hkill_j_g0_const : (b2SimplifyProgram (b2RestrictInMap j cR) S₀.program).env (.gate g₀) = .const maj₀ :=
                      b2SimplifyProgramOv_env_gate_const_of_ctrl_right _ S₀.program g₀ cR maj₀
                        (andType_ctrl_right_p6 hmin₀) (by rw [hj]; exact hkill_j_in)
                    have hkill_j_g0 : g₀ ∈ (b2SimplifyProgram (b2RestrictInMap j cR) S₀.program).eliminated :=
                      b2SimplifyProgramOv_elim_of_env_const_p6 _ _ S₀.program g₀ maj₀ hkill_j_g0_const
                    have helim_read_i : ∀ u : Fin S₀.size,
                        ((S₀.program.lines u).left = .input i ∨ (S₀.program.lines u).right = .input i) →
                        u ∈ (b2SimplifyProgram (b2RestrictInMap i cL) S₀.program).eliminated := fun u hr =>
                      b2SimplifyProgramOv_elim_of_const_arg _ _ S₀.program u cL
                        (by rcases hr with h | h <;> [exact Or.inl (by rw [h]; exact hkill_i_in); exact Or.inr (by rw [h]; exact hkill_i_in)])
                    have helim_read_j : ∀ u : Fin S₀.size,
                        ((S₀.program.lines u).left = .input j ∨ (S₀.program.lines u).right = .input j) →
                        u ∈ (b2SimplifyProgram (b2RestrictInMap j cR) S₀.program).eliminated := fun u hr =>
                      b2SimplifyProgramOv_elim_of_const_arg _ _ S₀.program u cR
                        (by rcases hr with h | h <;> [exact Or.inl (by rw [h]; exact hkill_j_in); exact Or.inr (by rw [h]; exact hkill_j_in)])
                    have helim_read_g0_i : ∀ u : Fin S₀.size,
                        ((S₀.program.lines u).left = .gate g₀ ∨ (S₀.program.lines u).right = .gate g₀) →
                        u ∈ (b2SimplifyProgram (b2RestrictInMap i cL) S₀.program).eliminated := fun u hr =>
                      b2SimplifyProgramOv_elim_of_const_arg _ _ S₀.program u maj₀
                        (by rcases hr with h | h <;> [exact Or.inl (by rw [h]; exact hkill_i_g0_const); exact Or.inr (by rw [h]; exact hkill_i_g0_const)])
                    have helim_read_g0_j : ∀ u : Fin S₀.size,
                        ((S₀.program.lines u).left = .gate g₀ ∨ (S₀.program.lines u).right = .gate g₀) →
                        u ∈ (b2SimplifyProgram (b2RestrictInMap j cR) S₀.program).eliminated := fun u hr =>
                      b2SimplifyProgramOv_elim_of_const_arg _ _ S₀.program u maj₀
                        (by rcases hr with h | h <;> [exact Or.inl (by rw [h]; exact hkill_j_g0_const); exact Or.inr (by rw [h]; exact hkill_j_g0_const)])
                    -- `g₀ ≠ u_out` has a reader `g₂`!
                    have hg2_ex : ∃ g₂ : Fin S₀.size, g₂ ≠ g₀ ∧
                        ((S₀.program.lines g₂).left = .gate g₀ ∨ (S₀.program.lines g₂).right = .gate g₀) := by
                      have hpos2 : 0 < S₀.program.wireFanout (.gate g₀) := by
                        have := hdead g₀ hg₀_ne_out; omega
                      obtain ⟨g₂, hg₂⟩ := Finset.card_pos.mp hpos2
                      have hr2 := (Finset.mem_filter.mp hg₂).2
                      have hne2 : g₂ ≠ g₀ := by
                        rintro rfl
                        rcases hr2 with h | h
                        · have hlt' := S₀.program.lines_left_lt g₀; rw [h] at hlt'; exact lt_irrefl _ hlt'
                        · have hlt' := S₀.program.lines_right_lt g₀; rw [h] at hlt'; exact lt_irrefl _ hlt'
                      exact ⟨g₂, hne2, hr2⟩
                    obtain ⟨g₂, hg₂_ne, hg₂_read⟩ := hg2_ex
                    -- By `HasQ23`, `{i, j}` has another reader `g₁ ≠ g₀`!
                    obtain ⟨g₁, hg₁_ne, hg₁_read⟩ :=
                      hq.exists_other_reader_of_input_gate (by omega) hC₀_comp g₀ hij hi hj
                    -- Shared handler when `g₁` reads `x_i` OR `x_j`!
                    have hhandle : ∀ (g₁ : Fin S₀.size) (hg₁_ne : g₁ ≠ g₀),
                        (((S₀.program.lines g₁).left = .input i ∨ (S₀.program.lines g₁).right = .input i) ∨
                         ((S₀.program.lines g₁).left = .input j ∨ (S₀.program.lines g₁).right = .input j)) →
                        3 * (m + 1) - 2 * r - 1 ≤ s := by
                      intro g₁ hg₁_ne hg₁_r
                      by_cases h12 : g₁ ≠ g₂
                      · rcases hg₁_r with hri | hrj
                        · exact hfinish3 i cL g₁ g₂ hg₁_ne hg₂_ne h12 hkill_i_g0 (helim_read_i g₁ hri) (helim_read_g0_i g₂ hg₂_read)
                        · exact hfinish3 j cR g₁ g₂ hg₁_ne hg₂_ne h12 hkill_j_g0 (helim_read_j g₁ hrj) (helim_read_g0_j g₂ hg₂_read)
                      · push Not at h12; subst h12
                        -- Now `g₁ = g₂`: `g₁` reads `.gate g₀` AND (`.input i` OR `.input j`)!
                        by_cases hg0_fan2 : ∃ g₂' : Fin S₀.size, g₂' ≠ g₀ ∧ g₂' ≠ g₁ ∧
                            ((S₀.program.lines g₂').left = .gate g₀ ∨ (S₀.program.lines g₂').right = .gate g₀)
                        · obtain ⟨g₂', hg₂'_ne0, hg₂'_ne1, hg₂'_r⟩ := hg0_fan2
                          rcases hg₁_r with hri | hrj
                          · exact hfinish3 i cL g₁ g₂' hg₁_ne hg₂'_ne0 hg₂'_ne1.symm
                              hkill_i_g0 (helim_read_i g₁ hri) (helim_read_g0_i g₂' hg₂'_r)
                          · exact hfinish3 j cR g₁ g₂' hg₁_ne hg₂'_ne0 hg₂'_ne1.symm
                              hkill_j_g0 (helim_read_j g₁ hrj) (helim_read_g0_j g₂' hg₂'_r)
                        · push Not at hg0_fan2
                          -- `g₁` is the UNIQUE reader of `.gate g₀`!
                          -- Then by `HasQ23`, there MUST exist `g₃ ∉ {g₀, g₁}` reading `.input i` OR `.input j`!
                          have hex_g3 : ∃ g₃ : Fin S₀.size, g₃ ≠ g₀ ∧ g₃ ≠ g₁ ∧
                              (((S₀.program.lines g₃).left = .input i ∨ (S₀.program.lines g₃).right = .input i) ∨
                               ((S₀.program.lines g₃).left = .input j ∨ (S₀.program.lines g₃).right = .input j)) := by
                            by_contra hno3
                            push Not at hno3
                            -- Both `g₀` and `g₁` depend ONLY on `(x_i, x_j)`!
                            have hg1_only_ij : ∃ f1 : Bool → Bool → Bool, ∀ (x : Fin (m + 1) → Bool),
                                S₀.program.eval x g₁ = f1 (x i) (x j) := by
                              have hg0_ev : ∀ x : Fin (m + 1) → Bool, S₀.program.eval x g₀ = (S₀.program.lines g₀).op (x i) (x j) := by
                                intro x; rw [S₀.program.eval_eq_lines, hi, hj]; rfl
                              rcases hg₂_read with hLg0 | hRg0
                              · rcases hg₁_r with (hLi | hRi) | (hLj | hRj)
                                · rw [hLg0] at hLi; cases hLi
                                · refine ⟨fun xi xj => (S₀.program.lines g₁).op ((S₀.program.lines g₀).op xi xj) xi, fun x => ?_⟩
                                  rw [S₀.program.eval_eq_lines, hLg0, hRi, B2Program.trace_gate, B2Program.trace_input, hg0_ev]
                                · rw [hLg0] at hLj; cases hLj
                                · refine ⟨fun xi xj => (S₀.program.lines g₁).op ((S₀.program.lines g₀).op xi xj) xj, fun x => ?_⟩
                                  rw [S₀.program.eval_eq_lines, hLg0, hRj, B2Program.trace_gate, B2Program.trace_input, hg0_ev]
                              · rcases hg₁_r with (hLi | hRi) | (hLj | hRj)
                                · refine ⟨fun xi xj => (S₀.program.lines g₁).op xi ((S₀.program.lines g₀).op xi xj), fun x => ?_⟩
                                  rw [S₀.program.eval_eq_lines, hLi, hRg0, B2Program.trace_gate, B2Program.trace_input, hg0_ev]
                                · rw [hRg0] at hRi; cases hRi
                                · refine ⟨fun xi xj => (S₀.program.lines g₁).op xj ((S₀.program.lines g₀).op xi xj), fun x => ?_⟩
                                  rw [S₀.program.eval_eq_lines, hLj, hRg0, B2Program.trace_gate, B2Program.trace_input, hg0_ev]
                                · rw [hRg0] at hRj; cases hRj
                            obtain ⟨f1, hf1⟩ := hg1_only_ij
                            obtain ⟨⟨a₁, d₁⟩, ⟨a₂, d₂⟩, ⟨a₃, d₃⟩, ⟨x₁₂, h₁₂⟩, ⟨x₁₃, h₁₃⟩, ⟨x₂₃, h₂₃⟩⟩ := hq i j hij
                            have hsame_cof : ∀ (a d a' d' : Bool), f1 a d = f1 a' d' →
                                ∀ x : Fin (m + 1) → Bool,
                                  f (Function.update (Function.update x i a) j d) =
                                    f (Function.update (Function.update x i a') j d') := by
                              intro a d a' d' hfeq x
                              set y₁ := Function.update (Function.update x i a) j d
                              set y₂ := Function.update (Function.update x i a') j d'
                              have hg1_eq : S₀.program.eval y₁ g₁ = S₀.program.eval y₂ g₁ := by
                                rw [hf1, hf1]
                                simp only [y₁, y₂, Function.update_of_ne hij, Function.update_self]
                                exact hfeq
                              have hall_v : ∀ (idx : ℕ) (hidx : idx < S₀.size),
                                  (⟨idx, hidx⟩ : Fin S₀.size) ≠ g₀ →
                                  S₀.program.eval y₁ ⟨idx, hidx⟩ = S₀.program.eval y₂ ⟨idx, hidx⟩ := by
                                intro idx
                                induction idx using Nat.strong_induction_on with
                                | ind idx ih_v =>
                                    intro hidx hne0
                                    let u : Fin S₀.size := ⟨idx, hidx⟩
                                    by_cases hu1 : u = g₁
                                    · subst hu1; exact hg1_eq
                                    · have hno_u := hno3 u hne0 hu1
                                      have hno_g0 := hg0_fan2 u hne0 hu1
                                      rw [S₀.program.eval_eq_lines _ u, S₀.program.eval_eq_lines _ u]
                                      have htr : ∀ w : B2Wire (m + 1) S₀.size, b2WireLt w u →
                                          w ≠ .input i → w ≠ .input j → w ≠ .gate g₀ →
                                          S₀.program.trace y₁ w = S₀.program.trace y₂ w := by
                                        intro w hwlt hwi hwj hwg0
                                        cases w with
                                        | input t =>
                                            have hti : t ≠ i := fun h => hwi (congrArg B2Wire.input h)
                                            have htj : t ≠ j := fun h => hwj (congrArg B2Wire.input h)
                                            simp [y₁, y₂, B2Program.trace_input, Function.update_of_ne hti, Function.update_of_ne htj]
                                        | gate v =>
                                            have hv0 : v ≠ g₀ := fun h => hwg0 (congrArg B2Wire.gate h)
                                            exact ih_v v.val hwlt v.isLt hv0
                                      rw [htr _ (S₀.program.lines_left_lt u) hno_u.1.1 hno_u.2.1 hno_g0.1,
                                          htr _ (S₀.program.lines_right_lt u) hno_u.1.2 hno_u.2.2 hno_g0.2]
                              have hc1 := hC₀_comp y₁; have hc2 := hC₀_comp y₂
                              simp only [C₀, B2Circuit.eval, hw₀, B2Program.trace_gate] at hc1 hc2
                              rw [hall_v u_out.val u_out.isLt hg₀_ne_out.symm, hc2] at hc1
                              exact bool_xor_inj hc1.symm
                            cases hb1 : f1 a₁ d₁ <;> cases hb2 : f1 a₂ d₂ <;> cases hb3 : f1 a₃ d₃
                            · exact h₁₂ (hsame_cof a₁ d₁ a₂ d₂ (by rw [hb1, hb2]) x₁₂)
                            · exact h₁₂ (hsame_cof a₁ d₁ a₂ d₂ (by rw [hb1, hb2]) x₁₂)
                            · exact h₁₃ (hsame_cof a₁ d₁ a₃ d₃ (by rw [hb1, hb3]) x₁₃)
                            · exact h₂₃ (hsame_cof a₂ d₂ a₃ d₃ (by rw [hb2, hb3]) x₂₃)
                            · exact h₂₃ (hsame_cof a₂ d₂ a₃ d₃ (by rw [hb2, hb3]) x₂₃)
                            · exact h₁₃ (hsame_cof a₁ d₁ a₃ d₃ (by rw [hb1, hb3]) x₁₃)
                            · exact h₁₂ (hsame_cof a₁ d₁ a₂ d₂ (by rw [hb1, hb2]) x₁₂)
                            · exact h₁₂ (hsame_cof a₁ d₁ a₂ d₂ (by rw [hb1, hb2]) x₁₂)
                          obtain ⟨g₃, hg₃_ne0, hg₃_ne1, hg₃_r⟩ := hex_g3
                          rcases hg₃_r with h3i | h3j
                          · exact hfinish3 i cL g₁ g₃ hg₁_ne hg₃_ne0 hg₃_ne1.symm
                              hkill_i_g0 (helim_read_g0_i g₁ hg₂_read) (helim_read_i g₃ h3i)
                          · exact hfinish3 j cR g₁ g₃ hg₁_ne hg₃_ne0 hg₃_ne1.symm
                              hkill_j_g0 (helim_read_g0_j g₁ hg₂_read) (helim_read_j g₃ h3j)
                    rcases hg₁_read with h1 | h2 | h3 | h4
                    · exact hhandle g₁ hg₁_ne (Or.inl (Or.inl h1))
                    · exact hhandle g₁ hg₁_ne (Or.inl (Or.inr h2))
                    · exact hhandle g₁ hg₁_ne (Or.inr (Or.inl h3))
                    · exact hhandle g₁ hg₁_ne (Or.inr (Or.inr h4))

/-! ### 3d. Bit-Parallel `k = 6` `HasQ23` & `NoTwoDrops` Certificates on `15`-Bit `tt15NearPLoP6` → `275` Binary / `283` Total `U_2` -/

private theorem one_shiftLeft_eq_pow (n : ℕ) : (1 <<< n) = 2 ^ n :=
  (Nat.shiftLeft_eq 1 n).trans (Nat.one_mul _)

private def tt15NearPLoP6 : ℕ := tt16NearPValP6 &&& ((1 <<< 32768) - 1)

private theorem tt15NearPLoP6_testBit_eq (t : ℕ) (ht : t < 32768) :
    tt15NearPLoP6.testBit t = isValidSecpXNat (baseNat17P6 + t) := by
  unfold tt15NearPLoP6
  have hpow := one_shiftLeft_eq_pow 32768
  rw [Nat.testBit_and, hpow, Nat.testBit_two_pow_sub_one]
  simp only [ht, decide_true, Bool.and_true]
  exact tt16NearPValP6_testBit_eq t (by omega)

private def repBlockP6 (block stride : ℕ) : ℕ → ℕ
  | 0 => block
  | k + 1 => repBlockP6 (block ||| (block <<< stride)) (2 * stride) k

private def maskZero15P6 (d : ℕ) : ℕ :=
  repBlockP6 ((1 <<< (1 <<< d)) - 1) (1 <<< (d + 1)) (14 - d)

private theorem repBlockP6_testBit :
    ∀ (k block s : ℕ) (P : ℕ → Bool),
      block < 2 ^ s →
      (∀ j < s, block.testBit j = P j) →
      (∀ j, P (j + s) = P j) →
      ∀ x : ℕ, (repBlockP6 block s k).testBit x = (decide (x < s * 2 ^ k) && P x)
  | 0, block, s, P, hlt, hbase, _, x => by
      simp only [repBlockP6, pow_zero, mul_one]
      by_cases hx : x < s
      · simp [hx, hbase x hx]
      · simp only [hx, decide_false, Bool.false_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
  | k + 1, block, s, P, hlt, hbase, hper, x => by
      unfold repBlockP6
      have hlt' : block ||| (block <<< s) < 2 ^ (2 * s) := by
        refine Nat.or_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (show s ≤ 2 * s by omega))) ?_
        rw [Nat.shiftLeft_eq, two_mul, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos s)
      have hbase' : ∀ j < 2 * s, (block ||| (block <<< s)).testBit j = P j := by
        intro j hj
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hjs : j < s
        · have hnot : ¬ (s ≤ j) := by omega
          simp [hnot, hbase j hjs]
        · have hge : s ≤ j := by omega
          have hhi : block.testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge))
          have hsub : j - s < s := by omega
          rw [hhi, Bool.false_or]; simp only [hge, decide_true, Bool.true_and, hbase (j - s) hsub]
          have heq : (j - s) + s = j := by omega
          rw [← hper (j - s), heq]
      have hper' : ∀ j, P (j + 2 * s) = P j := fun j => by
        rw [show j + 2 * s = (j + s) + s by omega, hper, hper]
      have ih := repBlockP6_testBit k (block ||| (block <<< s)) (2 * s) P hlt' hbase' hper' x
      have hsize : (2 * s) * 2 ^ k = s * 2 ^ (k + 1) := by
        rw [pow_succ']
        ac_rfl
      rw [ih, hsize]

private theorem testBit_maskZero15P6 (d : ℕ) (hd : d < 15) (x : ℕ) :
    (maskZero15P6 d).testBit x = (decide (x < 32768) && !(x.testBit d)) := by
  unfold maskZero15P6
  have hp1 : (1 <<< d) = 2 ^ d := by simp [Nat.shiftLeft_eq]
  have hp2 : (1 <<< (d + 1)) = 2 ^ (d + 1) := by simp [Nat.shiftLeft_eq]
  have hp3 : (1 <<< (2 ^ d)) = 2 ^ (2 ^ d) := by simp [Nat.shiftLeft_eq]
  rw [hp1, hp2, hp3]
  have hlt : 2 ^ (2 ^ d) - 1 < 2 ^ (2 ^ (d + 1)) := by
    have h1 : 2 ^ (2 ^ d) - 1 < 2 ^ (2 ^ d) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hbase : ∀ j < 2 ^ (d + 1), (2 ^ (2 ^ d) - 1).testBit j = !(j.testBit d) := by
    intro j hj
    rw [Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hjd : j < 2 ^ d
    · have hdiv0 : j / 2 ^ d = 0 := Nat.div_eq_of_lt hjd
      simp [hjd, hdiv0]
    · have hdiv1 : j / 2 ^ d = 1 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
        have hlo : 1 ≤ j / 2 ^ d := Nat.div_pos (by omega) (Nat.two_pow_pos d)
        have hhi : j / 2 ^ d < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      simp [hjd, hdiv1]
  have hper : ∀ j, (!((j + 2 ^ (d + 1)).testBit d)) = !(j.testBit d) := by
    intro j
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
    rw [h2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d)]
    simp
  have hrep := repBlockP6_testBit (14 - d) (2 ^ (2 ^ d) - 1) (2 ^ (d + 1)) (fun j => !(j.testBit d)) hlt hbase hper x
  rw [hrep]
  have hmul : 2 ^ (d + 1) * 2 ^ (14 - d) = 32768 := by
    rw [← pow_add, show d + 1 + (14 - d) = 15 by omega]; decide
  rw [hmul]

private def foldOrP6 (v M : ℕ) : ℕ := M ||| (M >>> (1 <<< v))

private theorem nat_add_two_pow_eq_or {y v : ℕ} (hy : y.testBit v = false) :
    y + 2 ^ v = y ||| (1 <<< v) := by
  have hpow : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  have hand0 : y &&& 2 ^ v = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkv : v = k
    · subst hkv; simp [hy]
    · simp [hkv]
  let w := y + 2 ^ v
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  have hyw : y < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right ..) hw
  have hvw : 2 ^ v < 2 ^ w := lt_of_le_of_lt (Nat.le_add_left ..) hw
  let x := BitVec.ofNatLT y hyw
  let z := BitVec.ofNatLT (2 ^ v) hvw
  have hdisjoint : x &&& z = 0 := by
    apply BitVec.eq_of_toNat_eq
    simpa [x, z] using hand0
  have heq := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero x z hdisjoint)
  have hsum : y + 2 ^ v < 2 ^ w := hw
  simpa [x, z, Nat.mod_eq_of_lt hsum] using heq

private theorem testBit_foldOrP6 {v M y : ℕ} (hy : y.testBit v = false) :
    (foldOrP6 v M).testBit y = true ↔ M.testBit y = true ∨ M.testBit (y ||| (1 <<< v)) = true := by
  rw [foldOrP6, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight]
  have hshift : (1 <<< v) = 2 ^ v := by rw [Nat.shiftLeft_eq, one_mul]
  have hadd : (1 <<< v) + y = y ||| (1 <<< v) := by
    rw [Nat.add_comm]
    exact (congrArg (y + ·) hshift).trans (nat_add_two_pow_eq_or hy)
  rw [hadd]

private def foldOrListP6 : List ℕ → ℕ → ℕ
  | [], M => M
  | v :: rest, M => foldOrListP6 rest (foldOrP6 v M)

private theorem testBit_foldOrListP6 : ∀ (L : List ℕ) (M y : ℕ),
    L.Nodup → (∀ v ∈ L, y.testBit v = false) →
    ((foldOrListP6 L M).testBit y = true ↔
      ∃ z : ℕ, (∀ k, k ∉ L → z.testBit k = y.testBit k) ∧ M.testBit z = true)
  | [], M, y, _, _ => by
      simp only [foldOrListP6, List.not_mem_nil, not_false_eq_true, forall_const]
      constructor
      · intro h; exact ⟨y, fun _ => rfl, h⟩
      · rintro ⟨z, hz, hm⟩; rw [Nat.eq_of_testBit_eq hz] at hm; exact hm
  | v :: rest, M, y, hnd, hy => by
      have hv_not : v ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hyv : y.testBit v = false := hy v (List.mem_cons_self ..)
      have hy_rest : ∀ w ∈ rest, y.testBit w = false := fun w hw => hy w (List.mem_cons_of_mem _ hw)
      rw [foldOrListP6, testBit_foldOrListP6 rest (foldOrP6 v M) y hrest_nd hy_rest]
      constructor
      · rintro ⟨z, hz, hfold⟩
        have hzv : z.testBit v = false := (hz v hv_not).trans hyv
        rcases (testBit_foldOrP6 hzv).mp hfold with hm0 | hm1
        · exact ⟨z, fun k hk => hz k (fun h => hk (List.mem_cons_of_mem _ h)), hm0⟩
        · refine ⟨z ||| (1 <<< v), fun k hk => ?_, hm1⟩
          have hkv : v ≠ k := fun h => hk (h ▸ List.mem_cons_self ..)
          have hkrest : k ∉ rest := fun h => hk (List.mem_cons_of_mem _ h)
          have hpow : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
          rw [Nat.testBit_or, hpow, Nat.testBit_two_pow]
          simp [hkv, hz k hkrest]
      · rintro ⟨z, hz, hm⟩
        by_cases hzv : z.testBit v = true
        · let z0 := z ^^^ (1 <<< v)
          have hpow : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
          have hz0_v : z0.testBit v = false := by
            simp [z0, Nat.testBit_xor, hpow, hzv]
          have hz0_or : z0 ||| (1 <<< v) = z := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_or, hpow, Nat.testBit_two_pow]
            by_cases hvk : v = k
            · subst hvk; simp [hzv]
            · simp [z0, Nat.testBit_xor, hpow, hvk]
          refine ⟨z0, fun k hk => ?_, (testBit_foldOrP6 hz0_v).mpr (Or.inr (by rwa [hz0_or]))⟩
          by_cases hvk : v = k
          · subst hvk; rw [hz0_v, hyv]
          · have hnot : k ∉ v :: rest := by simp [Ne.symm hvk, hk]
            simp [z0, Nat.testBit_xor, hpow, hvk, hz k hnot]
        · have hzv0 : z.testBit v = false := by cases h : z.testBit v <;> simp_all
          refine ⟨z, fun k hk => ?_, (testBit_foldOrP6 hzv0).mpr (Or.inl hm)⟩
          by_cases hvk : v = k
          · subst hvk; rw [hzv0, hyv]
          · exact hz k (by simp [Ne.symm hvk, hk])

private def maskList15P6 : List ℕ → ℕ
  | [] => (1 <<< 32768) - 1
  | v :: rest => maskList15P6 rest &&& maskZero15P6 v

private theorem testBit_maskList15P6 : ∀ (L : List ℕ) (_hlt : ∀ v ∈ L, v < 15) (x : ℕ),
    (maskList15P6 L).testBit x = true ↔ x < 32768 ∧ ∀ v ∈ L, x.testBit v = false
  | [], _, x => by
      unfold maskList15P6
      have hpow := one_shiftLeft_eq_pow 32768
      rw [hpow, Nat.testBit_two_pow_sub_one]; simp
  | v :: rest, hlt, x => by
      have hv : v < 15 := hlt v (List.mem_cons_self ..)
      have hrest : ∀ w ∈ rest, w < 15 := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
      unfold maskList15P6
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskList15P6 rest hrest x, testBit_maskZero15P6 v hv x]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.mem_cons, forall_eq_or_imp]
      tauto

private def checkQ23DFSP6 : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, d01, d02, d03, d12, d13, d23, vmask =>
      let tri := (d01 &&& d02 &&& d12) ||| (d01 &&& d03 &&& d13) |||
                 (d02 &&& d03 &&& d23) ||| (d12 &&& d13 &&& d23)
      (tri &&& vmask) == vmask
  | [], _ + 1, _, _, _, _, _, _, _ => true
  | v :: rest, r + 1, d01, d02, d03, d12, d13, d23, vmask =>
      checkQ23DFSP6 rest r
        (foldOrP6 v d01) (foldOrP6 v d02) (foldOrP6 v d03)
        (foldOrP6 v d12) (foldOrP6 v d13) (foldOrP6 v d23)
        (vmask &&& maskZero15P6 v) &&
      checkQ23DFSP6 rest (r + 1) d01 d02 d03 d12 d13 d23 vmask

private theorem checkQ23DFSP6_sound :
    ∀ (others : List ℕ) (rem : ℕ) (d01 d02 d03 d12 d13 d23 vmask : ℕ),
      checkQ23DFSP6 others rem d01 d02 d03 d12 d13 d23 vmask = true →
      ∀ (T : List ℕ), T.Sublist others → T.length = rem →
      ∀ y : ℕ, (vmask &&& maskList15P6 T).testBit y = true →
        (((foldOrListP6 T d01 &&& foldOrListP6 T d02 &&& foldOrListP6 T d12) |||
          (foldOrListP6 T d01 &&& foldOrListP6 T d03 &&& foldOrListP6 T d13) |||
          (foldOrListP6 T d02 &&& foldOrListP6 T d03 &&& foldOrListP6 T d23) |||
          (foldOrListP6 T d12 &&& foldOrListP6 T d13 &&& foldOrListP6 T d23)).testBit y = true)
  | _, 0, d01, d02, d03, d12, d13, d23, vmask, hchk, T, _, hlen, y, hy => by
      have hT : T = [] := List.eq_nil_of_length_eq_zero hlen
      subst hT
      simp only [checkQ23DFSP6, beq_iff_eq] at hchk
      simp only [foldOrListP6]
      have hyv : vmask.testBit y = true := by
        rw [Nat.testBit_and, Bool.and_eq_true] at hy; exact hy.1
      have htb := congrArg (fun m => m.testBit y) hchk
      rw [Nat.testBit_and, hyv, Bool.and_true] at htb
      exact htb
  | [], r + 1, _, _, _, _, _, _, _, _, T, hsub, hlen, _, _ => by
      have hT := List.sublist_nil.mp hsub; subst hT; simp at hlen
  | v :: rest, r + 1, d01, d02, d03, d12, d13, d23, vmask, hchk, T, hsub, hlen, y, hy => by
      simp only [checkQ23DFSP6, Bool.and_eq_true] at hchk
      cases hsub with
      | cons _ hsub' =>
          exact checkQ23DFSP6_sound rest (r + 1) d01 d02 d03 d12 d13 d23 vmask hchk.2 T hsub' hlen y hy
      | cons_cons _ hsub' =>
          rename_i T'
          have hlen' : T'.length = r := by simp at hlen; omega
          have hy' : ((vmask &&& maskZero15P6 v) &&& maskList15P6 T').testBit y = true := by
            simp only [maskList15P6, Nat.testBit_and, Bool.and_eq_true] at hy ⊢
            exact ⟨⟨hy.1, hy.2.2⟩, hy.2.1⟩
          exact checkQ23DFSP6_sound rest r
            (foldOrP6 v d01) (foldOrP6 v d02) (foldOrP6 v d03)
            (foldOrP6 v d12) (foldOrP6 v d13) (foldOrP6 v d23)
            (vmask &&& maskZero15P6 v) hchk.1 T' hsub' hlen' y hy'

private def checkQ23PairP6 (a b : ℕ) : Bool :=
  let m_ab := maskZero15P6 a &&& maskZero15P6 b
  let t00 := tt15NearPLoP6 &&& m_ab
  let t10 := (tt15NearPLoP6 >>> (1 <<< a)) &&& m_ab
  let t01 := (tt15NearPLoP6 >>> (1 <<< b)) &&& m_ab
  let t11 := (tt15NearPLoP6 >>> ((1 <<< a) + (1 <<< b))) &&& m_ab
  let others := (List.range 15).filter fun v => v != a && v != b
  checkQ23DFSP6 others 4 (t00 ^^^ t10) (t00 ^^^ t01) (t00 ^^^ t11) (t10 ^^^ t01) (t10 ^^^ t11) (t01 ^^^ t11) m_ab

private def checkQ23RowP6 (a : ℕ) : Bool :=
  (List.range 15).all fun b => !(a < b) || checkQ23PairP6 a b

private theorem checkQ23RowP6_0  : checkQ23RowP6 0  = true := by decide +kernel
private theorem checkQ23RowP6_1  : checkQ23RowP6 1  = true := by decide +kernel
private theorem checkQ23RowP6_2  : checkQ23RowP6 2  = true := by decide +kernel
private theorem checkQ23RowP6_3  : checkQ23RowP6 3  = true := by decide +kernel
private theorem checkQ23RowP6_4  : checkQ23RowP6 4  = true := by decide +kernel
private theorem checkQ23RowP6_5  : checkQ23RowP6 5  = true := by decide +kernel
private theorem checkQ23RowP6_6  : checkQ23RowP6 6  = true := by decide +kernel
private theorem checkQ23RowP6_7  : checkQ23RowP6 7  = true := by decide +kernel
private theorem checkQ23RowP6_8  : checkQ23RowP6 8  = true := by decide +kernel
private theorem checkQ23RowP6_9  : checkQ23RowP6 9  = true := by decide +kernel
private theorem checkQ23RowP6_10 : checkQ23RowP6 10 = true := by decide +kernel
private theorem checkQ23RowP6_11 : checkQ23RowP6 11 = true := by decide +kernel
private theorem checkQ23RowP6_12 : checkQ23RowP6 12 = true := by decide +kernel
private theorem checkQ23RowP6_13 : checkQ23RowP6 13 = true := by decide +kernel
private theorem checkQ23RowP6_14 : checkQ23RowP6 14 = true := by decide +kernel

private theorem checkQ23PairP6_all {a b : ℕ} (ha : a < 15) (hb : b < 15) (hab : a < b) :
    checkQ23PairP6 a b = true := by
  have hrow : checkQ23RowP6 a = true := by
    interval_cases a
    · exact checkQ23RowP6_0
    · exact checkQ23RowP6_1
    · exact checkQ23RowP6_2
    · exact checkQ23RowP6_3
    · exact checkQ23RowP6_4
    · exact checkQ23RowP6_5
    · exact checkQ23RowP6_6
    · exact checkQ23RowP6_7
    · exact checkQ23RowP6_8
    · exact checkQ23RowP6_9
    · exact checkQ23RowP6_10
    · exact checkQ23RowP6_11
    · exact checkQ23RowP6_12
    · exact checkQ23RowP6_13
    · exact checkQ23RowP6_14
  have h1 := List.all_eq_true.mp hrow b (List.mem_range.mpr hb)
  simpa [hab] using h1

private def checkNoTwoDropsGoP6 (vm6 sv : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, c2 => c2 == 0
  | ma :: rest, c1, c2 =>
      let m0 := ma &&& vm6
      let c2' := c2 ||| (c1 &&& m0)
      let c1' := c1 ||| m0
      let m1 := (ma >>> sv) &&& vm6
      let c2'' := c2' ||| (c1' &&& m1)
      let c1'' := c1' ||| m1
      checkNoTwoDropsGoP6 vm6 sv rest c1'' c2''

private theorem checkNoTwoDropsGoP6_sound (vm6 sv : ℕ) :
    ∀ (ms : List ℕ) (c1 c2 : ℕ),
      checkNoTwoDropsGoP6 vm6 sv ms c1 c2 = true →
      ∀ y : ℕ, vm6.testBit y = true →
        c2.testBit y = false ∧
        (∀ m ∈ ms, ∀ b : Bool, (m >>> (if b then sv else 0)).testBit y = true → c1.testBit y = false) ∧
        (∀ (i₁ i₂ : Fin ms.length) (b₁ b₂ : Bool), (i₁, b₁) ≠ (i₂, b₂) →
          ¬ ((ms[i₁.val] >>> (if b₁ then sv else 0)).testBit y = true ∧
             (ms[i₂.val] >>> (if b₂ then sv else 0)).testBit y = true))
  | [], c1, c2, hchk, y, _ => by
      simp only [checkNoTwoDropsGoP6, beq_iff_eq] at hchk
      subst hchk
      refine ⟨Nat.zero_testBit _, ?_, fun i₁ => Fin.elim0 i₁⟩
      simp
  | ma :: rest, c1, c2, hchk, y, hy => by
      unfold checkNoTwoDropsGoP6 at hchk
      set m0 := ma &&& vm6
      set c2' := c2 ||| (c1 &&& m0)
      set c1' := c1 ||| m0
      set m1 := (ma >>> sv) &&& vm6
      set c2'' := c2' ||| (c1' &&& m1)
      set c1'' := c1' ||| m1
      obtain ⟨hc2'', hrest_c1, hrest_pair⟩ := checkNoTwoDropsGoP6_sound vm6 sv rest c1'' c2'' hchk y hy
      have hc2'_0 : c2'.testBit y = false := by
        simp only [c2'', Nat.testBit_or, Bool.or_eq_false_iff] at hc2''; exact hc2''.1
      have hc1'm1_0 : (c1' &&& m1).testBit y = false := by
        simp only [c2'', Nat.testBit_or, Bool.or_eq_false_iff] at hc2''; exact hc2''.2
      have hc2_0 : c2.testBit y = false := by
        simp only [c2', Nat.testBit_or, Bool.or_eq_false_iff] at hc2'_0; exact hc2'_0.1
      have hc1m0_0 : (c1 &&& m0).testBit y = false := by
        simp only [c2', Nat.testBit_or, Bool.or_eq_false_iff] at hc2'_0; exact hc2'_0.2
      have hma0_not_c1 : ma.testBit y = true → c1.testBit y = false := by
        intro hma; simp only [Nat.testBit_and, m0, hma, hy, Bool.and_true] at hc1m0_0; exact hc1m0_0
      have hma1_not_c1' : (ma >>> sv).testBit y = true → c1'.testBit y = false := by
        intro hma; simp only [Nat.testBit_and, m1, hma, hy, Bool.and_true] at hc1'm1_0; exact hc1'm1_0
      have hma1_not_c1 : (ma >>> sv).testBit y = true → c1.testBit y = false := by
        intro hma; have h := hma1_not_c1' hma; simp only [c1', Nat.testBit_or, Bool.or_eq_false_iff] at h; exact h.1
      have hma01_disj : ¬ (ma.testBit y = true ∧ (ma >>> sv).testBit y = true) := by
        rintro ⟨h0, h1⟩; have h := hma1_not_c1' h1
        simp only [c1', m0, Nat.testBit_or, Nat.testBit_and, h0, hy, Bool.and_true, Bool.or_true] at h
        cases h
      refine ⟨hc2_0, ?_, ?_⟩
      · intro m hm b hmb
        rcases List.mem_cons.mp hm with rfl | hm_rest
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero] at hmb; exact hma0_not_c1 hmb
          · simp only [↓reduceIte] at hmb; exact hma1_not_c1 hmb
        · have hc1''0 := hrest_c1 m hm_rest b hmb
          simp only [c1'', c1', Nat.testBit_or, Bool.or_eq_false_iff] at hc1''0
          exact hc1''0.1.1
      · intro i₁ i₂ b₁ b₂ hne ⟨h1, h2⟩
        cases i₁ using Fin.cases with
        | zero =>
            cases i₂ using Fin.cases with
            | zero =>
                have hbne : b₁ ≠ b₂ := fun h => hne (by rw [h])
                simp only [Fin.val_zero, List.getElem_cons_zero] at h1 h2
                cases b₁ <;> cases b₂
                · exact hbne rfl
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero] at h1
                  simp only [↓reduceIte] at h2; exact hma01_disj ⟨h1, h2⟩
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero] at h2
                  simp only [↓reduceIte] at h1; exact hma01_disj ⟨h2, h1⟩
                · exact hbne rfl
            | succ i₂' =>
                simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
                have hc1''0 := hrest_c1 rest[i₂'.val] (List.getElem_mem _) b₂ h2
                simp only [c1'', c1', m0, m1, Nat.testBit_or, Nat.testBit_and, hy, Bool.and_true, Bool.or_eq_false_iff] at hc1''0
                cases b₁
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero] at h1
                  rw [h1] at hc1''0; exact Bool.noConfusion hc1''0.1.2
                · simp only [↓reduceIte] at h1
                  rw [h1] at hc1''0; exact Bool.noConfusion hc1''0.2
        | succ i₁' =>
            cases i₂ using Fin.cases with
            | zero =>
                simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
                have hc1''0 := hrest_c1 rest[i₁'.val] (List.getElem_mem _) b₁ h1
                simp only [c1'', c1', m0, m1, Nat.testBit_or, Nat.testBit_and, hy, Bool.and_true, Bool.or_eq_false_iff] at hc1''0
                cases b₂
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_zero] at h2
                  rw [h2] at hc1''0; exact Bool.noConfusion hc1''0.1.2
                · simp only [↓reduceIte] at h2
                  rw [h2] at hc1''0; exact Bool.noConfusion hc1''0.2
            | succ i₂' =>
                have hne' : (i₁', b₁) ≠ (i₂', b₂) := fun h => by
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hne rfl
                exact hrest_pair i₁' i₂' b₁ b₂ hne' ⟨h1, h2⟩

private def checkNoTwoDropsS5P6 (S5 : List ℕ) : Bool :=
  let vm5 := maskList15P6 S5
  let misses := S5.map fun a =>
    let d0 := (tt15NearPLoP6 ^^^ (tt15NearPLoP6 >>> (1 <<< a))) &&& maskZero15P6 a
    let d := foldOrListP6 (S5.filter (· != a)) d0
    vm5 ^^^ (d &&& vm5)
  (List.range 15).all fun v =>
    S5.contains v || checkNoTwoDropsGoP6 (vm5 &&& maskZero15P6 v) (1 <<< v) misses 0 0

private theorem checkNoTwoDrops_01 : (allIncListsAuxP6 13 3 2).all (fun T => checkNoTwoDropsS5P6 (0 :: 1 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_02 : (allIncListsAuxP6 12 3 3).all (fun T => checkNoTwoDropsS5P6 (0 :: 2 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_03 : (allIncListsAuxP6 11 3 4).all (fun T => checkNoTwoDropsS5P6 (0 :: 3 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_04 : (allIncListsAuxP6 11 4 4).all (fun T => checkNoTwoDropsS5P6 (0 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_12 : (allIncListsAuxP6 12 3 3).all (fun T => checkNoTwoDropsS5P6 (1 :: 2 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_13 : (allIncListsAuxP6 11 3 4).all (fun T => checkNoTwoDropsS5P6 (1 :: 3 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_14 : (allIncListsAuxP6 11 4 4).all (fun T => checkNoTwoDropsS5P6 (1 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_23 : (allIncListsAuxP6 11 3 4).all (fun T => checkNoTwoDropsS5P6 (2 :: 3 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_24 : (allIncListsAuxP6 11 4 4).all (fun T => checkNoTwoDropsS5P6 (2 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_34 : (allIncListsAuxP6 11 4 4).all (fun T => checkNoTwoDropsS5P6 (3 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_4  : (allIncListsAuxP6 10 4 5).all (fun T => checkNoTwoDropsS5P6 (4 :: T)) = true := by decide +kernel
private theorem checkNoTwoDrops_5  : (allIncListsAuxP6 10 5 5).all checkNoTwoDropsS5P6 = true := by decide +kernel

private theorem checkNoTwoDropsAll_ok : (allIncListsAuxP6 15 5 0).all checkNoTwoDropsS5P6 = true := by
  have h15 : allIncListsAuxP6 15 5 0 =
      (allIncListsAuxP6 14 4 1).map (0 :: ·) ++ allIncListsAuxP6 14 5 1 := rfl
  have h14_4 : allIncListsAuxP6 14 4 1 =
      (allIncListsAuxP6 13 3 2).map (1 :: ·) ++
      ((allIncListsAuxP6 12 3 3).map (2 :: ·) ++
      ((allIncListsAuxP6 11 3 4).map (3 :: ·) ++ allIncListsAuxP6 11 4 4)) := rfl
  have h14_5 : allIncListsAuxP6 14 5 1 =
      (allIncListsAuxP6 13 4 2).map (1 :: ·) ++
      ((allIncListsAuxP6 12 4 3).map (2 :: ·) ++
      ((allIncListsAuxP6 11 4 4).map (3 :: ·) ++
      ((allIncListsAuxP6 10 4 5).map (4 :: ·) ++ allIncListsAuxP6 10 5 5))) := rfl
  have h13_4 : allIncListsAuxP6 13 4 2 =
      (allIncListsAuxP6 12 3 3).map (2 :: ·) ++
      ((allIncListsAuxP6 11 3 4).map (3 :: ·) ++ allIncListsAuxP6 11 4 4) := rfl
  have h12_4 : allIncListsAuxP6 12 4 3 =
      (allIncListsAuxP6 11 3 4).map (3 :: ·) ++ allIncListsAuxP6 11 4 4 := rfl
  rw [h15, h14_4, h14_5, h13_4, h12_4]
  simp only [List.map_append, List.map_map, List.all_append, List.all_map, Function.comp_def, Bool.and_eq_true]
  exact ⟨⟨checkNoTwoDrops_01, checkNoTwoDrops_02, checkNoTwoDrops_03, checkNoTwoDrops_04⟩,
    ⟨checkNoTwoDrops_12, checkNoTwoDrops_13, checkNoTwoDrops_14⟩,
    ⟨checkNoTwoDrops_23, checkNoTwoDrops_24⟩,
    checkNoTwoDrops_34, checkNoTwoDrops_4, checkNoTwoDrops_5⟩

-- `15`-variable subcube indexing helpers (`assignList15P6`, `subFn15SizedP6`).
private def assignList15P6 : ∀ (S : List ℕ), (Fin S.length → Bool) → (Fin 15 → Bool) → (Fin 15 → Bool)
  | [], _, baseFn => baseFn
  | a :: rest, vals, baseFn =>
      let base' := if h : a < 15 then Function.update baseFn ⟨a, h⟩ (vals 0) else baseFn
      assignList15P6 rest (fun j => vals j.succ) base'

private theorem assignList15P6_eq_of_eq {S₁ S₂ : List ℕ} (hS : S₁ = S₂)
    (v₁ : Fin S₁.length → Bool) (v₂ : Fin S₂.length → Bool)
    (hv : ∀ (i : ℕ) (h1 : i < S₁.length) (h2 : i < S₂.length), v₁ ⟨i, h1⟩ = v₂ ⟨i, h2⟩)
    (baseFn : Fin 15 → Bool) :
    assignList15P6 S₁ v₁ baseFn = assignList15P6 S₂ v₂ baseFn := by
  subst hS; have heqv : v₁ = v₂ := funext fun j => hv j.val j.isLt j.isLt; rw [heqv]

private theorem assignList15P6_update_of_not_mem : ∀ (S : List ℕ) (vals : Fin S.length → Bool)
    (baseFn : Fin 15 → Bool) (a : ℕ) (ha : a < 15) (b : Bool),
    a ∉ S →
    assignList15P6 S vals (Function.update baseFn ⟨a, ha⟩ b) =
      Function.update (assignList15P6 S vals baseFn) ⟨a, ha⟩ b
  | [], _, _, _, _, _, _ => rfl
  | c :: rest, vals, baseFn, a, ha, b, hnot => by
      have hac : a ≠ c := fun h => hnot (h ▸ List.mem_cons_self ..)
      have ha_rest : a ∉ rest := fun h => hnot (List.mem_cons_of_mem c h)
      unfold assignList15P6; dsimp only
      split_ifs with hc
      · have hne : (⟨a, ha⟩ : Fin 15) ≠ ⟨c, hc⟩ := fun h => hac (congrArg Fin.val h)
        rw [Function.update_comm hne]
        exact assignList15P6_update_of_not_mem rest _ _ a ha b ha_rest
      · exact assignList15P6_update_of_not_mem rest _ _ a ha b ha_rest

private theorem assignList15P6_apply : ∀ (S : List ℕ) (_hnd : S.Nodup) (_hlt : ∀ a ∈ S, a < 15)
    (vals : Fin S.length → Bool) (baseFn : Fin 15 → Bool) (j : Fin 15),
    (j.val ∉ S → assignList15P6 S vals baseFn j = baseFn j) ∧
    (∀ (i : Fin S.length), S[i.val] = j.val → assignList15P6 S vals baseFn j = vals i)
  | [], _, _, _, baseFn, j => ⟨fun _ => rfl, fun i => Fin.elim0 i⟩
  | a :: rest, hnd, hlt, vals, baseFn, j => by
      have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have ha_lt : a < 15 := hlt a (List.mem_cons_self ..)
      have hrest_lt : ∀ c ∈ rest, c < 15 := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      unfold assignList15P6; dsimp only; simp only [ha_lt, ↓reduceDIte]
      have ih := assignList15P6_apply rest hrest_nd hrest_lt (fun k => vals k.succ)
        (Function.update baseFn ⟨a, ha_lt⟩ (vals 0)) j
      constructor
      · intro hnot
        have hja : j ≠ ⟨a, ha_lt⟩ := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
        have hjrest : j.val ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
        rw [ih.1 hjrest, Function.update_of_ne hja]
      · intro i hi
        cases i using Fin.cases with
        | zero =>
            simp only [Fin.val_zero, List.getElem_cons_zero] at hi
            have hjeq : j = ⟨a, ha_lt⟩ := Fin.ext hi.symm
            subst hjeq
            rw [ih.1 ha_not, Function.update_self]
        | succ i' =>
            simp only [Fin.val_succ, List.getElem_cons_succ] at hi
            exact ih.2 i' hi

private theorem assignList15P6_eraseIdx : ∀ {m : ℕ} (S : List ℕ) (hlen : S.length = m + 1),
    S.Nodup → ∀ (hlt : ∀ a ∈ S, a < 15) (baseFn : Fin 15 → Bool)
    (i : Fin (m + 1)) (b : Bool) (y : Fin m → Bool),
    assignList15P6 S ((i.insertNth b y) ∘ Fin.cast hlen) baseFn =
      assignList15P6 (S.eraseIdx i.val)
        (y ∘ Fin.cast (by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega))
        (Function.update baseFn ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ b)
  | _, [], hlen, _, _, _, _, _, _ => by simp at hlen
  | m, a :: rest, hlen, hnodup, hlt, baseFn, i, b, y => by
      have ha_not : a ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have ha_lt : a < 15 := hlt a (List.mem_cons_self ..)
      have hrest_lt : ∀ c ∈ rest, c < 15 := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
      cases i using Fin.cases with
      | zero =>
          simp only [Fin.val_zero, List.getElem_cons_zero]
          conv_lhs => unfold assignList15P6
          dsimp only; simp only [ha_lt, ↓reduceDIte]
          have h0 : ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) 0 = b := by
            change ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y) 0 = b
            exact Fin.insertNth_apply_same (α := fun _ => Bool) (0 : Fin (m + 1)) b y
          have hsucc : (fun j : Fin rest.length => ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) j.succ) =
              y ∘ Fin.cast (by simp at hlen; omega) := by
            funext j
            change ((0 : Fin (m + 1)).insertNth (α := fun _ => Bool) b y)
              ((0 : Fin (m + 1)).succAbove (Fin.cast (by simp at hlen; omega) j)) = _
            rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool)]; rfl
          rw [h0, hsucc]
          rfl
      | succ i' =>
          cases m with
          | zero => exact Fin.elim0 i'
          | succ m' =>
              have hlen_rest : rest.length = m' + 1 := by simp at hlen; omega
              simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.getElem_cons_succ]
              unfold assignList15P6; dsimp only; simp only [ha_lt, ↓reduceDIte]
              have h0 : (i'.succ.insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) 0 = y 0 := by
                change (i'.succ.insertNth (α := fun _ => Bool) b y) 0 = y 0
                have hzero : (0 : Fin (m' + 2)) = i'.succ.succAbove 0 := by simp [Fin.succAbove]
                rw [hzero, Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
              have hsucc : (fun j : Fin rest.length => (i'.succ.insertNth (α := fun _ => Bool) b y ∘ Fin.cast hlen) j.succ) =
                  (i'.insertNth (α := fun _ => Bool) b (fun t => y t.succ)) ∘ Fin.cast hlen_rest := by
                funext j
                change (i'.succ.insertNth (α := fun _ => Bool) b y) (Fin.cast hlen_rest j).succ =
                  (i'.insertNth (α := fun _ => Bool) b (fun t => y t.succ)) (Fin.cast hlen_rest j)
                generalize Fin.cast hlen_rest j = k
                induction k using Fin.succAboveCases i' with
                | x =>
                    rw [Fin.insertNth_apply_same (α := fun _ => Bool),
                      Fin.insertNth_apply_same (α := fun _ => Bool)]
                | p t =>
                    rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
                    have hsa : (i'.succAbove t).succ = i'.succ.succAbove t.succ := by
                      unfold Fin.succAbove; by_cases h : t.castSucc < i' <;> simp [h]
                    rw [hsa, Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
              rw [h0, hsucc]
              have ha_ne : (⟨a, ha_lt⟩ : Fin 15) ≠
                  ⟨rest[i'.val]'(by omega), hrest_lt _ (List.getElem_mem _)⟩ :=
                fun h => ha_not (by
                  have heq : a = rest[i'.val]'(by omega) := congrArg Fin.val h
                  rw [heq]
                  exact List.getElem_mem _)
              have hrec := assignList15P6_eraseIdx rest hlen_rest hrest_nd hrest_lt
                (Function.update baseFn ⟨a, ha_lt⟩ (y 0)) i' b (fun t => y t.succ)
              rw [Function.update_comm ha_ne] at hrec
              exact hrec

private def subFn15SizedP6 {m : ℕ} (S : List ℕ) (hlen : S.length = m) (baseFn : Fin 15 → Bool) :
    (Fin m → Bool) → Bool :=
  fun y => isValidSecpXNat (baseNat17P6 + decodeNat (assignList15P6 S (y ∘ Fin.cast hlen) baseFn))

private theorem subFn15SizedP6_restrict {m : ℕ} (S : List ℕ) (hlen : S.length = m + 1)
    (hnodup : S.Nodup) (hlt : ∀ a ∈ S, a < 15) (baseFn : Fin 15 → Bool)
    (i : Fin (m + 1)) (b : Bool) :
    restrictFn (subFn15SizedP6 S hlen baseFn) i b =
      subFn15SizedP6 (S.eraseIdx i.val)
        (by rw [List.length_eraseIdx_of_lt (by omega), hlen]; omega)
        (Function.update baseFn ⟨S[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩ b) := by
  funext y; unfold restrictFn subFn15SizedP6
  rw [assignList15P6_eraseIdx S hlen hnodup hlt baseFn i b y]

private theorem sublist_range_of_pairwise_lt : ∀ (L : List ℕ) (n : ℕ),
    L.Pairwise (· < ·) → (∀ a ∈ L, a < n) → L.Sublist (List.range n) := by
  have hgen : ∀ (k r : ℕ) (L : List ℕ),
      L.Pairwise (· < ·) → (∀ a ∈ L, k ≤ a ∧ a < k + r) → L.Sublist (List.range' k r) := by
    intro k r
    induction r generalizing k with
    | zero =>
        intro L _ hrange
        cases L with
        | nil => exact List.Sublist.slnil
        | cons a _ => have := hrange a (List.mem_cons_self ..); omega
    | succ r ih =>
        intro L hpw hrange
        rw [List.range'_succ]
        cases L with
        | nil => exact List.nil_sublist _
        | cons a rest =>
            have ha := hrange a (List.mem_cons_self ..)
            by_cases hak : a = k
            · subst hak
              refine List.Sublist.cons_cons a (ih (a + 1) rest (List.pairwise_cons.mp hpw).2 fun b hb => ?_)
              have hab := (List.pairwise_cons.mp hpw).1 b hb
              have hbr := hrange b (List.mem_cons_of_mem _ hb); omega
            · refine List.Sublist.cons k (ih (k + 1) (a :: rest) hpw fun b hb => ?_)
              have hbr := hrange b hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · omega
              · have hab := (List.pairwise_cons.mp hpw).1 b hb'; omega
  intro L n hpw hlt
  rw [List.range_eq_range']
  exact hgen 0 n L hpw fun a ha => ⟨Nat.zero_le _, by simpa using hlt a ha⟩

/-- Every `6`-dimensional subcube of `tt15NearPLoP6` satisfies **`HasQ23`**! -/
private theorem secp256k1_nearP15_dim6_hasQ23 (S : List ℕ) (hlen : S.length = 6)
    (hpw : S.Pairwise (· < ·)) (hlt : ∀ a ∈ S, a < 15) (baseFn : Fin 15 → Bool) :
    HasQ23 (subFn15SizedP6 S hlen baseFn) := by
  have hnd : S.Nodup := hpw.imp ne_of_lt
  have hlt_case : ∀ (i j : Fin 6), i.val < j.val →
      ∃ (p₁ p₂ p₃ : Bool × Bool),
        (∃ x, subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
              subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i p₂.1) j p₂.2)) ∧
        (∃ x, subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i p₁.1) j p₁.2) ≠
              subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i p₃.1) j p₃.2)) ∧
        (∃ x, subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i p₂.1) j p₂.2) ≠
              subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i p₃.1) j p₃.2)) := by
    intro i j hij
    let a := S[i.val]'(by omega)
    let b := S[j.val]'(by omega)
    have ha15 : a < 15 := hlt a (List.getElem_mem _)
    have hb15 : b < 15 := hlt b (List.getElem_mem _)
    have hab : a < b := List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hij
    let T := S.filter fun v => v != a && v != b
    have hT_sub_S : T.Sublist S := List.filter_sublist
    have hT_pw : T.Pairwise (· < ·) := hpw.sublist hT_sub_S
    have hT_nd : T.Nodup := hT_pw.imp ne_of_lt
    have hT_lt : ∀ v ∈ T, v < 15 := fun v hv => hlt v (hT_sub_S.subset hv)
    have hT_sub_others : T.Sublist ((List.range 15).filter fun v => v != a && v != b) :=
      (sublist_range_of_pairwise_lt S 15 hpw hlt).filter _
    have hT_len : T.length = 4 := by
      have ha_in : a ∈ S := List.getElem_mem _
      have hb_in : b ∈ S := List.getElem_mem _
      have hab_ne : a ≠ b := ne_of_lt hab
      have hcard_S : S.toFinset.card = 6 := by rw [List.toFinset_card_of_nodup hnd, hlen]
      have hcard_T : T.toFinset.card = T.length := List.toFinset_card_of_nodup hT_nd
      have heq_fs : T.toFinset = (S.toFinset.erase a).erase b := by
        ext v; simp [T, Finset.mem_erase, and_comm, and_assoc]
      rw [← hcard_T, heq_fs, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hcard_S]
      · exact List.mem_toFinset.mpr ha_in
      · exact Finset.mem_erase.mpr ⟨hab_ne.symm, List.mem_toFinset.mpr hb_in⟩
    let y0 : ℕ := decodeNat (fun t : Fin 15 => if t.val ∈ S then false else baseFn t)
    have hy0_lt : y0 < 32768 := decodeNat_lt_p6 _
    have hy0_tb : ∀ t : Fin 15, y0.testBit t.val = (if t.val ∈ S then false else baseFn t) := fun t => by
      have h := congrFun (encodeNat_decodeNat_p6 (fun t : Fin 15 => if t.val ∈ S then false else baseFn t)) t
      simpa [encodeNat, y0] using h
    have hy0_S : ∀ v ∈ S, y0.testBit v = false := fun v hv => by
      have hv15 := hlt v hv
      have h := hy0_tb ⟨v, hv15⟩; simp [hv] at h; exact h
    have hy0_vmask : ((maskZero15P6 a &&& maskZero15P6 b) &&& maskList15P6 T).testBit y0 = true := by
      rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true,
        testBit_maskZero15P6 a ha15 y0, testBit_maskZero15P6 b hb15 y0,
        testBit_maskList15P6 T hT_lt y0]
      exact ⟨⟨by simp [hy0_lt, hy0_S a (List.getElem_mem _)], by simp [hy0_lt, hy0_S b (List.getElem_mem _)]⟩,
        hy0_lt, fun v hv => hy0_S v (hT_sub_S.subset hv)⟩
    have hchk := checkQ23PairP6_all ha15 hb15 hab
    unfold checkQ23PairP6 at hchk
    have htri := checkQ23DFSP6_sound _ 4 _ _ _ _ _ _ _ hchk T hT_sub_others hT_len y0 hy0_vmask
    -- Helper: turning any `(foldOrListP6 T (tp ^^^ tq)).testBit y0 = true` into a cofactor separation witness!
    let m_ab := maskZero15P6 a &&& maskZero15P6 b
    let tSlice : Bool × Bool → ℕ := fun p =>
      (tt15NearPLoP6 >>> ((if p.1 then 1 <<< a else 0) + (if p.2 then 1 <<< b else 0))) &&& m_ab
    have hwit : ∀ (p q : Bool × Bool),
        (foldOrListP6 T (tSlice p ^^^ tSlice q)).testBit y0 = true →
        ∃ x : Fin 6 → Bool,
          subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i p.1) j p.2) ≠
          subFn15SizedP6 S hlen baseFn (Function.update (Function.update x i q.1) j q.2) := by
      intro p q hf
      obtain ⟨z, hz_agree, hdz⟩ :=
        (testBit_foldOrListP6 T _ y0 hT_nd (fun v hv => hy0_S v (hT_sub_S.subset hv))).mp hf
      simp only [tSlice, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight] at hdz
      have hmab : m_ab.testBit z = true := by
        cases h : m_ab.testBit z
        · simp [h] at hdz
        · rfl
      simp only [hmab, Bool.and_true] at hdz
      dsimp only [m_ab] at hmab
      rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskZero15P6 a ha15 z,
        testBit_maskZero15P6 b hb15 z] at hmab
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmab
      have hz_lt : z < 32768 := hmab.1.1
      have hza : z.testBit a = false := hmab.1.2
      have hzb : z.testBit b = false := hmab.2.2
      let x : Fin 6 → Bool := fun idx => z.testBit (S[idx.val]'(by omega))
      refine ⟨x, ?_⟩
      have heval_p : ∀ r : Bool × Bool,
          decodeNat (assignList15P6 S ((Function.update (Function.update x i r.1) j r.2) ∘ Fin.cast hlen) baseFn) =
            ((if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0)) + z := by
        intro r
        have hsum_lt : ((if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0)) + z < 32768 := by
          have h1 : (if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0) + z =
              (z ||| (if r.1 then 1 <<< a else 0)) ||| (if r.2 then 1 <<< b else 0) := by
            have hp_a : (1 <<< a) = 2 ^ a := by simp [Nat.shiftLeft_eq]
            have hp_b : (1 <<< b) = 2 ^ b := by simp [Nat.shiftLeft_eq]
            cases r.1 <;> cases r.2
            · simp
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.or_zero]
              rw [Nat.add_comm, hp_b, nat_add_two_pow_eq_or hzb, hp_b]
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.or_zero]
              rw [Nat.add_comm, hp_a, nat_add_two_pow_eq_or hza, hp_a]
            · simp only [↓reduceIte]
              have h1' : z + 2 ^ a = z ||| 2 ^ a := by rw [nat_add_two_pow_eq_or hza, hp_a]
              have hzb' : (z ||| 2 ^ a).testBit b = false := by
                rw [Nat.testBit_or, Nat.testBit_two_pow]; simp [hzb, ne_of_lt hab]
              have h2' : (z ||| 2 ^ a) + 2 ^ b = (z ||| 2 ^ a) ||| 2 ^ b := by
                rw [nat_add_two_pow_eq_or hzb', hp_b]
              rw [hp_a, hp_b, show 2 ^ a + 2 ^ b + z = (z + 2 ^ a) + 2 ^ b by omega, h1', h2']
          rw [h1]
          change ((z ||| (if r.1 then 1 <<< a else 0)) ||| (if r.2 then 1 <<< b else 0)) < 2 ^ 15
          refine Nat.or_lt_two_pow (Nat.or_lt_two_pow hz_lt ?_) ?_
          · cases r.1 <;> [exact Nat.two_pow_pos 15; (rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) ha15)]
          · cases r.2 <;> [exact Nat.two_pow_pos 15; (rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) hb15)]
        have hbits_eq : assignList15P6 S ((Function.update (Function.update x i r.1) j r.2) ∘ Fin.cast hlen) baseFn =
            encodeNat 15 (((if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0)) + z) := by
          have h1 : (if r.1 then 1 <<< a else 0) + (if r.2 then 1 <<< b else 0) + z =
              (z ||| (if r.1 then 1 <<< a else 0)) ||| (if r.2 then 1 <<< b else 0) := by
            have hp_a : (1 <<< a) = 2 ^ a := by simp [Nat.shiftLeft_eq]
            have hp_b : (1 <<< b) = 2 ^ b := by simp [Nat.shiftLeft_eq]
            cases r.1 <;> cases r.2
            · simp
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.or_zero]
              rw [Nat.add_comm, hp_b, nat_add_two_pow_eq_or hzb, hp_b]
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.or_zero]
              rw [Nat.add_comm, hp_a, nat_add_two_pow_eq_or hza, hp_a]
            · simp only [↓reduceIte]
              have h1' : z + 2 ^ a = z ||| 2 ^ a := by rw [nat_add_two_pow_eq_or hza, hp_a]
              have hzb' : (z ||| 2 ^ a).testBit b = false := by
                rw [Nat.testBit_or, Nat.testBit_two_pow]; simp [hzb, ne_of_lt hab]
              have h2' : (z ||| 2 ^ a) + 2 ^ b = (z ||| 2 ^ a) ||| 2 ^ b := by
                rw [nat_add_two_pow_eq_or hzb', hp_b]
              rw [hp_a, hp_b, show 2 ^ a + 2 ^ b + z = (z + 2 ^ a) + 2 ^ b by omega, h1', h2']
          rw [h1]
          funext t
          have hp_a : (1 <<< a) = 2 ^ a := by simp [Nat.shiftLeft_eq]
          have hp_b : (1 <<< b) = 2 ^ b := by simp [Nat.shiftLeft_eq]
          have hrhs : encodeNat 15 ((z ||| (if r.1 then 1 <<< a else 0)) ||| (if r.2 then 1 <<< b else 0)) t =
              if t.val = a then r.1 else if t.val = b then r.2 else z.testBit t.val := by
            unfold encodeNat
            rw [Nat.testBit_or, Nat.testBit_or]
            have hbit (c : Bool) (v : ℕ) :
                (if c then 1 <<< v else 0).testBit t.val = (decide (v = t.val) && c) := by
              cases c
              · simp
              · simp only [↓reduceIte, one_shiftLeft_eq_pow, Nat.testBit_two_pow, Bool.and_true]
            rw [hbit, hbit]
            by_cases hta : t.val = a
            · simp [hta, hza, ne_of_gt hab]
            · by_cases htb : t.val = b
              · rw [ite_eq_right hta, ite_eq_left htb]
                simp [htb, hzb, ne_of_lt hab]
              · simp [hta, htb, Ne.symm hta, Ne.symm htb]
          rw [hrhs]
          have happ := assignList15P6_apply S hnd hlt ((Function.update (Function.update x i r.1) j r.2) ∘ Fin.cast hlen) baseFn t
          by_cases htS : t.val ∈ S
          · rcases List.mem_iff_getElem.mp htS with ⟨idx, hidx, hSidx⟩
            rw [happ.2 ⟨idx, hidx⟩ hSidx]
            dsimp only [Function.comp_apply]
            by_cases hta : t.val = a
            · have hidx_i : idx = i.val := (List.Nodup.getElem_inj_iff hnd).mp (hSidx.trans hta)
              have hfin_i : Fin.cast hlen ⟨idx, hidx⟩ = i := Fin.ext hidx_i
              have hij_ne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
              rw [hfin_i, Function.update_of_ne hij_ne, Function.update_self]; simp [hta]
            · by_cases htb : t.val = b
              · have hidx_j : idx = j.val := (List.Nodup.getElem_inj_iff hnd).mp (hSidx.trans htb)
                have hfin_j : Fin.cast hlen ⟨idx, hidx⟩ = j := Fin.ext hidx_j
                rw [hfin_j, Function.update_self]; simp [htb, ne_of_gt hab]
              · have hidx_ne_i : Fin.cast hlen ⟨idx, hidx⟩ ≠ i := fun h => hta (by
                  have heq : idx = i.val := congrArg Fin.val h
                  exact hSidx.symm.trans (by simp only [heq]; rfl))
                have hidx_ne_j : Fin.cast hlen ⟨idx, hidx⟩ ≠ j := fun h => htb (by
                  have heq : idx = j.val := congrArg Fin.val h
                  exact hSidx.symm.trans (by simp only [heq]; rfl))
                rw [Function.update_of_ne hidx_ne_j, Function.update_of_ne hidx_ne_i]
                simp [x, hSidx, hta, htb]
          · rw [happ.1 htS]
            have hta : t.val ≠ a := fun h => htS (h ▸ List.getElem_mem _)
            have htb : t.val ≠ b := fun h => htS (h ▸ List.getElem_mem _)
            have htT : t.val ∉ T := fun h => htS (hT_sub_S.subset h)
            simp only [hta, htb, ↓reduceIte]
            rw [hz_agree t.val htT, hy0_tb t]; simp [htS]
        rw [hbits_eq, decodeNat_encodeNat 15 _ hsum_lt]
      unfold subFn15SizedP6
      rw [heval_p p, heval_p q]
      have hlt_p : ((if p.1 then 1 <<< a else 0) + (if p.2 then 1 <<< b else 0)) + z < 32768 := by
        rw [← heval_p p]; exact decodeNat_lt_p6 _
      have hlt_q : ((if q.1 then 1 <<< a else 0) + (if q.2 then 1 <<< b else 0)) + z < 32768 := by
        rw [← heval_p q]; exact decodeNat_lt_p6 _
      rw [← tt15NearPLoP6_testBit_eq _ hlt_p, ← tt15NearPLoP6_testBit_eq _ hlt_q]
      intro heq; rw [heq] at hdz; simp at hdz
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at htri
    rcases htri with (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨(false, false), (true, false), (false, true),
        hwit (false, false) (true, false) (by simpa [tSlice] using h1),
        hwit (false, false) (false, true) (by simpa [tSlice] using h2),
        hwit (true, false) (false, true) (by simpa [tSlice] using h3)⟩
    · exact ⟨(false, false), (true, false), (true, true),
        hwit (false, false) (true, false) (by simpa [tSlice] using h1),
        hwit (false, false) (true, true) (by simpa [tSlice] using h2),
        hwit (true, false) (true, true) (by simpa [tSlice] using h3)⟩
    · exact ⟨(false, false), (false, true), (true, true),
        hwit (false, false) (false, true) (by simpa [tSlice] using h1),
        hwit (false, false) (true, true) (by simpa [tSlice] using h2),
        hwit (false, true) (true, true) (by simpa [tSlice] using h3)⟩
    · exact ⟨(true, false), (false, true), (true, true),
        hwit (true, false) (false, true) (by simpa [tSlice] using h1),
        hwit (true, false) (true, true) (by simpa [tSlice] using h2),
        hwit (false, true) (true, true) (by simpa [tSlice] using h3)⟩
  intro i j hij
  by_cases hlt' : i.val < j.val
  · exact hlt_case i j hlt'
  · have hgt : j.val < i.val := by have := Fin.val_ne_of_ne hij; omega
    obtain ⟨p₁, p₂, p₃, h12, h13, h23⟩ := hlt_case j i hgt
    have hswap : ∀ (x : Fin 6 → Bool) (a b : Bool),
        Function.update (Function.update x i b) j a = Function.update (Function.update x j a) i b :=
      fun x a b => Function.update_comm hij b a x
    refine ⟨(p₁.2, p₁.1), (p₂.2, p₂.1), (p₃.2, p₃.1), ?_, ?_, ?_⟩
    · rcases h12 with ⟨x, hx⟩; exact ⟨x, by rw [hswap, hswap]; exact hx⟩
    · rcases h13 with ⟨x, hx⟩; exact ⟨x, by rw [hswap, hswap]; exact hx⟩
    · rcases h23 with ⟨x, hx⟩; exact ⟨x, by rw [hswap, hswap]; exact hx⟩

/-- Every `6`-dimensional subcube of `tt15NearPLoP6` satisfies **`NoTwoDrops`**! -/
private theorem secp256k1_nearP15_dim6_noTwoDrops (S : List ℕ) (hlen : S.length = 6)
    (hpw : S.Pairwise (· < ·)) (hlt : ∀ a ∈ S, a < 15) (baseFn : Fin 15 → Bool) :
    NoTwoDrops (subFn15SizedP6 S hlen baseFn) := by
  have hnd : S.Nodup := hpw.imp ne_of_lt
  intro i c₁ c₂ a₁ a₂ hne ⟨hind₁, hind₂⟩
  let v := S[i.val]'(by omega)
  have hv15 : v < 15 := hlt v (List.getElem_mem _)
  let S5 := S.eraseIdx i.val
  have hS5_len : S5.length = 5 := by simp [S5, List.length_eraseIdx_of_lt (by omega : i.val < S.length), hlen]
  have hS5_pw : S5.Pairwise (· < ·) := hpw.sublist (List.eraseIdx_sublist S i.val)
  have hS5_nd : S5.Nodup := hS5_pw.imp ne_of_lt
  have hS5_lt : ∀ a ∈ S5, a < 15 := fun a ha => hlt a ((List.eraseIdx_sublist S i.val).subset ha)
  have hv_not_S5 : v ∉ S5 := by
    intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjeq⟩
    rw [List.getElem_eraseIdx] at hjeq
    split_ifs at hjeq with hji
    · have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
    · have := (List.Nodup.getElem_inj_iff hnd).mp hjeq; omega
  have hS5_mem : S5 ∈ allIncListsAuxP6 15 5 0 :=
    mem_allIncListsAuxP6 15 5 0 S5 hS5_len hS5_pw fun a ha => ⟨Nat.zero_le _, by have := hS5_lt a ha; omega⟩
  have hchk := List.all_eq_true.mp checkNoTwoDropsAll_ok S5 hS5_mem
  unfold checkNoTwoDropsS5P6 at hchk
  have hchk_v := List.all_eq_true.mp hchk v (List.mem_range.mpr hv15)
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk_v
  have hgo : checkNoTwoDropsGoP6 (maskList15P6 S5 &&& maskZero15P6 v) (1 <<< v)
      (S5.map fun a =>
        let d0 := (tt15NearPLoP6 ^^^ (tt15NearPLoP6 >>> (1 <<< a))) &&& maskZero15P6 a
        let d := foldOrListP6 (S5.filter (· != a)) d0
        maskList15P6 S5 ^^^ (d &&& maskList15P6 S5)) 0 0 = true := by
    rcases hchk_v with hvmem | hok
    · exact absurd hvmem hv_not_S5
    · exact hok
  let y0 : ℕ := decodeNat (fun t : Fin 15 => if t.val ∈ S then false else baseFn t)
  have hy0_lt : y0 < 32768 := decodeNat_lt_p6 _
  have hy0_tb : ∀ t : Fin 15, y0.testBit t.val = (if t.val ∈ S then false else baseFn t) := fun t => by
    have h := congrFun (encodeNat_decodeNat_p6 (fun t : Fin 15 => if t.val ∈ S then false else baseFn t)) t
    simpa [encodeNat, y0] using h
  have hy0_S : ∀ w ∈ S, y0.testBit w = false := fun w hw => by
    have hw15 := hlt w hw; have h := hy0_tb ⟨w, hw15⟩; simp [hw] at h; exact h
  have hy0_vm6 : (maskList15P6 S5 &&& maskZero15P6 v).testBit y0 = true := by
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskList15P6 S5 hS5_lt y0, testBit_maskZero15P6 v hv15 y0]
    exact ⟨⟨hy0_lt, fun w hw => hy0_S w ((List.eraseIdx_sublist S i.val).subset hw)⟩,
      by simp [hy0_lt, hy0_S v (List.getElem_mem _)]⟩
  have hpair := (checkNoTwoDropsGoP6_sound _ (1 <<< v) _ 0 0 hgo y0 hy0_vm6).2.2
  -- Show that `IndepOf (restrictFn f i c) idx` forces the corresponding `miss` mask bit at `y0` to be `true`!
  have hmiss_of_indep : ∀ (c : Bool) (idx : Fin 5),
      IndepOf (restrictFn (subFn15SizedP6 S hlen baseFn) i c) idx →
      let a := S5[idx.val]'(by omega)
      let d0 := (tt15NearPLoP6 ^^^ (tt15NearPLoP6 >>> (1 <<< a))) &&& maskZero15P6 a
      let d := foldOrListP6 (S5.filter (· != a)) d0
      ((maskList15P6 S5 ^^^ (d &&& maskList15P6 S5)) >>> (if c then 1 <<< v else 0)).testBit y0 = true := by
    intro c idx hind
    rw [subFn15SizedP6_restrict S hlen hnd hlt baseFn i c] at hind
    let a := S5[idx.val]'(by omega)
    have ha15 : a < 15 := hS5_lt a (List.getElem_mem _)
    have hav : a ≠ v := fun hEq => hv_not_S5 (hEq ▸ List.getElem_mem _)
    let yc : ℕ := if c then y0 ||| (1 <<< v) else y0
    have hyc_eq : (if c then 1 <<< v else 0) + y0 = yc := by
      cases c
      · simp [yc]
      · simp only [↓reduceIte, yc]; rw [Nat.add_comm]
        have hpv : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
        rw [hpv, nat_add_two_pow_eq_or (hy0_S v (List.getElem_mem _)), hpv]
    dsimp only
    rw [Nat.testBit_shiftRight, hyc_eq]
    have hyc_lt : yc < 32768 := by
      cases c
      · simpa [yc] using hy0_lt
      · simp only [↓reduceIte, yc]; change y0 ||| (1 <<< v) < 2 ^ 15
        refine Nat.or_lt_two_pow hy0_lt ?_
        rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) hv15
    have hyc_S5 : ∀ w ∈ S5, yc.testBit w = false := by
      intro w hw
      have hwv : w ≠ v := fun h => hv_not_S5 (h ▸ hw)
      have hw0 := hy0_S w ((List.eraseIdx_sublist S i.val).subset hw)
      cases c
      · simpa [yc] using hw0
      · simp only [↓reduceIte, yc, Nat.testBit_or]
        have hpv : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
        rw [hpv, Nat.testBit_two_pow]; simp [hw0, hwv.symm]
    have hyc_vm5 : (maskList15P6 S5).testBit yc = true :=
      (testBit_maskList15P6 S5 hS5_lt yc).mpr ⟨hyc_lt, hyc_S5⟩
    rw [Nat.testBit_xor, Nat.testBit_and, hyc_vm5, Bool.and_true]
    -- Must show `(foldOrListP6 (S5.filter (· != a)) d0).testBit yc = false`!
    suffices hd_false : (foldOrListP6 (S5.filter (· != a))
        ((tt15NearPLoP6 ^^^ (tt15NearPLoP6 >>> (1 <<< a))) &&& maskZero15P6 a)).testBit yc = false by
      rw [hd_false]; rfl
    by_contra hd_ne
    have hd_true : (foldOrListP6 (S5.filter (· != a))
        ((tt15NearPLoP6 ^^^ (tt15NearPLoP6 >>> (1 <<< a))) &&& maskZero15P6 a)).testBit yc = true := by
      cases h : (foldOrListP6 _ _).testBit yc <;> simp_all
    have hfilt_nd : (S5.filter (· != a)).Nodup := hS5_nd.sublist List.filter_sublist
    have hfilt_yc : ∀ w ∈ S5.filter (· != a), yc.testBit w = false := fun w hw =>
      hyc_S5 w (List.filter_sublist.subset hw)
    obtain ⟨z, hz_agree, hdz⟩ := (testBit_foldOrListP6 _ _ yc hfilt_nd hfilt_yc).mp hd_true
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_maskZero15P6 a ha15 z] at hdz
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.testBit_xor, Nat.testBit_shiftRight] at hdz
    have hz_lt : z < 32768 := hdz.2.1
    have hza : z.testBit a = false := hdz.2.2
    let x : Fin 5 → Bool := fun j => z.testBit (S5[j.val]'(by omega))
    have hxa : x idx = false := hza
    have hbase_c : ∀ t : Fin 15, t.val ∉ S5 →
        Function.update baseFn ⟨v, hv15⟩ c t = z.testBit t.val := by
      intro t htS5
      have ht_not_filt : t.val ∉ S5.filter (· != a) := fun h => htS5 (List.filter_sublist.subset h)
      rw [hz_agree t.val ht_not_filt]
      by_cases htv : t.val = v
      · have hteq : t = ⟨v, hv15⟩ := Fin.ext htv
        subst hteq; rw [Function.update_self]
        cases c
        · simp [yc, hy0_S v (List.getElem_mem _)]
        · simp [yc, Nat.testBit_or, Nat.shiftLeft_eq]
      · have htne : t ≠ ⟨v, hv15⟩ := fun h => htv (congrArg Fin.val h)
        rw [Function.update_of_ne htne]
        have htS : t.val ∉ S := by
          intro hmem
          rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hSk⟩
          by_cases hki : k = i.val
          · subst hki; exact htv hSk.symm
          · apply htS5
            by_cases hlti : k < i.val
            · refine List.mem_iff_getElem.mpr ⟨k, by rw [List.length_eraseIdx_of_lt (by omega)]; omega, ?_⟩
              rw [List.getElem_eraseIdx]; simp [hlti, hSk]
            · refine List.mem_iff_getElem.mpr ⟨k - 1, by rw [List.length_eraseIdx_of_lt (by omega)]; omega, ?_⟩
              rw [List.getElem_eraseIdx]
              have hnot : ¬ (k - 1 < i.val) := by omega
              have hadd : k - 1 + 1 = k := by omega
              simp [hnot, hadd, hSk]
        have hyc_t : yc.testBit t.val = y0.testBit t.val := by
          cases c
          · rfl
          · simp only [↓reduceIte, yc, Nat.testBit_or]
            have hpv : (1 <<< v) = 2 ^ v := by simp [Nat.shiftLeft_eq]
            rw [hpv, Nat.testBit_two_pow]; simp [Ne.symm htv]
        rw [hyc_t, hy0_tb t]; simp [htS]
    have hdec0 : decodeNat (assignList15P6 S5 (x ∘ Fin.cast hS5_len) (Function.update baseFn ⟨v, hv15⟩ c)) = z := by
      have hbits : assignList15P6 S5 (x ∘ Fin.cast hS5_len) (Function.update baseFn ⟨v, hv15⟩ c) = encodeNat 15 z := by
        funext t
        have happ := assignList15P6_apply S5 hS5_nd hS5_lt (x ∘ Fin.cast hS5_len) (Function.update baseFn ⟨v, hv15⟩ c) t
        by_cases htS5 : t.val ∈ S5
        · rcases List.mem_iff_getElem.mp htS5 with ⟨k, hk, hSk⟩
          rw [happ.2 ⟨k, hk⟩ hSk]; simp [x, encodeNat, hSk]
        · rw [happ.1 htS5]; exact hbase_c t htS5
      rw [hbits, decodeNat_encodeNat 15 z hz_lt]
    have hdec1 : decodeNat (assignList15P6 S5 (Function.update x idx (!(x idx)) ∘ Fin.cast hS5_len)
        (Function.update baseFn ⟨v, hv15⟩ c)) = (1 <<< a) + z := by
      have hpa : (1 <<< a) = 2 ^ a := by simp [Nat.shiftLeft_eq]
      have hsum_eq : (1 <<< a) + z = z ||| (1 <<< a) := by rw [Nat.add_comm, hpa, nat_add_two_pow_eq_or hza, hpa]
      have hsum_lt : (1 <<< a) + z < 32768 := by
        rw [hsum_eq]; change z ||| (1 <<< a) < 2 ^ 15
        refine Nat.or_lt_two_pow hz_lt ?_; rw [hpa]; exact Nat.pow_lt_pow_right (by decide) ha15
      have hbits : assignList15P6 S5 (Function.update x idx (!(x idx)) ∘ Fin.cast hS5_len)
          (Function.update baseFn ⟨v, hv15⟩ c) = encodeNat 15 ((1 <<< a) + z) := by
        rw [hsum_eq]; funext t
        have happ := assignList15P6_apply S5 hS5_nd hS5_lt
          (Function.update x idx (!(x idx)) ∘ Fin.cast hS5_len) (Function.update baseFn ⟨v, hv15⟩ c) t
        by_cases htS5 : t.val ∈ S5
        · rcases List.mem_iff_getElem.mp htS5 with ⟨k, hk, hSk⟩
          rw [happ.2 ⟨k, hk⟩ hSk]; dsimp only [Function.comp_apply]
          by_cases hta : t.val = a
          · have hk_idx : k = idx.val := (List.Nodup.getElem_inj_iff hS5_nd).mp (hSk.trans hta)
            have hfin : Fin.cast hS5_len ⟨k, hk⟩ = idx := Fin.ext hk_idx
            rw [hfin, Function.update_self, hxa]; simp [encodeNat, Nat.testBit_or, hpa, hta]
          · have hfin_ne : Fin.cast hS5_len ⟨k, hk⟩ ≠ idx := fun h => hta (by
              have heq : k = idx.val := congrArg Fin.val h
              exact hSk.symm.trans (by simp only [heq]; rfl))
            rw [Function.update_of_ne hfin_ne]
            simp [x, hSk, encodeNat, Nat.testBit_or, hpa, Ne.symm hta]
        · rw [happ.1 htS5, hbase_c t htS5]
          have hta : t.val ≠ a := fun h => htS5 (h ▸ List.getElem_mem _)
          simp [encodeNat, Nat.testBit_or, hpa, Ne.symm hta]
      rw [hbits, decodeNat_encodeNat 15 _ hsum_lt]
    have heq_f := hind x
    unfold subFn15SizedP6 at heq_f
    rw [hdec0, hdec1] at heq_f
    have hsum_lt : (1 <<< a) + z < 32768 := by rw [← hdec1]; exact decodeNat_lt_p6 _
    rw [← tt15NearPLoP6_testBit_eq _ hsum_lt, ← tt15NearPLoP6_testBit_eq _ hz_lt] at heq_f
    rw [heq_f] at hdz
    simp at hdz
  have hm1 := hmiss_of_indep c₁ a₁ hind₁
  have hm2 := hmiss_of_indep c₂ a₂ hind₂
  let misses := S5.map fun a =>
    let d0 := (tt15NearPLoP6 ^^^ (tt15NearPLoP6 >>> (1 <<< a))) &&& maskZero15P6 a
    let d := foldOrListP6 (S5.filter (· != a)) d0
    maskList15P6 S5 ^^^ (d &&& maskList15P6 S5)
  let i₁' : Fin misses.length := ⟨a₁.val, by simp [misses, hS5_len]⟩
  let i₂' : Fin misses.length := ⟨a₂.val, by simp [misses, hS5_len]⟩
  have hne' : (i₁', c₁) ≠ (i₂', c₂) := fun h => by
    rcases Prod.mk.inj h with ⟨hi', hc'⟩
    have hval : i₁'.val = i₂'.val := congrArg Fin.val hi'
    have ha_eq : a₁ = a₂ := Fin.ext hval
    exact hne (Prod.ext hc' ha_eq)
  exact hpair i₁' i₂' c₁ c₂ hne' ⟨by simpa [i₁', misses] using hm1, by simpa [i₂', misses] using hm2⟩

private theorem secp256k1_nearP15_level_ge6_hasU2ElimTo :
    ∀ (d : ℕ) (S : List ℕ) (hlen : S.length = 6 + d),
      S.Pairwise (· < ·) → (∀ a ∈ S, a < 15) → ∀ baseFn : Fin 15 → Bool,
      HasU2ElimTo 5 (subFn15SizedP6 S hlen baseFn)
  | 0, S, hlen, hpw, hlt, baseFn =>
      .base (secp256k1_nearP15_dim6_hasQ23 S hlen hpw hlt baseFn)
            (secp256k1_nearP15_dim6_noTwoDrops S hlen hpw hlt baseFn)
  | d + 1, S, hlen, hpw, hlt, baseFn => by
      have hnd : S.Nodup := hpw.imp ne_of_lt
      have hrec : ∀ (i : Fin (6 + d + 1)) (c : Bool),
          HasU2ElimTo 5 (restrictFn (subFn15SizedP6 S hlen baseFn) i c) := by
        intro i c
        rw [subFn15SizedP6_restrict S hlen hnd hlt baseFn i c]
        exact secp256k1_nearP15_level_ge6_hasU2ElimTo d (S.eraseIdx i.val)
          (by simp [List.length_eraseIdx_of_lt (by omega : i.val < S.length), hlen])
          (hpw.sublist (List.eraseIdx_sublist S i.val))
          (fun a ha => hlt a ((List.eraseIdx_sublist S i.val).subset ha)) _
      have hn : 6 ≤ 6 + d := Nat.le_add_right 6 d
      exact HasU2ElimTo.step (n := 6 + d) hn
        (HasQ23.of_restrict_p6 (Nat.le_trans (by decide : 2 ≤ 6) hn)
          fun i => ⟨false, (hrec i false).hasQ23⟩) hrec

private theorem assignList15P6_range15 (x baseFn : Fin 15 → Bool) :
    assignList15P6 (List.range 15) (x ∘ Fin.cast (List.length_range (n := 15))) baseFn = x := by
  have hgen : ∀ (r k : ℕ) (_hkr : k + r = 15) (f : Fin r → Bool) (bf : Fin 15 → Bool) (j : Fin 15)
      (_hkj : k ≤ j.val),
      assignList15P6 (List.range' k r) (f ∘ Fin.cast (List.length_range' ..)) bf j =
        f ⟨j.val - k, by have := j.isLt; omega⟩ := by
    intro r
    induction r with
    | zero => intro k hkr _ _ j hkj; have := j.isLt; omega
    | succ r ih =>
        intro k hkr f bf j hkj
        have hk15 : k < 15 := by omega
        have hstep : assignList15P6 (List.range' k (r + 1)) (f ∘ Fin.cast (List.length_range' ..)) bf =
            assignList15P6 (k :: List.range' (k + 1) r)
              (f ∘ Fin.cast (by simp [List.length_range'])) bf :=
          assignList15P6_eq_of_eq List.range'_succ _ _ (fun _ _ _ => rfl) bf
        rw [hstep]; unfold assignList15P6; dsimp only; simp only [hk15, ↓reduceDIte]
        have hk_not : k ∉ List.range' (k + 1) r := by
          simp only [List.mem_range']; omega
        rw [assignList15P6_update_of_not_mem (List.range' (k + 1) r) _ bf k hk15 _ hk_not]
        by_cases hjk : j.val = k
        · have hj_eq : j = ⟨k, hk15⟩ := Fin.ext hjk; subst hj_eq
          rw [Function.update_self]; simp
        · have hj_ne : j ≠ ⟨k, hk15⟩ := fun h => hjk (congrArg Fin.val h)
          rw [Function.update_of_ne hj_ne]
          have htail : assignList15P6 (List.range' (k + 1) r)
              (fun t => (f ∘ Fin.cast (by simp [List.length_range'])) t.succ) bf =
              assignList15P6 (List.range' (k + 1) r)
                ((fun t : Fin r => f ⟨t.val + 1, by omega⟩) ∘ Fin.cast (List.length_range' ..)) bf :=
            assignList15P6_eq_of_eq rfl _ _ (fun _ _ _ => rfl) bf
          rw [htail]
          have hih := ih (k + 1) (by omega) (fun t : Fin r => f ⟨t.val + 1, by omega⟩) bf j (by omega)
          rw [hih]; congr 1; apply Fin.ext; dsimp; omega
  have heq_list : assignList15P6 (List.range 15) (x ∘ Fin.cast (List.length_range (n := 15))) baseFn =
      assignList15P6 (List.range' 0 15) (x ∘ Fin.cast (List.length_range' ..)) baseFn :=
    assignList15P6_eq_of_eq (List.range_eq_range' (n := 15)) _ _ (fun _ _ _ => rfl) baseFn
  rw [heq_list]; funext j; exact hgen 15 0 rfl x baseFn j (Nat.zero_le _)

/-- **Verified `15`-Bit Near-`p` All-Restrictions `U_2` `3`-Gate Elimination Certificate (`HasU2ElimTo 5`):**
Every `6`-dimensional subcube of `x ↦ isValidSecpXNat (baseNat17P6 + decodeNat x)` (`x : Fin 15 → Bool`)
satisfies both `HasQ23` and `NoTwoDrops`, certifying `9` consecutive `3`-gate `U_2` eliminations
plus a `7`-gate base floor (`34` binary gates on the low `15` variables alone)! -/
theorem secp256k1_isValidSecpX_nearP15_hasU2ElimTo_5 :
    HasU2ElimTo 5 (fun x : Fin 15 → Bool => isValidSecpXNat (baseNat17P6 + decodeNat x)) := by
  have h := secp256k1_nearP15_level_ge6_hasU2ElimTo 9 (List.range 15) (by simp)
    (List.pairwise_lt_range) (fun a ha => List.mem_range.mp ha) (fun _ => false)
  have hfun : subFn15SizedP6 (List.range 15) (by simp) (fun _ => false) =
      fun x : Fin 15 → Bool => isValidSecpXNat (baseNat17P6 + decodeNat x) := by
    funext x; unfold subFn15SizedP6; rw [assignList15P6_range15]
  rwa [hfun] at h

private def topVal15P6 : Fin 241 → Bool := encodeNat 241 (baseNat17P6 >>> 15)

private theorem topVal15P6_eq : 2 ^ 15 * decodeNat topVal15P6 = baseNat17P6 := by
  have hbound : baseNat17P6 >>> 15 < 2 ^ 241 := by decide
  rw [topVal15P6, decodeNat_encodeNat _ _ hbound]
  decide

/-- **NEW ALL-AND-TYPE (`U_2`) BINARY-GATE BREAKTHROUGH ON `isValidSecpXBool` (`275 ≤ C.size`):** -/
theorem secp256k1_isValidSecpX_b2_allAnd_size_ge_275 (b : Bool) (C : B2Circuit 256 1)
    (hall : ∀ u : Fin C.size, isAndTypeB2Op (C.program.lines u).op = true)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    275 ≤ C.size := by
  have hsupp_univ : C.program.wireSupport (C.outputs 0) = Finset.univ := by
    have h := secp256k1_isValidSecpX_b2_inputSupport_eq_univ b C hcomp
    simpa [B2Circuit.inputSupport] using h
  have hsupp_top : ∀ t : Fin 241, (⟨15 + t.val, by omega⟩ : Fin (15 + 241)) ∈
      C.program.wireSupport (C.outputs 0) := fun t => by
    rw [hsupp_univ]; exact Finset.mem_univ _
  let S := b2SimplifyProgram (inMapTopConst 15 241 topVal15P6) C.program
  have hS_sound : ∀ x : Fin 15 → Bool,
      (S.env (C.outputs 0)).eval S.program x = xor b (isValidSecpXNat (baseNat17P6 + decodeNat x)) := by
    intro x
    have h1 := b2SimplifyProgramOv_sound (inMapTopConst 15 241 topVal15P6) (fun _ => none) C.program x
      (fun _ _ h => by cases h) (C.outputs 0)
    rw [inMapTopConst_eval] at h1
    have h2 := hcomp (padTopConst topVal15P6 x)
    unfold B2Circuit.eval isValidSecpXBool at h2
    rw [decodeNat_padTopConst, topVal15P6_eq, Nat.add_comm] at h2
    exact h1.trans h2
  cases hout : S.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨x, y, hxy⟩ := secp256k1_isValidSecpX_nearP15_hasU2ElimTo_5.nonconst (by decide)
      have hx := hS_sound x; rw [hout] at hx
      have hy := hS_sound y; rw [hout] at hy
      simp only [B2SymWire.eval] at hx hy
      exact hxy (bool_xor_inj (hx.symm.trans hy))
  | wire neg w' =>
      have helim : 241 + S.size ≤ C.size :=
        b2_restrict_top_const_eliminates_ge (m := 15) (k := 241) topVal15P6 C.program (C.outputs 0) hsupp_top hout
      let C15 : B2Circuit 15 1 := ⟨S.size, S.program, fun _ => w'⟩
      have hC15_all : ∀ u : Fin C15.size, isAndTypeB2Op (C15.program.lines u).op = true :=
        b2SimplifyProgramOv_allAndType (inMapTopConst 15 241 topVal15P6) (fun _ => none) C.program hall
      have hC15_comp : ∀ x : Fin 15 → Bool,
          C15.eval x 0 = xor (xor b neg) (isValidSecpXNat (baseNat17P6 + decodeNat x)) := by
        intro x
        have h1 := hS_sound x; rw [hout] at h1
        simp only [B2SymWire.eval] at h1
        change S.program.trace x w' = _
        have h2 := (bool_xor_eq_iff neg (S.program.trace x w') _).mp h1
        rw [h2]; cases b <;> cases neg <;> cases isValidSecpXNat (baseNat17P6 + decodeNat x) <;> rfl
      have h34 : 3 * 15 - 2 * 5 - 1 ≤ C15.size :=
        u2_allAnd_size_ge_of_hasU2ElimTo (by decide) secp256k1_isValidSecpX_nearP15_hasU2ElimTo_5
          (xor b neg) C15 hC15_all hC15_comp
      change 3 * 15 - 2 * 5 - 1 ≤ S.size at h34
      omega

/-- **MONSTER `U_2` BINARY-GATE BREAKTHROUGH ON `isValidSecpXBool` (`275 ≤ binaryGateCount C`, `+8` Past Push #5's `267`!):**
Every unrestricted `Cslib` De Morgan `BoolCircuit 256 1` deciding `isValidSecpXBool` has **at least
`275` binary (`AND`/`OR`) gates alone**! -/
theorem secp256k1_isValidSecpX_u2_binaryGateCount_ge_275 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    275 ≤ binaryGateCount C := by
  let acc := boolProgramToB2Acc C.program
  have hsound : ∀ xb : Fin 256 → Bool, (acc.env (C.outputs 0)).eval acc.program xb = isValidSecpXBool xb :=
    fun xb => (boolProgramToB2Acc_sound C.program xb (C.outputs 0)).trans (hcomp xb)
  cases hout : acc.env (C.outputs 0) with
  | const c =>
      exfalso
      obtain ⟨x, y, hxy⟩ := secp256k1_isValidSecpX_nearP15_hasU2ElimTo_5.nonconst (by decide)
      have hx := hsound (padTopConst topVal15P6 x); rw [hout] at hx
      have hy := hsound (padTopConst topVal15P6 y); rw [hout] at hy
      simp only [B2SymWire.eval, isValidSecpXBool, decodeNat_padTopConst, topVal15P6_eq, Nat.add_comm] at hx hy
      exact hxy (hx.symm.trans hy)
  | wire neg w' =>
      let C' : B2Circuit 256 1 := ⟨acc.size, acc.program, fun _ => w'⟩
      have hC'_all : ∀ u : Fin C'.size, isAndTypeB2Op (C'.program.lines u).op = true :=
        boolProgramToB2Acc_allAndType C.program
      have hC'_comp : ∀ xb : Fin 256 → Bool, C'.eval xb 0 = xor neg (isValidSecpXBool xb) := by
        intro xb
        have h1 := hsound xb; rw [hout] at h1
        simp only [B2SymWire.eval] at h1
        change acc.program.trace xb w' = _
        exact (bool_xor_eq_iff neg (acc.program.trace xb w') _).mp h1
      have h275 : 275 ≤ acc.size := secp256k1_isValidSecpX_b2_allAnd_size_ge_275 neg C' hC'_all hC'_comp
      exact le_trans h275 (boolProgramToB2Acc_size_le C.program)

/-- **MONSTER `U_2` TOTAL-SIZE BREAKTHROUGH ON `isValidSecpXBool` (`283 ≤ C.size`, `+8` Past Push #5's `275`!):**
Stacks `275 ≤ binaryGateCount C` with Markov's sharp inversion floor `8 ≤ notGateCount C` via
`binaryGateCount_add_notGateCount_le_size`! -/
theorem secp256k1_isValidSecpX_u2_size_ge_283 (C : BoolCircuit 256 1)
    (hcomp : ∀ x : Cube 256, evalBool C x 0 = isValidSecpXBool x) :
    283 ≤ C.size := by
  have hbin := secp256k1_isValidSecpX_u2_binaryGateCount_ge_275 C hcomp
  have hnot := secp256k1_isValidSecpX_notGateCount_ge_8 C hcomp
  have hsum := binaryGateCount_add_notGateCount_le_size C
  omega

/-- **Upgraded Combined Full-`B_2` Silicon Profile v3 on Concrete `secp256k1` Curve Membership:**
Simultaneously certifies `268 ≤ C.size`, `8 ≤ C.depth`, and `16 ≤ C.nonlinearGateCount`! -/
theorem secp256k1_isValidSecpX_b2_full_profile_v3 (b : Bool) (C : B2Circuit 256 1)
    (hcomp : ∀ xb : Fin 256 → Bool, C.eval xb 0 = xor b (isValidSecpXBool xb)) :
    268 ≤ C.size ∧ 8 ≤ C.depth ∧ 16 ≤ C.nonlinearGateCount :=
  ⟨secp256k1_isValidSecpX_b2_size_ge_268 b C hcomp,
   (secp256k1_isValidSecpX_b2_depth_ge_8 b C hcomp).2,
   secp256k1_isValidSecpX_b2_nonlinear_ge_16 b C hcomp⟩

end RhoFloor.CurveCheckPush6
