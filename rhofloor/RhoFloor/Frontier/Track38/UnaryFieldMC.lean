module

public import Mathlib
public import RhoFloor.WeilCharSumEngine
public import RhoFloor.Secp256k1
public import RhoFloor.BitcoinPQShrincsVsP521Floor
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.Frontier.Track25
public import RhoFloor.Frontier.Track33Core
public import RhoFloor.Frontier.Track34
public import RhoFloor.Frontier.Track38.BeyondDegreeCore

/-!
# Track 38 — Front B (`UnaryFieldMC`):
Unconditional Arbitrary-Depth `MC`, Full-`B₂` Nonlinear Gate Count, and `MAJ ∘ XOR` Lower Bounds
for Literal Unary Bitcoin `secp256k1` & `NIST P-521` Prime-Field & Elliptic Decompression Maps

Zero-hypothesis, 100% unconditional Lean 4 formalization using our pure finite-sum 2-term rational
Lyapunov Riesz–Weil engine (`Track34.walshRiesz_dyadic_L1_le_2term` + `Track33Core`), exact
quadratic Gauss sums (`‖∑_x e((a x² + b x)/p)‖ = √p`), paired-sine twin-invariant minorants,
Track 25 non-quadratic bias-sharing, and Track 18 / `P521UnconditionalWeil` sharp elliptic Weil
bounds (ZERO heavy Era-2 shards, ZERO custom recursion or heartbeat overrides):

1. **Unary Modular Squaring `x ↦ x² mod p` — Single-Bit LSB (`bit 0`) & Literal MSB (`bit 255` / `bit 520`):**
   - Bitcoin `secp256k1`: **`MC, B₂ NL ≥ 22`**, **`MAJ ∘ XOR ≥ 3,900,000`**
   - `NIST P-521`: **`MC, B₂ NL ≥ 47`**, **`MAJ ∘ XOR ≥ 180,000,000,000,000`**
2. **Unary Modular Squaring `x ↦ x² mod p` — Multi-Output Low Bits & Canonical Full-Width `0 ≤ x < p`:**
   - Bitcoin `secp256k1` (`d = 32` low bits `0..31`, AND canonical full-width `256 → 256` on `0 ≤ x < p`):
     **`MC, B₂ NL ≥ 32`** (plus `d = 27`, `m_bias = 3` Track 25 bias-sharing **`MC, B₂ NL ≥ 30`**)
   - `NIST P-521` (`d = 95` low bits `0..94`, AND canonical full-width `521 → 521` on `0 ≤ x < p`):
     **`MC, B₂ NL ≥ 95`** (plus `d = 88`, `m_bias = 3` Track 25 bias-sharing **`MC, B₂ NL ≥ 91`**)
3. **Unary `QR_p` Modular Square Root (`y ↦ MSB(even-√y)` & `y ↦ LSB(small-√y)`):**
   - Bitcoin `secp256k1`: **`MC, B₂ NL ≥ 21`**, **`MAJ ∘ XOR ≥ 1,900,000`**
   - `NIST P-521`: **`MC, B₂ NL ≥ 46`**, **`MAJ ∘ XOR ≥ 90,000,000,000,000`**
4. **Literal Forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7 mod secp_p`) & `NIST P-521` Point
   Decompression (`y² = x³ - 3x + b₅₂₁ mod P-521`) (`x ↦ MSB(y_even(x))` & `x ↦ LSB(y_small(x))`):**
   - Bitcoin `secp256k1`: **`MC, B₂ NL ≥ 19`**, **`MAJ ∘ XOR ≥ 480,000`**
   - `NIST P-521`: **`MC, B₂ NL ≥ 44`**, **`MAJ ∘ XOR ≥ 22,000,000,000,000`**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RhoFloor.Frontier.Track38

open scoped BigOperators Classical
open RhoFloor.Secp256k1
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalWeil
open RhoFloor.WeilCharSumEngine
open RhoFloor.Frontier.Track18 (shortWeierstrass elliptic_expSum_sharp_weil_eta_ne_zero
  elliptic_expSum_sharp_weil_eta_eq_zero shortWeierstrass_cofactor_one_card_and_sum)

/-! ## Section 1: Exact Circuit Translators, Restrictions, & Affine-Independence `MC ≥ d` Floor -/

section Section1CircuitTranslators

/-- Translate a `Track38.MCAffine` directly into a `Track25.MCAffine`. -/
def toTrack25Affine {k : ℕ} (L : MCAffine k) : Track25.MCAffine k :=
  ⟨L.const, L.mask⟩

lemma toTrack25Affine_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    (toTrack25Affine L).eval v = L.eval v := rfl

/-- Translate a `Track38.MCGate` directly into a `Track25.MCGate`. -/
def toTrack25Gate {k : ℕ} (g : MCGate k) : Track25.MCGate k :=
  ⟨toTrack25Affine g.left, toTrack25Affine g.right⟩

/-- Translate a `Track38.MCProgram` directly into a `Track25.MCProgram`. -/
def toTrack25Program {n : ℕ} : {k : ℕ} → MCProgram n k → Track25.MCProgram n k
  | 0, .nil => .nil
  | _ + 1, .snoc prev gate => .snoc (toTrack25Program prev) (toTrack25Gate gate)

lemma toTrack25Program_evalWires {n : ℕ} :
    ∀ {k : ℕ} (P : MCProgram n k) (x : Fin n → Bool),
      (toTrack25Program P).evalWires x = P.evalWires x
  | 0, .nil, _ => rfl
  | _ + 1, .snoc prev gate, x => by
    have ih := toTrack25Program_evalWires prev x
    simp only [toTrack25Program, Track25.MCProgram.evalWires, MCProgram.evalWires, ih]
    rfl

/-- Translate a `Track38.MCCircuit` into a `Track25.MCCircuit` with identical `mcSize` and `eval`. -/
def toTrack25MC {n m : ℕ} (C : MCCircuit n m) : Track25.MCCircuit n m :=
  ⟨C.mcSize, toTrack25Program C.prog, fun j => toTrack25Affine (C.outputs j)⟩

lemma toTrack25MC_mcSize {n m : ℕ} (C : MCCircuit n m) :
    (toTrack25MC C).mcSize = C.mcSize := rfl

lemma toTrack25MC_eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) :
    (toTrack25MC C).eval x = C.eval x := by
  funext j
  simp only [toTrack25MC, Track25.MCCircuit.eval, MCCircuit.eval, toTrack25Program_evalWires]
  rfl

/-- Zero-AND restriction fixing the highest input bit `Fin.last m` to `false` in an `MCAffine`. -/
def restrictAffineLastFalse {m k : ℕ} (L : MCAffine ((m + 1) + k)) : MCAffine (m + k) where
  const := L.const
  mask := fun idx =>
    if h : idx.val < m then
      L.mask ⟨idx.val, by omega⟩
    else
      L.mask ⟨idx.val + 1, by omega⟩

/-- Helper wire vector inserting `false` at position `m` between `Fin m` and `Fin k`. -/
def insertWireFalse {m k : ℕ} (v : Fin (m + k) → Bool) : Fin ((m + 1) + k) → Bool :=
  fun i =>
    if h1 : i.val < m then
      v ⟨i.val, by omega⟩
    else if h2 : i.val = m then
      false
    else
      v ⟨i.val - 1, by omega⟩

lemma restrictAffineLastFalse_eval {m k : ℕ} (L : MCAffine ((m + 1) + k))
    (v : Fin (m + k) → Bool) :
    (restrictAffineLastFalse L).eval v = L.eval (insertWireFalse v) := by
  apply boolToZ2_injective
  rw [mcAffine_eval_z2, mcAffine_eval_z2]
  dsimp only [restrictAffineLastFalse]
  congr 1
  let e : Fin ((m + 1) + k) ≃ Option (Fin (m + k)) :=
    { toFun := fun i =>
        if h1 : i.val < m then some ⟨i.val, by omega⟩
        else if h2 : i.val = m then none
        else some ⟨i.val - 1, by omega⟩
      invFun := fun o =>
        match o with
        | none => ⟨m, by omega⟩
        | some j => if h : j.val < m then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      left_inv := fun i => by
        dsimp only
        split_ifs with h1 h2
        · simp [h1]
        · ext; exact h2.symm
        · have hnot : ¬ i.val - 1 < m := by omega
          simp only [hnot, ↓reduceDIte]
          ext; dsimp only; omega
      right_inv := fun o => by
        cases o with
        | none => simp
        | some j =>
          dsimp only
          by_cases h1 : j.val < m
          · simp [h1]
          · simp only [h1, ↓reduceDIte]
            have hnot1 : ¬ j.val + 1 < m := by omega
            have hnot2 : ¬ j.val + 1 = m := by omega
            simp only [hnot1, hnot2, ↓reduceDIte, Option.some.injEq]
            ext; dsimp only; omega }
  symm
  rw [Fintype.sum_equiv e _ (fun o => match o with
    | none => (0 : ZMod 2)
    | some j =>
        boolToZ2 (if h : j.val < m then L.mask ⟨j.val, by omega⟩
          else L.mask ⟨j.val + 1, by omega⟩) * boolToZ2 (v j))]
  · rw [Fintype.sum_option, zero_add]
  · intro i
    by_cases h1 : i.val < m
    · simp [e, insertWireFalse, h1]
    · by_cases h2 : i.val = m
      · simp [e, insertWireFalse, h2]
      · have hnot : ¬ i.val - 1 < m := by omega
        have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin ((m + 1) + k)) = i := by
          ext; dsimp only; omega
        simp [e, insertWireFalse, h1, h2, hnot, hidx]

/-- Zero-AND restriction fixing the highest input bit `Fin.last m` to `false` in an `MCProgram`. -/
def restrictProgramLastFalse {m : ℕ} : {k : ℕ} → MCProgram (m + 1) k → MCProgram m k
  | 0, .nil => .nil
  | _ + 1, .snoc prev gate =>
      .snoc (restrictProgramLastFalse prev)
        ⟨restrictAffineLastFalse gate.left, restrictAffineLastFalse gate.right⟩

lemma restrictProgramLastFalse_evalWires {m : ℕ} :
    ∀ {k : ℕ} (P : MCProgram (m + 1) k) (x : Fin m → Bool),
      insertWireFalse ((restrictProgramLastFalse P).evalWires x) =
        P.evalWires (Fin.snoc (α := fun _ => Bool) x false)
  | 0, .nil, x => by
    funext i
    simp only [restrictProgramLastFalse, MCProgram.evalWires, insertWireFalse]
    split_ifs with h1 h2
    · have : (Fin.cast (Nat.add_zero (m + 1)) i) = (⟨i.val, h1⟩ : Fin m).castSucc := by
        ext; rfl
      rw [this, Fin.snoc_castSucc]; rfl
    · have : (Fin.cast (Nat.add_zero (m + 1)) i) = Fin.last m := by
        ext; exact h2
      rw [this, Fin.snoc_last]
    · omega
  | k + 1, .snoc prev gate, x => by
    have ih := restrictProgramLastFalse_evalWires prev x
    funext i
    simp only [restrictProgramLastFalse, MCProgram.evalWires]
    have hgate :
        ((restrictAffineLastFalse gate.left).eval ((restrictProgramLastFalse prev).evalWires x) &&
         (restrictAffineLastFalse gate.right).eval ((restrictProgramLastFalse prev).evalWires x)) =
        (gate.left.eval (prev.evalWires (Fin.snoc (α := fun _ => Bool) x false)) &&
         gate.right.eval (prev.evalWires (Fin.snoc (α := fun _ => Bool) x false))) := by
      rw [restrictAffineLastFalse_eval, restrictAffineLastFalse_eval, ih]
    rw [hgate]
    refine Fin.lastCases ?_ ?_ i
    · have hnot1 : ¬ ((m + 1) + k) < m := by omega
      have hnot2 : ¬ ((m + 1) + k) = m := by omega
      simp only [insertWireFalse, Fin.val_last, Nat.add_eq, hnot1, hnot2, ↓reduceDIte]
      have hlast : (⟨(m + 1) + k - 1, by omega⟩ : Fin (m + (k + 1))) = Fin.last (m + k) := by
        ext; dsimp only [Fin.val_last]; omega
      rw [hlast, Fin.snoc_last, Fin.snoc_last]
    · intro j
      have hjlt : j.val < (m + 1) + k := by
        change j.val < (m + 1).add k; exact j.isLt
      rw [Fin.snoc_castSucc, ← ih]
      simp only [insertWireFalse, Fin.val_castSucc]
      split_ifs with h1 h2
      · have hcast : (⟨j.val, by omega⟩ : Fin (m + (k + 1))) =
            (⟨j.val, by omega⟩ : Fin (m + k)).castSucc := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]
      · rfl
      · have hcast : (⟨j.val - 1, by omega⟩ : Fin (m + (k + 1))) =
            (⟨j.val - 1, by omega⟩ : Fin (m + k)).castSucc := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]

/-- Zero-AND circuit restriction fixing input bit `Fin.last m` to `false` and keeping the first
`d ≤ outN` output wires. -/
def restrictLastFalseProj {m outN d : ℕ} (hd : d ≤ outN) (C : MCCircuit (m + 1) outN) :
    MCCircuit m d where
  mcSize := C.mcSize
  prog := restrictProgramLastFalse C.prog
  outputs := fun j => restrictAffineLastFalse (C.outputs ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)

lemma restrictLastFalseProj_mcSize {m outN d : ℕ} (hd : d ≤ outN) (C : MCCircuit (m + 1) outN) :
    (restrictLastFalseProj hd C).mcSize = C.mcSize := rfl

lemma restrictLastFalseProj_eval {m outN d : ℕ} (hd : d ≤ outN) (C : MCCircuit (m + 1) outN)
    (x : Fin m → Bool) (j : Fin d) :
    (restrictLastFalseProj hd C).eval x j =
      C.eval (Fin.snoc (α := fun _ => Bool) x false) ⟨j.val, lt_of_lt_of_le j.isLt hd⟩ := by
  simp only [restrictLastFalseProj, MCCircuit.eval, restrictAffineLastFalse_eval,
    restrictProgramLastFalse_evalWires]

lemma mcProgram_evalWires_castAdd {m : ℕ} :
    ∀ {k : ℕ} (P : MCProgram m k) (x : Fin m → Bool) (i : Fin m),
      P.evalWires x (Fin.castAdd k i) = x i
  | 0, .nil, x, i => by simp [MCProgram.evalWires]
  | k + 1, .snoc prev gate, x, i => by
      simp only [MCProgram.evalWires]
      have hcast : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by ext; rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mcProgram_evalWires_castAdd prev x i

/-- **Universal Linear-Algebraic `MC ≥ d` Floor from Affine-Independence:**
If `F : (Fin m → Bool) → Fin d → Bool` has no nonzero `𝔽₂`-linear combination lying in
`Track25.affSubspace m`, then EVERY `MCCircuit m d` computing `F` uses at least `d` AND gates. -/
theorem mc_ge_d_of_indep_mod_aff {m d : ℕ} (F : (Fin m → Bool) → Fin d → Bool)
    (hFindep : ∀ c : Fin d → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) ∈ Track25.affSubspace m → c = 0)
    (C : MCCircuit m d) (hC : C.computes F) :
    d ≤ C.mcSize := by
  by_contra hlt
  have hlt' : C.mcSize < d := Nat.lt_of_not_le hlt
  -- Linear map `c ↦ (u ↦ ∑ j, c j * (C.outputs j).mask (m + u))` from `Fin d → ZMod 2` to `Fin C.mcSize → ZMod 2`
  let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin C.mcSize → ZMod 2) :=
    { toFun := fun c u => ∑ j : Fin d, c j * Track25.boolToZ2 ((C.outputs j).mask ⟨m + u.val, by omega⟩)
      map_add' := fun c₁ c₂ => by
        funext u; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        funext u; simp [Finset.mul_sum, mul_assoc] }
  have hrank : Module.finrank (ZMod 2) (Fin C.mcSize → ZMod 2) <
      Module.finrank (ZMod 2) (Fin d → ZMod 2) := by
    simp [hlt']
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective φ := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hzero_gate : ∀ u : Fin C.mcSize,
      ∑ j : Fin d, c j * Track25.boolToZ2 ((C.outputs j).mask ⟨m + u.val, by omega⟩) = 0 := by
    intro u
    have h0 : φ c = 0 := LinearMap.mem_ker.mp hc_ker
    exact congrFun h0 u
  -- Show `linComb c F` is affine in `x`!
  have hlin_aff : Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) ∈ Track25.affSubspace m := by
    have hconst : Track25.boolToZ2 = boolToZ2 := by funext b; cases b <;> rfl
    let b₀ : ZMod 2 := ∑ j : Fin d, c j * Track25.boolToZ2 (C.outputs j).const
    let a : Fin m → ZMod 2 := fun i =>
      ∑ j : Fin d, c j * Track25.boolToZ2 ((C.outputs j).mask ⟨i.val, by omega⟩)
    have heq_fn : Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) =
        b₀ • (fun _ : Fin m → Bool => (1 : ZMod 2)) +
        ∑ i : Fin m, (a i) • (fun x : Fin m → Bool => Track25.boolToZ2 (x i)) := by
      funext x
      rw [Track25.linComb_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply]
      have hrew : ∀ j : Fin d,
          Track25.boolToZ2 (F x j) =
            Track25.boolToZ2 (C.outputs j).const +
            (∑ i : Fin m, Track25.boolToZ2 ((C.outputs j).mask ⟨i.val, by omega⟩) *
              Track25.boolToZ2 (x i)) +
            (∑ u : Fin C.mcSize, Track25.boolToZ2 ((C.outputs j).mask ⟨m + u.val, by omega⟩) *
              Track25.boolToZ2 (C.prog.evalWires x ⟨m + u.val, by omega⟩)) := by
        intro j
        rw [← hC x, MCCircuit.eval, hconst, mcAffine_eval_z2, ← hconst]
        rw [Fin.sum_univ_add]
        have hpref : ∀ i : Fin m, C.prog.evalWires x (Fin.castAdd C.mcSize i) = x i :=
          mcProgram_evalWires_castAdd C.prog x
        have hleft : (∑ i : Fin m, Track25.boolToZ2 ((C.outputs j).mask (Fin.castAdd C.mcSize i)) *
              Track25.boolToZ2 (C.prog.evalWires x (Fin.castAdd C.mcSize i))) =
            ∑ i : Fin m, Track25.boolToZ2 ((C.outputs j).mask ⟨i.val, by omega⟩) *
              Track25.boolToZ2 (x i) :=
          Finset.sum_congr rfl fun i _ => by rw [hpref i]; rfl
        have hright : (∑ u : Fin C.mcSize, Track25.boolToZ2 ((C.outputs j).mask (Fin.natAdd m u)) *
              Track25.boolToZ2 (C.prog.evalWires x (Fin.natAdd m u))) =
            ∑ u : Fin C.mcSize, Track25.boolToZ2 ((C.outputs j).mask ⟨m + u.val, by omega⟩) *
              Track25.boolToZ2 (C.prog.evalWires x ⟨m + u.val, by omega⟩) :=
          Finset.sum_congr rfl fun u _ => rfl
        rw [hleft, hright, add_assoc]
      simp_rw [hrew, mul_add, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin d, c j * ∑ i : Fin m,
            Track25.boolToZ2 ((C.outputs j).mask ⟨i.val, by omega⟩) * Track25.boolToZ2 (x i)) =
          ∑ i : Fin m, a i * Track25.boolToZ2 (x i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [a]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ j : Fin d, c j * ∑ u : Fin C.mcSize,
            Track25.boolToZ2 ((C.outputs j).mask ⟨m + u.val, by omega⟩) *
              Track25.boolToZ2 (C.prog.evalWires x ⟨m + u.val, by omega⟩)) = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hfac : (∑ j : Fin d, c j * (Track25.boolToZ2 ((C.outputs j).mask ⟨m + u.val, by omega⟩) *
              Track25.boolToZ2 (C.prog.evalWires x ⟨m + u.val, by omega⟩))) =
            (∑ j : Fin d, c j * Track25.boolToZ2 ((C.outputs j).mask ⟨m + u.val, by omega⟩)) *
              Track25.boolToZ2 (C.prog.evalWires x ⟨m + u.val, by omega⟩) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, hzero_gate u, zero_mul]
      rw [h1, h2, add_zero]
    rw [heq_fn]
    unfold Track25.affSubspace
    exact Submodule.add_mem _
      (Submodule.smul_mem _ b₀ (Submodule.subset_span (Or.inl rfl)))
      (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (a i) (Submodule.subset_span (Or.inr ⟨i, rfl⟩)))
  exact hc_ne (hFindep c hlin_aff)

end Section1CircuitTranslators

/-! ## Section 2: Tight 2-Term Lyapunov Riesz–Weil Engine (`λ₂ = 1323/1000`, `Cw₂ = 263/200`) -/

section Section2TightTwoTermLyapunov

lemma track33_eCircle_eq_track34 (θ : ℝ) :
    Track33.eCircle θ = Track34.eCircle θ := rfl

lemma track33_bitDecode_eq_track34 {m : ℕ} (x : Fin m → Bool) :
    Track33.bitDecode x = Track34.bitDecode x := rfl

lemma track33_bitInner_eq_track34 {m : ℕ} (a x : Fin m → Bool) :
    Track33.bitInner a x = Track34.bitInner a x := rfl

lemma track33_z2SignR_eq_track34 (z : ZMod 2) :
    Track33.z2SignR z = Track34.z2SignR z := rfl

lemma track33_walshRieszSum_eq_track34 {m : ℕ} (a : Fin m → Bool) (θ : ℝ) :
    Track33.walshRieszSum a θ = Track34.walshRieszSum a θ := rfl

/-- **Tight Half-Cube 2-Term Lyapunov Prime-Modulus Walsh–Riesz `L¹` Bound:**
For `m ≥ 1` and `2^m < p < 2^{m+1}`, combining `Track33.trigPoly_modulus_L1_le_grid_L1`
(`A = 2^{m+1}, B = c = 2^{m-1}, M = 4 * 2^m`) with `Track34.walshRiesz_dyadic_L1_le_2term`
(`Cw₂ = 263/200`, `λ₂ = 1323/1000`) yields:
`(1/p) ∑_{ξ < p} ‖walshRieszSum a (ξ/p)‖ ≤ (5/3 + (8/3)(1 - p / 2^{m+1})) * (263/200) * (1323/1000)^m`. -/
theorem modulus_walsh_riesz_L1_le_2term_tight
    {m p : ℕ} (hm : 1 ≤ m) (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (a : Fin m → Bool) :
    (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖Track33.walshRieszSum a ((ξ.val : ℝ) / (p : ℝ))‖ ≤
      ((5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        ((263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ m) := by
  set N : ℕ := 2 ^ m
  set B : ℕ := 2 ^ (m - 1)
  set A : ℕ := 2 ^ (m + 1)
  set M : ℕ := 4 * 2 ^ m
  have h2m : N = 2 * B := by
    dsimp [N, B]
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', pow_succ, mul_comm]
  have hA_eq : A = 4 * B := by
    dsimp [A]; rw [pow_succ, mul_comm]; omega
  have hM_eq : M = 8 * B := by
    dsimp [M]; omega
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hppos : 0 < p := by omega
  let e := Equiv.ofBijective _ (@Track33.bitDecode_bijective_fin m)
  let coeff : Fin N → ℂ := fun n => (Track33.z2SignR (Track33.bitInner a (e.symm n)) : ℂ)
  have hpoly : ∀ θ : ℝ,
      (∑ n : Fin N, coeff n * Track33.eCircle ((n.val : ℝ) * θ)) = Track33.walshRieszSum a θ := by
    intro θ
    unfold Track33.walshRieszSum
    symm
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hev : (e x).val = Track33.bitDecode x := rfl
    simp [coeff, hev]
  have htr := Track33.trigPoly_modulus_L1_le_grid_L1 (N := N) (p := p) (A := A) (B := B)
    (c := B) (M := M) hppos hBpos (by omega) (by omega) (by omega) hMpos
    (le_refl B) (by omega) (by omega) (by omega) coeff
  dsimp only at htr
  simp_rw [hpoly] at htr
  have hK_eq :
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) =
      (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have hmax : max (0 : ℝ) (1 - (p : ℝ) / (A : ℝ)) = 1 - (p : ℝ) / (A : ℝ) := by
      apply max_eq_right
      have : (p : ℝ) / (A : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hhi.le)
      linarith
    have hAB : (A - B : ℕ) = 3 * B := by omega
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
    have hA_R : (A : ℝ) = 4 * (B : ℝ) := by exact_mod_cast hA_eq
    have hAB_R : ((A - B : ℕ) : ℝ) = 3 * (B : ℝ) := by exact_mod_cast hAB
    rw [hmax, hAB_R, hA_R]
    have hdiv1 : (4 * (B : ℝ)) / (3 * (B : ℝ)) = 4 / 3 := by field_simp
    have hdiv2 : (B : ℝ) / (3 * (B : ℝ)) = 1 / 3 := by field_simp
    rw [hdiv1, hdiv2, ← hA_R]
    change (4 / 3 : ℝ) * (1 + 2 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) + 1 / 3 = _
    ring
  rw [hK_eq] at htr
  have hgrid : (M : ℝ)⁻¹ * ∑ t : Fin M, ‖Track33.walshRieszSum a ((t.val : ℝ) / (M : ℝ))‖ ≤
      (263 / 200 : ℝ) * (1323 / 1000 : ℝ) ^ m := by
    simp_rw [track33_walshRieszSum_eq_track34]
    exact Track34.walshRiesz_dyadic_L1_le_2term (m := m) (q := 4) (by decide) a
  have hKnn : 0 ≤ (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have : (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast hhi.le)
    linarith
  exact htr.trans (mul_le_mul_of_nonneg_left hgrid hKnn)

/-! ### 2.1 Small-Integer 2-Term Power Arithmetic & Concrete `secp256k1` / `NIST P-521` Ceilings -/

lemma pow_1323_1000_16_le : (1323 / 1000 : ℝ) ^ 16 ≤ (137651 / 100000 : ℝ) * (2 : ℝ) ^ 6 := by
  norm_num

lemma pow_1323_1000_128_le : (1323 / 1000 : ℝ) ^ 128 ≤ (1007 / 1250 : ℝ) * (2 : ℝ) ^ 52 := by
  rw [show (1323 / 1000 : ℝ) ^ 128 = ((1323 / 1000 : ℝ) ^ 16) ^ 8 by rw [← pow_mul]]
  calc ((1323 / 1000 : ℝ) ^ 16) ^ 8
      ≤ ((137651 / 100000 : ℝ) * 2 ^ 6) ^ 8 :=
        pow_le_pow_left₀ (by positivity) pow_1323_1000_16_le 8
    _ = (137651 / 100000 : ℝ) ^ 8 * (2 : ℝ) ^ 48 := by rw [mul_pow, ← pow_mul]
    _ ≤ ((1007 / 1250 : ℝ) * 2 ^ 4) * (2 : ℝ) ^ 48 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (1007 / 1250 : ℝ) * (2 : ℝ) ^ 52 := by
        rw [mul_assoc, ← pow_add]

lemma pow_1323_1000_255_le : (1323 / 1000 : ℝ) ^ 255 ≤ (9811 / 10000 : ℝ) * (2 : ℝ) ^ 103 := by
  have h1 : (1323 / 1000 : ℝ) ^ 255 = (1000 / 1323 : ℝ) * ((1323 / 1000 : ℝ) ^ 128) ^ 2 := by
    have : (1323 / 1000 : ℝ) ^ 256 = ((1323 / 1000 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]
    rw [← this, show (256 : ℕ) = 255 + 1 by rfl, pow_succ]
    ring
  rw [h1]
  calc (1000 / 1323 : ℝ) * ((1323 / 1000 : ℝ) ^ 128) ^ 2
      ≤ (1000 / 1323 : ℝ) * ((1007 / 1250 : ℝ) * 2 ^ 52) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pow_1323_1000_128_le 2) (by positivity)
    _ = ((1000 / 1323 : ℝ) * (1007 / 1250 : ℝ) ^ 2 * 2) * (2 : ℝ) ^ 103 := by
        rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ 104 = 2 * (2 : ℝ) ^ 103 by rw [← pow_succ']]; ring
    _ ≤ (9811 / 10000 : ℝ) * (2 : ℝ) ^ 103 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma pow_1323_1000_520_le : (1323 / 1000 : ℝ) ^ 520 ≤ (6177 / 6250 : ℝ) * (2 : ℝ) ^ 210 := by
  have h1 : (1323 / 1000 : ℝ) ^ 520 = (1323 / 1000 : ℝ) ^ 8 * ((1323 / 1000 : ℝ) ^ 128) ^ 4 := by
    rw [← pow_mul, ← pow_add]
  rw [h1]
  calc (1323 / 1000 : ℝ) ^ 8 * ((1323 / 1000 : ℝ) ^ 128) ^ 4
      ≤ (1323 / 1000 : ℝ) ^ 8 * ((1007 / 1250 : ℝ) * 2 ^ 52) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pow_1323_1000_128_le 4) (by positivity)
    _ = ((1323 / 1000 : ℝ) ^ 8 * (1007 / 1250 : ℝ) ^ 4 / 4) * (2 : ℝ) ^ 210 := by
        rw [mul_pow, ← pow_mul, show (2 : ℝ) ^ 210 = 4 * (2 : ℝ) ^ 208 by
          rw [show (210 : ℕ) = 2 + 208 by rfl, pow_add]; norm_num]; ring
    _ ≤ (6177 / 6250 : ℝ) * (2 : ℝ) ^ 210 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma K_half_le_of_gap {m q : ℕ} (hq : q < 2 ^ (m + 1))
    (hgap : 800000 * (2 ^ (m + 1) - q) ≤ 2 ^ (m + 1)) :
    (5 / 3 : ℝ) + (8 / 3 : ℝ) * (1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 500001 / 300000 := by
  have h2pos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hgapR : 800000 * (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hcast : ((800000 * (2 ^ (m + 1) - q) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgap
    rw [Nat.cast_mul, Nat.cast_sub hq.le] at hcast
    simpa using hcast
  have h1 : 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / 800000 := by
    rw [show 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) by field_simp]
    rw [div_le_div_iff₀ h2pos (by norm_num)]
    linarith
  linarith

lemma K_full_le_of_gap {m q : ℕ} (hq : q < 2 ^ (m + 1))
    (hgap : 800000 * (2 ^ (m + 1) - q) ≤ 2 ^ (m + 1)) :
    3 + 4 * (1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 3000005 / 1000000 := by
  have h2pos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hgapR : 800000 * (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
    have hcast : ((800000 * (2 ^ (m + 1) - q) : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hgap
    rw [Nat.cast_mul, Nat.cast_sub hq.le] at hcast
    simpa using hcast
  have h1 : 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 / 800000 := by
    rw [show 1 - (q : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) =
        (((2 ^ (m + 1) : ℕ) : ℝ) - (q : ℝ)) / ((2 ^ (m + 1) : ℕ) : ℝ) by field_simp]
    rw [div_le_div_iff₀ h2pos (by norm_num)]
    linarith
  linarith

lemma secp_p_basic_bounds :
    5 ≤ Secp256k1.p ∧ 2 ^ 255 < Secp256k1.p ∧ Secp256k1.p < 2 ^ 256 ∧
    800000 * (2 ^ 256 - Secp256k1.p) ≤ 2 ^ 256 ∧
    Secp256k1.n ≤ Secp256k1.p + 1 ∧
    (Secp256k1.p + 1 - Secp256k1.n) ^ 2 < 4 * Secp256k1.p := by decide

lemma p521_p_basic_bounds :
    5 ≤ p521_p ∧ 2 ^ 520 < p521_p ∧ p521_p < 2 ^ 521 ∧
    800000 * (2 ^ 521 - p521_p) ≤ 2 ^ 521 ∧
    p521_n ≤ p521_p + 1 ∧
    (p521_p + 1 - p521_n) ^ 2 < 4 * p521_p := by decide

lemma sqrt_two_le_14143 : Real.sqrt 2 ≤ 14143 / 10000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma sqrt_secp_p_le : Real.sqrt (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 128 := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (Secp256k1.p : ℝ) ≤ ((2 ^ 256 : ℕ) : ℝ) := by
    exact_mod_cast secp_p_basic_bounds.2.2.1.le
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1
  calc (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 256 := h1
    _ = ((2 : ℝ) ^ 128) ^ 2 := by rw [← pow_mul]

lemma sqrt_p521_p_le : Real.sqrt (p521_p : ℝ) ≤ (14143 / 10000 : ℝ) * (2 : ℝ) ^ 260 := by
  have h1 : (p521_p : ℝ) ≤ 2 * ((2 : ℝ) ^ 260) ^ 2 := by
    have hc : (p521_p : ℝ) ≤ ((2 ^ 521 : ℕ) : ℝ) := by
      exact_mod_cast p521_p_basic_bounds.2.2.1.le
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc
    calc (p521_p : ℝ) ≤ (2 : ℝ) ^ 521 := hc
      _ = 2 * ((2 : ℝ) ^ 260) ^ 2 := by rw [← pow_mul, ← pow_succ']
  calc Real.sqrt (p521_p : ℝ)
      ≤ Real.sqrt (2 * ((2 : ℝ) ^ 260) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt 2 * Real.sqrt (((2 : ℝ) ^ 260) ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * (2 : ℝ) ^ 260 := by rw [Real.sqrt_sq (by positivity)]
    _ ≤ (14143 / 10000 : ℝ) * (2 : ℝ) ^ 260 :=
        mul_le_mul_of_nonneg_right sqrt_two_le_14143 (by positivity)

/-- Concrete 2-term Lyapunov ceiling for `secp256k1` `L¹` norm: `secpL1_2term = (21503/10000) * 2^103`. -/
noncomputable def secpL1_2term : ℝ := (21503 / 10000 : ℝ) * (2 : ℝ) ^ 103

/-- Concrete 2-term Lyapunov ceiling for `NIST P-521` `L¹` norm:
`p521L1_2term = (500001/300000) * (263/200) * (6177/6250) * 2^210`. -/
noncomputable def p521L1_2term : ℝ :=
  (500001 / 300000 : ℝ) * (263 / 200 : ℝ) * (6177 / 6250 : ℝ) * (2 : ℝ) ^ 210

lemma secp_p_walsh_L1_2term_le (a : Fin 255 → Bool) :
    (Secp256k1.p : ℝ)⁻¹ * ∑ ξ : Fin Secp256k1.p,
        ‖Track33.walshRieszSum a ((ξ.val : ℝ) / (Secp256k1.p : ℝ))‖ ≤ secpL1_2term := by
  have h1 := modulus_walsh_riesz_L1_le_2term_tight (m := 255) (p := Secp256k1.p) (by omega)
    secp_p_basic_bounds.2.1 secp_p_basic_bounds.2.2.1 a
  have hK := K_half_le_of_gap secp_p_basic_bounds.2.2.1 secp_p_basic_bounds.2.2.2.1
  have hp := pow_1323_1000_255_le
  unfold secpL1_2term
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * ((263 / 200 : ℝ) * ((9811 / 10000 : ℝ) * (2 : ℝ) ^ 103)) := by
        gcongr
    _ = ((500001 / 300000 : ℝ) * (263 / 200 : ℝ) * (9811 / 10000 : ℝ)) * (2 : ℝ) ^ 103 := by ring
    _ ≤ (21503 / 10000 : ℝ) * (2 : ℝ) ^ 103 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma secp_sqrt_mul_L1_2term_le :
    Real.sqrt (Secp256k1.p : ℝ) * secpL1_2term ≤ (21503 / 10000 : ℝ) * (2 : ℝ) ^ 231 := by
  unfold secpL1_2term
  calc Real.sqrt (Secp256k1.p : ℝ) * ((21503 / 10000 : ℝ) * (2 : ℝ) ^ 103)
      ≤ (2 : ℝ) ^ 128 * ((21503 / 10000 : ℝ) * (2 : ℝ) ^ 103) :=
        mul_le_mul_of_nonneg_right sqrt_secp_p_le (by positivity)
    _ = (21503 / 10000 : ℝ) * ((2 : ℝ) ^ 128 * (2 : ℝ) ^ 103) := by ring
    _ = (21503 / 10000 : ℝ) * (2 : ℝ) ^ 231 := by rw [← pow_add]

lemma p521_p_walsh_L1_2term_le (a : Fin 520 → Bool) :
    (p521_p : ℝ)⁻¹ * ∑ ξ : Fin p521_p,
        ‖Track33.walshRieszSum a ((ξ.val : ℝ) / (p521_p : ℝ))‖ ≤ p521L1_2term := by
  have h1 := modulus_walsh_riesz_L1_le_2term_tight (m := 520) (p := p521_p) (by omega)
    p521_p_basic_bounds.2.1 p521_p_basic_bounds.2.2.1 a
  have hK := K_half_le_of_gap p521_p_basic_bounds.2.2.1 p521_p_basic_bounds.2.2.2.1
  have hp := pow_1323_1000_520_le
  unfold p521L1_2term
  calc _ ≤ _ := h1
    _ ≤ (500001 / 300000 : ℝ) * ((263 / 200 : ℝ) * ((6177 / 6250 : ℝ) * (2 : ℝ) ^ 210)) := by
        gcongr
    _ = (500001 / 300000 : ℝ) * (263 / 200 : ℝ) * (6177 / 6250 : ℝ) * (2 : ℝ) ^ 210 := by ring

lemma p521_sqrt_mul_L1_2term_le :
    Real.sqrt (p521_p : ℝ) * p521L1_2term ≤ (6127 / 2000 : ℝ) * (2 : ℝ) ^ 470 := by
  unfold p521L1_2term
  calc Real.sqrt (p521_p : ℝ) *
          ((500001 / 300000 : ℝ) * (263 / 200 : ℝ) * (6177 / 6250 : ℝ) * (2 : ℝ) ^ 210)
      ≤ ((14143 / 10000 : ℝ) * (2 : ℝ) ^ 260) *
          ((500001 / 300000 : ℝ) * (263 / 200 : ℝ) * (6177 / 6250 : ℝ) * (2 : ℝ) ^ 210) :=
        mul_le_mul_of_nonneg_right sqrt_p521_p_le (by positivity)
    _ = ((14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (263 / 200 : ℝ) * (6177 / 6250 : ℝ)) *
          ((2 : ℝ) ^ 260 * (2 : ℝ) ^ 210) := by ring
    _ = ((14143 / 10000 : ℝ) * (500001 / 300000 : ℝ) * (263 / 200 : ℝ) * (6177 / 6250 : ℝ)) *
          (2 : ℝ) ^ 470 := by rw [← pow_add]
    _ ≤ (6127 / 2000 : ℝ) * (2 : ℝ) ^ 470 :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Section2TightTwoTermLyapunov

/-! ## Section 3: Exact Quadratic Gauss Sum, Walsh-Twist Engines, & Weighted-Minorant `MAJ ∘ XOR` -/

section Section3GaussAndTwists

/-- **Exact Quadratic Gauss Sum Modulus (`‖∑_{x ∈ 𝔽_p} e((a x² + b x)/p)‖ = √p`):**
Proved directly by squaring and shifting `x = y + h` for every odd prime `p` and every `a ≠ 0`. -/
theorem norm_sum_stdAddChar_quadratic_eq_sqrt
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (a * x ^ 2 + b * x) : ℂ)‖ = Real.sqrt (p : ℝ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  set S : ℂ := ∑ x : ZMod p, (ZMod.stdAddChar (a * x ^ 2 + b * x) : ℂ)
  have hsqC : ((‖S‖ ^ 2 : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
    rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S by
      rw [Complex.mul_conj', Complex.ofReal_pow]]
    have hconj : starRingEnd ℂ S = ∑ y : ZMod p, (ZMod.stdAddChar (-(a * y ^ 2 + b * y)) : ℂ) := by
      dsimp only [S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Track33.eCircle_stdAddChar, Track33.eCircle_conj, ← neg_div]
      have hneg : (ZMod.stdAddChar (-(a * y ^ 2 + b * y)) : ℂ) =
          Track33.eCircle (-((a * y ^ 2 + b * y).val : ℝ) / (p : ℝ)) := by
        rw [show -((a * y ^ 2 + b * y).val : ℝ) / (p : ℝ) =
            (((-((a * y ^ 2 + b * y).val : ℤ) : ℤ) : ℝ) / (p : ℝ)) by push_cast; ring,
          Track33.eCircle_div_eq_stdAddChar]
        simp
      exact hneg.symm
    rw [hconj]
    calc S * ∑ y : ZMod p, (ZMod.stdAddChar (-(a * y ^ 2 + b * y)) : ℂ)
        = ∑ y : ZMod p, ∑ x : ZMod p,
            (ZMod.stdAddChar ((a * x ^ 2 + b * x) - (a * y ^ 2 + b * y)) : ℂ) := by
          dsimp only [S]
          rw [Finset.sum_mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [← AddChar.map_add_eq_mul, sub_eq_add_neg]
      _ = ∑ y : ZMod p, ∑ h : ZMod p,
            (ZMod.stdAddChar ((2 * a * h) * y + (a * h ^ 2 + b * h)) : ℂ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          let eShift : ZMod p ≃ ZMod p := Equiv.addRight y
          symm
          refine Fintype.sum_equiv eShift _ _ fun h => ?_
          congr 2; dsimp [eShift]; ring
      _ = ∑ h : ZMod p, (ZMod.stdAddChar (a * h ^ 2 + b * h) : ℂ) *
            ∑ y : ZMod p, (ZMod.stdAddChar ((2 * a * h) * y) : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← AddChar.map_add_eq_mul]
          exact congrArg (fun z : ZMod p => (ZMod.stdAddChar z : ℂ)) (by ring)
      _ = ∑ h : ZMod p, (ZMod.stdAddChar (a * h ^ 2 + b * h) : ℂ) *
            (if 2 * a * h = 0 then (p : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [sum_stdAddChar_mul]
      _ = ((p : ℝ) : ℂ) := by
          rw [Finset.sum_eq_single (0 : ZMod p)]
          · simp
          · intro h _ hh0
            have hne : 2 * a * h ≠ 0 := mul_ne_zero (mul_ne_zero h2ne ha) hh0
            simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsqR : ‖S‖ ^ 2 = (p : ℝ) := Complex.ofReal_injective hsqC
  have hnn : 0 ≤ ‖S‖ := norm_nonneg S
  rw [← Real.sqrt_sq hnn, hsqR]

/-- Elementary Fourier indicator identity on `ZMod p` for `m`-bit inputs `x : Fin m → Bool` (`2^m < p`):
for EVERY `z : ZMod p`,
`(1/p) ∑_{ξ : Fin p} walshRieszSum u (ξ/p) * stdAddChar (-(ξ : ZMod p) * z)` equals
`z2SignR (bitInner u x)` if `z.val = bitDecode x`, and `0` if `z.val ≥ 2^m`. -/
lemma walshRieszSum_fourier_eval_zmod {p m : ℕ} [hp : Fact p.Prime] (h2mp : 2 ^ m < p)
    (u : Fin m → Bool) (z : ZMod p) :
    ((p : ℝ) : ℂ)⁻¹ *
        ∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * z) : ℂ) =
      if z.val < 2 ^ m then
        (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m z.val)) : ℂ)
      else 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  have hswap :
      (∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * z) : ℂ)) =
      ∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
        ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * ((Track33.bitDecode x : ZMod p) - z)) : ℂ) := by
    unfold Track33.walshRieszSum
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [mul_assoc]
    congr 1
    have he : Track33.eCircle ((Track33.bitDecode x : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) =
        (ZMod.stdAddChar ((ξ.val : ZMod p) * (Track33.bitDecode x : ZMod p)) : ℂ) := by
      rw [show (Track33.bitDecode x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) =
            ((((ξ.val * Track33.bitDecode x : ℕ) : ℤ) : ℝ) / (p : ℝ)) by push_cast; ring,
          Track33.eCircle_div_eq_stdAddChar]
      simp
    rw [he, ← AddChar.map_add_eq_mul]
    congr 2; ring
  have horth : ∀ w : ZMod p,
      (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * w) : ℂ)) =
        if w = 0 then (p : ℂ) else 0 := by
    intro w
    let eFin : Fin p ≃ ZMod p :=
      { toFun := fun ξ => (ξ.val : ZMod p)
        invFun := fun a => ⟨a.val, a.val_lt⟩
        left_inv := fun ξ => Fin.ext (ZMod.val_natCast_of_lt ξ.isLt)
        right_inv := fun a => ZMod.natCast_zmod_val a }
    rw [Fintype.sum_equiv eFin _ (fun a : ZMod p => (ZMod.stdAddChar (w * a) : ℂ))
      (fun ξ => by simp [eFin, mul_comm])]
    exact sum_stdAddChar_mul w
  rw [hswap]
  simp_rw [horth]
  by_cases hz : z.val < 2 ^ m
  · rw [ite_eq_left hz]
    set x₀ : Fin m → Bool := Track34.bitEncode m z.val
    have hx₀_dec : Track33.bitDecode x₀ = z.val := by
      rw [track33_bitDecode_eq_track34]
      exact Track34.bitDecode_bitEncode hz
    have hx₀_zmod : (Track33.bitDecode x₀ : ZMod p) = z := by
      rw [hx₀_dec, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single x₀]
    · simp only [hx₀_zmod, sub_self, ↓reduceIte]
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
        mul_assoc, inv_mul_cancel₀ hpC, mul_one]
    · intro x _ hne
      have hneZ : (Track33.bitDecode x : ZMod p) - z ≠ 0 := by
        intro h0
        have heqZ : (Track33.bitDecode x : ZMod p) = z := sub_eq_zero.mp h0
        have hlt : Track33.bitDecode x < p := lt_trans (Track33.bitDecode_lt_two_pow x) h2mp
        have hval : Track33.bitDecode x = z.val := by
          rw [← heqZ, ZMod.val_natCast_of_lt hlt]
        exact hne (Track33.bitDecode_injective (hval.trans hx₀_dec.symm))
      simp [hneZ]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right hz]
    have hzero : (∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
        (if (Track33.bitDecode x : ZMod p) - z = 0 then (p : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hneZ : (Track33.bitDecode x : ZMod p) - z ≠ 0 := by
        intro h0
        have heqZ : (Track33.bitDecode x : ZMod p) = z := sub_eq_zero.mp h0
        have hlt : Track33.bitDecode x < p := lt_trans (Track33.bitDecode_lt_two_pow x) h2mp
        have hval : Track33.bitDecode x = z.val := by
          rw [← heqZ, ZMod.val_natCast_of_lt hlt]
        exact hz (hval ▸ Track33.bitDecode_lt_two_pow x)
      simp [hneZ]
    rw [hzero, mul_zero]

/-- **Universal Walsh-Twisted Quadratic Exponential-Sum Bound (`x ↦ x² mod p`):**
For EVERY odd prime `p`, `2^m < p`, `η ≠ 0`, and `u : Fin m → Bool`:
`‖∑_{x : Fin m → Bool} (-1)^{⟨u, x⟩} e(η x² / p)‖ ≤ √p * L1_p(u)`. -/
theorem quad_walsh_twist_le
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    {η : ZMod p} (hη : η ≠ 0) (u : Fin m → Bool) :
    ‖∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
        (ZMod.stdAddChar (η * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)‖ ≤
      Real.sqrt (p : ℝ) * L1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hident :
      (∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
          (ZMod.stdAddChar (η * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) =
      ((p : ℝ) : ℂ)⁻¹ *
        ∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
          ∑ z : ZMod p, (ZMod.stdAddChar (η * z ^ 2 + (-(ξ.val : ZMod p)) * z) : ℂ) := by
    have hstep1 :
        (∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
            (ZMod.stdAddChar (η * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) =
        ∑ z : ZMod p,
          (if z.val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m z.val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * z ^ 2) : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : ZMod p => z.val < 2 ^ m)]
      have hzero : (∑ z ∈ Finset.univ.filter (fun z : ZMod p => ¬ z.val < 2 ^ m),
          (if z.val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m z.val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * z ^ 2) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun z hz => by
          have hnot := (Finset.mem_filter.mp hz).2
          simp [hnot]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun (x : Fin m → Bool) _ => (Track33.bitDecode x : ZMod p))
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ZMod.val_natCast_of_lt (lt_trans (Track33.bitDecode_lt_two_pow x) h2mp)]
          exact Track33.bitDecode_lt_two_pow x⟩)
        (fun x₁ _ x₂ _ h => by
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (lt_trans (Track33.bitDecode_lt_two_pow x₁) h2mp),
            ZMod.val_natCast_of_lt (lt_trans (Track33.bitDecode_lt_two_pow x₂) h2mp)] at hv
          exact Track33.bitDecode_injective hv)
        (fun z hz => by
          have hzlt : z.val < 2 ^ m := (Finset.mem_filter.mp hz).2
          refine ⟨Track34.bitEncode m z.val, Finset.mem_univ _, ?_⟩
          rw [track33_bitDecode_eq_track34, Track34.bitDecode_bitEncode hzlt, ZMod.natCast_zmod_val])
        (fun x _ => by
          have hlt := Track33.bitDecode_lt_two_pow x
          have hval : (Track33.bitDecode x : ZMod p).val = Track33.bitDecode x :=
            ZMod.val_natCast_of_lt (lt_trans hlt h2mp)
          have hzlt : (Track33.bitDecode x : ZMod p).val < 2 ^ m := hval.symm ▸ hlt
          rw [ite_eq_left hzlt, hval]
          have henc : Track34.bitEncode m (Track33.bitDecode x) = x := by
            apply Track33.bitDecode_injective
            rw [track33_bitDecode_eq_track34, Track34.bitDecode_bitEncode hlt]
          rw [henc])
    rw [hstep1]
    simp_rw [← walshRieszSum_fourier_eval_zmod h2mp u, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; ring
  rw [hident, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
  calc (p : ℝ)⁻¹ * ‖∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
          ∑ z : ZMod p, (ZMod.stdAddChar (η * z ^ 2 + (-(ξ.val : ZMod p)) * z) : ℂ)‖
      ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
            ∑ z : ZMod p, (ZMod.stdAddChar (η * z ^ 2 + (-(ξ.val : ZMod p)) * z) : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ * Real.sqrt (p : ℝ) := by
        congr 1; refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [norm_mul, norm_sum_stdAddChar_quadratic_eq_sqrt hp3 hη]
    _ = Real.sqrt (p : ℝ) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
          ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ Real.sqrt (p : ℝ) * L1 :=
        mul_le_mul_of_nonneg_left (hL1 u) (Real.sqrt_nonneg _)

/-- Exact sum of `(-1)^{⟨u, x⟩}` over `Fin m → Bool`. -/
lemma sum_z2SignR_bitInner_eq {m : ℕ} (u : Fin m → Bool) :
    (∑ x : Fin m → Bool, Track33.z2SignR (Track33.bitInner u x)) =
      if u = fun _ => false then (2 ^ m : ℝ) else 0 := by
  by_cases hu : u = fun _ => false
  · subst hu
    simp [Track33.bitInner_zero_left, Track33.z2SignR_zero]
  · rw [ite_eq_right hu]
    have hex : ∃ i₀ : Fin m, u i₀ = true := by
      by_contra hall; push Not at hall
      exact hu (funext fun i => Bool.eq_false_iff.mpr (hall i))
    rcases hex with ⟨i₀, hi₀⟩
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun x i => if i = i₀ then !x i else x i
        invFun := fun x i => if i = i₀ then !x i else x i
        left_inv := fun x => by funext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun x => by funext i; by_cases h : i = i₀ <;> simp [h] }
    set S : ℝ := ∑ x : Fin m → Bool, Track33.z2SignR (Track33.bitInner u x)
    have hshift : S = ∑ x : Fin m → Bool, Track33.z2SignR (Track33.bitInner u (flip x)) :=
      Fintype.sum_equiv flip _ _ (fun x => congrArg (fun z => Track33.z2SignR (Track33.bitInner u z))
        (flip.left_inv x).symm)
    have hneg : ∀ x : Fin m → Bool,
        Track33.z2SignR (Track33.bitInner u (flip x)) = -Track33.z2SignR (Track33.bitInner u x) := by
      intro x
      have hbit : Track33.bitInner u (flip x) = Track33.bitInner u x + 1 := by
        unfold Track33.bitInner
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀,
              Track25.boolToZ2 (u i) * Track25.boolToZ2 (flip x i) =
            ∑ i ∈ Finset.univ.erase i₀, Track25.boolToZ2 (u i) * Track25.boolToZ2 (x i) :=
          Finset.sum_congr rfl fun i hi => by
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [flip, hne]
        rw [hrest]
        have hf0 : flip x i₀ = !x i₀ := by simp [flip]
        rw [hf0, hi₀, Track25.boolToZ2_not]
        change (1 : ZMod 2) * (1 + Track25.boolToZ2 (x i₀)) + _ = (1 : ZMod 2) * Track25.boolToZ2 (x i₀) + _ + 1
        ring
      rw [hbit, Track33.z2SignR_add, Track33.z2SignR_one]; ring
    have hS : S = -S := by
      conv_lhs => rw [hshift]
      simp_rw [hneg]
      rw [Finset.sum_neg_distrib]
    linarith

lemma walshRieszSum_zero_eq {m : ℕ} (u : Fin m → Bool) :
    Track33.walshRieszSum u 0 =
      if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0 := by
  unfold Track33.walshRieszSum
  simp only [mul_zero, Track33.eCircle_zero, mul_one, ← Complex.ofReal_sum, sum_z2SignR_bitInner_eq]
  split_ifs <;> simp

/-- **Universal Preimage Walsh-Twist Bound for `QR_p` Square Roots (`y = t² < 2^m`):**
1. For EVERY `η ≠ 0` and EVERY `u : Fin m → Bool`:
   `‖∑_{t : (t²).val < 2^m} (-1)^{⟨u, bitEncode m (t²).val⟩} e(η t / p)‖ ≤ √p * L1`.
2. For `η = 0` (DC count) and EVERY `u : Fin m → Bool`:
   `‖(∑_{t : (t²).val < 2^m} (-1)^{⟨u, bitEncode m (t²).val⟩}) - (if u = 0 then 2^m else 0)‖ ≤ √p * L1`. -/
theorem quad_preimage_walsh_twist_le
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (u : Fin m → Bool) :
    (∀ η : ZMod p, η ≠ 0 →
      ‖∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ) *
            (ZMod.stdAddChar (η * t) : ℂ)‖ ≤ Real.sqrt (p : ℝ) * L1) ∧
    ‖(∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤
      Real.sqrt (p : ℝ) * L1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  have hfour : ∀ η : ZMod p,
      (∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ) *
            (ZMod.stdAddChar (η * t) : ℂ)) =
      ((p : ℝ) : ℂ)⁻¹ *
        ∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
          ∑ t : ZMod p, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * t ^ 2 + η * t) : ℂ) := by
    intro η
    have hfilt :
        (∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ) *
              (ZMod.stdAddChar (η * t) : ℂ)) =
        ∑ t : ZMod p,
          (if (t ^ 2).val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * t) : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : ZMod p => (t ^ 2).val < 2 ^ m)]
      have h1 : (∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (if (t ^ 2).val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * t) : ℂ)) =
          ∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ) *
              (ZMod.stdAddChar (η * t) : ℂ) :=
        Finset.sum_congr rfl fun t ht => by rw [ite_eq_left (Finset.mem_filter.mp ht).2]
      have h2 : (∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (t ^ 2).val < 2 ^ m),
          (if (t ^ 2).val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m (t ^ 2).val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * t) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [ite_eq_right (Finset.mem_filter.mp ht).2, zero_mul]
      rw [h1, h2, add_zero]
    rw [hfilt]
    simp_rw [← walshRieszSum_fourier_eval_zmod h2mp u, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
  constructor
  · intro η hη
    rw [hfour η, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
    calc (p : ℝ)⁻¹ * ‖∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
            ∑ t : ZMod p, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * t ^ 2 + η * t) : ℂ)‖
        ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ *
              ‖∑ t : ZMod p, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * t ^ 2 + η * t) : ℂ)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ ∑ ξ : Fin p, ‖_‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
      _ ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ * Real.sqrt (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hξ0 : ξ.val = 0
          · simp only [hξ0, Nat.cast_zero, neg_zero, zero_mul, zero_add]
            rw [sum_stdAddChar_mul, ite_eq_right hη, norm_zero]
            exact Real.sqrt_nonneg _
          · have hne : -(ξ.val : ZMod p) ≠ 0 := by
              intro h0
              have hdvd : p ∣ ξ.val := (ZMod.natCast_eq_zero_iff ξ.val p).mp (neg_eq_zero.mp h0)
              exact hξ0 (Nat.eq_zero_of_dvd_of_lt hdvd ξ.isLt)
            exact (norm_sum_stdAddChar_quadratic_eq_sqrt hp3 hne η).le
      _ = Real.sqrt (p : ℝ) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ Real.sqrt (p : ℝ) * L1 := mul_le_mul_of_nonneg_left (hL1 u) (Real.sqrt_nonneg _)
  · have h0 := hfour 0
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, add_zero] at h0
    rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p)), mul_add]
    have hdc : ((p : ℝ) : ℂ)⁻¹ *
        (Track33.walshRieszSum u (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)) *
          ∑ t : ZMod p, (ZMod.stdAddChar (-(((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p)) * t ^ 2) : ℂ)) =
        if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0 := by
      simp only [Nat.cast_zero, zero_div, walshRieszSum_zero_eq, neg_zero, zero_mul,
        AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      split_ifs
      · rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
          mul_assoc, inv_mul_cancel₀ hpC, mul_one]
      · simp
    rw [hdc, add_sub_cancel_left, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp_pos]
    calc (p : ℝ)⁻¹ * ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
            Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
              ∑ t : ZMod p, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * t ^ 2) : ℂ)‖
        ≤ (p : ℝ)⁻¹ * ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ * Real.sqrt (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)) (by positivity)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hξne : -(ξ.val : ZMod p) ≠ 0 := by
            intro h0
            have hdvd : p ∣ ξ.val := (ZMod.natCast_eq_zero_iff ξ.val p).mp (neg_eq_zero.mp h0)
            exact (Finset.mem_erase.mp hξ).1 (Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd ξ.isLt))
          simpa using (norm_sum_stdAddChar_quadratic_eq_sqrt hp3 hξne 0).le
      _ ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ * Real.sqrt (p : ℝ) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => by positivity)) (by positivity)
      _ = Real.sqrt (p : ℝ) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ Real.sqrt (p : ℝ) * L1 := mul_le_mul_of_nonneg_left (hL1 u) (Real.sqrt_nonneg _)

/-- Affine elliptic curve subset `{ (x, y) ∈ E_aff(𝔽_p) : x.val < 2^m }`. -/
def ellipticAffSub (p m : ℕ) [NeZero p] (a b : ZMod p) : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧ xy.1.val < 2 ^ m

lemma mem_ellipticAffSub {p m : ℕ} [NeZero p] {a b : ZMod p} {xy : ZMod p × ZMod p} :
    xy ∈ ellipticAffSub p m a b ↔
      (xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧ xy.1.val < 2 ^ m) := by
  simp [ellipticAffSub]

lemma ellipticAffSub_subset_aff (p m : ℕ) [NeZero p] (a b : ZMod p) :
    ellipticAffSub p m a b ⊆
      Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) := by
  intro xy hxy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_ellipticAffSub.mp hxy).1⟩

/-- **Universal Elliptic Affine-Point Walsh-Twist Bound for Forward Decompression (`y² = x³ + a x + b`):**
Using Track 18's unconditional sharp Weil bounds (`≤ 4√p` for `η ≠ 0`, `≤ 3√p` for `η = 0, ξ ≠ 0`):
1. For EVERY `η ≠ 0` and EVERY `u : Fin m → Bool`:
   `‖∑_{xy ∈ E_aff, x < 2^m} (-1)^{⟨u, bitEncode m x⟩} e(η y / p)‖ ≤ 4 √p * L1`.
2. For `η = 0` (DC count) and EVERY `u : Fin m → Bool`, assuming `#E_aff = n - 1` with
   `n ≤ p + 1` and `(p + 1 - n)² < 4 p`:
   `‖(∑_{xy ∈ E_aff, x < 2^m} (-1)^{⟨u, bitEncode m x⟩}) - (if u = 0 then 2^m else 0)‖ ≤ 3 √p * L1 + 2 √p`. -/
theorem elliptic_aff_walsh_twist_le
    {p n m : ℕ} [hp : Fact p.Prime] [NeZero p] (hp5 : 5 ≤ p) (h2mp : 2 ^ m < p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (hcard : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card = n - 1)
    (hn_le : n ≤ p + 1) (hhasse : (p + 1 - n) ^ 2 < 4 * p) (hn1 : 1 ≤ n)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (u : Fin m → Bool) :
    (∀ η : ZMod p, η ≠ 0 →
      ‖∑ xy ∈ ellipticAffSub p m a b,
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ) *
            (ZMod.stdAddChar (η * xy.2) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) * L1) ∧
    ‖(∑ xy ∈ ellipticAffSub p m a b,
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤
      3 * Real.sqrt (p : ℝ) * L1 + 2 * Real.sqrt (p : ℝ) := by
  let E_sub : Finset (ZMod p × ZMod p) := ellipticAffSub p m a b
  change (∀ η : ZMod p, η ≠ 0 →
      ‖∑ xy ∈ E_sub,
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ) *
            (ZMod.stdAddChar (η * xy.2) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) * L1) ∧
    ‖(∑ xy ∈ E_sub,
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤
      3 * Real.sqrt (p : ℝ) * L1 + 2 * Real.sqrt (p : ℝ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
  set E_aff : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)
  have hfour : ∀ η : ZMod p,
      (∑ xy ∈ E_sub,
          (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ) *
            (ZMod.stdAddChar (η * xy.2) : ℂ)) =
      ((p : ℝ) : ℂ)⁻¹ *
        ∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
          ∑ xy ∈ E_aff, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * xy.1 + η * xy.2) : ℂ) := by
    intro η
    have hfilt :
        (∑ xy ∈ E_sub,
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ) *
              (ZMod.stdAddChar (η * xy.2) : ℂ)) =
        ∑ xy ∈ E_aff,
          (if xy.1.val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * xy.2) : ℂ) := by
      have hEsub_eq : E_sub = E_aff.filter (fun xy : ZMod p × ZMod p => xy.1.val < 2 ^ m) := by
        ext xy; simp [E_sub, ellipticAffSub, E_aff]
      rw [hEsub_eq, ← Finset.sum_filter_add_sum_filter_not E_aff (fun xy : ZMod p × ZMod p => xy.1.val < 2 ^ m)]
      have h1 : (∑ xy ∈ E_aff.filter (fun xy : ZMod p × ZMod p => xy.1.val < 2 ^ m),
          (if xy.1.val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * xy.2) : ℂ)) =
          ∑ xy ∈ E_aff.filter (fun xy : ZMod p × ZMod p => xy.1.val < 2 ^ m),
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ) *
              (ZMod.stdAddChar (η * xy.2) : ℂ) :=
        Finset.sum_congr rfl fun xy hxy => by rw [ite_eq_left (Finset.mem_filter.mp hxy).2]
      have h2 : (∑ xy ∈ E_aff.filter (fun xy : ZMod p × ZMod p => ¬ xy.1.val < 2 ^ m),
          (if xy.1.val < 2 ^ m then
            (Track33.z2SignR (Track33.bitInner u (Track34.bitEncode m xy.1.val)) : ℂ)
           else 0) * (ZMod.stdAddChar (η * xy.2) : ℂ)) = 0 :=
        Finset.sum_eq_zero fun xy hxy => by rw [ite_eq_right (Finset.mem_filter.mp hxy).2, zero_mul]
      rw [h1, h2, add_zero]
    rw [hfilt]
    simp_rw [← walshRieszSum_fourier_eval_zmod h2mp u, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
  constructor
  · intro η hη
    rw [hfour η, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
    calc (p : ℝ)⁻¹ * ‖∑ ξ : Fin p, Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
            ∑ xy ∈ E_aff, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * xy.1 + η * xy.2) : ℂ)‖
        ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ * (4 * Real.sqrt (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)) (by positivity)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (elliptic_expSum_sharp_weil_eta_ne_zero hp5 hΔ hη).2 (norm_nonneg _)
      _ = 4 * Real.sqrt (p : ℝ) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
            ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 4 * Real.sqrt (p : ℝ) * L1 :=
          mul_le_mul_of_nonneg_left (hL1 u) (by positivity)
  · have h0 := hfour 0
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, add_zero] at h0
    rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p)), mul_add]
    set dcDiff : ℂ := ((p : ℝ) : ℂ)⁻¹ *
        (Track33.walshRieszSum u (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)) *
          ∑ xy ∈ E_aff, (ZMod.stdAddChar (-(((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p)) * xy.1) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)
    have hsplit : ((p : ℝ) : ℂ)⁻¹ *
        (Track33.walshRieszSum u (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)) *
          ∑ xy ∈ E_aff, (ZMod.stdAddChar (-(((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p)) * xy.1) : ℂ)) +
        ((p : ℝ) : ℂ)⁻¹ * ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
          Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
            ∑ xy ∈ E_aff, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * xy.1) : ℂ) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0) =
      dcDiff + ((p : ℝ) : ℂ)⁻¹ * ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
          Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
            ∑ xy ∈ E_aff, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * xy.1) : ℂ) := by
      dsimp only [dcDiff]; ring
    rw [hsplit]
    have hdc_bound : ‖dcDiff‖ ≤ 2 * Real.sqrt (p : ℝ) := by
      dsimp only [dcDiff]
      simp only [Nat.cast_zero, zero_div, walshRieszSum_zero_eq, neg_zero, zero_mul,
        AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      by_cases hu : u = fun _ => false
      · rw [ite_eq_left hu]
        have hdiff_eq : ((p : ℝ) : ℂ)⁻¹ * (((2 ^ m : ℕ) : ℂ) * ((n - 1 : ℕ) : ℂ)) -
            ((2 ^ m : ℕ) : ℂ) =
            (((-(((2 ^ m : ℕ) : ℝ) * (((p + 1 - n : ℕ) : ℝ) / (p : ℝ))) : ℝ)) : ℂ) := by
          have hsubR : ((n - 1 : ℕ) : ℝ) - (p : ℝ) = -((p + 1 - n : ℕ) : ℝ) := by
            have h1 : (n - 1 : ℕ) + (p + 1 - n : ℕ) = p := by omega
            have h1R : ((n - 1 : ℕ) : ℝ) + ((p + 1 - n : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast h1
            linarith
          have hdiffR : (p : ℝ)⁻¹ * (((2 ^ m : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) -
              ((2 ^ m : ℕ) : ℝ) =
              -(((2 ^ m : ℕ) : ℝ) * (((p + 1 - n : ℕ) : ℝ) / (p : ℝ))) := by
            calc (p : ℝ)⁻¹ * (((2 ^ m : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) - ((2 ^ m : ℕ) : ℝ)
                = ((2 ^ m : ℕ) : ℝ) * ((((n - 1 : ℕ) : ℝ) - (p : ℝ)) / (p : ℝ)) := by
                  field_simp [hp_pos.ne']
              _ = -(((2 ^ m : ℕ) : ℝ) * (((p + 1 - n : ℕ) : ℝ) / (p : ℝ))) := by
                  rw [hsubR]; ring
          have hcast := congrArg (fun r : ℝ => (r : ℂ)) hdiffR
          simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast] using hcast
        rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        have ht_le : ((p + 1 - n : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((p + 1 - n : ℕ) : ℝ))]
          have h4p : (((p + 1 - n : ℕ) : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hhasse.le
          calc Real.sqrt ((((p + 1 - n : ℕ) : ℝ)) ^ 2)
              ≤ Real.sqrt (4 * (p : ℝ)) := Real.sqrt_le_sqrt h4p
            _ = Real.sqrt 4 * Real.sqrt (p : ℝ) := Real.sqrt_mul (by norm_num) _
            _ = 2 * Real.sqrt (p : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hfrac_le : ((2 ^ m : ℕ) : ℝ) / (p : ℝ) ≤ 1 :=
          (div_le_one hp_pos).mpr (by exact_mod_cast h2mp.le)
        calc ((2 ^ m : ℕ) : ℝ) * (((p + 1 - n : ℕ) : ℝ) / (p : ℝ))
            = (((2 ^ m : ℕ) : ℝ) / (p : ℝ)) * ((p + 1 - n : ℕ) : ℝ) := by ring
          _ ≤ 1 * (2 * Real.sqrt (p : ℝ)) :=
              mul_le_mul hfrac_le ht_le (by positivity) (by norm_num)
          _ = 2 * Real.sqrt (p : ℝ) := one_mul _
      · rw [ite_eq_right hu]; simp [Real.sqrt_nonneg]
    have hrest_bound : ‖((p : ℝ) : ℂ)⁻¹ * ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
          Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ)) *
            ∑ xy ∈ E_aff, (ZMod.stdAddChar ((-(ξ.val : ZMod p)) * xy.1) : ℂ)‖ ≤
        3 * Real.sqrt (p : ℝ) * L1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
      calc (p : ℝ)⁻¹ * ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), _‖
          ≤ (p : ℝ)⁻¹ * ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
              ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ * (3 * Real.sqrt (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)) (by positivity)
            rw [norm_mul]
            have hξne : -(ξ.val : ZMod p) ≠ 0 := by
              intro h0
              have hdvd : p ∣ ξ.val := (ZMod.natCast_eq_zero_iff ξ.val p).mp (neg_eq_zero.mp h0)
              exact (Finset.mem_erase.mp hξ).1 (Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd ξ.isLt))
            exact mul_le_mul_of_nonneg_left
              (elliptic_expSum_sharp_weil_eta_eq_zero hp5 hΔ hξne).2 (norm_nonneg _)
        _ ≤ (p : ℝ)⁻¹ * ∑ ξ : Fin p,
              ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ * (3 * Real.sqrt (p : ℝ)) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ => by positivity)) (by positivity)
        _ = 3 * Real.sqrt (p : ℝ) * ((p : ℝ)⁻¹ * ∑ ξ : Fin p,
              ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ 3 * Real.sqrt (p : ℝ) * L1 := mul_le_mul_of_nonneg_left (hL1 u) (by positivity)
    exact (norm_add_le _ _).trans (by linarith)

attribute [irreducible] ellipticAffSub

/-- Generic polymorphic filtered subset wrapper (avoids unfolding large `Finset.univ` domains). -/
private def goodSubFinset {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] : Finset α :=
  S.filter P

private lemma mem_goodSubFinset {α : Type*} {S : Finset α} {P : α → Prop} [DecidablePred P] {x : α} :
    x ∈ goodSubFinset S P ↔ x ∈ S ∧ P x :=
  Finset.mem_filter

private lemma goodSubFinset_subset {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    goodSubFinset S P ⊆ S :=
  Finset.filter_subset P S

attribute [irreducible] goodSubFinset

private lemma mem_sdiff_goodSubFinset {α : Type*} [DecidableEq α] {S : Finset α}
    {P : α → Prop} [DecidablePred P] {x : α} (hx : x ∈ S \ goodSubFinset S P) :
    x ∈ S ∧ ¬ P x := by
  have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
  exact ⟨h1, fun hp => h2 (mem_goodSubFinset.mpr ⟨h1, hp⟩)⟩

private lemma sum_sdiff_good_univ_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ x, ¬ P x → f x ≤ c) :
    ∑ x ∈ Finset.univ \ goodSubFinset Finset.univ P, f x ≤ (Fintype.card α : ℝ) * c := by
  calc ∑ x ∈ Finset.univ \ goodSubFinset Finset.univ P, f x
      ≤ ∑ _x ∈ Finset.univ \ goodSubFinset Finset.univ P, c :=
        Finset.sum_le_sum fun x hx => hc x (mem_sdiff_goodSubFinset hx).2
    _ = ((Finset.univ \ goodSubFinset Finset.univ P).card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card α : ℝ) * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hc0

private lemma sum_sdiff_self_eq_zero {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∑ x ∈ S \ S, f x = 0 := by
  rw [Finset.sdiff_self, Finset.sum_empty]

/-- **Universal Weighted-Minorant `MAJ ∘ XOR` Lower Bound (With Optional Tiny Band Tolerance & Promise Masking):**
If `target : (Fin m → Bool) → ℝ` takes values in `{-1, 0, 1}` and is computed by `MAJ_s ∘ Poly_1`
(requiring strict majority agreement only on inputs where `target x ≠ 0`, i.e., masked to `0` off
the promise set), `S_good ⊆ S_idx`, on `S_good` we have `0 ≤ W_minor i ≤ target (proj i) * W_agree i`
and either `target (proj i) ∈ {-1, 1}` or `W_minor i = W_agree i = 0`, while outside `S_good`
(`S_idx \ S_good`) both `∑ |W_minor|` and `∑ |W_agree|` are `≤ E_band`, then
`DC_coeff * 2^m - E_minor - E_band ≤ s * (E_agree + E_band)`. -/
theorem maj_poly1_lower_of_weighted_minorant {m s : ℕ} {ι : Type*} [DecidableEq ι]
    (S_idx S_good : Finset ι) (hsub : S_good ⊆ S_idx)
    (proj : ι → (Fin m → Bool)) (target : (Fin m → Bool) → ℝ)
    (W_agree W_minor : ι → ℝ) (DC_coeff E_agree E_minor E_band : ℝ)
    (htarget_pm : ∀ i ∈ S_good, (target (proj i) = 1 ∨ target (proj i) = -1) ∨ (W_minor i = 0 ∧ W_agree i = 0))
    (hmin_nn : ∀ i ∈ S_good, 0 ≤ W_minor i)
    (hmin_pt : ∀ i ∈ S_good, W_minor i ≤ target (proj i) * W_agree i)
    (hagree_ub : ∀ u : Fin m → Bool,
      |∑ i ∈ S_idx, Track33.z2SignR (Track33.bitInner u (proj i)) * W_agree i| ≤ E_agree)
    (hminor_lb : DC_coeff * (2 ^ m : ℝ) - E_minor ≤ ∑ i ∈ S_idx, W_minor i)
    (hband_min : ∑ i ∈ S_idx \ S_good, |W_minor i| ≤ E_band)
    (hband_agr : ∑ i ∈ S_idx \ S_good, |W_agree i| ≤ E_band)
    (hmaj : Track33.ComputedByMajOfPolyDeg 1 s target) :
    DC_coeff * (2 ^ m : ℝ) - E_minor - E_band ≤ (s : ℝ) * (E_agree + E_band) := by
  rcases hmaj with ⟨polys, hdeg, hsign⟩
  have hpt : ∀ i ∈ S_good,
      W_minor i ≤ W_agree i * ∑ j : Fin s, Track33.z2SignR (polys j (proj i)) := by
    intro i hi
    rcases htarget_pm i hi with hpm | ⟨hm0, ha0⟩
    · have hne : target (proj i) ≠ 0 := by rcases hpm with h | h <;> simp [h]
      have hpos := hsign (proj i) hne
      let zInt : ℤ := (if target (proj i) = 1 then 1 else -1) *
        ∑ j : Fin s, (if polys j (proj i) = 0 then (1 : ℤ) else -1)
      have hz_eq : (zInt : ℝ) = target (proj i) * ∑ j : Fin s, Track33.z2SignR (polys j (proj i)) := by
        dsimp only [zInt]
        push_cast
        refine congrArg₂ (· * ·) ?_ ?_
        · rcases hpm with h | h
          · simp [h]
          · rw [h]; norm_num
        · refine Finset.sum_congr rfl fun j _ => by
            unfold Track33.z2SignR; split_ifs <;> norm_num
      have hge1 : 1 ≤ target (proj i) * ∑ j : Fin s, Track33.z2SignR (polys j (proj i)) := by
        rw [← hz_eq] at hpos ⊢
        have hposZ : (0 : ℤ) < zInt := by exact_mod_cast hpos
        exact_mod_cast (by omega : (1 : ℤ) ≤ zInt)
      have htw_nn : 0 ≤ target (proj i) * W_agree i := (hmin_nn i hi).trans (hmin_pt i hi)
      have htsq : target (proj i) * target (proj i) = 1 := by rcases hpm with h | h <;> simp [h]
      calc W_minor i ≤ target (proj i) * W_agree i := hmin_pt i hi
        _ = (target (proj i) * W_agree i) * 1 := (mul_one _).symm
        _ ≤ (target (proj i) * W_agree i) *
              (target (proj i) * ∑ j : Fin s, Track33.z2SignR (polys j (proj i))) :=
            mul_le_mul_of_nonneg_left hge1 htw_nn
        _ = (target (proj i) * target (proj i)) *
              (W_agree i * ∑ j : Fin s, Track33.z2SignR (polys j (proj i))) := by ring
        _ = W_agree i * ∑ j : Fin s, Track33.z2SignR (polys j (proj i)) := by rw [htsq, one_mul]
    · rw [hm0, ha0, zero_mul]
  have hsum_good_lb : DC_coeff * (2 ^ m : ℝ) - E_minor - E_band ≤ ∑ i ∈ S_good, W_minor i := by
    have hpart : ∑ i ∈ S_idx, W_minor i =
        (∑ i ∈ S_good, W_minor i) + ∑ i ∈ S_idx \ S_good, W_minor i :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    have htail : ∑ i ∈ S_idx \ S_good, W_minor i ≤ E_band :=
      (Finset.sum_le_sum fun i _ => le_abs_self (W_minor i)).trans hband_min
    linarith
  have hsum_good_ub : ∑ i ∈ S_good, W_minor i ≤
      ∑ j : Fin s, ∑ i ∈ S_good, W_agree i * Track33.z2SignR (polys j (proj i)) := by
    calc ∑ i ∈ S_good, W_minor i
        ≤ ∑ i ∈ S_good, W_agree i * ∑ j : Fin s, Track33.z2SignR (polys j (proj i)) :=
          Finset.sum_le_sum fun i hi => hpt i hi
      _ = ∑ i ∈ S_good, ∑ j : Fin s, W_agree i * Track33.z2SignR (polys j (proj i)) :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ j : Fin s, ∑ i ∈ S_good, W_agree i * Track33.z2SignR (polys j (proj i)) :=
          Finset.sum_comm
  have hterm : ∀ j : Fin s,
      ∑ i ∈ S_good, W_agree i * Track33.z2SignR (polys j (proj i)) ≤ E_agree + E_band := by
    intro j
    obtain ⟨a, b, hab⟩ := (Track33.hasBoolDegLe_one_iff_affine (polys j)).mp (hdeg j)
    have hpart :
        (∑ i ∈ S_idx, W_agree i * Track33.z2SignR (polys j (proj i))) =
        (∑ i ∈ S_good, W_agree i * Track33.z2SignR (polys j (proj i))) +
        ∑ i ∈ S_idx \ S_good, W_agree i * Track33.z2SignR (polys j (proj i)) :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    have hfull : |∑ i ∈ S_idx, W_agree i * Track33.z2SignR (polys j (proj i))| ≤ E_agree := by
      have hrew : (∑ i ∈ S_idx, W_agree i * Track33.z2SignR (polys j (proj i))) =
          Track33.z2SignR b *
            ∑ i ∈ S_idx, Track33.z2SignR (Track33.bitInner a (proj i)) * W_agree i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hab (proj i), Track33.z2SignR_add]; ring
      rw [hrew, abs_mul, Track33.abs_z2SignR, one_mul]
      exact hagree_ub a
    have hdiff : |∑ i ∈ S_idx \ S_good, W_agree i * Track33.z2SignR (polys j (proj i))| ≤ E_band := by
      calc |∑ i ∈ S_idx \ S_good, W_agree i * Track33.z2SignR (polys j (proj i))|
          ≤ ∑ i ∈ S_idx \ S_good, |W_agree i * Track33.z2SignR (polys j (proj i))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S_idx \ S_good, |W_agree i| :=
            Finset.sum_congr rfl fun i _ => by rw [abs_mul, Track33.abs_z2SignR, mul_one]
        _ ≤ E_band := hband_agr
    have h1 := (le_abs_self _).trans hfull
    have h2 := (neg_le_abs _).trans hdiff
    linarith
  calc DC_coeff * (2 ^ m : ℝ) - E_minor - E_band
      ≤ ∑ j : Fin s, ∑ i ∈ S_good, W_agree i * Track33.z2SignR (polys j (proj i)) :=
        hsum_good_lb.trans hsum_good_ub
    _ ≤ ∑ _j : Fin s, (E_agree + E_band) := Finset.sum_le_sum fun j _ => hterm j
    _ = (s : ℝ) * (E_agree + E_band) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Section3GaussAndTwists

/-! ## Section 4: Elementary Minorants (`sin(2π y / p)`, Twin-Invariant Paired-Sine, & `secp256k1` Band) -/

section Section4Minorants

/-- **Half-Threshold Sine Minorant (`sin(2π y / p)` & `sin²(2π y / p)`):**
For every odd `p ≥ 3` and every `y : ZMod p`, `sin(2π y.val / p)` aligns in sign with
`(-1)^{decide (p < 2 * y.val)}` everywhere, satisfies `sin²(2π y/p) ≤ |sin(2π y/p)|`, and has exact
2-mode / 3-mode `ZMod.stdAddChar` expansions! -/
theorem sin_two_pi_minorant {p : ℕ} [NeZero p] (hp3 : 3 ≤ p) (_hodd : Odd p) (y : ZMod p) :
    let s : ℝ := Real.sin (2 * Real.pi * (y.val : ℝ) / (p : ℝ))
    0 ≤ s ^ 2 ∧
    s ^ 2 ≤ Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * y.val))) * s ∧
    ((s : ℝ) : ℂ) =
      (-Complex.I / 2) * (ZMod.stdAddChar ((1 : ZMod p) * y) : ℂ) +
      (Complex.I / 2) * (ZMod.stdAddChar ((-(1 : ZMod p)) * y) : ℂ) ∧
    ((s ^ 2 : ℝ) : ℂ) =
      (1 / 2 : ℂ) -
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((2 : ZMod p) * y) : ℂ) -
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((-(2 : ZMod p)) * y) : ℂ) := by
  intro s
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  set θ : ℝ := 2 * Real.pi * (y.val : ℝ) / (p : ℝ)
  have hmatch : Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * y.val))) * s = |s| := by
    by_cases hhi : p < 2 * y.val
    · rw [decide_eq_true hhi, show Track25.boolToZ2 true = 1 from rfl, Track33.z2SignR_one]
      have hgt : Real.pi < θ := by
        dsimp [θ]; rw [lt_div_iff₀ hp_pos]
        have : (p : ℝ) < 2 * (y.val : ℝ) := by exact_mod_cast hhi
        nlinarith [Real.pi_pos]
      have hlt2 : θ < 2 * Real.pi := by
        dsimp [θ]; rw [div_lt_iff₀ hp_pos]
        have : (y.val : ℝ) < (p : ℝ) := by exact_mod_cast y.val_lt
        nlinarith [Real.pi_pos]
      have hs_np : s ≤ 0 := by
        dsimp only [s]
        have h1 : Real.sin θ = -Real.sin (θ - Real.pi) := by
          conv_lhs => rw [show θ = (θ - Real.pi) + Real.pi by ring]
          exact Real.sin_add_pi _
        rw [h1]
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith) (by linarith)
        linarith
      rw [abs_of_nonpos hs_np]; ring
    · rw [decide_eq_false hhi, show Track25.boolToZ2 false = 0 from rfl, Track33.z2SignR_zero, one_mul]
      have hle : θ ≤ Real.pi := by
        dsimp [θ]; rw [div_le_iff₀ hp_pos]
        have hnat : 2 * y.val ≤ p := by omega
        have : 2 * (y.val : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnat
        nlinarith [Real.pi_pos]
      have hs_nn : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle
      rw [abs_of_nonneg hs_nn]
  have hsq_le : s ^ 2 ≤ |s| := by
    have h1 : |s| ≤ 1 := Real.abs_sin_le_one _
    have h0 : 0 ≤ |s| := abs_nonneg _
    rw [← sq_abs]; nlinarith
  have he1 : (ZMod.stdAddChar ((1 : ZMod p) * y) : ℂ) = Complex.exp ((θ : ℝ) * Complex.I) := by
    rw [one_mul, Track33.eCircle_stdAddChar]
    unfold Track33.eCircle; congr 1; dsimp [θ]; push_cast; ring
  have he1n : (ZMod.stdAddChar ((-(1 : ZMod p)) * y) : ℂ) = Complex.exp ((-(θ : ℝ) : ℝ) * Complex.I) := by
    have hcast : (-(1 : ZMod p)) * y = ((-((y.val : ℕ) : ℤ) : ℤ) : ZMod p) := by
      simp
    rw [hcast, ← Track33.eCircle_div_eq_stdAddChar]
    unfold Track33.eCircle; congr 1; dsimp [θ]; push_cast; ring
  have he2 : (ZMod.stdAddChar ((2 : ZMod p) * y) : ℂ) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    have hcast : (2 : ZMod p) * y = (((2 * y.val : ℕ) : ℤ) : ZMod p) := by simp
    rw [hcast, ← Track33.eCircle_div_eq_stdAddChar]
    unfold Track33.eCircle; congr 1; dsimp [θ]; push_cast; ring
  have he2n : (ZMod.stdAddChar ((-(2 : ZMod p)) * y) : ℂ) = Complex.exp ((-(2 * θ) : ℝ) * Complex.I) := by
    have hcast : (-(2 : ZMod p)) * y = ((-((2 * y.val : ℕ) : ℤ) : ℤ) : ZMod p) := by
      push_cast; simp
    rw [hcast, ← Track33.eCircle_div_eq_stdAddChar]
    unfold Track33.eCircle; congr 1; dsimp [θ]; push_cast; ring
  refine ⟨sq_nonneg s, hmatch ▸ hsq_le, ?_, ?_⟩
  · rw [he1, he1n, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    change ((Real.sin θ : ℝ) : ℂ) = _
    linear_combination (Real.sin θ : ℂ) * Complex.I_sq
  · rw [he2, he2n, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    have hcos2 : Real.cos (2 * θ) = 1 - 2 * (Real.sin θ) ^ 2 := by
      linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ]
    have hcos2C : ((Real.cos (2 * θ) : ℝ) : ℂ) = 1 - 2 * ((Real.sin θ : ℝ) : ℂ) ^ 2 := by
      rw [hcos2]; push_cast; ring
    rw [hcos2C]
    change (((Real.sin θ) ^ 2 : ℝ) : ℂ) = _
    push_cast; ring

/-- Canonical even representative of the twin pair `{t, -t}` in `ZMod p` (odd `p`). -/
def evenTwin {p : ℕ} (t : ZMod p) : ZMod p :=
  if t.val % 2 = 0 then t else -t

/-- Canonical small representative (`< p/2`) of the twin pair `{t, -t}` in `ZMod p` (odd `p`). -/
def smallTwin {p : ℕ} (t : ZMod p) : ZMod p :=
  if 2 * t.val < p then t else -t

lemma zmod_neg_val_of_ne_zero {p : ℕ} [NeZero p] {t : ZMod p} (ht : t ≠ 0) :
    (-t).val = p - t.val := by
  have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h => ht (by
    have := ZMod.natCast_zmod_val t; rw [h, Nat.cast_zero] at this; exact this.symm)
  have hlt : t.val < p := t.val_lt
  rw [ZMod.neg_val' t, Nat.mod_eq_of_lt (by omega)]

lemma evenTwin_neg {p : ℕ} [NeZero p] (hodd : Odd p) (t : ZMod p) :
    evenTwin (-t) = evenTwin t := by
  by_cases ht0 : t = 0
  · subst ht0; simp [evenTwin]
  · have hneg_val : (-t).val = p - t.val := zmod_neg_val_of_ne_zero ht0
    have hlt : t.val < p := t.val_lt
    have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h => ht0 (by
      have := ZMod.natCast_zmod_val t; rw [h, Nat.cast_zero] at this; exact this.symm)
    rcases hodd with ⟨k, rfl⟩
    unfold evenTwin
    rw [hneg_val]
    by_cases he : t.val % 2 = 0
    · have hne : ¬ (2 * k + 1 - t.val) % 2 = 0 := by omega
      simp [he, hne]
    · have he' : (2 * k + 1 - t.val) % 2 = 0 := by omega
      simp [he, he']

lemma smallTwin_neg {p : ℕ} [NeZero p] (hodd : Odd p) (t : ZMod p) :
    smallTwin (-t) = smallTwin t := by
  by_cases ht0 : t = 0
  · subst ht0; simp [smallTwin]
  · have hneg_val : (-t).val = p - t.val := zmod_neg_val_of_ne_zero ht0
    have hlt : t.val < p := t.val_lt
    rcases hodd with ⟨k, rfl⟩
    unfold smallTwin
    rw [hneg_val]
    by_cases hs : 2 * t.val < 2 * k + 1
    · have hns : ¬ 2 * (2 * k + 1 - t.val) < 2 * k + 1 := by omega
      simp [hs, hns]
    · have hs' : 2 * (2 * k + 1 - t.val) < 2 * k + 1 := by omega
      simp [hs, hs']

/-- Exact equivalence between `p < 2 * (evenTwin t).val` and `(smallTwin t).val % 2 = 1`
for every nonzero `t : ZMod p` (`p` odd): both detect whether the small twin is odd! -/
lemma evenTwin_hi_iff_smallTwin_odd {p : ℕ} [NeZero p] (hodd : Odd p) {t : ZMod p} (ht : t ≠ 0) :
    (p < 2 * (evenTwin t).val) ↔ ((smallTwin t).val % 2 = 1) := by
  have hneg_val : (-t).val = p - t.val := zmod_neg_val_of_ne_zero ht
  have hlt : t.val < p := t.val_lt
  have hpos : 0 < t.val := Nat.pos_of_ne_zero fun h => ht (by
    have := ZMod.natCast_zmod_val t; rw [h, Nat.cast_zero] at this; exact this.symm)
  rcases hodd with ⟨k, rfl⟩
  unfold evenTwin smallTwin
  by_cases he : t.val % 2 = 0 <;> by_cases hs : 2 * t.val < 2 * k + 1 <;> simp [he, hs, hneg_val] <;> omega

/-- Twin-invariant paired-sine agreement weight on `ZMod p`:
`W_agree(t) = sineMask p t * sin(2π t.val / p)`. -/
noncomputable def pairedSineAgree (p : ℕ) (t : ZMod p) : ℝ :=
  Track33.sineMask p t * Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ))

/-- Twin-invariant paired-sine minorant on `ZMod p`:
`W_minor(t) = sin²(π t.val / p) * sin²(2π t.val / p)`. -/
noncomputable def pairedSineMinor (p : ℕ) (t : ZMod p) : ℝ :=
  (Real.sin (Real.pi * (t.val : ℝ) / (p : ℝ))) ^ 2 *
    (Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ))) ^ 2

lemma pairedSineAgree_zero (p : ℕ) : pairedSineAgree p 0 = 0 := by
  simp [pairedSineAgree]

lemma pairedSineMinor_zero (p : ℕ) : pairedSineMinor p 0 = 0 := by
  simp [pairedSineMinor]

/-- **Paired-Sine Minorant & Exact Fourier Decomposition Theorem:**
For EVERY odd `p ≥ 5` and EVERY `t : ZMod p`:
1. `0 ≤ pairedSineMinor p t`.
2. For `t ≠ 0`, `pairedSineMinor p t ≤ (-1)^{decide (p < 2 * (evenTwin t).val)} * pairedSineAgree p t`
   (and equivalently with `decide ((smallTwin t).val % 2 = 1)`).
3. `pairedSineAgree p t` is an exact 4-mode `stdAddChar` sum over nonzero frequencies
   `{h+1, h-1, -(h-1), -(h+1)}` with `∑ |c| = 1`.
4. `pairedSineMinor p t` is `1/4` plus an exact 6-mode `stdAddChar` sum over nonzero frequencies
   `{±1, ±2, ±3}` with `∑ |c| = 1/2`. -/
theorem paired_sine_minorant {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) (hodd : Odd p) (t : ZMod p) :
    0 ≤ pairedSineMinor p t ∧
    (t ≠ 0 →
      pairedSineMinor p t ≤
        Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * (evenTwin t).val))) *
          pairedSineAgree p t) ∧
    ((pairedSineAgree p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((Track33.halfFreq p + 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((Track33.halfFreq p - 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((-(Track33.halfFreq p) + 1) * t) : ℂ) +
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((-(Track33.halfFreq p) - 1) * t) : ℂ) ∧
    ((pairedSineMinor p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((2 : ZMod p) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((-(2 : ZMod p)) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((3 : ZMod p) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((-(3 : ZMod p)) * t) : ℂ) := by
  have hnn : 0 ≤ pairedSineMinor p t := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpt : t ≠ 0 → pairedSineMinor p t ≤
      Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * (evenTwin t).val))) *
        pairedSineAgree p t := by
    intro ht
    have hlt : t.val < p := t.val_lt
    have hpos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr fun h => ht (by
      have := ZMod.natCast_zmod_val t; rw [h, Nat.cast_zero] at this; exact this.symm)
    have hlsb := Track33.sineMask_mul_lsb_eq_sin hodd t
    have hsin1 := Track33.sin_sq_le_sin_and_eCircle hpos hlt
    have hsin2 := sin_two_pi_minorant (by omega) hodd t
    -- Sign product check: `z2SignR(p < 2 * (evenTwin t).val) = (if t.val % 2 = 0 then 1 else -1) * z2SignR(p < 2 * t.val)`!
    have hsgn : Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * (evenTwin t).val))) =
        (if t.val % 2 = 0 then (1 : ℝ) else -1) *
          Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * t.val))) := by
      have hneg_val : (-t).val = p - t.val := zmod_neg_val_of_ne_zero ht
      rcases hodd with ⟨k, rfl⟩
      unfold evenTwin
      by_cases he : t.val % 2 = 0 <;> by_cases hhi : 2 * k + 1 < 2 * t.val
      · simp [he, hhi]
      · simp [he, hhi]
      · have hnot : ¬ 2 * k + 1 < 2 * (2 * k + 1 - t.val) := by omega
        simp only [he, hhi, hneg_val, hnot, ↓reduceIte, decide_false, decide_true]
        norm_num [Track25.boolToZ2, Track33.z2SignR]
      · have hyes : 2 * k + 1 < 2 * (2 * k + 1 - t.val) := by omega
        simp only [he, hhi, hneg_val, hyes, ↓reduceIte, decide_false, decide_true]
        norm_num [Track25.boolToZ2, Track33.z2SignR]
    have hprod :
        Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * (evenTwin t).val))) *
          pairedSineAgree p t =
        Real.sin (Real.pi * (t.val : ℝ) / (p : ℝ)) *
          (Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * t.val))) *
            Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ))) := by
      unfold pairedSineAgree
      rw [hsgn]
      calc ((if t.val % 2 = 0 then (1 : ℝ) else -1) *
              Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * t.val)))) *
            (Track33.sineMask p t * Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ)))
          = (Track33.sineMask p t * (if t.val % 2 = 0 then (1 : ℝ) else -1)) *
            (Track33.z2SignR (Track25.boolToZ2 (decide (p < 2 * t.val))) *
              Real.sin (2 * Real.pi * (t.val : ℝ) / (p : ℝ))) := by ring
        _ = _ := by rw [hlsb]
    rw [hprod]
    unfold pairedSineMinor
    exact mul_le_mul hsin1.1 hsin2.2.1 (sq_nonneg _) hsin1.2.1
  have hfourA : ((pairedSineAgree p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((Track33.halfFreq p + 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((Track33.halfFreq p - 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((-(Track33.halfFreq p) + 1) * t) : ℂ) +
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((-(Track33.halfFreq p) - 1) * t) : ℂ) := by
    unfold pairedSineAgree
    rw [Complex.ofReal_mul, Track33.sineMask_eq_stdAddChar,
      (sin_two_pi_minorant (by omega) hodd t).2.2.1]
    set e1 : ℂ := (ZMod.stdAddChar (Track33.halfFreq p * t) : ℂ)
    set e2 : ℂ := (ZMod.stdAddChar (-(Track33.halfFreq p) * t) : ℂ)
    set f1 : ℂ := (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ)
    set f2 : ℂ := (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ)
    have hmul : ∀ a b : ZMod p,
        (ZMod.stdAddChar (a * t) : ℂ) * (ZMod.stdAddChar (b * t) : ℂ) =
          (ZMod.stdAddChar ((a + b) * t) : ℂ) := fun a b => by
      rw [← AddChar.map_add_eq_mul, add_mul]
    have h11 : e1 * f1 = (ZMod.stdAddChar ((Track33.halfFreq p + 1) * t) : ℂ) := hmul _ _
    have h12 : e1 * f2 = (ZMod.stdAddChar ((Track33.halfFreq p - 1) * t) : ℂ) := by
      rw [hmul]; congr 2; ring
    have h21 : e2 * f1 = (ZMod.stdAddChar ((-(Track33.halfFreq p) + 1) * t) : ℂ) := hmul _ _
    have h22 : e2 * f2 = (ZMod.stdAddChar ((-(Track33.halfFreq p) - 1) * t) : ℂ) := by
      rw [hmul]; congr 2; ring
    rw [← h11, ← h12, ← h21, ← h22]
    linear_combination (-(1 / 4 : ℂ) * (e1 * f1 - e1 * f2 - e2 * f1 + e2 * f2)) * Complex.I_sq
  have hfourM : ((pairedSineMinor p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((2 : ZMod p) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((-(2 : ZMod p)) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((3 : ZMod p) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((-(3 : ZMod p)) * t) : ℂ) := by
    unfold pairedSineMinor
    rw [Complex.ofReal_mul]
    have hsin1_eq : (((Real.sin (Real.pi * (t.val : ℝ) / (p : ℝ))) ^ 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) - (1 / 4 : ℂ) * (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) -
          (1 / 4 : ℂ) * (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) := by
      by_cases ht0 : t.val = 0
      · have htZ : t = 0 := by
          have := ZMod.natCast_zmod_val t; rw [ht0, Nat.cast_zero] at this; exact this.symm
        subst htZ; simp; ring
      · have hpos : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr ht0
        have h3 := (Track33.sin_sq_le_sin_and_eCircle hpos t.val_lt).2.2
        have he1 : Track33.eCircle ((t.val : ℝ) / (p : ℝ)) =
            (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) := by
          rw [one_mul, Track33.eCircle_stdAddChar]
        have he1n : Track33.eCircle (-(t.val : ℝ) / (p : ℝ)) =
            (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) := by
          rw [show -(t.val : ℝ) / (p : ℝ) = (((-(t.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) by push_cast; ring,
            Track33.eCircle_div_eq_stdAddChar]
          simp
        rw [h3, he1, he1n]
    rw [hsin1_eq, (sin_two_pi_minorant (by omega) hodd t).2.2.2]
    have hmul : ∀ a b : ZMod p,
        (ZMod.stdAddChar (a * t) : ℂ) * (ZMod.stdAddChar (b * t) : ℂ) =
          (ZMod.stdAddChar ((a + b) * t) : ℂ) := fun a b => by
      rw [← AddChar.map_add_eq_mul, add_mul]
    have h12 : (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) * (ZMod.stdAddChar ((2 : ZMod p) * t) : ℂ) =
        (ZMod.stdAddChar ((3 : ZMod p) * t) : ℂ) := by rw [hmul]; congr 2; ring
    have h1m2 : (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) * (ZMod.stdAddChar ((-(2 : ZMod p)) * t) : ℂ) =
        (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) := by rw [hmul]; congr 2; ring
    have hm12 : (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) * (ZMod.stdAddChar ((2 : ZMod p) * t) : ℂ) =
        (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) := by rw [hmul]; congr 2; ring
    have hm1m2 : (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) * (ZMod.stdAddChar ((-(2 : ZMod p)) * t) : ℂ) =
        (ZMod.stdAddChar ((-(3 : ZMod p)) * t) : ℂ) := by rw [hmul]; congr 2; ring
    rw [← h12, ← hm1m2]
    linear_combination (1 / 16 : ℂ) * h1m2 + (1 / 16 : ℂ) * hm12
  exact ⟨hnn, hpt, hfourA, hfourM⟩

lemma paired_sine_freqs_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (Track33.halfFreq p + 1 ≠ 0) ∧
    (Track33.halfFreq p - 1 ≠ 0) ∧
    (-(Track33.halfFreq p) + 1 ≠ 0) ∧
    (-(Track33.halfFreq p) - 1 ≠ 0) ∧
    ((1 : ZMod p) ≠ 0) ∧ (-(1 : ZMod p) ≠ 0) ∧
    ((2 : ZMod p) ≠ 0) ∧ (-(2 : ZMod p) ≠ 0) ∧
    ((3 : ZMod p) ≠ 0) ∧ (-(3 : ZMod p) ≠ 0) := by
  have hnat_ne : ∀ k : ℕ, 1 ≤ k → k < p → (k : ZMod p) ≠ 0 := fun k hk1 hkp h0 => by
    have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hh1 : Track33.halfFreq p + 1 ≠ 0 := by
    unfold Track33.halfFreq
    rw [show (((p - 1) / 2 : ℕ) : ZMod p) + 1 = ((((p - 1) / 2 + 1 : ℕ) : ZMod p)) by push_cast; rfl]
    exact hnat_ne _ (by omega) (by omega)
  have hhm1 : Track33.halfFreq p - 1 ≠ 0 := by
    unfold Track33.halfFreq
    have hsub : (((p - 1) / 2 : ℕ) : ZMod p) - 1 = ((((p - 1) / 2 - 1 : ℕ) : ZMod p)) := by
      have h1 : (p - 1) / 2 - 1 + 1 = (p - 1) / 2 := by omega
      have := congrArg (fun n : ℕ => (n : ZMod p)) h1
      push_cast at this
      linear_combination -this
    rw [hsub]
    exact hnat_ne _ (by omega) (by omega)
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2 : (2 : ZMod p) ≠ 0 := by simpa only [Nat.cast_ofNat] using hnat_ne 2 (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa only [Nat.cast_ofNat] using hnat_ne 3 (by omega) (by omega)
  refine ⟨hh1, hhm1, ?_, ?_, h1, neg_ne_zero.mpr h1, h2, neg_ne_zero.mpr h2, h3, neg_ne_zero.mpr h3⟩
  · intro h0; exact hhm1 (by linear_combination -h0)
  · intro h0; exact hh1 (by linear_combination -h0)

/-- **Universal Tiny-Band Bound for Literal `bit_255` on `secp256k1`:**
Whenever `Secp256k1.p < 2 * y` and `y < 2^255`, `|sin(2π y / Secp256k1.p)| ≤ (2⁻¹)^220`. -/
lemma secp_bit255_band_sin_le {y : ℕ} (hlo : Secp256k1.p < 2 * y) (hhi : y < 2 ^ 255) :
    |Real.sin (2 * Real.pi * (y : ℝ) / (Secp256k1.p : ℝ))| ≤ ((2 : ℝ) ^ 220)⁻¹ := by
  have hp_pos : (0 : ℝ) < Secp256k1.p := Nat.cast_pos.mpr (by decide)
  set δ : ℝ := Real.pi * (2 * (y : ℝ) - (Secp256k1.p : ℝ)) / (Secp256k1.p : ℝ)
  have hangle : 2 * Real.pi * (y : ℝ) / (Secp256k1.p : ℝ) = δ + Real.pi := by
    dsimp [δ]; field_simp; ring
  have hδ_nn : 0 ≤ δ := by
    dsimp [δ]
    have : (Secp256k1.p : ℝ) < 2 * (y : ℝ) := by exact_mod_cast hlo
    positivity
  have hgap : 2 * y - Secp256k1.p ≤ 2 ^ 33 := by
    have hp_eq : 2 ^ 256 - Secp256k1.p ≤ 2 ^ 33 := by decide
    omega
  have hgapR : 2 * (y : ℝ) - (Secp256k1.p : ℝ) ≤ (2 : ℝ) ^ 33 := by
    have : ((2 * y - Secp256k1.p : ℕ) : ℝ) ≤ ((2 ^ 33 : ℕ) : ℝ) := by exact_mod_cast hgap
    rw [Nat.cast_sub hlo.le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have hp_ge : (2 : ℝ) ^ 255 ≤ (Secp256k1.p : ℝ) := by
    have : 2 ^ 255 ≤ Secp256k1.p := secp_p_basic_bounds.2.1.le
    exact_mod_cast this
  rw [hangle, Real.sin_add_pi, abs_neg]
  calc |Real.sin δ| ≤ |δ| := Real.abs_sin_le_abs
    _ = δ := abs_of_nonneg hδ_nn
    _ ≤ 4 * (2 : ℝ) ^ 33 / (2 : ℝ) ^ 255 := by
        dsimp [δ]
        have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
        have h2y_ge : (0 : ℝ) ≤ 2 * (y : ℝ) - (Secp256k1.p : ℝ) := by
          have : (Secp256k1.p : ℝ) < 2 * (y : ℝ) := by exact_mod_cast hlo
          linarith
        have hnum : Real.pi * (2 * (y : ℝ) - (Secp256k1.p : ℝ)) ≤ 4 * (2 : ℝ) ^ 33 :=
          mul_le_mul hpi4 hgapR h2y_ge (by norm_num)
        exact div_le_div₀ (by positivity) hnum (by positivity) hp_ge
    _ = ((2 : ℝ) ^ 220)⁻¹ := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add,
          show (2 : ℝ) ^ 255 = (2 : ℝ) ^ 35 * (2 : ℝ) ^ 220 by rw [← pow_add]]
        field_simp

lemma p521_bit520_iff_two_mul_gt (y : ZMod p521_p) :
    ((y.val / 2 ^ 520) % 2 = 1) ↔ p521_p < 2 * y.val := by
  have hy := y.val_lt
  have hp : p521_p = 2 ^ 521 - 1 := rfl
  have h2 : 2 ^ 521 = 2 * 2 ^ 520 := by rw [pow_succ, mul_comm]
  constructor
  · intro hbit
    by_contra hle
    have hlt : y.val < 2 ^ 520 := by omega
    rw [Nat.div_eq_of_lt hlt] at hbit
    omega
  · intro hgt
    have hge : 2 ^ 520 ≤ y.val := by omega
    have hdiv : y.val / 2 ^ 520 = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hdiv]

lemma secp_bit255_iff_of_not_band (y : ZMod Secp256k1.p)
    (hnot : ¬ (Secp256k1.p < 2 * y.val ∧ y.val < 2 ^ 255)) :
    ((y.val / 2 ^ 255) % 2 = 1) ↔ Secp256k1.p < 2 * y.val := by
  have hy := y.val_lt
  have hlo : 2 ^ 255 < Secp256k1.p := secp_p_basic_bounds.2.1
  have hhi : Secp256k1.p < 2 ^ 256 := secp_p_basic_bounds.2.2.1
  have h2 : 2 ^ 256 = 2 * 2 ^ 255 := by rw [pow_succ, mul_comm]
  constructor
  · intro hbit
    by_contra hle
    have hlt : y.val < 2 ^ 255 := by omega
    rw [Nat.div_eq_of_lt hlt] at hbit
    omega
  · intro hgt
    have hge : 2 ^ 255 ≤ y.val := by omega
    have hdiv : y.val / 2 ^ 255 = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hdiv]

end Section4Minorants

/-! ## Section 5: Universal Low-`d` Multi-Output Squaring Walsh Engine & Subspace-Minorant Helpers -/

section Section5MultiOutputAndHelpers

lemma bitDecode_div_two_pow_mod_two_t38 {d : ℕ} (y : Fin d → Bool) (i : Fin d) :
    (Track33.bitDecode y / 2 ^ i.val) % 2 = if y i then 1 else 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    have hdecomp : Track33.bitDecode y = Track33.bitDecode (fun j : Fin d => y j.castSucc) +
        if y (Fin.last d) then 2 ^ d else 0 := by
      unfold Track33.bitDecode; rw [Fin.sum_univ_castSucc]; rfl
    rw [hdecomp]
    refine Fin.lastCases ?_ ?_ i
    · have hlt : Track33.bitDecode (fun j : Fin d => y j.castSucc) < 2 ^ d :=
        Track33.bitDecode_lt_two_pow _
      simp only [Fin.val_last]
      cases hlast : y (Fin.last d)
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hpos : 0 < 2 ^ d := by positivity
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
    · intro j
      simp only [Fin.val_castSucc]
      have hdiv_eq : (Track33.bitDecode (fun k : Fin d => y k.castSucc) +
            if y (Fin.last d) then 2 ^ d else 0) / 2 ^ j.val % 2 =
          (Track33.bitDecode (fun k : Fin d => y k.castSucc) / 2 ^ j.val) % 2 := by
        cases hlast : y (Fin.last d)
        · simp
        · simp only [↓reduceIte]
          have hpow : 2 ^ d = (2 ^ (d - j.val)) * 2 ^ j.val := by
            rw [← pow_add, Nat.sub_add_cancel j.isLt.le]
          have heven : 2 ∣ 2 ^ (d - j.val) := by
            obtain ⟨k, hk⟩ : ∃ k, d - j.val = k + 1 := ⟨d - j.val - 1, by omega⟩
            rw [hk, pow_succ]; exact dvd_mul_left 2 _
          rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          rcases heven with ⟨q, hq⟩
          rw [hq, Nat.add_mul_mod_self_left]
      rw [hdiv_eq]
      exact ih (fun k => y k.castSucc) j

/-- Factorized `L¹` bound for the low-`d`-bit Walsh character `x ↦ (-1)^{⟨c, x_{0..d-1}⟩}` on
`[0, Q * 2^d)` evaluated at `ξ / p` (`2^m < p < 2^{m+1}`, `Q * 2^d ≤ 2^{m+1}`). -/
theorem low_d_block_factorized_L1_le_t38
    {m d p Q : ℕ} (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1)) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    (c : Fin d → Bool) :
    let g_nat : ℕ → ℝ := fun x =>
      Track33.z2SignR (∑ i : Fin d, Track25.boolToZ2 (c i) *
        Track25.boolToZ2 (decide ((x / 2 ^ i.val) % 2 = 1)))
    (p : ℝ)⁻¹ * ∑ ξ : Fin p,
        ‖∑ x ∈ Finset.range (Q * 2 ^ d),
            (g_nat x : ℂ) * Track33.eCircle ((x : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
      (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
          ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) := by
  intro g_nat
  have hfactor : ∀ φ : ℝ,
      (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * Track33.eCircle ((x : ℝ) * φ)) =
      Track33.walshRieszSum c φ *
        ∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
    intro φ
    have hsplit : (∑ x ∈ Finset.range (Q * 2 ^ d), (g_nat x : ℂ) * Track33.eCircle ((x : ℝ) * φ)) =
        ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (2 ^ d),
          (g_nat (q * 2 ^ d + r) : ℂ) * Track33.eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
        (fun qr hqr => by
          rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
          rw [Finset.mem_range] at hq hr ⊢
          have h1 : (qr.1 + 1) * 2 ^ d ≤ Q * 2 ^ d := Nat.mul_le_mul_right _ hq
          linarith)
        (fun qr₁ h₁ qr₂ h₂ heq => by
          rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
          rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
          rw [Finset.mem_range] at hr₁ hr₂
          have hq : qr₁.1 = qr₂.1 := by
            have := congrArg (· / 2 ^ d) heq
            rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
            exact this
          have hr : qr₁.2 = qr₂.2 := by
            have := congrArg (· % 2 ^ d) heq
            rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                 Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
          exact Prod.ext hq hr)
        (fun x hx => by
          rw [Finset.mem_range] at hx
          refine ⟨(x / 2 ^ d, x % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt x (by positivity))⟩, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hx
          · rw [mul_comm]; exact Nat.div_add_mod x (2 ^ d))
        (fun _ _ => rfl)
    rw [hsplit]
    have hgnat_per : ∀ q r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := by
      intro q r; dsimp only [g_nat]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmod : ((q * 2 ^ d + r) / 2 ^ i.val) % 2 = (r / 2 ^ i.val) % 2 := by
        have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
        have heven : 2 ∣ 2 ^ (d - i.val) := by
          obtain ⟨k, hk⟩ : ∃ k, d - i.val = k + 1 := ⟨d - i.val - 1, by omega⟩
          rw [hk, pow_succ]; exact dvd_mul_left 2 _
        rcases heven with ⟨s, hs⟩
        rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
          show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
      rw [hmod]
    have hinner : ∀ q : ℕ,
        (∑ r ∈ Finset.range (2 ^ d),
            (g_nat (q * 2 ^ d + r) : ℂ) * Track33.eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ)) =
        Track33.walshRieszSum c φ * Track33.eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := by
      intro q
      simp_rw [hgnat_per]
      have hterm : ∀ r : ℕ,
          (g_nat r : ℂ) * Track33.eCircle (((q * 2 ^ d + r : ℕ) : ℝ) * φ) =
          ((g_nat r : ℂ) * Track33.eCircle ((r : ℝ) * φ)) *
            Track33.eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ)) := fun r => by
        rw [show (((q * 2 ^ d + r : ℕ) : ℝ) * φ) =
              (r : ℝ) * φ + (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * φ) by push_cast; ring,
          Track33.eCircle_add, mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul]
      congr 1
      let e := Equiv.ofBijective _ (@Track33.bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ) * Track33.eCircle ((r : ℝ) * φ)) (2 ^ d)]
      symm
      unfold Track33.walshRieszSum
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have hev : (e y).val = Track33.bitDecode y := rfl
      rw [hev]; congr 2; dsimp only [g_nat]; congr 1; unfold Track33.bitInner
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bitDecode_div_two_pow_mod_two_t38 y i]; cases y i <;> simp
    simp_rw [hinner, ← Finset.mul_sum]
  set N : ℕ := Q * 2 ^ d
  set B : ℕ := 2 ^ m
  set A : ℕ := 2 ^ (m + 1)
  set M : ℕ := 2 ^ (m + 2)
  have hA_eq : A = 2 * B := by dsimp [A, B]; rw [pow_succ]; ring
  have hM_eq : M = 4 * B := by dsimp [M, B]; rw [pow_succ, pow_succ]; ring
  have htr := Track33.trigPoly_modulus_L1_le_grid_L1 (N := N) (p := p) (A := A) (B := B) (c := B)
    (M := M) (by omega) (by dsimp [B]; positivity) hlo.le (by omega) (by omega)
    (by dsimp [M]; positivity) (le_refl B) (by omega) (by omega) (by omega)
    (fun x : Fin N => (g_nat x.val : ℂ))
  dsimp only at htr
  have hP_eq : ∀ φ : ℝ,
      (∑ x : Fin N, (g_nat x.val : ℂ) * Track33.eCircle ((x.val : ℝ) * φ)) =
      ∑ x ∈ Finset.range N, (g_nat x : ℂ) * Track33.eCircle ((x : ℝ) * φ) := fun φ =>
    Fin.sum_univ_eq_sum_range (fun x => (g_nat x : ℂ) * Track33.eCircle ((x : ℝ) * φ)) N
  simp_rw [hP_eq] at htr
  have hK_eq :
      ((A : ℝ) / ((A - B : ℕ) : ℝ)) * (1 + 2 * max 0 (1 - (p : ℝ) / (A : ℝ))) +
        ((B : ℝ) / ((A - B : ℕ) : ℝ)) =
      3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have hmax : max (0 : ℝ) (1 - (p : ℝ) / (A : ℝ)) = 1 - (p : ℝ) / (A : ℝ) := by
      apply max_eq_right
      have : (p : ℝ) / (A : ℝ) ≤ 1 :=
        (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hhi.le)
      linarith
    have hAB : (A - B : ℕ) = B := by omega
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [B]; positivity)
    have hA_div_B : (A : ℝ) / (B : ℝ) = 2 := by
      rw [hA_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hBne]
    rw [hmax, hAB, hA_div_B, div_self hBne]
    have hA_cast : (A : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := rfl
    rw [hA_cast]; ring
  rw [hK_eq] at htr
  set L : ℕ := 2 ^ (m + 2 - d)
  set H : ℕ := 2 ^ (m + 1 - d)
  have hL_eq : L = 2 * H := by
    dsimp [L, H]; rw [show m + 2 - d = (m + 1 - d) + 1 by omega, pow_succ]; ring
  have hML : M = L * 2 ^ d := by dsimp [M, L]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hgrid_le :
      (M : ℝ)⁻¹ * ∑ t : Fin M, ‖∑ x ∈ Finset.range N, (g_nat x : ℂ) *
          Track33.eCircle ((x : ℝ) * ((t.val : ℝ) / (M : ℝ)))‖ ≤
      (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d * ((2 / Real.pi) * Real.log (L : ℝ) + 2) := by
    simp_rw [hfactor, norm_mul]
    have hbij :
        (∑ t : Fin M, ‖Track33.walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
          ‖∑ q ∈ Finset.range Q,
              Track33.eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
        ∑ t₀ : Fin L,
          ‖∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
          ∑ r : Fin (2 ^ d), ‖Track33.walshRieszSum c
            (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ := by
      have hprod :
          (∑ t : Fin M, ‖Track33.walshRieszSum c ((t.val : ℝ) / (M : ℝ))‖ *
            ‖∑ q ∈ Finset.range Q,
                Track33.eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) * ((t.val : ℝ) / (M : ℝ))))‖) =
          ∑ p_tr : Fin L × Fin (2 ^ d),
            ‖Track33.walshRieszSum c ((((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ)))‖ *
            ‖∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
              (((p_tr.1.val + p_tr.2.val * L : ℕ) : ℝ) / (M : ℝ))))‖ := by
        symm
        refine Finset.sum_bij (fun p_tr _ => ⟨p_tr.1.val + p_tr.2.val * L, by
            have h1 : p_tr.1.val < L := p_tr.1.isLt
            have h2 : p_tr.2.val + 1 ≤ 2 ^ d := p_tr.2.isLt
            have h3 : (p_tr.2.val + 1) * L ≤ 2 ^ d * L := Nat.mul_le_mul_right L h2
            rw [hML]; linarith⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => by
            have hval := congrArg Fin.val heq; dsimp only at hval
            have hmod : a.1.val = b.1.val := by
              have := congrArg (· % L) hval
              rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.1.isLt,
                   Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.1.isLt] at this
            have hdiv : a.2.val = b.2.val := by
              have := congrArg (· / L) hval
              rwa [Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt a.1.isLt, zero_add,
                   Nat.add_mul_div_right _ _ (by dsimp [L]; positivity), Nat.div_eq_of_lt b.1.isLt, zero_add] at this
            exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv))
          (fun t _ => by
            have hdiv_lt : t.val / L < 2 ^ d := (Nat.div_lt_iff_lt_mul (by dsimp [L]; positivity)).mpr (by
              rw [mul_comm, ← hML]; exact t.isLt)
            refine ⟨(⟨t.val % L, Nat.mod_lt t.val (by dsimp [L]; positivity)⟩, ⟨t.val / L, hdiv_lt⟩),
              Finset.mem_univ _, Fin.ext ?_⟩
            dsimp only; rw [mul_comm, add_comm]; exact Nat.div_add_mod t.val L)
          (fun _ _ => rfl)
      rw [hprod, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [L]; positivity)
      have h2dne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have harg1 : (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ)) =
          ((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ) := by
        rw [hM_cast]; push_cast; field_simp [hLne, h2dne]
      have hdir : (∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * (((2 ^ d : ℕ) : ℝ) *
            (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))))) =
          ∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have harg2 : (q : ℝ) * (((2 ^ d : ℕ) : ℝ) * (((t₀.val + r.val * L : ℕ) : ℝ) / (M : ℝ))) =
            (q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)) + ((q * r.val : ℤ) : ℝ) := by
          rw [hM_cast]; push_cast; field_simp [hLne, h2dne]
        rw [harg2, Track33.eCircle_add_int]
      rw [hdir, harg1, mul_comm]
    rw [hbij]
    have hM_inv : (M : ℝ)⁻¹ = (L : ℝ)⁻¹ * (((2 ^ d : ℕ) : ℝ))⁻¹ := by
      have hM_cast : (M : ℝ) = (L : ℝ) * ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hML
      rw [hM_cast, mul_inv]
    have hinner_le : ∀ t₀ : Fin L,
        (((2 ^ d : ℕ) : ℝ))⁻¹ *
          ∑ r : Fin (2 ^ d), ‖Track33.walshRieszSum c
            (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ ≤
        (9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d := by
      intro t₀
      have hsub := Track33.subset_riesz_shifted_dyadic_L1_le (m := d) (q := 1) (le_refl 1)
        Finset.univ c ((t₀.val : ℝ) / (L : ℝ))
      simp only [Finset.card_univ, Fintype.card_fin] at hsub
      have hsum_eq :
          (((2 ^ d : ℕ) : ℝ))⁻¹ *
            ∑ r : Fin (2 ^ d), ‖Track33.walshRieszSum c
              (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖ =
          ((1 * 2 ^ d : ℕ) : ℝ)⁻¹ *
            ∑ r : Fin (1 * 2 ^ d), ‖Track33.subsetRieszProd Finset.univ c
              (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((1 * 2 ^ d : ℕ) : ℝ))‖ := by
        simp only [one_mul]
        congr 1
        refine Fintype.sum_equiv (finCongr (one_mul (2 ^ d)).symm) _ _ fun r => ?_
        rw [Track33.walshRieszSum_eq_subsetRieszProd_univ]; rfl
      rw [hsum_eq]; exact hsub
    have hQ_le_L : Q ≤ 2 * H := by
      have hQ_le_H : Q ≤ H := by
        have h1 : Q * 2 ^ d ≤ H * 2 ^ d := by
          dsimp [H]; rwa [← pow_add, Nat.sub_add_cancel (by omega)]
        exact Nat.le_of_mul_le_mul_right h1 (by positivity)
      omega
    have hdir_le := Track33.discrete_dirichlet_even_grid_L1_le (H := H) (Q := Q)
      (Nat.one_le_pow _ _ (by omega)) hQ_le_L
    rw [← hL_eq] at hdir_le
    calc (M : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ∑ r : Fin (2 ^ d), ‖Track33.walshRieszSum c
              (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖
        = (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ((((2 ^ d : ℕ) : ℝ))⁻¹ *
              ∑ r : Fin (2 ^ d), ‖Track33.walshRieszSum c
                (((t₀.val : ℝ) / (L : ℝ) + (r.val : ℝ)) / ((2 ^ d : ℕ) : ℝ))‖) := by
          rw [hM_inv, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun t₀ _ => by ring
      _ ≤ (L : ℝ)⁻¹ * ∑ t₀ : Fin L,
            ‖∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖ *
            ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₀ _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hinner_le t₀) (norm_nonneg _)
      _ = ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) *
            ((L : ℝ)⁻¹ * ∑ t₀ : Fin L,
              ‖∑ q ∈ Finset.range Q, Track33.eCircle ((q : ℝ) * ((t₀.val : ℝ) / (L : ℝ)))‖) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d) * ((2 / Real.pi) * Real.log (L : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hdir_le (by positivity)
  have hKnn : 0 ≤ 3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
    have : (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by positivity))).mpr (by exact_mod_cast hhi.le)
    linarith
  exact htr.trans (mul_le_mul_of_nonneg_left hgrid_le hKnn)

/-- **Universal Multi-Output Unary Modular Squaring `x ↦ (x² mod p)_{0..d-1}` Walsh-Bias Bound:**
For EVERY odd prime `p`, `d ≤ m`, `2^m < p < 2^{m+1}`, `p ≤ Q * 2^d ≤ 2^{m+1}`, EVERY nonzero
`c : Fin d → ZMod 2`, and EVERY `w_aff ∈ Track25.affSubspace m`:
`|∑_x chi((linComb c F + w_aff) x)| ≤ (Q * 2^d - p) + √p * L1 * (gL1 + (Q * 2^d - p))`. -/
theorem quad_low_d_block_walsh_le
    {p m d Q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hdm : d ≤ m)
    (hlo : 2 ^ m < p) (hhi : p < 2 ^ (m + 1))
    (hpQ : p ≤ Q * 2 ^ d) (hQ_le : Q * 2 ^ d ≤ 2 ^ (m + 1))
    {L1 gL1 : ℝ} (hL1_nn : 0 ≤ L1)
    (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (hgL1 : (3 + 4 * (1 - (p : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ))) *
      ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ d *
        ((2 / Real.pi) * Real.log ((2 ^ (m + 2 - d) : ℕ) : ℝ) + 2)) ≤ gL1)
    (c : Fin d → ZMod 2) (hc : c ≠ 0)
    (w_aff : (Fin m → Bool) → ZMod 2) (hw_aff : w_aff ∈ Track25.affSubspace m) :
    let F : (Fin m → Bool) → Fin d → Bool := fun x i =>
      decide (((((Track33.bitDecode x : ZMod p) ^ 2).val) / 2 ^ i.val) % 2 = 1)
    |∑ x : Fin m → Bool,
        (Track25.chi ((Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) + w_aff) x) : ℝ)| ≤
      ((Q * 2 ^ d - p : ℕ) : ℝ) +
        Real.sqrt (p : ℝ) * L1 * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
  intro F
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  obtain ⟨b₀, ℓ, hℓ⟩ := Track25.mem_affSubspace_iff_affine hw_aff
  let u : Fin m → Bool := fun j => Track25.z2ToBool (ℓ (Pi.single j 1))
  have hℓ_eq : ∀ x : Fin m → Bool, ℓ (Track25.boolVecToZ2 m x) = Track33.bitInner u x := by
    intro x
    have hdecomp : Track25.boolVecToZ2 m x =
        ∑ j : Fin m, Track25.boolToZ2 (x j) • Pi.single j (1 : ZMod 2) := by
      funext j; simp [Track25.boolVecToZ2, Pi.single_apply]
    rw [hdecomp, map_sum]
    unfold Track33.bitInner
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; simp [u]
  let c_bool : Fin d → Bool := fun i => Track25.z2ToBool (c i)
  have hc_bool : c_bool ≠ fun _ => false := by
    intro h0; apply hc; funext i
    have hi := congrArg Track25.boolToZ2 (congrFun h0 i)
    simp only [c_bool, Track25.boolToZ2_z2ToBool] at hi
    exact hi
  let g_nat : ℕ → ℝ := fun y =>
    Track33.z2SignR (∑ i : Fin d, Track25.boolToZ2 (c_bool i) *
      Track25.boolToZ2 (decide ((y / 2 ^ i.val) % 2 = 1)))
  have hchi_eq : ∀ b : ZMod 2, (Track25.chi b : ℝ) = Track33.z2SignR b := fun b => by
    unfold Track25.chi Track33.z2SignR; split_ifs <;> norm_num
  have hsum_abs :
      |∑ x : Fin m → Bool,
          (Track25.chi ((Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) + w_aff) x) : ℝ)| =
      |∑ x : Fin m → Bool,
          Track33.z2SignR (Track33.bitInner u x) * g_nat ((Track33.bitDecode x : ZMod p) ^ 2).val| := by
    have hfac : ∀ x : Fin m → Bool,
        (Track25.chi ((Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) + w_aff) x) : ℝ) =
        Track33.z2SignR b₀ *
          (Track33.z2SignR (Track33.bitInner u x) * g_nat ((Track33.bitDecode x : ZMod p) ^ 2).val) := by
      intro x
      rw [hchi_eq, Pi.add_apply, hℓ x, hℓ_eq x, Track25.linComb_apply]
      have hlin : (∑ i : Fin d, c i * Track25.boolToZ2 (F x i)) =
          ∑ i : Fin d, Track25.boolToZ2 (c_bool i) *
            Track25.boolToZ2 (decide (((((Track33.bitDecode x : ZMod p) ^ 2).val) / 2 ^ i.val) % 2 = 1)) :=
        Finset.sum_congr rfl fun i _ => by simp [c_bool, F]
      rw [hlin, Track33.z2SignR_add, Track33.z2SignR_add]
      dsimp only [g_nat]; ring
    simp_rw [hfac, ← Finset.mul_sum, abs_mul, Track33.abs_z2SignR, one_mul]
  rw [hsum_abs]
  let coeff : Fin p → ℂ := fun ξ =>
    ((p : ℝ) : ℂ)⁻¹ * ∑ y : ZMod p, (g_nat y.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * y) : ℂ)
  have hinv : ∀ y : ZMod p,
      (g_nat y.val : ℂ) = ∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * y) : ℂ) := by
    intro y
    have h1 : (∑ ξ : Fin p, coeff ξ * (ZMod.stdAddChar (-(ξ.val : ZMod p) * y) : ℂ)) =
        ((p : ℝ) : ℂ)⁻¹ * ∑ z : ZMod p, (g_nat z.val : ℂ) *
          ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (z - y)) : ℂ) := by
      dsimp only [coeff]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      calc (∑ ξ : Fin p, (∑ z : ZMod p, (g_nat z.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * z) : ℂ)) *
              (ZMod.stdAddChar (-(ξ.val : ZMod p) * y) : ℂ))
          = ∑ ξ : Fin p, ∑ z : ZMod p, (g_nat z.val : ℂ) *
              (ZMod.stdAddChar ((ξ.val : ZMod p) * (z - y)) : ℂ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
        _ = ∑ z : ZMod p, (g_nat z.val : ℂ) *
              ∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (z - y)) : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    have horth : ∀ z : ZMod p,
        (∑ ξ : Fin p, (ZMod.stdAddChar ((ξ.val : ZMod p) * (z - y)) : ℂ)) =
          if z = y then (p : ℂ) else 0 := by
      intro z
      let eFin : Fin p ≃ ZMod p :=
        { toFun := fun ξ => (ξ.val : ZMod p)
          invFun := fun a => ⟨a.val, a.val_lt⟩
          left_inv := fun ξ => Fin.ext (ZMod.val_natCast_of_lt ξ.isLt)
          right_inv := fun a => ZMod.natCast_zmod_val a }
      rw [Fintype.sum_equiv eFin _ (fun a : ZMod p => (ZMod.stdAddChar ((z - y) * a) : ℂ))
        (fun ξ => by simp [eFin, mul_comm]), sum_stdAddChar_mul]
      by_cases hz : z = y
      · subst hz; simp
      · rw [ite_eq_right (sub_ne_zero.mpr hz), ite_eq_right hz]
    simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpC : ((p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, ← mul_assoc, mul_comm (((p : ℝ) : ℂ)⁻¹),
      mul_assoc, inv_mul_cancel₀ hpC, mul_one]
  have hcoeff_split : ∀ ξ : Fin p,
      coeff ξ = ((p : ℝ) : ℂ)⁻¹ *
        ((∑ y ∈ Finset.range (Q * 2 ^ d),
            (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) -
         (∑ y ∈ Finset.Ico p (Q * 2 ^ d),
            (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))) := by
    intro ξ; dsimp only [coeff]; congr 1
    have hrange : (∑ y : ZMod p, (g_nat y.val : ℂ) * (ZMod.stdAddChar ((ξ.val : ZMod p) * y) : ℂ)) =
        ∑ y ∈ Finset.range p, (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ))) := by
      refine Finset.sum_bij (fun (y : ZMod p) _ => y.val)
        (fun y _ => Finset.mem_range.mpr y.val_lt)
        (fun y₁ _ y₂ _ h => ZMod.val_injective p h)
        (fun y hy => ⟨(y : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)⟩)
        (fun y _ => ?_)
      congr 1
      rw [show (y.val : ℝ) * ((ξ.val : ℝ) / (p : ℝ)) = ((((ξ.val * y.val : ℕ) : ℤ) : ℝ) / (p : ℝ)) by
        push_cast; ring, Track33.eCircle_div_eq_stdAddChar]
      simp
    rw [hrange]
    have hadd := Finset.sum_range_add_sum_Ico
      (fun y => (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))) hpQ
    linear_combination hadd
  have hc0 : ‖coeff ⟨0, hp.out.pos⟩‖ ≤ ((Q * 2 ^ d - p : ℕ) : ℝ) / (p : ℝ) := by
    rw [hcoeff_split ⟨0, hp.out.pos⟩]
    have hzero_block : (∑ y ∈ Finset.range (Q * 2 ^ d),
        (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))) = 0 := by
      simp only [Nat.cast_zero, zero_div, mul_zero, Track33.eCircle_zero, mul_one]
      have hsplit : (∑ y ∈ Finset.range (Q * 2 ^ d), (g_nat y : ℂ)) =
          ∑ q ∈ Finset.range Q, ∑ r ∈ Finset.range (2 ^ d), (g_nat (q * 2 ^ d + r) : ℂ) := by
        rw [← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun qr _ => qr.1 * 2 ^ d + qr.2)
          (fun qr hqr => by
            rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
            rw [Finset.mem_range] at hq hr ⊢
            have h1 : (qr.1 + 1) * 2 ^ d ≤ Q * 2 ^ d := Nat.mul_le_mul_right _ hq
            linarith)
          (fun qr₁ h₁ qr₂ h₂ heq => by
            rcases Finset.mem_product.mp h₁ with ⟨_, hr₁⟩
            rcases Finset.mem_product.mp h₂ with ⟨_, hr₂⟩
            rw [Finset.mem_range] at hr₁ hr₂
            have hq : qr₁.1 = qr₂.1 := by
              have := congrArg (· / 2 ^ d) heq
              rw [mul_comm qr₁.1 (2 ^ d), mul_comm qr₂.1 (2 ^ d),
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₁, add_zero,
                  Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr₂, add_zero] at this
              exact this
            have hr : qr₁.2 = qr₂.2 := by
              have := congrArg (· % 2 ^ d) heq
              rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁,
                   Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₂] at this
            exact Prod.ext hq hr)
          (fun y hy => by
            rw [Finset.mem_range] at hy
            refine ⟨(y / 2 ^ d, y % 2 ^ d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
              Finset.mem_range.mpr (Nat.mod_lt y (by positivity))⟩, ?_⟩
            · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hy
            · rw [mul_comm]; exact Nat.div_add_mod y (2 ^ d))
          (fun _ _ => rfl)
      rw [hsplit]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hper : ∀ r : ℕ, g_nat (q * 2 ^ d + r) = g_nat r := fun r => by
        dsimp only [g_nat]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        have hmod : ((q * 2 ^ d + r) / 2 ^ i.val) % 2 = (r / 2 ^ i.val) % 2 := by
          have hpow : 2 ^ d = 2 ^ (d - i.val) * 2 ^ i.val := by
            rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
          have heven : 2 ∣ 2 ^ (d - i.val) := by
            obtain ⟨k, hk⟩ : ∃ k, d - i.val = k + 1 := ⟨d - i.val - 1, by omega⟩
            rw [hk, pow_succ]; exact dvd_mul_left 2 _
          rcases heven with ⟨s, hs⟩
          rw [hpow, ← mul_assoc, mul_comm (q * 2 ^ (d - i.val)), Nat.mul_add_div (by positivity), hs,
            show q * (2 * s) = 2 * (q * s) by ring, Nat.mul_add_mod]
        rw [hmod]
      simp_rw [hper]
      let e := Equiv.ofBijective _ (@Track33.bitDecode_bijective_fin d)
      rw [← Fin.sum_univ_eq_sum_range (fun r => (g_nat r : ℂ)) (2 ^ d)]
      have hsum_y : (∑ r : Fin (2 ^ d), (g_nat r.val : ℂ)) =
          ((∑ y : Fin d → Bool, Track33.z2SignR (Track33.bitInner c_bool y) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        symm
        refine Fintype.sum_equiv e _ _ fun y => ?_
        have hev : (e y).val = Track33.bitDecode y := rfl
        rw [hev]; dsimp only [g_nat]; congr 2; unfold Track33.bitInner
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bitDecode_div_two_pow_mod_two_t38 y i]; cases y i <;> simp
      rw [hsum_y, sum_z2SignR_bitInner_eq, ite_eq_right hc_bool, Complex.ofReal_zero]
    rw [hzero_block, zero_sub, norm_mul, norm_inv, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    calc ‖∑ y ∈ Finset.Ico p (Q * 2 ^ d), (g_nat y : ℂ) * Track33.eCircle _‖
        ≤ ∑ y ∈ Finset.Ico p (Q * 2 ^ d), ‖(g_nat y : ℂ) * Track33.eCircle _‖ := norm_sum_le _ _
      _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := by
          have h1 : ∀ y ∈ Finset.Ico p (Q * 2 ^ d),
              ‖(g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * (((⟨0, hp.out.pos⟩ : Fin p).val : ℝ) / (p : ℝ)))‖ = 1 :=
            fun y _ => by dsimp only [g_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Track33.abs_z2SignR, Track33.norm_eCircle, one_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hL1_coeff : ∑ ξ : Fin p, ‖coeff ξ‖ ≤ gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ) := by
    have hterm : ∀ ξ : Fin p,
        ‖coeff ξ‖ ≤ (p : ℝ)⁻¹ * ‖∑ y ∈ Finset.range (Q * 2 ^ d), (g_nat y : ℂ) *
            Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ) := by
      intro ξ
      rw [hcoeff_split ξ, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
      have htail : ‖∑ y ∈ Finset.Ico p (Q * 2 ^ d),
            (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ ≤
          ((Q * 2 ^ d - p : ℕ) : ℝ) := by
        calc _ ≤ ∑ y ∈ Finset.Ico p (Q * 2 ^ d),
                ‖(g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ := norm_sum_le _ _
          _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := by
              have h1 : ∀ y, ‖(g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ = 1 :=
                fun y => by dsimp only [g_nat]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Track33.abs_z2SignR, Track33.norm_eCircle, one_mul]
              simp_rw [h1]; rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have hsub := norm_sub_le
        (∑ y ∈ Finset.range (Q * 2 ^ d), (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
        (∑ y ∈ Finset.Ico p (Q * 2 ^ d), (g_nat y : ℂ) * Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ))))
      nlinarith [inv_nonneg.mpr hp_pos.le]
    have hfacL1 := (low_d_block_factorized_L1_le_t38 hdm hlo hhi hQ_le c_bool).trans hgL1
    calc ∑ ξ : Fin p, ‖coeff ξ‖
        ≤ ∑ ξ : Fin p, ((p : ℝ)⁻¹ * ‖∑ y ∈ Finset.range (Q * 2 ^ d), (g_nat y : ℂ) *
            Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖ +
          (p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ)) := Finset.sum_le_sum fun ξ _ => hterm ξ
      _ = ((p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖∑ y ∈ Finset.range (Q * 2 ^ d), (g_nat y : ℂ) *
            Track33.eCircle ((y : ℝ) * ((ξ.val : ℝ) / (p : ℝ)))‖) +
          ((p : ℝ) * ((p : ℝ)⁻¹ * ((Q * 2 ^ d - p : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]; linarith
  have hnorm : |∑ x : Fin m → Bool,
        Track33.z2SignR (Track33.bitInner u x) * g_nat ((Track33.bitDecode x : ZMod p) ^ 2).val| =
      ‖((∑ x : Fin m → Bool,
        Track33.z2SignR (Track33.bitInner u x) * g_nat ((Track33.bitDecode x : ZMod p) ^ 2).val : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hswap : ((∑ x : Fin m → Bool,
        Track33.z2SignR (Track33.bitInner u x) * g_nat ((Track33.bitDecode x : ZMod p) ^ 2).val : ℝ) : ℂ) =
      ∑ ξ : Fin p, coeff ξ * ∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
        (ZMod.stdAddChar (-(ξ.val : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc (∑ x : Fin m → Bool,
          ((Track33.z2SignR (Track33.bitInner u x) * g_nat ((Track33.bitDecode x : ZMod p) ^ 2).val : ℝ) : ℂ))
        = ∑ x : Fin m → Bool, ∑ ξ : Fin p, coeff ξ * ((Track33.z2SignR (Track33.bitInner u x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.ofReal_mul, hinv ((Track33.bitDecode x : ZMod p) ^ 2), Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => by ring
      _ = ∑ ξ : Fin p, coeff ξ * ∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
            (ZMod.stdAddChar (-(ξ.val : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ξ _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hp.out.pos⟩ : Fin p))]
  have h0_term : ‖coeff ⟨0, hp.out.pos⟩ * ∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
        (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)‖ ≤
      ((Q * 2 ^ d - p : ℕ) : ℝ) := by
    rw [norm_mul]
    have hcard_le : ‖∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
          (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)‖ ≤
        (p : ℝ) := by
      calc _ ≤ ∑ x : Fin m → Bool, ‖(Track33.z2SignR (Track33.bitInner u x) : ℂ) *
              (ZMod.stdAddChar (-((⟨0, hp.out.pos⟩ : Fin p).val : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)‖ :=
            norm_sum_le _ _
        _ = ((2 ^ m : ℕ) : ℝ) := by
            simp [Complex.norm_real, Real.norm_eq_abs, Track33.abs_z2SignR, Fintype.card_pi]
        _ ≤ (p : ℝ) := by exact_mod_cast hlo.le
    calc ‖coeff ⟨0, hp.out.pos⟩‖ * ‖_‖
        ≤ (((Q * 2 ^ d - p : ℕ) : ℝ) / (p : ℝ)) * (p : ℝ) :=
          mul_le_mul hc0 hcard_le (norm_nonneg _) (by positivity)
      _ = ((Q * 2 ^ d - p : ℕ) : ℝ) := div_mul_cancel₀ _ hp_pos.ne'
  have hrest_term : ‖∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
        coeff ξ * ∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
          (ZMod.stdAddChar (-(ξ.val : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)‖ ≤
      Real.sqrt (p : ℝ) * L1 * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) := by
    calc _ ≤ ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p),
            ‖coeff ξ‖ * (Real.sqrt (p : ℝ) * L1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
          rw [norm_mul]
          have hξne : -(ξ.val : ZMod p) ≠ 0 := by
            intro h0
            have hval0 : ξ.val = 0 :=
              Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ξ.val p).mp (neg_eq_zero.mp h0)) ξ.isLt
            exact (Finset.mem_erase.mp hξ).1 (Fin.ext hval0)
          exact mul_le_mul_of_nonneg_left (quad_walsh_twist_le hp3 hlo hL1 hξne u) (norm_nonneg _)
      _ = (Real.sqrt (p : ℝ) * L1) *
            ∑ ξ ∈ Finset.univ.erase (⟨0, hp.out.pos⟩ : Fin p), ‖coeff ξ‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (Real.sqrt (p : ℝ) * L1) * (∑ ξ : Fin p, ‖coeff ξ‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) (fun _ _ _ => norm_nonneg _)) (by positivity)
      _ ≤ (Real.sqrt (p : ℝ) * L1) * (gL1 + ((Q * 2 ^ d - p : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1_coeff (by positivity)
  exact (norm_add_le _ _).trans (add_le_add h0_term hrest_term)

/-- Clean bridge from strict `< 2^m` uniform Walsh bound to affine-independence (for `MC ≥ d`)
and from `≤ 2^m / 2^{m_bias}` to `Track25.HasBiasBound`! -/
lemma indep_mod_aff_of_walsh_lt {m d : ℕ} (F : (Fin m → Bool) → Fin d → Bool)
    (hW : ∀ (c : Fin d → ZMod 2), c ≠ 0 →
      ∀ (w_aff : (Fin m → Bool) → ZMod 2), w_aff ∈ Track25.affSubspace m →
        |∑ x : Fin m → Bool,
            (Track25.chi ((Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) + w_aff) x) : ℝ)| <
          ((2 ^ m : ℕ) : ℝ)) :
    ∀ c : Fin d → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) ∈ Track25.affSubspace m → c = 0 := by
  intro c hc_aff
  by_contra hc_ne
  have hbound := hW c hc_ne (Track25.linComb c (fun i x => Track25.boolToZ2 (F x i))) hc_aff
  have hzero : ∀ x : Fin m → Bool,
      (Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) +
        Track25.linComb c (fun i x => Track25.boolToZ2 (F x i))) x = 0 := fun x => by
    simp only [Pi.add_apply, Track25.z2_add_self]
  simp_rw [hzero, Track25.chi_zero, Rat.cast_one] at hbound
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi] at hbound
  simp only [Fintype.card_bool, Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ m : ℕ))] at hbound
  exact lt_irrefl _ hbound

lemma track25_indep_and_bias_of_walsh_le_t38 {m d m_bias : ℕ} (hmb : 1 ≤ m_bias)
    (F : (Fin m → Bool) → Fin d → Bool)
    (hW : ∀ (c : Fin d → ZMod 2), c ≠ 0 →
      ∀ (w_aff : (Fin m → Bool) → ZMod 2), w_aff ∈ Track25.affSubspace m →
        |∑ x : Fin m → Bool,
            (Track25.chi ((Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) + w_aff) x) : ℝ)| ≤
          ((2 ^ m : ℕ) : ℝ) * (((2 : ℝ) ^ m_bias)⁻¹)) :
    (∀ c : Fin d → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) ∈ Track25.affSubspace m → c = 0) ∧
    Track25.HasBiasBound (Track25.affSubspace m)
      (Track25.affSubspace m ⊔
        Submodule.span (ZMod 2) (Set.range fun i : Fin d => fun x => Track25.boolToZ2 (F x i)))
      m_bias := by
  have hindep : ∀ c : Fin d → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) ∈ Track25.affSubspace m → c = 0 := by
    refine indep_mod_aff_of_walsh_lt F fun c hc w_aff hw_aff => ?_
    have h2pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hinv_lt : ((2 : ℝ) ^ m_bias)⁻¹ < 1 := by
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m_bias := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ m_bias := pow_le_pow_right₀ (by norm_num) hmb
      exact inv_lt_one_of_one_lt₀ (by linarith)
    exact (hW c hc w_aff hw_aff).trans_lt (by nlinarith)
  refine ⟨hindep, ?_⟩
  intro w hw_sup hw_not
  rcases Submodule.mem_sup.mp hw_sup with ⟨w_aff, hw_aff, w_sp, hw_sp, rfl⟩
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hw_sp with ⟨c_fs, hc_fs⟩
  let c : Fin d → ZMod 2 := fun i => c_fs i
  have hw_sp_eq : w_sp = Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) := by
    rw [← hc_fs, Finsupp.sum_fintype _ _ (fun _ => by simp)]; rfl
  have hc_ne : c ≠ 0 := by
    intro hc0; apply hw_not
    have hw0 : w_sp = 0 := by rw [hw_sp_eq, hc0, Track25.linComb_zero]
    rwa [hw0, add_zero]
  have hbound := hW c hc_ne w_aff hw_aff
  have hw_eq : w_aff + w_sp = Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) + w_aff := by
    rw [hw_sp_eq, add_comm]
  rw [hw_eq]
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by rw [Fintype.card_pi]; simp
  rw [hcard]
  have hR : ((|∑ x : Fin m → Bool,
        Track25.chi ((Track25.linComb c (fun i x => Track25.boolToZ2 (F x i)) + w_aff) x)| : ℚ) : ℝ) ≤
      ((((2 ^ m : ℕ) : ℚ) * ((2 : ℚ) ^ m_bias)⁻¹ : ℚ) : ℝ) := by
    push_cast
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbound
  exact_mod_cast hR

/-- Subspace-averaged complex-mode bound helper: if for EVERY `u`, `‖∑_{i ∈ S} (-1)^{⟨u, proj i⟩} * f i‖ ≤ E`,
then for EVERY linear subspace `K ≤ (Fin m → ZMod 2)`,
`‖∑_{i ∈ S} indV (proj i) * f i‖ ≤ E`. -/
lemma subspace_avg_norm_le {m : ℕ} {ι : Type*} (S : Finset ι) (proj : ι → (Fin m → Bool))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2)) (f : ι → ℂ) {E : ℝ}
    (hE : ∀ u : Fin m → Bool,
      ‖∑ i ∈ S, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) * f i‖ ≤ E) :
    let indV : (Fin m → Bool) → ℝ := fun x =>
      ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x)
    ‖∑ i ∈ S, (indV (proj i) : ℂ) * f i‖ ≤ E := by
  intro indV
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  have hswap : (∑ i ∈ S, (indV (proj i) : ℂ) * f i) =
      (((Fintype.card K : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ w : K, ∑ i ∈ S, (Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) (proj i)) : ℂ) * f i := by
    dsimp only [indV]
    simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hswap, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hKpos]
  calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * ‖∑ w : K, _‖
      ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K,
          ‖∑ i ∈ S, (Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) (proj i)) : ℂ) * f i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K, E :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hE _) (by positivity)
    _ = E := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

/-- Subspace-averaged DC count helper: if for EVERY `u`,
`‖(∑_{i ∈ S} (-1)^{⟨u, proj i⟩}) - (if u = 0 then 2^m else 0)‖ ≤ E`,
then for EVERY `K ≤ (Fin m → ZMod 2)`,
`(2^m / 2^{finrank K}) - E ≤ ∑_{i ∈ S} indV (proj i)`. -/
lemma subspace_avg_dc_lb {m : ℕ} {ι : Type*} (S : Finset ι) (proj : ι → (Fin m → Bool))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2)) {E : ℝ}
    (hDC : ∀ u : Fin m → Bool,
      ‖(∑ i ∈ S, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤ E) :
    let indV : (Fin m → Bool) → ℝ := fun x =>
      ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x)
    (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - E ≤ ∑ i ∈ S, indV (proj i) := by
  intro indV
  have hKpos : (0 : ℝ) < (Fintype.card K : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩)
  have hcard : Fintype.card K = 2 ^ (Module.finrank (ZMod 2) K) := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card] at h1; exact h1
  have hzero_iff : ∀ w : K, (Track33.vecToBool w.1 = fun _ => false) ↔ w = 0 := fun w => by
    constructor
    · intro h
      apply Subtype.ext; funext i
      have hi := congrArg Track25.boolToZ2 (congrFun h i)
      simp only [Track33.vecToBool, Track25.boolToZ2_z2ToBool] at hi
      exact hi
    · rintro rfl
      funext i; simp [Track33.vecToBool, Track25.z2ToBool]
  have hdiff_eq : ((∑ i ∈ S, indV (proj i) - (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) : ℝ) : ℂ) =
      (((Fintype.card K : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ w : K, ((∑ i ∈ S, (Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) (proj i)) : ℂ)) -
          (if Track33.vecToBool w.1 = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)) := by
    rw [Finset.sum_sub_distrib, mul_sub]
    have h1 : (((Fintype.card K : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ w : K, ∑ i ∈ S, (Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) (proj i)) : ℂ) =
        ((∑ i ∈ S, indV (proj i) : ℝ) : ℂ) := by
      dsimp only [indV]
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : (((Fintype.card K : ℕ) : ℝ)⁻¹ : ℂ) *
        ∑ w : K, (if Track33.vecToBool w.1 = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0) =
        (((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) : ℝ) : ℂ) := by
      have hite : ∀ w : K,
          (if Track33.vecToBool w.1 = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0) =
          if w = 0 then ((2 ^ m : ℕ) : ℂ) else 0 := fun w => by
        by_cases hw : w = 0
        · rw [ite_eq_left ((hzero_iff w).mpr hw), ite_eq_left hw]
        · rw [ite_eq_right (fun h => hw ((hzero_iff w).mp h)), ite_eq_right hw]
      simp_rw [hite]
      rw [Finset.sum_ite_eq' Finset.univ (0 : K), ite_eq_left (Finset.mem_univ _), hcard]
      push_cast; ring
    rw [h1, h2, Complex.ofReal_sub]
  have hnorm_le : |∑ i ∈ S, indV (proj i) - (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)| ≤ E := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_eq, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hKpos]
    calc ((Fintype.card K : ℕ) : ℝ)⁻¹ * ‖∑ w : K, _‖
        ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K,
            ‖(∑ i ∈ S, (Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) (proj i)) : ℂ)) -
              (if Track33.vecToBool w.1 = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ _w : K, E :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hDC _) (by positivity)
      _ = E := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have hneg := (neg_le_abs _).trans hnorm_le
  linarith

end Section5MultiOutputAndHelpers

/-! ## Section 6: Concrete Unconditional Flagships on Literal Bitcoin `secp256k1` & `NIST P-521` -/

section Section6ConcreteFlagships

/-! ### 6.1 Universal `x ↦ x² mod p` Single-Bit LSB & MSB Master Theorems -/

/-- Universal single-bit LSB (`bit 0`) theorem for unary modular squaring `x ↦ (x² mod p) % 2`:
given `2^m < p` (`p` odd prime) and `√p * L1 ≤ B_sq`, yields BOTH:
- `MC`: `2^m ≤ 2^{C.mcSize} * (3 * B_sq)`
- `MAJ ∘ XOR`: `(1/2) * 2^m - (1/2) * B_sq ≤ s * B_sq`. -/
theorem quad_lsb_mc_and_maj_general
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 B_sq : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (hB_sq : Real.sqrt (p : ℝ) * L1 ≤ B_sq) (hB_nn : 0 ≤ B_sq) :
    let lsbTarget : (Fin m → Bool) → Bool := fun x =>
      decide (((Track33.bitDecode x : ZMod p) ^ 2).val % 2 = 1)
    (∀ C : MCCircuit m 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = lsbTarget x) →
      (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (3 * B_sq)) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s (fun x => Track33.z2SignR (Track25.boolToZ2 (lsbTarget x))) →
      (1 / 2 : ℝ) * (2 ^ m : ℝ) - (1 / 2 : ℝ) * B_sq ≤ (s : ℝ) * B_sq) := by
  intro lsbTarget
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  let W_agree : (Fin m → Bool) → ℝ := fun x => Track33.sineMask p ((Track33.bitDecode x : ZMod p) ^ 2)
  let W_minor : (Fin m → Bool) → ℝ := fun x =>
    (Real.sin (Real.pi * (((Track33.bitDecode x : ZMod p) ^ 2).val : ℝ) / (p : ℝ))) ^ 2
  have hmin_pt : ∀ x : Fin m → Bool,
      W_minor x ≤ Track33.z2SignR (Track25.boolToZ2 (lsbTarget x)) * W_agree x := by
    intro x
    set y : ZMod p := (Track33.bitDecode x : ZMod p) ^ 2
    have hsign : Track33.z2SignR (Track25.boolToZ2 (lsbTarget x)) =
        if y.val % 2 = 0 then (1 : ℝ) else -1 := by
      change Track33.z2SignR (Track25.boolToZ2 (decide (y.val % 2 = 1))) =
        if y.val % 2 = 0 then (1 : ℝ) else -1
      have hmod : y.val % 2 = 0 ∨ y.val % 2 = 1 := Nat.mod_two_eq_zero_or_one y.val
      rcases hmod with h0 | h1
      · rw [h0]; norm_num [Track25.boolToZ2, Track33.z2SignR]
      · rw [h1]; norm_num [Track25.boolToZ2, Track33.z2SignR]
    have halign : Track33.z2SignR (Track25.boolToZ2 (lsbTarget x)) * W_agree x =
        Real.sin (Real.pi * (y.val : ℝ) / (p : ℝ)) := by
      rw [hsign, mul_comm]
      exact Track33.sineMask_mul_lsb_eq_sin hodd y
    rw [halign]
    by_cases hy0 : y.val = 0
    · change (Real.sin (Real.pi * (y.val : ℝ) / (p : ℝ))) ^ 2 ≤
          Real.sin (Real.pi * (y.val : ℝ) / (p : ℝ))
      rw [hy0]; simp
    · exact (Track33.sin_sq_le_sin_and_eCircle (Nat.one_le_iff_ne_zero.mpr hy0) y.val_lt).1
  have hagree_ub : ∀ u : Fin m → Bool,
      |∑ x : Fin m → Bool, Track33.z2SignR (Track33.bitInner u x) * W_agree x| ≤ B_sq := by
    intro u
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    have hexp : (∑ x : Fin m → Bool,
          ((Track33.z2SignR (Track33.bitInner u x) * W_agree x : ℝ) : ℂ)) =
        (Complex.I / 2) * (∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
          (ZMod.stdAddChar (Track33.halfFreq p * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) +
        (-(Complex.I / 2)) * (∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
          (ZMod.stdAddChar ((-(Track33.halfFreq p)) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_mul]; dsimp only [W_agree]
      rw [Track33.sineMask_eq_stdAddChar]; ring
    rw [hexp]
    have hnormI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    have hnormNI : ‖(-(Complex.I / 2) : ℂ)‖ = 1 / 2 := by simp
    have h1 := (quad_walsh_twist_le hp3 h2mp hL1 (Track33.halfFreq_ne_zero hp3) u).trans hB_sq
    have h2 := (quad_walsh_twist_le hp3 h2mp hL1 (Track33.neg_halfFreq_ne_zero hp3) u).trans hB_sq
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq
      (show (1 / 2 : ℝ) * B_sq + (1 / 2 : ℝ) * B_sq = B_sq by ring))
    · rw [norm_mul, hnormI]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    · rw [norm_mul, hnormNI]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hminor_decomp : ∀ x : Fin m → Bool,
      ((W_minor x : ℝ) : ℂ) =
        (1 / 2 : ℂ) -
        (1 / 4 : ℂ) * (ZMod.stdAddChar ((1 : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ) -
        (1 / 4 : ℂ) * (ZMod.stdAddChar ((-(1 : ZMod p)) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ) := by
    intro x
    set y : ZMod p := (Track33.bitDecode x : ZMod p) ^ 2
    by_cases hy0 : y.val = 0
    · have hyZ : y = 0 := by
        have := ZMod.natCast_zmod_val y; rw [hy0, Nat.cast_zero] at this; exact this.symm
      dsimp only [W_minor]; change (((Real.sin (Real.pi * (y.val : ℝ) / (p : ℝ))) ^ 2 : ℝ) : ℂ) = _
      rw [hy0, hyZ]; simp; ring
    · have h3 := (Track33.sin_sq_le_sin_and_eCircle (Nat.one_le_iff_ne_zero.mpr hy0) y.val_lt).2.2
      have he1 : Track33.eCircle ((y.val : ℝ) / (p : ℝ)) = (ZMod.stdAddChar ((1 : ZMod p) * y) : ℂ) := by
        rw [one_mul, Track33.eCircle_stdAddChar]
      have he1n : Track33.eCircle (-(y.val : ℝ) / (p : ℝ)) = (ZMod.stdAddChar ((-(1 : ZMod p)) * y) : ℂ) := by
        rw [show -(y.val : ℝ) / (p : ℝ) = (((-(y.val : ℤ) : ℤ) : ℝ) / (p : ℝ)) by push_cast; ring,
          Track33.eCircle_div_eq_stdAddChar]; simp
      dsimp only [W_minor]; rw [← he1, ← he1n]; exact h3
  have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm1ne : (-(1 : ZMod p)) ≠ 0 := neg_ne_zero.mpr h1ne
  have hminor_K : ∀ (K : Submodule (ZMod 2) (Fin m → ZMod 2)),
      let indV : (Fin m → Bool) → ℝ := fun x =>
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x)
      (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - (1 / 2 : ℝ) * B_sq ≤
        ∑ x : Fin m → Bool, indV x * W_minor x := by
    intro K indV
    have hsum_ind : ∑ x : Fin m → Bool, indV x = (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) := by
      have hcard : Fintype.card K = 2 ^ (Module.finrank (ZMod 2) K) := by
        have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K); rw [ZMod.card] at h1; exact h1
      have h1 : ∑ x : Fin m → Bool, indV x =
          ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, ∑ x : Fin m → Bool,
            Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x) := by
        dsimp only [indV]; rw [← Finset.mul_sum, Finset.sum_comm]
      rw [h1, hcard]
      have hw_eval : ∀ w : K, ∑ x : Fin m → Bool,
          Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x) =
          if w = 0 then (2 ^ m : ℝ) else 0 := fun w => by
        rw [sum_z2SignR_bitInner_eq]
        have hiff : (Track33.vecToBool w.1 = fun _ => false) ↔ w = 0 := by
          constructor
          · intro h; apply Subtype.ext; funext i
            have hi := congrArg Track25.boolToZ2 (congrFun h i)
            simp only [Track33.vecToBool, Track25.boolToZ2_z2ToBool] at hi
            exact hi
          · rintro rfl; funext i; simp [Track33.vecToBool, Track25.z2ToBool]
        by_cases hw : w = 0
        · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw]
        · rw [ite_eq_right (fun h => hw (hiff.mp h)), ite_eq_right hw]
      simp_rw [hw_eval]
      rw [Finset.sum_ite_eq' Finset.univ (0 : K), ite_eq_left (Finset.mem_univ _)]
      push_cast; ring
    have hdiff : ((∑ x : Fin m → Bool, indV x * W_minor x -
          (1 / 2 : ℝ) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) : ℝ) : ℂ) =
        (-(1 / 4 : ℂ)) * (∑ x : Fin m → Bool, (indV x : ℂ) *
          (ZMod.stdAddChar ((1 : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) +
        (-(1 / 4 : ℂ)) * (∑ x : Fin m → Bool, (indV x : ℂ) *
          (ZMod.stdAddChar ((-(1 : ZMod p)) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) := by
      rw [← hsum_ind, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_mul (indV x), Complex.ofReal_mul (1 / 2 : ℝ),
        hminor_decomp x, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
      ring
    have herr : |∑ x : Fin m → Bool, indV x * W_minor x -
        (1 / 2 : ℝ) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ))| ≤ (1 / 2 : ℝ) * B_sq := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
      have h1 := subspace_avg_norm_le Finset.univ id K
        (fun x => (ZMod.stdAddChar ((1 : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ))
        (fun u => (quad_walsh_twist_le hp3 h2mp hL1 h1ne u).trans hB_sq)
      have h2 := subspace_avg_norm_le Finset.univ id K
        (fun x => (ZMod.stdAddChar ((-(1 : ZMod p)) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ))
        (fun u => (quad_walsh_twist_le hp3 h2mp hL1 hm1ne u).trans hB_sq)
      have hnorm4 : ‖(-(1 / 4 : ℂ))‖ = 1 / 4 := by norm_num
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq
        (show (1 / 4 : ℝ) * B_sq + (1 / 4 : ℝ) * B_sq = (1 / 2 : ℝ) * B_sq by ring))
      · rw [norm_mul, hnorm4]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      · rw [norm_mul, hnorm4]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hneg := (neg_le_abs _).trans herr
    have hdiv : (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) =
        (1 / 2 : ℝ) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) := by ring
    linarith
  constructor
  · intro C hC
    have hmc := Track33.mc_lower_of_weighted_minorant Finset.univ id (toTrack25MC C)
      W_agree W_minor (1 / 2) B_sq ((1 / 2) * B_sq) (by linarith)
      (fun x _ => by dsimp only [id]; rw [toTrack25MC_eval, hC x]; exact hmin_pt x)
      hagree_ub hminor_K
    rw [toTrack25MC_mcSize] at hmc
    linarith
  · intro s hmaj
    have hbot := hminor_K ⊥
    have hbot_eq : ∀ x : Fin m → Bool,
        ((Fintype.card (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)) : ℕ) : ℝ)⁻¹ *
          ∑ w : (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)),
            Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x) = 1 := fun x => by
      rw [Track33.linearSubspace_indicator]
      rw [ite_eq_left]; intro w hw
      simp only [Submodule.mem_bot] at hw; rw [hw]
      have hzero : Track33.vecToBool (0 : Fin m → ZMod 2) = fun _ => false := by
        funext i; simp [Track33.vecToBool, Track25.z2ToBool]
      rw [hzero, Track33.bitInner_zero_left]
    simp only [finrank_bot, pow_zero, div_one, hbot_eq, one_mul] at hbot
    have hM := maj_poly1_lower_of_weighted_minorant Finset.univ Finset.univ (Finset.Subset.refl _) id
      (fun x => Track33.z2SignR (Track25.boolToZ2 (lsbTarget x))) W_agree W_minor
      (1 / 2) B_sq ((1 / 2) * B_sq) 0
      (fun x _ => Or.inl (by unfold Track33.z2SignR; split_ifs <;> simp))
      (fun x _ => sq_nonneg _)
      (fun x _ => hmin_pt x)
      hagree_ub hbot (by simp) (by simp) hmaj
    linarith

/-- Universal single-bit MSB (`p < 2 * (x² mod p)`, plus optional tiny band for literal `bit_{m}`)
theorem for unary modular squaring `x ↦ x² mod p`. -/
theorem quad_msb_mc_and_maj_general
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 B_sq E_band : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖Track33.walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (hB_sq : Real.sqrt (p : ℝ) * L1 ≤ B_sq) (hB_nn : 0 ≤ B_sq) (hEb_nn : 0 ≤ E_band)
    (msbTarget : (Fin m → Bool) → Bool)
    (S_good : Finset (Fin m → Bool))
    (hgood_eq : ∀ x ∈ S_good,
      msbTarget x = decide (p < 2 * ((Track33.bitDecode x : ZMod p) ^ 2).val))
    (hband_err : ∑ x ∈ Finset.univ \ S_good,
        |Real.sin (2 * Real.pi * (((Track33.bitDecode x : ZMod p) ^ 2).val : ℝ) / (p : ℝ))| ≤ E_band) :
    (∀ C : MCCircuit m 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = msbTarget x) →
      (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (3 * B_sq + 4 * E_band)) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s (fun x => Track33.z2SignR (Track25.boolToZ2 (msbTarget x))) →
      (1 / 2 : ℝ) * (2 ^ m : ℝ) - (1 / 2 : ℝ) * B_sq - E_band ≤ (s : ℝ) * (B_sq + E_band)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  let W_agree : (Fin m → Bool) → ℝ := fun x =>
    Real.sin (2 * Real.pi * (((Track33.bitDecode x : ZMod p) ^ 2).val : ℝ) / (p : ℝ))
  let W_minor : (Fin m → Bool) → ℝ := fun x => (W_agree x) ^ 2
  have hgood_pt : ∀ x ∈ S_good,
      W_minor x ≤ Track33.z2SignR (Track25.boolToZ2 (msbTarget x)) * W_agree x := fun x hx => by
    rw [hgood_eq x hx]
    exact (sin_two_pi_minorant hp3 hodd ((Track33.bitDecode x : ZMod p) ^ 2)).2.1
  have hband_min : ∑ x ∈ Finset.univ \ S_good, |W_minor x| ≤ E_band := by
    calc ∑ x ∈ Finset.univ \ S_good, |W_minor x|
        ≤ ∑ x ∈ Finset.univ \ S_good, |W_agree x| := by
          refine Finset.sum_le_sum fun x _ => ?_
          dsimp only [W_minor]
          rw [abs_pow, sq]
          have h1 : |W_agree x| ≤ 1 := Real.abs_sin_le_one _
          nlinarith [abs_nonneg (W_agree x)]
      _ ≤ E_band := hband_err
  have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hm1ne : (-(1 : ZMod p)) ≠ 0 := neg_ne_zero.mpr h1ne
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)); omega
  have hm2ne : (-(2 : ZMod p)) ≠ 0 := neg_ne_zero.mpr h2ne
  have hagree_ub : ∀ u : Fin m → Bool,
      |∑ x : Fin m → Bool, Track33.z2SignR (Track33.bitInner u x) * W_agree x| ≤ B_sq := by
    intro u
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    have hexp : (∑ x : Fin m → Bool,
          ((Track33.z2SignR (Track33.bitInner u x) * W_agree x : ℝ) : ℂ)) =
        (-Complex.I / 2) * (∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
          (ZMod.stdAddChar ((1 : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) +
        (Complex.I / 2) * (∑ x : Fin m → Bool, (Track33.z2SignR (Track33.bitInner u x) : ℂ) *
          (ZMod.stdAddChar ((-(1 : ZMod p)) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_mul]; dsimp only [W_agree]
      rw [(sin_two_pi_minorant hp3 hodd ((Track33.bitDecode x : ZMod p) ^ 2)).2.2.1]; ring
    rw [hexp]
    have hnormI : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    have hnormNI : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp
    have h1 := (quad_walsh_twist_le hp3 h2mp hL1 h1ne u).trans hB_sq
    have h2 := (quad_walsh_twist_le hp3 h2mp hL1 hm1ne u).trans hB_sq
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq
      (show (1 / 2 : ℝ) * B_sq + (1 / 2 : ℝ) * B_sq = B_sq by ring))
    · rw [norm_mul, hnormNI]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    · rw [norm_mul, hnormI]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hminor_K : ∀ (K : Submodule (ZMod 2) (Fin m → ZMod 2)),
      let indV : (Fin m → Bool) → ℝ := fun x =>
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x)
      (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) - (1 / 2 : ℝ) * B_sq ≤
        ∑ x : Fin m → Bool, indV x * W_minor x := by
    intro K indV
    have hsum_ind : ∑ x : Fin m → Bool, indV x = (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) := by
      have hcard : Fintype.card K = 2 ^ (Module.finrank (ZMod 2) K) := by
        have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := K); rw [ZMod.card] at h1; exact h1
      have h1 : ∑ x : Fin m → Bool, indV x =
          ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, ∑ x : Fin m → Bool,
            Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x) := by
        dsimp only [indV]; rw [← Finset.mul_sum, Finset.sum_comm]
      rw [h1, hcard]
      have hw_eval : ∀ w : K, ∑ x : Fin m → Bool,
          Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x) =
          if w = 0 then (2 ^ m : ℝ) else 0 := fun w => by
        rw [sum_z2SignR_bitInner_eq]
        have hiff : (Track33.vecToBool w.1 = fun _ => false) ↔ w = 0 := by
          constructor
          · intro h; apply Subtype.ext; funext i
            have hi := congrArg Track25.boolToZ2 (congrFun h i)
            simp only [Track33.vecToBool, Track25.boolToZ2_z2ToBool] at hi
            exact hi
          · rintro rfl; funext i; simp [Track33.vecToBool, Track25.z2ToBool]
        by_cases hw : w = 0
        · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw]
        · rw [ite_eq_right (fun h => hw (hiff.mp h)), ite_eq_right hw]
      simp_rw [hw_eval]
      rw [Finset.sum_ite_eq' Finset.univ (0 : K), ite_eq_left (Finset.mem_univ _)]
      push_cast; ring
    have hdiff : ((∑ x : Fin m → Bool, indV x * W_minor x -
          (1 / 2 : ℝ) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) : ℝ) : ℂ) =
        (-(1 / 4 : ℂ)) * (∑ x : Fin m → Bool, (indV x : ℂ) *
          (ZMod.stdAddChar ((2 : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) +
        (-(1 / 4 : ℂ)) * (∑ x : Fin m → Bool, (indV x : ℂ) *
          (ZMod.stdAddChar ((-(2 : ZMod p)) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ)) := by
      rw [← hsum_ind, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_mul (indV x), Complex.ofReal_mul (1 / 2 : ℝ)]
      dsimp only [W_minor, W_agree]
      rw [(sin_two_pi_minorant hp3 hodd ((Track33.bitDecode x : ZMod p) ^ 2)).2.2.2,
        show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
      ring
    have herr : |∑ x : Fin m → Bool, indV x * W_minor x -
        (1 / 2 : ℝ) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ))| ≤ (1 / 2 : ℝ) * B_sq := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
      have h1 := subspace_avg_norm_le Finset.univ id K
        (fun x => (ZMod.stdAddChar ((2 : ZMod p) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ))
        (fun u => (quad_walsh_twist_le hp3 h2mp hL1 h2ne u).trans hB_sq)
      have h2 := subspace_avg_norm_le Finset.univ id K
        (fun x => (ZMod.stdAddChar ((-(2 : ZMod p)) * (Track33.bitDecode x : ZMod p) ^ 2) : ℂ))
        (fun u => (quad_walsh_twist_le hp3 h2mp hL1 hm2ne u).trans hB_sq)
      have hnorm4 : ‖(-(1 / 4 : ℂ))‖ = 1 / 4 := by norm_num
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq
        (show (1 / 4 : ℝ) * B_sq + (1 / 4 : ℝ) * B_sq = (1 / 2 : ℝ) * B_sq by ring))
      · rw [norm_mul, hnorm4]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      · rw [norm_mul, hnorm4]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hneg := (neg_le_abs _).trans herr
    have hdiv : (1 / 2 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) =
        (1 / 2 : ℝ) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) := by ring
    linarith
  constructor
  · intro C hC
    let W_minor' : (Fin m → Bool) → ℝ := fun x =>
      if x ∈ S_good then W_minor x else -|W_agree x|
    have hmc := Track33.mc_lower_of_weighted_minorant Finset.univ id (toTrack25MC C)
      W_agree W_minor' (1 / 2) B_sq ((1 / 2) * B_sq + 2 * E_band) (by linarith)
      (fun x _ => by
        dsimp only [id]
        rw [toTrack25MC_eval, hC x]
        dsimp only [W_minor']
        by_cases hx : x ∈ S_good
        · rw [ite_eq_left hx]; exact hgood_pt x hx
        · rw [ite_eq_right hx]
          have h2 := neg_abs_le (Track33.z2SignR (Track25.boolToZ2 (msbTarget x)) * W_agree x)
          rw [abs_mul, Track33.abs_z2SignR, one_mul] at h2
          exact h2)
      hagree_ub
      (fun K => by
        dsimp only [id]
        set indV : (Fin m → Bool) → ℝ := fun x =>
          ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x)
        have hind01 : ∀ x, 0 ≤ indV x ∧ indV x ≤ 1 := fun x => by
          dsimp only [indV]
          rw [Track33.linearSubspace_indicator]; split_ifs <;> norm_num
        have hdiff_sum : ∑ x : Fin m → Bool, indV x * (W_minor x - W_minor' x) ≤ 2 * E_band := by
          have hpart : (∑ x : Fin m → Bool, indV x * (W_minor x - W_minor' x)) =
              ∑ x ∈ Finset.univ \ S_good, indV x * (W_minor x + |W_agree x|) := by
            rw [← Finset.sum_sdiff (Finset.subset_univ S_good)]
            have hzero : ∑ x ∈ S_good, indV x * (W_minor x - W_minor' x) = 0 :=
              Finset.sum_eq_zero fun x hx => by simp [W_minor', hx]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun x hx => by
              have hnot : x ∉ S_good := (Finset.mem_sdiff.mp hx).2
              simp [W_minor', hnot, sub_neg_eq_add]
          rw [hpart]
          calc ∑ x ∈ Finset.univ \ S_good, indV x * (W_minor x + |W_agree x|)
              ≤ ∑ x ∈ Finset.univ \ S_good, (|W_minor x| + |W_agree x|) := by
                refine Finset.sum_le_sum fun x _ => ?_
                have hmnn : 0 ≤ W_minor x := sq_nonneg _
                have hnn : 0 ≤ W_minor x + |W_agree x| := add_nonneg hmnn (abs_nonneg _)
                have hle1 : indV x * (W_minor x + |W_agree x|) ≤ 1 * (W_minor x + |W_agree x|) :=
                  mul_le_mul_of_nonneg_right (hind01 x).2 hnn
                rw [one_mul] at hle1
                rwa [abs_of_nonneg hmnn]
            _ = (∑ x ∈ Finset.univ \ S_good, |W_minor x|) + ∑ x ∈ Finset.univ \ S_good, |W_agree x| :=
                Finset.sum_add_distrib
            _ ≤ E_band + E_band := add_le_add hband_min hband_err
            _ = 2 * E_band := by ring
        have hK := hminor_K K
        dsimp only at hK
        have hrew : (∑ x : Fin m → Bool, indV x * W_minor x) -
            (∑ x : Fin m → Bool, indV x * W_minor' x) =
            ∑ x : Fin m → Bool, indV x * (W_minor x - W_minor' x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        dsimp only [indV] at hdiff_sum hrew
        linarith)
    rw [toTrack25MC_mcSize] at hmc
    linarith
  · intro s hmaj
    have hbot := hminor_K ⊥
    have hbot_eq : ∀ x : Fin m → Bool,
        ((Fintype.card (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)) : ℕ) : ℝ)⁻¹ *
          ∑ w : (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)),
            Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x) = 1 := fun x => by
      rw [Track33.linearSubspace_indicator]
      rw [ite_eq_left]; intro w hw
      simp only [Submodule.mem_bot] at hw; rw [hw]
      have hzero : Track33.vecToBool (0 : Fin m → ZMod 2) = fun _ => false := by
        funext i; simp [Track33.vecToBool, Track25.z2ToBool]
      rw [hzero, Track33.bitInner_zero_left]
    simp only [finrank_bot, pow_zero, div_one, hbot_eq, one_mul] at hbot
    exact maj_poly1_lower_of_weighted_minorant Finset.univ S_good (Finset.subset_univ _) id
      (fun x => Track33.z2SignR (Track25.boolToZ2 (msbTarget x))) W_agree W_minor
      (1 / 2) B_sq ((1 / 2) * B_sq) E_band
      (fun x _ => Or.inl (by unfold Track33.z2SignR; split_ifs <;> simp))
      (fun x _ => sq_nonneg _)
      hgood_pt hagree_ub hbot hband_min hband_err hmaj

/-! ### 6.2 Universal Paired-Sine Master Theorem (Powers BOTH `QR_p` Square Root & Forward `lift_x`!) -/

/-- **Universal Paired-Sine Master Theorem (`MC` & Promise-Only `MAJ ∘ XOR`):**
Applies simultaneously to BOTH:
- Unary `QR_p` modular square root (`S_idx = {t : (t²).val < 2^m}`, `proj t = bitEncode m (t²).val`,
  `val t = t`, `B_nondc = B_dc = B_sq` → ratio `7 B_sq`), AND
- Forward elliptic point decompression `lift_x` (`S_idx = {xy ∈ E_aff : x < 2^m}`,
  `proj xy = bitEncode m xy.1.val`, `val xy = xy.2`, `B_nondc = 4 B_sq`, `B_dc = 3 B_sq + 2√p`
  → ratio `27 B_sq + 2√p`)!
Both the `MC` bound and the `MAJ ∘ XOR` bound are genuinely promise-only: off the `promise` domain,
the masked real target equals `0 : ℝ`, imposing zero constraint on the `MAJ ∘ XOR` circuit. -/
theorem paired_sine_master_mc_and_maj
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {ι : Type*} [DecidableEq ι]
    (S_idx : Finset ι) (proj : ι → (Fin m → Bool)) (coord : ι → ZMod p)
    {B_nondc B_dc E_band : ℝ} (hBn_nn : 0 ≤ B_nondc) (hBd_nn : 0 ≤ B_dc) (hEb_nn : 0 ≤ E_band)
    (hnondc : ∀ (u : Fin m → Bool) (η : ZMod p), η ≠ 0 →
      ‖∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
        (ZMod.stdAddChar (η * coord i) : ℂ)‖ ≤ B_nondc)
    (hdc : ∀ u : Fin m → Bool,
      ‖(∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤ B_dc)
    (target : (Fin m → Bool) → Bool)
    (promise : (Fin m → Bool) → Prop) [∀ x, Decidable (promise x)]
    (hprom : ∀ i ∈ S_idx, coord i ≠ 0 → promise (proj i))
    (S_good : Finset ι) (hsub : S_good ⊆ S_idx)
    (hgood_eq : ∀ i ∈ S_good, coord i ≠ 0 →
      target (proj i) = decide (p < 2 * (evenTwin (coord i)).val))
    (hband_err : ∑ i ∈ S_idx \ S_good, |pairedSineAgree p (coord i)| ≤ E_band)
    (hband_min : ∑ i ∈ S_idx \ S_good, |pairedSineMinor p (coord i)| ≤ E_band) :
    (∀ C : MCCircuit m 1, (∀ i ∈ S_idx, coord i ≠ 0 → C.eval (proj i) ⟨0, Nat.zero_lt_one⟩ = target (proj i)) →
      (2 ^ m : ℝ) ≤ (2 ^ C.mcSize : ℝ) * (6 * B_nondc + B_dc + 8 * E_band)) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => if promise x then Track33.z2SignR (Track25.boolToZ2 (target x)) else 0) →
      (1 / 4 : ℝ) * (2 ^ m : ℝ) - ((1 / 4 : ℝ) * B_dc + (1 / 2 : ℝ) * B_nondc) - E_band ≤
        (s : ℝ) * (B_nondc + E_band)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  obtain ⟨hf1, hf2, hf3, hf4, h1ne, hm1ne, h2ne, hm2ne, h3ne, hm3ne⟩ := paired_sine_freqs_ne_zero hp5
  let W_agree : ι → ℝ := fun i => pairedSineAgree p (coord i)
  let W_minor : ι → ℝ := fun i => pairedSineMinor p (coord i)
  have hgood_pt : ∀ i ∈ S_good,
      W_minor i ≤ Track33.z2SignR (Track25.boolToZ2 (target (proj i))) * W_agree i := fun i hi => by
    by_cases h0 : coord i = 0
    · simp [W_minor, W_agree, h0, pairedSineAgree_zero, pairedSineMinor_zero]
    · rw [hgood_eq i hi h0]
      exact (paired_sine_minorant hp5 hodd (coord i)).2.1 h0
  have hagree_ub : ∀ u : Fin m → Bool,
      |∑ i ∈ S_idx, Track33.z2SignR (Track33.bitInner u (proj i)) * W_agree i| ≤ B_nondc := by
    intro u
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    have hexp : (∑ i ∈ S_idx, ((Track33.z2SignR (Track33.bitInner u (proj i)) * W_agree i : ℝ) : ℂ)) =
        (1 / 4 : ℂ) * (∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
          (ZMod.stdAddChar ((Track33.halfFreq p + 1) * coord i) : ℂ)) +
        (-(1 / 4 : ℂ)) * (∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
          (ZMod.stdAddChar ((Track33.halfFreq p - 1) * coord i) : ℂ)) +
        (-(1 / 4 : ℂ)) * (∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
          (ZMod.stdAddChar ((-(Track33.halfFreq p) + 1) * coord i) : ℂ)) +
        (1 / 4 : ℂ) * (∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
          (ZMod.stdAddChar ((-(Track33.halfFreq p) - 1) * coord i) : ℂ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_mul]; dsimp only [W_agree]
      rw [(paired_sine_minorant hp5 hodd (coord i)).2.2.1]; ring
    rw [hexp]
    have hnorm4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    have hnormN4 : ‖(-(1 / 4 : ℂ))‖ = 1 / 4 := by norm_num
    have hb1 := hnondc u _ hf1
    have hb2 := hnondc u _ hf2
    have hb3 := hnondc u _ hf3
    have hb4 := hnondc u _ hf4
    have hle1 : ‖(1 / 4 : ℂ) * ∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
        (ZMod.stdAddChar ((Track33.halfFreq p + 1) * coord i) : ℂ)‖ ≤ (1 / 4 : ℝ) * B_nondc := by
      rw [norm_mul, hnorm4]; exact mul_le_mul_of_nonneg_left hb1 (by norm_num)
    have hle2 : ‖(-(1 / 4 : ℂ)) * ∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
        (ZMod.stdAddChar ((Track33.halfFreq p - 1) * coord i) : ℂ)‖ ≤ (1 / 4 : ℝ) * B_nondc := by
      rw [norm_mul, hnormN4]; exact mul_le_mul_of_nonneg_left hb2 (by norm_num)
    have hle3 : ‖(-(1 / 4 : ℂ)) * ∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
        (ZMod.stdAddChar ((-(Track33.halfFreq p) + 1) * coord i) : ℂ)‖ ≤ (1 / 4 : ℝ) * B_nondc := by
      rw [norm_mul, hnormN4]; exact mul_le_mul_of_nonneg_left hb3 (by norm_num)
    have hle4 : ‖(1 / 4 : ℂ) * ∑ i ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj i)) : ℂ) *
        (ZMod.stdAddChar ((-(Track33.halfFreq p) - 1) * coord i) : ℂ)‖ ≤ (1 / 4 : ℝ) * B_nondc := by
      rw [norm_mul, hnorm4]; exact mul_le_mul_of_nonneg_left hb4 (by norm_num)
    have h12 := (norm_add_le _ _).trans (add_le_add hle1 hle2)
    have h123 := (norm_add_le _ _).trans (add_le_add h12 hle3)
    have h1234 := (norm_add_le _ _).trans (add_le_add h123 hle4)
    linarith
  have hminor_K : ∀ (K : Submodule (ZMod 2) (Fin m → ZMod 2)),
      let indV : (Fin m → Bool) → ℝ := fun x =>
        ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x)
      (1 / 4 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) -
          ((1 / 4 : ℝ) * B_dc + (1 / 2 : ℝ) * B_nondc) ≤
        ∑ i ∈ S_idx, indV (proj i) * W_minor i := by
    intro K indV
    have hdc_lb := subspace_avg_dc_lb S_idx proj K hdc
    have hdiff : ((∑ i ∈ S_idx, indV (proj i) * W_minor i -
          (1 / 4 : ℝ) * (∑ i ∈ S_idx, indV (proj i)) : ℝ) : ℂ) =
        (-(1 / 16 : ℂ)) * (∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((1 : ZMod p) * coord i) : ℂ)) +
        (-(1 / 16 : ℂ)) * (∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((-(1 : ZMod p)) * coord i) : ℂ)) +
        (-(1 / 8 : ℂ)) * (∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((2 : ZMod p) * coord i) : ℂ)) +
        (-(1 / 8 : ℂ)) * (∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((-(2 : ZMod p)) * coord i) : ℂ)) +
        (1 / 16 : ℂ) * (∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((3 : ZMod p) * coord i) : ℂ)) +
        (1 / 16 : ℂ) * (∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((-(3 : ZMod p)) * coord i) : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_mul (indV (proj i)), Complex.ofReal_mul (1 / 4 : ℝ)]
      dsimp only [W_minor]
      rw [(paired_sine_minorant hp5 hodd (coord i)).2.2.2,
        show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num]
      ring
    have herr : |∑ i ∈ S_idx, indV (proj i) * W_minor i -
        (1 / 4 : ℝ) * (∑ i ∈ S_idx, indV (proj i))| ≤ (1 / 2 : ℝ) * B_nondc := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff]
      have h1 := subspace_avg_norm_le S_idx proj K (fun i => (ZMod.stdAddChar ((1 : ZMod p) * coord i) : ℂ))
        (fun u => hnondc u _ h1ne)
      have h2 := subspace_avg_norm_le S_idx proj K (fun i => (ZMod.stdAddChar ((-(1 : ZMod p)) * coord i) : ℂ))
        (fun u => hnondc u _ hm1ne)
      have h3 := subspace_avg_norm_le S_idx proj K (fun i => (ZMod.stdAddChar ((2 : ZMod p) * coord i) : ℂ))
        (fun u => hnondc u _ h2ne)
      have h4 := subspace_avg_norm_le S_idx proj K (fun i => (ZMod.stdAddChar ((-(2 : ZMod p)) * coord i) : ℂ))
        (fun u => hnondc u _ hm2ne)
      have h5 := subspace_avg_norm_le S_idx proj K (fun i => (ZMod.stdAddChar ((3 : ZMod p) * coord i) : ℂ))
        (fun u => hnondc u _ h3ne)
      have h6 := subspace_avg_norm_le S_idx proj K (fun i => (ZMod.stdAddChar ((-(3 : ZMod p)) * coord i) : ℂ))
        (fun u => hnondc u _ hm3ne)
      have hn16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
      have hnN16 : ‖(-(1 / 16 : ℂ))‖ = 1 / 16 := by norm_num
      have hnN8 : ‖(-(1 / 8 : ℂ))‖ = 1 / 8 := by norm_num
      have hle1 : ‖(-(1 / 16 : ℂ)) * ∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((1 : ZMod p) * coord i) : ℂ)‖ ≤ (1 / 16 : ℝ) * B_nondc := by
        rw [norm_mul, hnN16]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      have hle2 : ‖(-(1 / 16 : ℂ)) * ∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((-(1 : ZMod p)) * coord i) : ℂ)‖ ≤ (1 / 16 : ℝ) * B_nondc := by
        rw [norm_mul, hnN16]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hle3 : ‖(-(1 / 8 : ℂ)) * ∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((2 : ZMod p) * coord i) : ℂ)‖ ≤ (1 / 8 : ℝ) * B_nondc := by
        rw [norm_mul, hnN8]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
      have hle4 : ‖(-(1 / 8 : ℂ)) * ∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((-(2 : ZMod p)) * coord i) : ℂ)‖ ≤ (1 / 8 : ℝ) * B_nondc := by
        rw [norm_mul, hnN8]; exact mul_le_mul_of_nonneg_left h4 (by norm_num)
      have hle5 : ‖(1 / 16 : ℂ) * ∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((3 : ZMod p) * coord i) : ℂ)‖ ≤ (1 / 16 : ℝ) * B_nondc := by
        rw [norm_mul, hn16]; exact mul_le_mul_of_nonneg_left h5 (by norm_num)
      have hle6 : ‖(1 / 16 : ℂ) * ∑ i ∈ S_idx, (indV (proj i) : ℂ) * (ZMod.stdAddChar ((-(3 : ZMod p)) * coord i) : ℂ)‖ ≤ (1 / 16 : ℝ) * B_nondc := by
        rw [norm_mul, hn16]; exact mul_le_mul_of_nonneg_left h6 (by norm_num)
      have hs2 := (norm_add_le _ _).trans (add_le_add hle1 hle2)
      have hs3 := (norm_add_le _ _).trans (add_le_add hs2 hle3)
      have hs4 := (norm_add_le _ _).trans (add_le_add hs3 hle4)
      have hs5 := (norm_add_le _ _).trans (add_le_add hs4 hle5)
      have hs6 := (norm_add_le _ _).trans (add_le_add hs5 hle6)
      linarith
    have hneg := (neg_le_abs _).trans herr
    have hdiv : (1 / 4 : ℝ) * (2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ) =
        (1 / 4 : ℝ) * ((2 ^ m : ℝ) / (2 ^ (Module.finrank (ZMod 2) K) : ℝ)) := by ring
    linarith
  constructor
  · intro C hC
    let W_minor' : ι → ℝ := fun i => if i ∈ S_good then W_minor i else -|W_agree i|
    have hmc := Track33.mc_lower_of_weighted_minorant S_idx proj (toTrack25MC C)
      W_agree W_minor' (1 / 4) B_nondc ((1 / 4) * B_dc + (1 / 2) * B_nondc + 2 * E_band) (by linarith)
      (fun i hi => by
        rw [toTrack25MC_eval]
        dsimp only [W_minor']
        by_cases h0 : coord i = 0
        · split_ifs <;> simp [W_minor, W_agree, h0, pairedSineAgree_zero, pairedSineMinor_zero]
        · rw [hC i hi h0]
          by_cases hg : i ∈ S_good
          · rw [ite_eq_left hg]; exact hgood_pt i hg
          · rw [ite_eq_right hg]
            have h2 := neg_abs_le (Track33.z2SignR (Track25.boolToZ2 (target (proj i))) * W_agree i)
            rw [abs_mul, Track33.abs_z2SignR, one_mul] at h2
            exact h2)
      hagree_ub
      (fun K => by
        dsimp only [id]
        set indV : (Fin m → Bool) → ℝ := fun x =>
          ((Fintype.card K : ℕ) : ℝ)⁻¹ * ∑ w : K, Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x)
        have hind01 : ∀ x, 0 ≤ indV x ∧ indV x ≤ 1 := fun x => by
          dsimp only [indV]
          rw [Track33.linearSubspace_indicator]; split_ifs <;> norm_num
        have hdiff_sum : ∑ i ∈ S_idx, indV (proj i) * (W_minor i - W_minor' i) ≤ 2 * E_band := by
          have hpart : (∑ i ∈ S_idx, indV (proj i) * (W_minor i - W_minor' i)) =
              ∑ i ∈ S_idx \ S_good, indV (proj i) * (W_minor i + |W_agree i|) := by
            rw [← Finset.sum_sdiff hsub]
            have hzero : ∑ i ∈ S_good, indV (proj i) * (W_minor i - W_minor' i) = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [W_minor', hi]
            rw [hzero, add_zero]
            refine Finset.sum_congr rfl fun i hi => by
              have hnot : i ∉ S_good := (Finset.mem_sdiff.mp hi).2
              simp [W_minor', hnot, sub_neg_eq_add]
          rw [hpart]
          calc ∑ i ∈ S_idx \ S_good, indV (proj i) * (W_minor i + |W_agree i|)
              ≤ ∑ i ∈ S_idx \ S_good, (|W_minor i| + |W_agree i|) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hmnn : 0 ≤ W_minor i := (paired_sine_minorant hp5 hodd (coord i)).1
                have hnn : 0 ≤ W_minor i + |W_agree i| := add_nonneg hmnn (abs_nonneg _)
                have hle1 : indV (proj i) * (W_minor i + |W_agree i|) ≤ 1 * (W_minor i + |W_agree i|) :=
                  mul_le_mul_of_nonneg_right (hind01 (proj i)).2 hnn
                rw [one_mul] at hle1
                rwa [abs_of_nonneg hmnn]
            _ = (∑ i ∈ S_idx \ S_good, |W_minor i|) + ∑ i ∈ S_idx \ S_good, |W_agree i| :=
                Finset.sum_add_distrib
            _ ≤ E_band + E_band := add_le_add hband_min hband_err
            _ = 2 * E_band := by ring
        have hK := hminor_K K
        dsimp only at hK
        have hrew : (∑ i ∈ S_idx, indV (proj i) * W_minor i) -
            (∑ i ∈ S_idx, indV (proj i) * W_minor' i) =
            ∑ i ∈ S_idx, indV (proj i) * (W_minor i - W_minor' i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith)
    rw [toTrack25MC_mcSize] at hmc
    linarith
  · intro s hmaj
    have hbot := hminor_K ⊥
    have hbot_eq : ∀ x : Fin m → Bool,
        ((Fintype.card (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)) : ℕ) : ℝ)⁻¹ *
          ∑ w : (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)),
            Track33.z2SignR (Track33.bitInner (Track33.vecToBool w.1) x) = 1 := fun x => by
      rw [Track33.linearSubspace_indicator]
      rw [ite_eq_left]; intro w hw
      simp only [Submodule.mem_bot] at hw; rw [hw]
      have hzero : Track33.vecToBool (0 : Fin m → ZMod 2) = fun _ => false := by
        funext i; simp [Track33.vecToBool, Track25.z2ToBool]
      rw [hzero, Track33.bitInner_zero_left]
    simp only [finrank_bot, pow_zero, div_one, hbot_eq, one_mul] at hbot
    exact maj_poly1_lower_of_weighted_minorant S_idx S_good hsub proj
      (fun x => if promise x then Track33.z2SignR (Track25.boolToZ2 (target x)) else 0) W_agree W_minor
      (1 / 4) B_nondc ((1 / 4) * B_dc + (1 / 2) * B_nondc) E_band
      (fun i hi => by
        by_cases h0 : coord i = 0
        · exact Or.inr ⟨by simp [W_minor, h0, pairedSineMinor_zero],
            by simp [W_agree, h0, pairedSineAgree_zero]⟩
        · left
          rw [ite_eq_left (hprom i (hsub hi) h0)]
          unfold Track33.z2SignR; split_ifs <;> simp)
      (fun i _ => (paired_sine_minorant hp5 hodd (coord i)).1)
      (fun i hi => by
        by_cases h0 : coord i = 0
        · simp [W_minor, W_agree, h0, pairedSineAgree_zero, pairedSineMinor_zero]
        · rw [ite_eq_left (hprom i (hsub hi) h0)]
          exact hgood_pt i hi)
      hagree_ub hbot hband_min hband_err hmaj

/-! ### 6.3 Helper Converting `2^m ≤ 2^{mcSize} * C * 2^E` to `Nat` Lower Bound `mcSize ≥ k` -/

lemma mcSize_ge_of_pow_le {m E k mcSize : ℕ} {C : ℝ}
    (hk : k + E ≤ m) (hC : C < (2 : ℝ) ^ (m - E - (k - 1)))
    (hk1 : 1 ≤ k)
    (hle : (2 ^ m : ℝ) ≤ (2 ^ mcSize : ℝ) * (C * (2 : ℝ) ^ E)) :
    k ≤ mcSize := by
  by_contra hlt
  have hle_mc : mcSize ≤ k - 1 := by omega
  have hpow : (2 : ℝ) ^ mcSize ≤ (2 : ℝ) ^ (k - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_mc
  have hmul : (2 : ℝ) ^ mcSize * (C * (2 : ℝ) ^ E) < (2 : ℝ) ^ m := by
    calc (2 : ℝ) ^ mcSize * (C * (2 : ℝ) ^ E)
        < (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (m - E - (k - 1)) * (2 : ℝ) ^ E) := by
          have h1 : C * (2 : ℝ) ^ E < (2 : ℝ) ^ (m - E - (k - 1)) * (2 : ℝ) ^ E :=
            mul_lt_mul_of_pos_right hC (by positivity)
          have h2 : (2 : ℝ) ^ mcSize * (C * (2 : ℝ) ^ E) <
              (2 : ℝ) ^ mcSize * ((2 : ℝ) ^ (m - E - (k - 1)) * (2 : ℝ) ^ E) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
          have h3 : (2 : ℝ) ^ mcSize * ((2 : ℝ) ^ (m - E - (k - 1)) * (2 : ℝ) ^ E) ≤
              (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (m - E - (k - 1)) * (2 : ℝ) ^ E) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
          exact lt_of_lt_of_le h2 h3
      _ = (2 : ℝ) ^ ((k - 1) + (m - E - (k - 1)) + E) := by rw [← mul_assoc, ← pow_add, ← pow_add]
      _ = (2 : ℝ) ^ m := by congr 1; omega
  linarith

lemma maj_ge_of_linear_ineq {m E s lb : ℕ} {DC Ca Cm : ℝ}
    (hEm : E ≤ m) (hCa_pos : 0 < Ca)
    (hnum : ((lb - 1 : ℕ) : ℝ) * Ca < DC * (2 : ℝ) ^ (m - E) - Cm)
    (hlb1 : 1 ≤ lb)
    (hle : DC * (2 ^ m : ℝ) - Cm * (2 : ℝ) ^ E ≤ (s : ℝ) * (Ca * (2 : ℝ) ^ E)) :
    lb ≤ s := by
  by_contra hlt
  have hs_le : (s : ℝ) ≤ ((lb - 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ lb - 1 by omega)
  have h2E_pos : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
  have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - E) * (2 : ℝ) ^ E := by
    rw [← pow_add, Nat.sub_add_cancel hEm]
  rw [h2m] at hle
  have hstep : (s : ℝ) * Ca ≤ ((lb - 1 : ℕ) : ℝ) * Ca :=
    mul_le_mul_of_nonneg_right hs_le hCa_pos.le
  have hcancel : DC * (2 : ℝ) ^ (m - E) - Cm ≤ (s : ℝ) * Ca := by
    have hmul : (DC * (2 : ℝ) ^ (m - E) - Cm) * (2 : ℝ) ^ E ≤ ((s : ℝ) * Ca) * (2 : ℝ) ^ E := by
      linarith
    exact le_of_mul_le_mul_right hmul h2E_pos
  linarith

/-! ### 6.4 Concrete Target Definitions (Literal Bitcoin `secp256k1` & `NIST P-521`) -/

/-- Literal `secp256k1` unary squaring LSB (`x ↦ (x² mod secp_p) % 2`). -/
def secpQuadLSB (x : Fin 255 → Bool) : Bool :=
  decide (((Track33.bitDecode x : ZMod Secp256k1.p) ^ 2).val % 2 = 1)

/-- Literal `secp256k1` unary squaring MSB (`x ↦ bit_255(x² mod secp_p)`). -/
def secpQuadMSB (x : Fin 255 → Bool) : Bool :=
  decide (((((Track33.bitDecode x : ZMod Secp256k1.p) ^ 2).val) / 2 ^ 255) % 2 = 1)

/-- Literal `NIST P-521` unary squaring LSB (`x ↦ (x² mod p521_p) % 2`). -/
def p521QuadLSB (x : Fin 520 → Bool) : Bool :=
  decide (((Track33.bitDecode x : ZMod p521_p) ^ 2).val % 2 = 1)

/-- Literal `NIST P-521` unary squaring MSB (`x ↦ bit_520(x² mod p521_p)`). -/
def p521QuadMSB (x : Fin 520 → Bool) : Bool :=
  decide (((((Track33.bitDecode x : ZMod p521_p) ^ 2).val) / 2 ^ 520) % 2 = 1)

/-- Literal `secp256k1` multi-output unary squaring `x ↦ (x² mod secp_p)_{0..d-1}`. -/
def secpQuadLow (d : ℕ) (x : Fin 255 → Bool) (i : Fin d) : Bool :=
  decide (((((Track33.bitDecode x : ZMod Secp256k1.p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Literal `NIST P-521` multi-output unary squaring `x ↦ (x² mod p521_p)_{0..d-1}`. -/
def p521QuadLow (d : ℕ) (x : Fin 520 → Bool) (i : Fin d) : Bool :=
  decide (((((Track33.bitDecode x : ZMod p521_p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Canonical full-width 256-bit `secp256k1` unary modular squaring `x ↦ x² mod secp_p`. -/
def secpQuadFull (x : Fin 256 → Bool) (i : Fin 256) : Bool :=
  decide (((((Track33.bitDecode x : ZMod Secp256k1.p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Canonical full-width 521-bit `NIST P-521` unary modular squaring `x ↦ x² mod p521_p`. -/
def p521QuadFull (x : Fin 521 → Bool) (i : Fin 521) : Bool :=
  decide (((((Track33.bitDecode x : ZMod p521_p) ^ 2).val) / 2 ^ i.val) % 2 = 1)

/-- Canonical even square root of `y` in `ZMod p` (returns `0` if `y` is a non-residue). -/
noncomputable def canonicalEvenSqrt (p : ℕ) (y : ZMod p) : ZMod p :=
  if h : ∃ t : ZMod p, t ^ 2 = y then evenTwin (Classical.choose h) else 0

/-- Canonical small square root (`< p/2`) of `y` in `ZMod p`. -/
noncomputable def canonicalSmallSqrt (p : ℕ) (y : ZMod p) : ZMod p :=
  if h : ∃ t : ZMod p, t ^ 2 = y then smallTwin (Classical.choose h) else 0

lemma canonicalEvenSqrt_sq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t : ZMod p) :
    canonicalEvenSqrt p (t ^ 2) = evenTwin t := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hex : ∃ s : ZMod p, s ^ 2 = t ^ 2 := ⟨t, rfl⟩
  unfold canonicalEvenSqrt
  rw [dite_eq_left hex]
  have hs : (Classical.choose hex) ^ 2 = t ^ 2 := Classical.choose_spec hex
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [h]
  · rw [h, evenTwin_neg hodd]

lemma canonicalSmallSqrt_sq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t : ZMod p) :
    canonicalSmallSqrt p (t ^ 2) = smallTwin t := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hex : ∃ s : ZMod p, s ^ 2 = t ^ 2 := ⟨t, rfl⟩
  unfold canonicalSmallSqrt
  rw [dite_eq_left hex]
  have hs : (Classical.choose hex) ^ 2 = t ^ 2 := Classical.choose_spec hex
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [h]
  · rw [h, smallTwin_neg hodd]

/-- Literal `secp256k1` `QR_p` modular square root targets: MSB (`bit 255`) of `even-√y` and LSB of `small-√y`. -/
noncomputable def secpSqrtEvenMSB (y : Fin 255 → Bool) : Bool :=
  decide (((canonicalEvenSqrt Secp256k1.p (Track33.bitDecode y : ZMod Secp256k1.p)).val / 2 ^ 255) % 2 = 1)

noncomputable def secpSqrtSmallLSB (y : Fin 255 → Bool) : Bool :=
  decide ((canonicalSmallSqrt Secp256k1.p (Track33.bitDecode y : ZMod Secp256k1.p)).val % 2 = 1)

/-- Literal `NIST P-521` `QR_p` modular square root targets: MSB (`bit 520`) of `even-√y` and LSB of `small-√y`. -/
noncomputable def p521SqrtEvenMSB (y : Fin 520 → Bool) : Bool :=
  decide (((canonicalEvenSqrt p521_p (Track33.bitDecode y : ZMod p521_p)).val / 2 ^ 520) % 2 = 1)

noncomputable def p521SqrtSmallLSB (y : Fin 520 → Bool) : Bool :=
  decide ((canonicalSmallSqrt p521_p (Track33.bitDecode y : ZMod p521_p)).val % 2 = 1)

/-- Literal forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7 mod secp_p`):
MSB (`bit 255`) of the canonical even `y`-coordinate `y_even(x)` and LSB of `y_small(x)`. -/
noncomputable def secpLiftXEvenMSB (x : Fin 255 → Bool) : Bool :=
  decide (((canonicalEvenSqrt Secp256k1.p ((Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7)).val / 2 ^ 255) % 2 = 1)

noncomputable def secpLiftXSmallLSB (x : Fin 255 → Bool) : Bool :=
  decide ((canonicalSmallSqrt Secp256k1.p ((Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7)).val % 2 = 1)

/-- Literal forward `NIST P-521` point decompression (`y² = x³ - 3x + b₅₂₁ mod p521_p`):
MSB (`bit 520`) of `y_even(x)` and LSB of `y_small(x)`. -/
noncomputable def p521DecompressEvenMSB (x : Fin 520 → Bool) : Bool :=
  decide (((canonicalEvenSqrt p521_p
    ((Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
      (p521_b : ZMod p521_p))).val / 2 ^ 520) % 2 = 1)

noncomputable def p521DecompressSmallLSB (x : Fin 520 → Bool) : Bool :=
  decide ((canonicalSmallSqrt p521_p
    ((Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
      (p521_b : ZMod p521_p))).val % 2 = 1)

/-! ### 6.5 Flagship Group 1: Unary Modular Squaring `x ↦ x² mod p` Single-Bit LSB & MSB -/

/-- **[FLAGSHIP B1a — Bitcoin `secp256k1` Unary Squaring LSB (`MC ≥ 22`, `B₂ NL ≥ 22`, `MAJ ∘ XOR ≥ 3,900,000`)]:** -/
theorem secp256k1_quad_lsb_floors :
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => Track33.z2SignR (Track25.boolToZ2 (secpQuadLSB x))) → 3_900_000 ≤ s) := by
  have hgen := quad_lsb_mc_and_maj_general (p := Secp256k1.p) (m := 255)
    (by have := secp_p_basic_bounds.1; omega) secp_p_basic_bounds.2.1
    secp_p_walsh_L1_2term_le secp_sqrt_mul_L1_2term_le (by positivity)
  have hmc : ∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ C.mcSize := by
    intro C hC
    have hle := hgen.1 C hC
    refine mcSize_ge_of_pow_le (m := 255) (E := 231) (k := 22) (C := 3 * (21503 / 10000 : ℝ))
      (by omega) (by norm_num) (by omega) ?_
    linarith
  refine ⟨hmc, fun B hB => ?_, fun s hs => ?_⟩
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmc (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)
  · have hle := hgen.2 s hs
    exact maj_ge_of_linear_ineq (m := 255) (E := 231) (lb := 3_900_000)
      (DC := 1 / 2) (Ca := 21503 / 10000) (Cm := (1 / 2) * (21503 / 10000))
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith)

private def isSecpBand (y : ZMod Secp256k1.p) : Prop :=
  Secp256k1.p < 2 * y.val ∧ y.val < 2 ^ 255

private lemma isSecpBand_iff (y : ZMod Secp256k1.p) :
    isSecpBand y ↔ (Secp256k1.p < 2 * y.val ∧ y.val < 2 ^ 255) := Iff.rfl

attribute [irreducible] isSecpBand

/-- **[FLAGSHIP B1b — Bitcoin `secp256k1` Unary Squaring Literal MSB `bit_255` (`MC ≥ 22`, `B₂ NL ≥ 22`, `MAJ ∘ XOR ≥ 3,900,000`)]:** -/
theorem secp256k1_quad_msb_floors :
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => Track33.z2SignR (Track25.boolToZ2 (secpQuadMSB x))) → 3_900_000 ≤ s) := by
  let S_good : Finset (Fin 255 → Bool) :=
    goodSubFinset Finset.univ fun x => ¬ isSecpBand ((Track33.bitDecode x : ZMod Secp256k1.p) ^ 2)
  have hband : ∑ x ∈ Finset.univ \ S_good,
      |Real.sin (2 * Real.pi * (((Track33.bitDecode x : ZMod Secp256k1.p) ^ 2).val : ℝ) /
        (Secp256k1.p : ℝ))| ≤ (2 : ℝ) ^ 35 := by
    refine (sum_sdiff_good_univ_le_card _ _ ((2 : ℝ) ^ 220)⁻¹ (by positivity) fun x hnot => ?_).trans_eq ?_
    · have hmem : isSecpBand ((Track33.bitDecode x : ZMod Secp256k1.p) ^ 2) := by
        by_contra h; exact hnot h
      rw [isSecpBand_iff] at hmem
      exact secp_bit255_band_sin_le hmem.1 hmem.2
    · rw [Fintype.card_pi]
      simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [show (2 : ℝ) ^ 255 = (2 : ℝ) ^ 35 * (2 : ℝ) ^ 220 by rw [← pow_add]]
      field_simp
  have hgen := quad_msb_mc_and_maj_general (p := Secp256k1.p) (m := 255)
    (by have := secp_p_basic_bounds.1; omega) secp_p_basic_bounds.2.1
    secp_p_walsh_L1_2term_le secp_sqrt_mul_L1_2term_le (by positivity) (by positivity)
    secpQuadMSB S_good
    (fun x hx => by
      dsimp only [secpQuadMSB]
      have hnot := (mem_goodSubFinset.mp hx).2
      rw [isSecpBand_iff] at hnot
      exact decide_eq_decide.mpr (secp_bit255_iff_of_not_band _ hnot))
    hband
  have h235 : (2 : ℝ) ^ 35 ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 231 := by
    have hpow : (2 : ℝ) ^ 231 = (2 : ℝ) ^ 196 * (2 : ℝ) ^ 35 := by rw [← pow_add]
    rw [hpow]
    have h196 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 196 := by
      have h20 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
      exact h20.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 35 by positivity]
  have hmc : ∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ C.mcSize := by
    intro C hC
    have hle := hgen.1 C hC
    refine mcSize_ge_of_pow_le (m := 255) (E := 231) (k := 22)
      (C := 3 * (21503 / 10000 : ℝ) + 4 / 1000000) (by omega) (by norm_num) (by omega) ?_
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ C.mcSize := by positivity
    nlinarith
  refine ⟨hmc, fun B hB => ?_, fun s hs => ?_⟩
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmc (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)
  · have hle := hgen.2 s hs
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    refine maj_ge_of_linear_ineq (m := 255) (E := 231) (lb := 3_900_000)
      (DC := 1 / 2) (Ca := 21503 / 10000 + 1 / 1000000)
      (Cm := (1 / 2) * (21503 / 10000) + 1 / 1000000)
      (by omega) (by norm_num) (by norm_num) (by omega) ?_
    nlinarith

/-- **[FLAGSHIP B1c — `NIST P-521` Unary Squaring LSB (`MC ≥ 47`, `B₂ NL ≥ 47`, `MAJ ∘ XOR ≥ 180,000,000,000,000`)]:** -/
theorem p521_quad_lsb_floors :
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => Track33.z2SignR (Track25.boolToZ2 (p521QuadLSB x))) → 180_000_000_000_000 ≤ s) := by
  have hgen := quad_lsb_mc_and_maj_general (p := p521_p) (m := 520)
    (by have := p521_p_basic_bounds.1; omega) p521_p_basic_bounds.2.1
    p521_p_walsh_L1_2term_le p521_sqrt_mul_L1_2term_le (by positivity)
  have hmc : ∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ C.mcSize := by
    intro C hC
    have hle := hgen.1 C hC
    refine mcSize_ge_of_pow_le (m := 520) (E := 470) (k := 47) (C := 3 * (6127 / 2000 : ℝ))
      (by omega) (by norm_num) (by omega) (by linarith)
  refine ⟨hmc, fun B hB => ?_, fun s hs => ?_⟩
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmc (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)
  · have hle := hgen.2 s hs
    exact maj_ge_of_linear_ineq (m := 520) (E := 470) (lb := 180_000_000_000_000)
      (DC := 1 / 2) (Ca := 6127 / 2000) (Cm := (1 / 2) * (6127 / 2000))
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith)

/-- **[FLAGSHIP B1d — `NIST P-521` Unary Squaring Literal MSB `bit_520` (`MC ≥ 47`, `B₂ NL ≥ 47`, `MAJ ∘ XOR ≥ 180,000,000,000,000`)]:** -/
theorem p521_quad_msb_floors :
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => Track33.z2SignR (Track25.boolToZ2 (p521QuadMSB x))) → 180_000_000_000_000 ≤ s) := by
  have hgen := quad_msb_mc_and_maj_general (p := p521_p) (m := 520)
    (by have := p521_p_basic_bounds.1; omega) p521_p_basic_bounds.2.1
    p521_p_walsh_L1_2term_le p521_sqrt_mul_L1_2term_le (by positivity) (le_refl 0)
    p521QuadMSB Finset.univ
    (fun x _ => by dsimp only [p521QuadMSB]; exact decide_eq_decide.mpr (p521_bit520_iff_two_mul_gt _))
    (sum_sdiff_self_eq_zero _ _).le
  have hmc : ∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ C.mcSize := by
    intro C hC
    have hle := hgen.1 C hC
    refine mcSize_ge_of_pow_le (m := 520) (E := 470) (k := 47) (C := 3 * (6127 / 2000 : ℝ))
      (by omega) (by norm_num) (by omega) (by linarith)
  refine ⟨hmc, fun B hB => ?_, fun s hs => ?_⟩
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmc (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)
  · have hle := hgen.2 s hs
    exact maj_ge_of_linear_ineq (m := 520) (E := 470) (lb := 180_000_000_000_000)
      (DC := 1 / 2) (Ca := 6127 / 2000) (Cm := (1 / 2) * (6127 / 2000))
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith)

/-! ### 6.6 Flagship Group 2: Multi-Output & Canonical Full-Width Unary Squaring (`MC ≥ 32 / 95`) -/

lemma pow_53_40_16_le_t38 : (53 / 40 : ℝ) ^ 16 ≤ (141018 / 100000 : ℝ) * (2 : ℝ) ^ 6 := by
  norm_num

lemma log_two_pow_le_t38 (k : ℕ) :
    (2 / Real.pi) * Real.log ((2 ^ k : ℕ) : ℝ) + 2 ≤
      (2 : ℝ) * (100 / 314 : ℝ) * (k : ℝ) * (69315 / 100000 : ℝ) + 2 := by
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog]
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hinv : (Real.pi)⁻¹ ≤ 100 / 314 := by
    rw [show (100 / 314 : ℝ) = (314 / 100 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hpi.le
  have hln2 : Real.log 2 ≤ 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have h2pi : 2 / Real.pi ≤ 2 * (100 / 314 : ℝ) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hnn : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))
  have h1 : (2 / Real.pi) * ((k : ℝ) * Real.log 2) ≤ (2 * (100 / 314 : ℝ)) * ((k : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_right h2pi hnn
  have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (69315 / 100000 : ℝ) :=
    mul_le_mul_of_nonneg_left hln2 (Nat.cast_nonneg k)
  nlinarith

lemma bitDecode_snoc_false {m : ℕ} (x : Fin m → Bool) :
    Track33.bitDecode (Fin.snoc (α := fun _ => Bool) x false) = Track33.bitDecode x := by
  unfold Track33.bitDecode
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.snoc_castSucc]; rfl

/-- **[FLAGSHIP B2a — Bitcoin `secp256k1` 32-Bit Low & Full-Width Canonical Unary Squaring (`MC, B₂ NL ≥ 32`)]:**
Every unrestricted arbitrary-depth `MCCircuit` or `B2Circuit` computing the 32 low bits of
`x² mod secp_p` on `Fin 255 → Bool`, OR computing full-width `x ↦ x² mod secp_p` on all canonical
inputs `0 ≤ x < Secp256k1.p`, requires **`≥ 32`** nonlinear gates (`MC, B₂ NL ≥ 32`)! -/
theorem secp256k1_quad_low32_and_full_mc_ge_32 :
    (∀ C : MCCircuit 255 32, C.computes (secpQuadLow 32) → 32 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 32, B.computes (secpQuadLow 32) → 32 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit 256 256,
      (∀ x : Fin 256 → Bool, Track33.bitDecode x < Secp256k1.p → C.eval x = secpQuadFull x) →
      32 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 256 256,
      (∀ x : Fin 256 → Bool, Track33.bitDecode x < Secp256k1.p → B.eval x = secpQuadFull x) →
      32 ≤ B.nonlinearGateCount) := by
  have hindep : ∀ c : Fin 32 → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (secpQuadLow 32 x i)) ∈ Track25.affSubspace 255 →
      c = 0 := by
    refine indep_mod_aff_of_walsh_lt (secpQuadLow 32) fun c hc w_aff hw_aff => ?_
    set Q : ℕ := 2 ^ 224 - 1
    have hQ_eq : Q * 2 ^ 32 = Secp256k1.p + 977 := by decide
    have hQ_le : Q * 2 ^ 32 ≤ 2 ^ 256 := by decide
    have hK := K_full_le_of_gap secp_p_basic_bounds.2.2.1 secp_p_basic_bounds.2.2.2.1
    have hlog := log_two_pow_le_t38 225
    simp only [Nat.cast_ofNat] at hlog
    have hpow32 : (53 / 40 : ℝ) ^ 32 ≤ (141018 / 100000 : ℝ) ^ 2 * (2 : ℝ) ^ 12 := by
      rw [show (53 / 40 : ℝ) ^ 32 = ((53 / 40 : ℝ) ^ 16) ^ 2 by rw [← pow_mul]]
      calc ((53 / 40 : ℝ) ^ 16) ^ 2
          ≤ ((141018 / 100000 : ℝ) * (2 : ℝ) ^ 6) ^ 2 :=
            pow_le_pow_left₀ (by positivity) pow_53_40_16_le_t38 2
        _ = (141018 / 100000 : ℝ) ^ 2 * (2 : ℝ) ^ 12 := by rw [mul_pow, ← pow_mul]
    set gL1 : ℝ := (3000005 / 1000000 : ℝ) *
      ((9 / 7 : ℝ) * ((141018 / 100000 : ℝ) ^ 2 * (2 : ℝ) ^ 12) *
        ((2 : ℝ) * (100 / 314 : ℝ) * (225 : ℝ) * (69315 / 100000 : ℝ) + 2))
    have hgL1 : (3 + 4 * (1 - (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 32 *
          ((2 / Real.pi) * Real.log ((2 ^ (255 + 2 - 32) : ℕ) : ℝ) + 2)) ≤ gL1 := by
      change (3 + 4 * (1 - (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 32 *
          ((2 / Real.pi) * Real.log ((2 ^ 225 : ℕ) : ℝ) + 2)) ≤ gL1
      dsimp only [gL1]; gcongr
    have hw := quad_low_d_block_walsh_le (p := Secp256k1.p) (m := 255) (d := 32) (Q := Q)
      (by have := secp_p_basic_bounds.1; omega) (by omega)
      secp_p_basic_bounds.2.1 secp_p_basic_bounds.2.2.1 (by omega) hQ_le
      (by unfold secpL1_2term; positivity) secp_p_walsh_L1_2term_le hgL1 c hc w_aff hw_aff
    have hgap : Q * 2 ^ 32 - Secp256k1.p = 977 := by omega
    rw [hgap] at hw
    have hsqrt := secp_sqrt_mul_L1_2term_le
    have hnum : (977 : ℝ) + (21503 / 10000 : ℝ) * (gL1 + 977) < (2 : ℝ) ^ 24 := by
      dsimp only [gL1]; norm_num
    have hgL1_nn : 0 ≤ gL1 + 977 := by dsimp only [gL1]; positivity
    have h977 : (977 : ℝ) ≤ 977 * (2 : ℝ) ^ 231 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 231 := one_le_pow₀ (by norm_num)
      linarith
    have h255 : ((2 ^ 255 : ℕ) : ℝ) = (2 : ℝ) ^ 24 * (2 : ℝ) ^ 231 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    rw [h255]
    calc _ ≤ (977 : ℝ) + Real.sqrt (Secp256k1.p : ℝ) * secpL1_2term * (gL1 + 977) := hw
      _ ≤ 977 * (2 : ℝ) ^ 231 + ((21503 / 10000 : ℝ) * (2 : ℝ) ^ 231) * (gL1 + 977) := by
          gcongr
      _ = ((977 : ℝ) + (21503 / 10000 : ℝ) * (gL1 + 977)) * (2 : ℝ) ^ 231 := by ring
      _ < (2 : ℝ) ^ 24 * (2 : ℝ) ^ 231 := mul_lt_mul_of_pos_right hnum (by positivity)
  have hmc32 : ∀ C : MCCircuit 255 32, C.computes (secpQuadLow 32) → 32 ≤ C.mcSize :=
    fun C hC => mc_ge_d_of_indep_mod_aff (secpQuadLow 32) hindep C hC
  have hmcFull : ∀ C : MCCircuit 256 256,
      (∀ x : Fin 256 → Bool, Track33.bitDecode x < Secp256k1.p → C.eval x = secpQuadFull x) →
      32 ≤ C.mcSize := by
    intro C hC
    rw [← restrictLastFalseProj_mcSize (by omega : 32 ≤ 256) C]
    refine hmc32 (restrictLastFalseProj (by omega : 32 ≤ 256) C) (fun x => ?_)
    funext j
    rw [restrictLastFalseProj_eval]
    have hdec_snoc : Track33.bitDecode (Fin.snoc (α := fun _ => Bool) x false) = Track33.bitDecode x :=
      bitDecode_snoc_false x
    have hlt_p : Track33.bitDecode (Fin.snoc (α := fun _ => Bool) x false) < Secp256k1.p := by
      rw [hdec_snoc]; exact lt_trans (Track33.bitDecode_lt_two_pow x) secp_p_basic_bounds.2.1
    rw [hC _ hlt_p]
    unfold secpQuadFull secpQuadLow
    rw [hdec_snoc]
  refine ⟨hmc32, fun B hB => ?_, hmcFull, fun B hB => ?_⟩
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmc32 (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmcFull (b2Circuit_to_mcCircuit B) (fun x hx => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x hx)

/-- **[FLAGSHIP B2b — Bitcoin `secp256k1` 27-Bit Low Unary Squaring via `Track25` Bias-Sharing (`m_bias = 3`, `MC, B₂ NL ≥ 30` Strictly Beyond Output Rank `27`!)]:** -/
theorem secp256k1_quad_low27_track25_sharing_ge_30 :
    (∀ C : MCCircuit 255 27, C.computes (secpQuadLow 27) → 30 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 27, B.computes (secpQuadLow 27) → 30 ≤ B.nonlinearGateCount) := by
  have hpair := track25_indep_and_bias_of_walsh_le_t38 (m_bias := 3) (by omega) (secpQuadLow 27)
    (fun c hc w_aff hw_aff => by
      set Q : ℕ := 2 ^ 229 - 2 ^ 5
      have hQ_eq : Q * 2 ^ 27 = Secp256k1.p + 977 := by decide
      have hQ_le : Q * 2 ^ 27 ≤ 2 ^ 256 := by decide
      have hK := K_full_le_of_gap secp_p_basic_bounds.2.2.1 secp_p_basic_bounds.2.2.2.1
      have hlog := log_two_pow_le_t38 230
      simp only [Nat.cast_ofNat] at hlog
      have hpow27 : (53 / 40 : ℝ) ^ 27 ≤ (141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 11 * (2 : ℝ) ^ 6 := by
        rw [show (53 / 40 : ℝ) ^ 27 = (53 / 40 : ℝ) ^ 16 * (53 / 40 : ℝ) ^ 11 by rw [← pow_add]]
        calc (53 / 40 : ℝ) ^ 16 * (53 / 40 : ℝ) ^ 11
            ≤ ((141018 / 100000 : ℝ) * (2 : ℝ) ^ 6) * (53 / 40 : ℝ) ^ 11 :=
              mul_le_mul_of_nonneg_right pow_53_40_16_le_t38 (by positivity)
          _ = (141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 11 * (2 : ℝ) ^ 6 := by ring
      set gL1 : ℝ := (3000005 / 1000000 : ℝ) *
        ((9 / 7 : ℝ) * ((141018 / 100000 : ℝ) * (53 / 40 : ℝ) ^ 11 * (2 : ℝ) ^ 6) *
          ((2 : ℝ) * (100 / 314 : ℝ) * (230 : ℝ) * (69315 / 100000 : ℝ) + 2))
      have hgL1 : (3 + 4 * (1 - (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
          ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 27 *
            ((2 / Real.pi) * Real.log ((2 ^ (255 + 2 - 27) : ℕ) : ℝ) + 2)) ≤ gL1 := by
        change (3 + 4 * (1 - (Secp256k1.p : ℝ) / ((2 ^ 256 : ℕ) : ℝ))) *
          ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 27 *
            ((2 / Real.pi) * Real.log ((2 ^ 230 : ℕ) : ℝ) + 2)) ≤ gL1
        dsimp only [gL1]; gcongr
      have hw := quad_low_d_block_walsh_le (p := Secp256k1.p) (m := 255) (d := 27) (Q := Q)
        (by have := secp_p_basic_bounds.1; omega) (by omega)
        secp_p_basic_bounds.2.1 secp_p_basic_bounds.2.2.1 (by omega) hQ_le
        (by unfold secpL1_2term; positivity) secp_p_walsh_L1_2term_le hgL1 c hc w_aff hw_aff
      have hgap : Q * 2 ^ 27 - Secp256k1.p = 977 := by omega
      rw [hgap] at hw
      have hsqrt := secp_sqrt_mul_L1_2term_le
      have hnum : (977 : ℝ) + (21503 / 10000 : ℝ) * (gL1 + 977) ≤ (2 : ℝ) ^ 21 := by
        dsimp only [gL1]; norm_num
      have hgL1_nn : 0 ≤ gL1 + 977 := by dsimp only [gL1]; positivity
      have h977 : (977 : ℝ) ≤ 977 * (2 : ℝ) ^ 231 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ 231 := one_le_pow₀ (by norm_num); linarith
      have hrhs : ((2 ^ 255 : ℕ) : ℝ) * ((2 : ℝ) ^ 3)⁻¹ = (2 : ℝ) ^ 21 * (2 : ℝ) ^ 231 := by
        rw [Nat.cast_pow, Nat.cast_ofNat,
          show (2 : ℝ) ^ 255 = (2 : ℝ) ^ 21 * (2 : ℝ) ^ 231 * (2 : ℝ) ^ 3 by rw [← pow_add, ← pow_add]]
        field_simp
      rw [hrhs]
      calc _ ≤ (977 : ℝ) + Real.sqrt (Secp256k1.p : ℝ) * secpL1_2term * (gL1 + 977) := hw
        _ ≤ 977 * (2 : ℝ) ^ 231 + ((21503 / 10000 : ℝ) * (2 : ℝ) ^ 231) * (gL1 + 977) := by gcongr
        _ = ((977 : ℝ) + (21503 / 10000 : ℝ) * (gL1 + 977)) * (2 : ℝ) ^ 231 := by ring
        _ ≤ (2 : ℝ) ^ 21 * (2 : ℝ) ^ 231 := mul_le_mul_of_nonneg_right hnum (by positivity))
  have hmc : ∀ C : MCCircuit 255 27, C.computes (secpQuadLow 27) → 30 ≤ C.mcSize := by
    intro C hC
    rw [← toTrack25MC_mcSize C]
    exact Track25.sharing_mcCircuit_ge_d_add_m (d := 27) (m := 3) (by omega) (by omega)
      hpair.1 hpair.2 (toTrack25MC C) (fun x => by rw [toTrack25MC_eval]; exact hC x)
  refine ⟨hmc, fun B hB => ?_⟩
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact hmc (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)

/-- **[FLAGSHIP B2c — `NIST P-521` 95-Bit Low & Full-Width Canonical Unary Squaring (`MC, B₂ NL ≥ 95`)]:**
Every unrestricted arbitrary-depth `MCCircuit` or `B2Circuit` computing the 95 low bits of
`x² mod p521_p` on `Fin 520 → Bool`, OR computing full-width `x ↦ x² mod p521_p` on all canonical
inputs `0 ≤ x < p521_p`, requires **`≥ 95`** nonlinear gates (`MC, B₂ NL ≥ 95`)! -/
theorem p521_quad_low95_and_full_mc_ge_95 :
    (∀ C : MCCircuit 520 95, C.computes (p521QuadLow 95) → 95 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 95, B.computes (p521QuadLow 95) → 95 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit 521 521,
      (∀ x : Fin 521 → Bool, Track33.bitDecode x < p521_p → C.eval x = p521QuadFull x) →
      95 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 521 521,
      (∀ x : Fin 521 → Bool, Track33.bitDecode x < p521_p → B.eval x = p521QuadFull x) →
      95 ≤ B.nonlinearGateCount) := by
  have hindep : ∀ c : Fin 95 → ZMod 2,
      Track25.linComb c (fun i x => Track25.boolToZ2 (p521QuadLow 95 x i)) ∈ Track25.affSubspace 520 →
      c = 0 := by
    refine indep_mod_aff_of_walsh_lt (p521QuadLow 95) fun c hc w_aff hw_aff => ?_
    set Q : ℕ := 2 ^ 426
    have hQ_eq : Q * 2 ^ 95 = p521_p + 1 := by decide
    have hQ_le : Q * 2 ^ 95 ≤ 2 ^ 521 := by decide
    have hK := K_full_le_of_gap p521_p_basic_bounds.2.2.1 p521_p_basic_bounds.2.2.2.1
    have hlog := log_two_pow_le_t38 427
    simp only [Nat.cast_ofNat] at hlog
    have hpow95 : (53 / 40 : ℝ) ^ 95 ≤ (40 / 53 : ℝ) * (141018 / 100000 : ℝ) ^ 6 * (2 : ℝ) ^ 36 := by
      have h1 : (53 / 40 : ℝ) ^ 95 = (40 / 53 : ℝ) * ((53 / 40 : ℝ) ^ 16) ^ 6 := by
        have : (53 / 40 : ℝ) ^ 96 = ((53 / 40 : ℝ) ^ 16) ^ 6 := by rw [← pow_mul]
        rw [← this, show (96 : ℕ) = 95 + 1 by rfl, pow_succ]; ring
      rw [h1]
      calc (40 / 53 : ℝ) * ((53 / 40 : ℝ) ^ 16) ^ 6
          ≤ (40 / 53 : ℝ) * ((141018 / 100000 : ℝ) * (2 : ℝ) ^ 6) ^ 6 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) pow_53_40_16_le_t38 6) (by positivity)
        _ = (40 / 53 : ℝ) * (141018 / 100000 : ℝ) ^ 6 * (2 : ℝ) ^ 36 := by rw [mul_pow, ← pow_mul]; ring
    set gL1 : ℝ := (3000005 / 1000000 : ℝ) *
      ((9 / 7 : ℝ) * ((40 / 53 : ℝ) * (141018 / 100000 : ℝ) ^ 6 * (2 : ℝ) ^ 36) *
        ((2 : ℝ) * (100 / 314 : ℝ) * (427 : ℝ) * (69315 / 100000 : ℝ) + 2))
    have hgL1 : (3 + 4 * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 95 *
          ((2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 95) : ℕ) : ℝ) + 2)) ≤ gL1 := by
      change (3 + 4 * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
        ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 95 *
          ((2 / Real.pi) * Real.log ((2 ^ 427 : ℕ) : ℝ) + 2)) ≤ gL1
      dsimp only [gL1]; gcongr
    have hw := quad_low_d_block_walsh_le (p := p521_p) (m := 520) (d := 95) (Q := Q)
      (by have := p521_p_basic_bounds.1; omega) (by omega)
      p521_p_basic_bounds.2.1 p521_p_basic_bounds.2.2.1 (by omega) hQ_le
      (by unfold p521L1_2term; positivity) p521_p_walsh_L1_2term_le hgL1 c hc w_aff hw_aff
    have hgap : Q * 2 ^ 95 - p521_p = 1 := by omega
    rw [hgap] at hw
    simp only [Nat.cast_one] at hw
    have hsqrt := p521_sqrt_mul_L1_2term_le
    have hnum : (1 : ℝ) + (6127 / 2000 : ℝ) * (gL1 + 1) < (2 : ℝ) ^ 50 := by
      dsimp only [gL1]; norm_num
    have hgL1_nn : 0 ≤ gL1 + 1 := by dsimp only [gL1]; positivity
    have h1le : (1 : ℝ) ≤ 1 * (2 : ℝ) ^ 470 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ 470 := one_le_pow₀ (by norm_num); linarith
    have h520 : ((2 ^ 520 : ℕ) : ℝ) = (2 : ℝ) ^ 50 * (2 : ℝ) ^ 470 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    rw [h520]
    calc _ ≤ (1 : ℝ) + Real.sqrt (p521_p : ℝ) * p521L1_2term * (gL1 + 1) := hw
      _ ≤ 1 * (2 : ℝ) ^ 470 + ((6127 / 2000 : ℝ) * (2 : ℝ) ^ 470) * (gL1 + 1) := by gcongr
      _ = ((1 : ℝ) + (6127 / 2000 : ℝ) * (gL1 + 1)) * (2 : ℝ) ^ 470 := by ring
      _ < (2 : ℝ) ^ 50 * (2 : ℝ) ^ 470 := mul_lt_mul_of_pos_right hnum (by positivity)
  have hmc95 : ∀ C : MCCircuit 520 95, C.computes (p521QuadLow 95) → 95 ≤ C.mcSize :=
    fun C hC => mc_ge_d_of_indep_mod_aff (p521QuadLow 95) hindep C hC
  have hmcFull : ∀ C : MCCircuit 521 521,
      (∀ x : Fin 521 → Bool, Track33.bitDecode x < p521_p → C.eval x = p521QuadFull x) →
      95 ≤ C.mcSize := by
    intro C hC
    rw [← restrictLastFalseProj_mcSize (by omega : 95 ≤ 521) C]
    refine hmc95 (restrictLastFalseProj (by omega : 95 ≤ 521) C) (fun x => ?_)
    funext j
    rw [restrictLastFalseProj_eval]
    have hdec_snoc : Track33.bitDecode (Fin.snoc (α := fun _ => Bool) x false) = Track33.bitDecode x :=
      bitDecode_snoc_false x
    have hlt_p : Track33.bitDecode (Fin.snoc (α := fun _ => Bool) x false) < p521_p := by
      rw [hdec_snoc]; exact lt_trans (Track33.bitDecode_lt_two_pow x) p521_p_basic_bounds.2.1
    rw [hC _ hlt_p]
    unfold p521QuadFull p521QuadLow
    rw [hdec_snoc]
  refine ⟨hmc95, fun B hB => ?_, hmcFull, fun B hB => ?_⟩
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmc95 (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)
  · rw [← b2Circuit_to_mcCircuit_mcSize B]
    exact hmcFull (b2Circuit_to_mcCircuit B) (fun x hx => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x hx)

/-- **[FLAGSHIP B2d — `NIST P-521` 88-Bit Low Unary Squaring via `Track25` Bias-Sharing (`m_bias = 3`, `MC, B₂ NL ≥ 91` Strictly Beyond Output Rank `88`!)]:** -/
theorem p521_quad_low88_track25_sharing_ge_91 :
    (∀ C : MCCircuit 520 88, C.computes (p521QuadLow 88) → 91 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 88, B.computes (p521QuadLow 88) → 91 ≤ B.nonlinearGateCount) := by
  have hpair := track25_indep_and_bias_of_walsh_le_t38 (m_bias := 3) (by omega) (p521QuadLow 88)
    (fun c hc w_aff hw_aff => by
      set Q : ℕ := 2 ^ 433
      have hQ_eq : Q * 2 ^ 88 = p521_p + 1 := by decide
      have hQ_le : Q * 2 ^ 88 ≤ 2 ^ 521 := by decide
      have hK := K_full_le_of_gap p521_p_basic_bounds.2.2.1 p521_p_basic_bounds.2.2.2.1
      have hlog := log_two_pow_le_t38 434
      simp only [Nat.cast_ofNat] at hlog
      have hpow88 : (53 / 40 : ℝ) ^ 88 ≤ (141018 / 100000 : ℝ) ^ 5 * (53 / 40 : ℝ) ^ 8 * (2 : ℝ) ^ 30 := by
        rw [show (53 / 40 : ℝ) ^ 88 = ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
        calc ((53 / 40 : ℝ) ^ 16) ^ 5 * (53 / 40 : ℝ) ^ 8
            ≤ ((141018 / 100000 : ℝ) * (2 : ℝ) ^ 6) ^ 5 * (53 / 40 : ℝ) ^ 8 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) pow_53_40_16_le_t38 5) (by positivity)
          _ = (141018 / 100000 : ℝ) ^ 5 * (53 / 40 : ℝ) ^ 8 * (2 : ℝ) ^ 30 := by rw [mul_pow, ← pow_mul]; ring
      set gL1 : ℝ := (3000005 / 1000000 : ℝ) *
        ((9 / 7 : ℝ) * ((141018 / 100000 : ℝ) ^ 5 * (53 / 40 : ℝ) ^ 8 * (2 : ℝ) ^ 30) *
          ((2 : ℝ) * (100 / 314 : ℝ) * (434 : ℝ) * (69315 / 100000 : ℝ) + 2))
      have hgL1 : (3 + 4 * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
          ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 88 *
            ((2 / Real.pi) * Real.log ((2 ^ (520 + 2 - 88) : ℕ) : ℝ) + 2)) ≤ gL1 := by
        change (3 + 4 * (1 - (p521_p : ℝ) / ((2 ^ 521 : ℕ) : ℝ))) *
          ((9 / 7 : ℝ) * (53 / 40 : ℝ) ^ 88 *
            ((2 / Real.pi) * Real.log ((2 ^ 434 : ℕ) : ℝ) + 2)) ≤ gL1
        dsimp only [gL1]; gcongr
      have hw := quad_low_d_block_walsh_le (p := p521_p) (m := 520) (d := 88) (Q := Q)
        (by have := p521_p_basic_bounds.1; omega) (by omega)
        p521_p_basic_bounds.2.1 p521_p_basic_bounds.2.2.1 (by omega) hQ_le
        (by unfold p521L1_2term; positivity) p521_p_walsh_L1_2term_le hgL1 c hc w_aff hw_aff
      have hgap : Q * 2 ^ 88 - p521_p = 1 := by omega
      rw [hgap] at hw
      simp only [Nat.cast_one] at hw
      have hsqrt := p521_sqrt_mul_L1_2term_le
      have hnum : (1 : ℝ) + (6127 / 2000 : ℝ) * (gL1 + 1) ≤ (2 : ℝ) ^ 47 := by
        dsimp only [gL1]; norm_num
      have hgL1_nn : 0 ≤ gL1 + 1 := by dsimp only [gL1]; positivity
      have h1le : (1 : ℝ) ≤ 1 * (2 : ℝ) ^ 470 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ 470 := one_le_pow₀ (by norm_num); linarith
      have hrhs : ((2 ^ 520 : ℕ) : ℝ) * ((2 : ℝ) ^ 3)⁻¹ = (2 : ℝ) ^ 47 * (2 : ℝ) ^ 470 := by
        rw [Nat.cast_pow, Nat.cast_ofNat,
          show (2 : ℝ) ^ 520 = (2 : ℝ) ^ 47 * (2 : ℝ) ^ 470 * (2 : ℝ) ^ 3 by rw [← pow_add, ← pow_add]]
        field_simp
      rw [hrhs]
      calc _ ≤ (1 : ℝ) + Real.sqrt (p521_p : ℝ) * p521L1_2term * (gL1 + 1) := hw
        _ ≤ 1 * (2 : ℝ) ^ 470 + ((6127 / 2000 : ℝ) * (2 : ℝ) ^ 470) * (gL1 + 1) := by gcongr
        _ = ((1 : ℝ) + (6127 / 2000 : ℝ) * (gL1 + 1)) * (2 : ℝ) ^ 470 := by ring
        _ ≤ (2 : ℝ) ^ 47 * (2 : ℝ) ^ 470 := mul_le_mul_of_nonneg_right hnum (by positivity))
  have hmc : ∀ C : MCCircuit 520 88, C.computes (p521QuadLow 88) → 91 ≤ C.mcSize := by
    intro C hC
    rw [← toTrack25MC_mcSize C]
    exact Track25.sharing_mcCircuit_ge_d_add_m (d := 88) (m := 3) (by omega) (by omega)
      hpair.1 hpair.2 (toTrack25MC C) (fun x => by rw [toTrack25MC_eval]; exact hC x)
  refine ⟨hmc, fun B hB => ?_⟩
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact hmc (b2Circuit_to_mcCircuit B) (fun x => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x)

/-! ### 6.7 Flagship Group 3: Unary `QR_p` Modular Square Root (`MSB(even-√y)` & `LSB(small-√y)`) -/

/-- **[FLAGSHIP B3a — Bitcoin `secp256k1` Unary `QR_p` Modular Square Root (`MC, B₂ NL ≥ 21`, Promise-Only `MAJ ∘ XOR ≥ 1,900,000`)]:**
Applies to BOTH `y ↦ bit_255(even-√y)` AND `y ↦ LSB(small-√y)` on all nonzero quadratic residues
`y < 2^255` (arbitrary circuit behavior allowed off the promise domain, including for `MAJ ∘ XOR`)! -/
theorem secp256k1_qr_sqrt_floors :
    (∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)
        then Track33.z2SignR (Track25.boolToZ2 (secpSqrtEvenMSB y)) else 0) → 1_900_000 ≤ s) ∧
    (∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)
        then Track33.z2SignR (Track25.boolToZ2 (secpSqrtSmallLSB y)) else 0) → 1_900_000 ≤ s) := by
  have hp5 : 5 ≤ Secp256k1.p := secp_p_basic_bounds.1
  have hodd : Odd Secp256k1.p := Secp256k1.p_prime.odd_of_ne_two (by omega)
  set S_idx : Finset (ZMod Secp256k1.p) :=
    Finset.univ.filter fun t : ZMod Secp256k1.p => (t ^ 2).val < 2 ^ 255
  let proj : ZMod Secp256k1.p → Fin 255 → Bool := fun t => Track34.bitEncode 255 (t ^ 2).val
  have hproj_dec : ∀ t ∈ S_idx, (Track33.bitDecode (proj t) : ZMod Secp256k1.p) = t ^ 2 := fun t ht => by
    have hlt : (t ^ 2).val < 2 ^ 255 := (Finset.mem_filter.mp ht).2
    rw [track33_bitDecode_eq_track34, Track34.bitDecode_bitEncode hlt, ZMod.natCast_zmod_val]
  have hB : Real.sqrt (Secp256k1.p : ℝ) * secpL1_2term ≤ (21503 / 10000 : ℝ) * (2 : ℝ) ^ 231 :=
    secp_sqrt_mul_L1_2term_le
  have htw : ∀ u : Fin 255 → Bool,
      (∀ η : ZMod Secp256k1.p, η ≠ 0 →
        ‖∑ t ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj t)) : ℂ) *
          (ZMod.stdAddChar (η * t) : ℂ)‖ ≤ (21503 / 10000 : ℝ) * (2 : ℝ) ^ 231) ∧
      ‖(∑ t ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj t)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ 255 : ℕ) : ℂ) else 0)‖ ≤
        (21503 / 10000 : ℝ) * (2 : ℝ) ^ 231 := fun u => by
    have hq := quad_preimage_walsh_twist_le (by omega) secp_p_basic_bounds.2.1 secp_p_walsh_L1_2term_le u
    exact ⟨fun η hη => (hq.1 η hη).trans hB, hq.2.trans hB⟩
  -- Part 1: `secpSqrtEvenMSB` with tiny band `2^36`
  let S_good : Finset (ZMod Secp256k1.p) :=
    goodSubFinset S_idx fun t => ¬ isSecpBand (evenTwin t)
  have hband_pt : ∀ t ∈ S_idx \ S_good,
      |pairedSineAgree Secp256k1.p t| ≤ ((2 : ℝ) ^ 220)⁻¹ ∧
      |pairedSineMinor Secp256k1.p t| ≤ ((2 : ℝ) ^ 220)⁻¹ := by
    intro t ht
    have htS : t ∈ S_idx := (Finset.mem_sdiff.mp ht).1
    have hband : Secp256k1.p < 2 * (evenTwin t).val ∧ (evenTwin t).val < 2 ^ 255 := by
      have hm : isSecpBand (evenTwin t) := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp ht).2 (mem_goodSubFinset.mpr ⟨htS, hnot⟩)
      exact (isSecpBand_iff _).mp hm
    have hsin_eq : |Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| =
        |Real.sin (2 * Real.pi * ((evenTwin t).val : ℝ) / (Secp256k1.p : ℝ))| := by
      unfold evenTwin
      split_ifs
      · rfl
      · by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [zmod_neg_val_of_ne_zero ht0]
          have hsub : 2 * Real.pi * (((Secp256k1.p - t.val : ℕ) : ℝ)) / (Secp256k1.p : ℝ) =
              2 * Real.pi - 2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ) := by
            rw [Nat.cast_sub t.val_lt.le]
            have hpne : (Secp256k1.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
            field_simp
          rw [hsub, Real.sin_two_pi_sub, abs_neg]
    have hsin_le := hsin_eq.trans_le (secp_bit255_band_sin_le hband.1 hband.2)
    constructor
    · unfold pairedSineAgree
      rw [abs_mul]
      have h1 : |Track33.sineMask Secp256k1.p t| ≤ 1 := by
        unfold Track33.sineMask; rw [abs_neg]; exact Real.abs_sin_le_one _
      nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ)))]
    · unfold pairedSineMinor
      rw [abs_mul, abs_pow, abs_pow, sq, sq]
      have h1 : |Real.sin (Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| ≤ 1 := Real.abs_sin_le_one _
      have h1sq : |Real.sin (Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| *
          |Real.sin (Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin (Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ)))]
      have h2sq : |Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| *
          |Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| ≤
          |Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ))| := by
        nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ)))]
      nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (t.val : ℝ) / (Secp256k1.p : ℝ)))]
  have hcard_le : ((S_idx \ S_good).card : ℝ) ≤ (2 : ℝ) ^ 256 := by
    have h1 : (S_idx \ S_good).card ≤ Fintype.card (ZMod Secp256k1.p) := Finset.card_le_univ _
    rw [ZMod.card] at h1
    exact_mod_cast (h1.trans secp_p_basic_bounds.2.2.1.le)
  have hband_agr : ∑ t ∈ S_idx \ S_good, |pairedSineAgree Secp256k1.p t| ≤ (2 : ℝ) ^ 36 := by
    calc _ ≤ ∑ _t ∈ S_idx \ S_good, ((2 : ℝ) ^ 220)⁻¹ :=
          Finset.sum_le_sum fun t ht => (hband_pt t ht).1
      _ = ((S_idx \ S_good).card : ℝ) * ((2 : ℝ) ^ 220)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 220)⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 : ℝ) ^ 36 := by
          rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ 36 * (2 : ℝ) ^ 220 by rw [← pow_add]]; field_simp
  have hband_min : ∑ t ∈ S_idx \ S_good, |pairedSineMinor Secp256k1.p t| ≤ (2 : ℝ) ^ 36 := by
    calc _ ≤ ∑ _t ∈ S_idx \ S_good, ((2 : ℝ) ^ 220)⁻¹ :=
          Finset.sum_le_sum fun t ht => (hband_pt t ht).2
      _ = ((S_idx \ S_good).card : ℝ) * ((2 : ℝ) ^ 220)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 220)⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 : ℝ) ^ 36 := by
          rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ 36 * (2 : ℝ) ^ 220 by rw [← pow_add]]; field_simp
  have h236 : (2 : ℝ) ^ 36 ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 231 := by
    have hpow : (2 : ℝ) ^ 231 = (2 : ℝ) ^ 195 * (2 : ℝ) ^ 36 := by rw [← pow_add]
    rw [hpow]
    have h195 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 195 :=
      (by norm_num : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 36 by positivity]
  have hm_even := paired_sine_master_mc_and_maj hp5 S_idx proj id (by positivity) (by positivity) (by positivity)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    secpSqrtEvenMSB
    (fun y => ∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p))
    (fun t ht ht0 => ⟨t, ht0, (hproj_dec t ht).symm⟩)
    S_good (goodSubFinset_subset _ _)
    (fun t ht _ => by
      have htS := (mem_goodSubFinset.mp ht).1
      have hnot := (mem_goodSubFinset.mp ht).2
      rw [isSecpBand_iff] at hnot
      dsimp only [secpSqrtEvenMSB, id]
      rw [hproj_dec t htS, canonicalEvenSqrt_sq (by omega) t]
      exact decide_eq_decide.mpr (secp_bit255_iff_of_not_band _ hnot))
    hband_agr hband_min
  have hm_small := paired_sine_master_mc_and_maj hp5 S_idx proj id (by positivity) (by positivity) (le_refl 0)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    secpSqrtSmallLSB
    (fun y => ∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p))
    (fun t ht ht0 => ⟨t, ht0, (hproj_dec t ht).symm⟩)
    S_idx (Finset.Subset.refl _)
    (fun t ht ht0 => by
      dsimp only [secpSqrtSmallLSB, id] at ht0 ⊢
      rw [hproj_dec t ht, canonicalSmallSqrt_sq (by omega) t]
      exact decide_eq_decide.mpr (evenTwin_hi_iff_smallTwin_odd hodd ht0).symm)
    (sum_sdiff_self_eq_zero _ _).le (sum_sdiff_self_eq_zero _ _).le
  have hmc_even : ∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ C.mcSize := by
    intro C hC
    have hle := hm_even.1 C (fun t ht ht0 => hC (proj t) ⟨t, ht0, (hproj_dec t ht).symm⟩)
    refine mcSize_ge_of_pow_le (m := 255) (E := 231) (k := 21)
      (C := 7 * (21503 / 10000 : ℝ) + 8 / 1000000) (by omega) (by norm_num) (by omega) ?_
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ C.mcSize := by positivity
    nlinarith
  have hmc_small : ∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod Secp256k1.p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod Secp256k1.p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ C.mcSize := by
    intro C hC
    have hle := hm_small.1 C (fun t ht ht0 => hC (proj t) ⟨t, ht0, (hproj_dec t ht).symm⟩)
    refine mcSize_ge_of_pow_le (m := 255) (E := 231) (k := 21)
      (C := 7 * (21503 / 10000 : ℝ)) (by omega) (by norm_num) (by omega) (by linarith)
  refine ⟨hmc_even,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_even _ (fun y hy => by rw [b2Circuit_to_mcCircuit_eval]; exact hB y hy),
    fun s hs => ?_,
    hmc_small,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_small _ (fun y hy => by rw [b2Circuit_to_mcCircuit_eval]; exact hB y hy),
    fun s hs => ?_⟩
  · have hle := hm_even.2 s hs
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    refine maj_ge_of_linear_ineq (m := 255) (E := 231) (lb := 1_900_000)
      (DC := 1 / 4) (Ca := 21503 / 10000 + 1 / 1000000)
      (Cm := (3 / 4) * (21503 / 10000) + 1 / 1000000)
      (by omega) (by norm_num) (by norm_num) (by omega) ?_
    nlinarith
  · have hle := hm_small.2 s hs
    exact maj_ge_of_linear_ineq (m := 255) (E := 231) (lb := 1_900_000)
      (DC := 1 / 4) (Ca := 21503 / 10000) (Cm := (3 / 4) * (21503 / 10000))
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith)

/-- **[FLAGSHIP B3b — `NIST P-521` Unary `QR_p` Modular Square Root (`MC, B₂ NL ≥ 46`, Promise-Only `MAJ ∘ XOR ≥ 90,000,000,000,000`)]:**
Applies to BOTH `y ↦ bit_520(even-√y)` AND `y ↦ LSB(small-√y)` on all nonzero quadratic residues
`y < 2^520` (arbitrary circuit behavior allowed off the promise domain, including for `MAJ ∘ XOR`)! -/
theorem p521_qr_sqrt_floors :
    (∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)
        then Track33.z2SignR (Track25.boolToZ2 (p521SqrtEvenMSB y)) else 0) → 90_000_000_000_000 ≤ s) ∧
    (∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)
        then Track33.z2SignR (Track25.boolToZ2 (p521SqrtSmallLSB y)) else 0) → 90_000_000_000_000 ≤ s) := by
  have hp5 : 5 ≤ p521_p := p521_p_basic_bounds.1
  have hodd : Odd p521_p := p521_p_prime.odd_of_ne_two (by omega)
  set S_idx : Finset (ZMod p521_p) :=
    Finset.univ.filter fun t : ZMod p521_p => (t ^ 2).val < 2 ^ 520
  let proj : ZMod p521_p → Fin 520 → Bool := fun t => Track34.bitEncode 520 (t ^ 2).val
  have hproj_dec : ∀ t ∈ S_idx, (Track33.bitDecode (proj t) : ZMod p521_p) = t ^ 2 := fun t ht => by
    have hlt : (t ^ 2).val < 2 ^ 520 := (Finset.mem_filter.mp ht).2
    rw [track33_bitDecode_eq_track34, Track34.bitDecode_bitEncode hlt, ZMod.natCast_zmod_val]
  have hB : Real.sqrt (p521_p : ℝ) * p521L1_2term ≤ (6127 / 2000 : ℝ) * (2 : ℝ) ^ 470 :=
    p521_sqrt_mul_L1_2term_le
  have htw : ∀ u : Fin 520 → Bool,
      (∀ η : ZMod p521_p, η ≠ 0 →
        ‖∑ t ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj t)) : ℂ) *
          (ZMod.stdAddChar (η * t) : ℂ)‖ ≤ (6127 / 2000 : ℝ) * (2 : ℝ) ^ 470) ∧
      ‖(∑ t ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj t)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ 520 : ℕ) : ℂ) else 0)‖ ≤
        (6127 / 2000 : ℝ) * (2 : ℝ) ^ 470 := fun u => by
    have hq := quad_preimage_walsh_twist_le (by omega) p521_p_basic_bounds.2.1 p521_p_walsh_L1_2term_le u
    exact ⟨fun η hη => (hq.1 η hη).trans hB, hq.2.trans hB⟩
  have hm_even := paired_sine_master_mc_and_maj hp5 S_idx proj id (by positivity) (by positivity) (le_refl 0)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    p521SqrtEvenMSB
    (fun y => ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p))
    (fun t ht ht0 => ⟨t, ht0, (hproj_dec t ht).symm⟩)
    S_idx (Finset.Subset.refl _)
    (fun t ht _ => by
      dsimp only [p521SqrtEvenMSB, id]
      rw [hproj_dec t ht, canonicalEvenSqrt_sq (by omega) t]
      exact decide_eq_decide.mpr (p521_bit520_iff_two_mul_gt _))
    (sum_sdiff_self_eq_zero _ _).le (sum_sdiff_self_eq_zero _ _).le
  have hm_small := paired_sine_master_mc_and_maj hp5 S_idx proj id (by positivity) (by positivity) (le_refl 0)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    p521SqrtSmallLSB
    (fun y => ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p))
    (fun t ht ht0 => ⟨t, ht0, (hproj_dec t ht).symm⟩)
    S_idx (Finset.Subset.refl _)
    (fun t ht ht0 => by
      dsimp only [p521SqrtSmallLSB, id] at ht0 ⊢
      rw [hproj_dec t ht, canonicalSmallSqrt_sq (by omega) t]
      exact decide_eq_decide.mpr (evenTwin_hi_iff_smallTwin_odd hodd ht0).symm)
    (sum_sdiff_self_eq_zero _ _).le (sum_sdiff_self_eq_zero _ _).le
  have hmc_even : ∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ C.mcSize := fun C hC => by
    have hle := hm_even.1 C (fun t ht ht0 => hC (proj t) ⟨t, ht0, (hproj_dec t ht).symm⟩)
    exact mcSize_ge_of_pow_le (m := 520) (E := 470) (k := 46)
      (C := 7 * (6127 / 2000 : ℝ)) (by omega) (by norm_num) (by omega) (by linarith)
  have hmc_small : ∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (Track33.bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ C.mcSize := fun C hC => by
    have hle := hm_small.1 C (fun t ht ht0 => hC (proj t) ⟨t, ht0, (hproj_dec t ht).symm⟩)
    exact mcSize_ge_of_pow_le (m := 520) (E := 470) (k := 46)
      (C := 7 * (6127 / 2000 : ℝ)) (by omega) (by norm_num) (by omega) (by linarith)
  refine ⟨hmc_even,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_even _ (fun y hy => by rw [b2Circuit_to_mcCircuit_eval]; exact hB y hy),
    fun s hs => maj_ge_of_linear_ineq (m := 520) (E := 470) (lb := 90_000_000_000_000)
      (DC := 1 / 4) (Ca := 6127 / 2000) (Cm := (3 / 4) * (6127 / 2000))
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith [hm_even.2 s hs]),
    hmc_small,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_small _ (fun y hy => by rw [b2Circuit_to_mcCircuit_eval]; exact hB y hy),
    fun s hs => maj_ge_of_linear_ineq (m := 520) (E := 470) (lb := 90_000_000_000_000)
      (DC := 1 / 4) (Ca := 6127 / 2000) (Cm := (3 / 4) * (6127 / 2000))
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith [hm_small.2 s hs])⟩

/-! ### 6.8 Flagship Group 4: Literal Forward Bitcoin BIP-340 `lift_x` & `NIST P-521` Point Decompression -/

lemma secp256k1_aff_card_eq :
    (Finset.univ.filter (fun xy : ZMod Secp256k1.p × ZMod Secp256k1.p =>
      xy.2 ^ 2 = xy.1 ^ 3 + (0 : ZMod Secp256k1.p) * xy.1 + 7)).card = Secp256k1.n - 1 := by
  have hsum := (shortWeierstrass_cofactor_one_card_and_sum secp_p_basic_bounds.1
    (0 : ZMod Secp256k1.p) 7 Secp256k1.curve_Δ_ne_zero Secp256k1.G Secp256k1.G_ne_zero
    Secp256k1.n_nsmul_G (by decide) (by decide)).2.1 (fun _ _ => (1 : ℂ))
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at hsum
  exact_mod_cast hsum.symm

lemma p521_aff_card_eq :
    (Finset.univ.filter (fun xy : ZMod p521_p × ZMod p521_p =>
      xy.2 ^ 2 = xy.1 ^ 3 + (-3 : ZMod p521_p) * xy.1 + (p521_b : ZMod p521_p))).card = p521_n - 1 := by
  have hsum := p521_cofactor_one_card_and_sum.2.1 (fun _ _ => (1 : ℂ))
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at hsum
  exact_mod_cast hsum.symm

/-- **[FLAGSHIP B4a — Literal Forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7 mod secp_p`) (`MC, B₂ NL ≥ 19`, Promise-Only `MAJ ∘ XOR ≥ 480,000`)]:**
Applies to BOTH `x ↦ bit_255(y_even(x))` AND `x ↦ LSB(y_small(x))` on all valid `x`-coordinates
`x < 2^255` with `y² = x³ + 7` solvable (`y ≠ 0`) (arbitrary circuit behavior allowed off the
promise domain, including for `MAJ ∘ XOR`)! -/
theorem secp256k1_forward_lift_x_floors :
    (∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7
        then Track33.z2SignR (Track25.boolToZ2 (secpLiftXEvenMSB x)) else 0) → 480_000 ≤ s) ∧
    (∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7
        then Track33.z2SignR (Track25.boolToZ2 (secpLiftXSmallLSB x)) else 0) → 480_000 ≤ s) := by
  have hp5 : 5 ≤ Secp256k1.p := secp_p_basic_bounds.1
  have hodd : Odd Secp256k1.p := Secp256k1.p_prime.odd_of_ne_two (by omega)
  let S_idx : Finset (ZMod Secp256k1.p × ZMod Secp256k1.p) :=
    ellipticAffSub Secp256k1.p 255 (0 : ZMod Secp256k1.p) 7
  let proj : ZMod Secp256k1.p × ZMod Secp256k1.p → Fin 255 → Bool :=
    fun xy => Track34.bitEncode 255 xy.1.val
  have hproj_dec : ∀ xy ∈ S_idx, (Track33.bitDecode (proj xy) : ZMod Secp256k1.p) = xy.1 := fun xy hxy => by
    have hlt : xy.1.val < 2 ^ 255 := (mem_ellipticAffSub.mp hxy).2
    rw [track33_bitDecode_eq_track34, Track34.bitDecode_bitEncode hlt, ZMod.natCast_zmod_val]
  have hB : Real.sqrt (Secp256k1.p : ℝ) * secpL1_2term ≤ (21503 / 10000 : ℝ) * (2 : ℝ) ^ 231 :=
    secp_sqrt_mul_L1_2term_le
  have h2sqrt : 2 * Real.sqrt (Secp256k1.p : ℝ) ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 231 := by
    have h1 := sqrt_secp_p_le
    have hpow : (2 : ℝ) ^ 231 = (2 : ℝ) ^ 103 * (2 : ℝ) ^ 128 := by rw [← pow_add]
    rw [hpow]
    have h103 : (2000000 : ℝ) ≤ (2 : ℝ) ^ 103 :=
      (by norm_num : (2000000 : ℝ) ≤ (2 : ℝ) ^ 21).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 128 by positivity]
  have htw : ∀ u : Fin 255 → Bool,
      (∀ η : ZMod Secp256k1.p, η ≠ 0 →
        ‖∑ xy ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj xy)) : ℂ) *
          (ZMod.stdAddChar (η * xy.2) : ℂ)‖ ≤ 4 * (21503 / 10000 : ℝ) * (2 : ℝ) ^ 231) ∧
      ‖(∑ xy ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj xy)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ 255 : ℕ) : ℂ) else 0)‖ ≤
        (3 * (21503 / 10000 : ℝ) + 1 / 1000000) * (2 : ℝ) ^ 231 := fun u => by
    have he := elliptic_aff_walsh_twist_le hp5 secp_p_basic_bounds.2.1 Secp256k1.curve_Δ_ne_zero
      secp256k1_aff_card_eq secp_p_basic_bounds.2.2.2.2.1 secp_p_basic_bounds.2.2.2.2.2
      (by decide) secp_p_walsh_L1_2term_le u
    exact ⟨fun η hη => (he.1 η hη).trans (by linarith), he.2.trans (by linarith)⟩
  let S_good : Finset (ZMod Secp256k1.p × ZMod Secp256k1.p) :=
    goodSubFinset S_idx fun xy => ¬ isSecpBand (evenTwin xy.2)
  have hband_pt : ∀ xy ∈ S_idx \ S_good,
      |pairedSineAgree Secp256k1.p xy.2| ≤ ((2 : ℝ) ^ 220)⁻¹ ∧
      |pairedSineMinor Secp256k1.p xy.2| ≤ ((2 : ℝ) ^ 220)⁻¹ := by
    intro xy hxy
    have hxyS : xy ∈ S_idx := (Finset.mem_sdiff.mp hxy).1
    have hband : Secp256k1.p < 2 * (evenTwin xy.2).val ∧ (evenTwin xy.2).val < 2 ^ 255 := by
      have hm : isSecpBand (evenTwin xy.2) := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp hxy).2 (mem_goodSubFinset.mpr ⟨hxyS, hnot⟩)
      exact (isSecpBand_iff _).mp hm
    have hsin_eq : |Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| =
        |Real.sin (2 * Real.pi * ((evenTwin xy.2).val : ℝ) / (Secp256k1.p : ℝ))| := by
      unfold evenTwin; split_ifs
      · rfl
      · by_cases hy0 : xy.2 = 0
        · rw [hy0]; simp
        · rw [zmod_neg_val_of_ne_zero hy0]
          have hsub : 2 * Real.pi * (((Secp256k1.p - xy.2.val : ℕ) : ℝ)) / (Secp256k1.p : ℝ) =
              2 * Real.pi - 2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ) := by
            rw [Nat.cast_sub xy.2.val_lt.le]
            have hpne : (Secp256k1.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
            field_simp
          rw [hsub, Real.sin_two_pi_sub, abs_neg]
    have hsin_le := hsin_eq.trans_le (secp_bit255_band_sin_le hband.1 hband.2)
    constructor
    · unfold pairedSineAgree; rw [abs_mul]
      have h1 : |Track33.sineMask Secp256k1.p xy.2| ≤ 1 := by
        unfold Track33.sineMask; rw [abs_neg]; exact Real.abs_sin_le_one _
      nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ)))]
    · unfold pairedSineMinor; rw [abs_mul, abs_pow, abs_pow, sq, sq]
      have h1 : |Real.sin (Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| ≤ 1 := Real.abs_sin_le_one _
      have h1sq : |Real.sin (Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| *
          |Real.sin (Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin (Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ)))]
      have h2sq : |Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| *
          |Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| ≤
          |Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ))| := by
        nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ)))]
      nlinarith [abs_nonneg (Real.sin (2 * Real.pi * (xy.2.val : ℝ) / (Secp256k1.p : ℝ)))]
  have hcard_le : ((S_idx \ S_good).card : ℝ) ≤ (2 : ℝ) ^ 256 := by
    have hsub1 : S_idx \ S_good ⊆
        Finset.univ.filter (fun xy : ZMod Secp256k1.p × ZMod Secp256k1.p =>
          xy.2 ^ 2 = xy.1 ^ 3 + (0 : ZMod Secp256k1.p) * xy.1 + 7) :=
      Finset.sdiff_subset.trans (ellipticAffSub_subset_aff Secp256k1.p 255 0 7)
    have hc1 := (Finset.card_le_card hsub1).trans_eq secp256k1_aff_card_eq
    have hc2 : Secp256k1.n - 1 ≤ 2 ^ 256 := by decide
    exact_mod_cast (hc1.trans hc2)
  have hband_agr : ∑ xy ∈ S_idx \ S_good, |pairedSineAgree Secp256k1.p xy.2| ≤ (2 : ℝ) ^ 36 := by
    calc _ ≤ ∑ _xy ∈ S_idx \ S_good, ((2 : ℝ) ^ 220)⁻¹ :=
          Finset.sum_le_sum fun xy hxy => (hband_pt xy hxy).1
      _ = ((S_idx \ S_good).card : ℝ) * ((2 : ℝ) ^ 220)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 220)⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 : ℝ) ^ 36 := by
          rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ 36 * (2 : ℝ) ^ 220 by rw [← pow_add]]; field_simp
  have hband_min : ∑ xy ∈ S_idx \ S_good, |pairedSineMinor Secp256k1.p xy.2| ≤ (2 : ℝ) ^ 36 := by
    calc _ ≤ ∑ _xy ∈ S_idx \ S_good, ((2 : ℝ) ^ 220)⁻¹ :=
          Finset.sum_le_sum fun xy hxy => (hband_pt xy hxy).2
      _ = ((S_idx \ S_good).card : ℝ) * ((2 : ℝ) ^ 220)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 220)⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 : ℝ) ^ 36 := by
          rw [show (2 : ℝ) ^ 256 = (2 : ℝ) ^ 36 * (2 : ℝ) ^ 220 by rw [← pow_add]]; field_simp
  have h236 : (2 : ℝ) ^ 36 ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 231 := by
    have hpow : (2 : ℝ) ^ 231 = (2 : ℝ) ^ 195 * (2 : ℝ) ^ 36 := by rw [← pow_add]
    rw [hpow]
    have h195 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 195 :=
      (by norm_num : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 36 by positivity]
  have hm_even := paired_sine_master_mc_and_maj hp5 S_idx proj Prod.snd
    (by positivity) (by positivity) (by positivity)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    secpLiftXEvenMSB
    (fun x => ∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7)
    (fun xy hxy hy0 => ⟨xy.2, hy0, by
      rw [hproj_dec xy hxy]; have := (mem_ellipticAffSub.mp hxy).1; simpa using this⟩)
    S_good (goodSubFinset_subset _ _)
    (fun xy hxy _ => by
      have hxyS := (mem_goodSubFinset.mp hxy).1
      have hnot := (mem_goodSubFinset.mp hxy).2
      rw [isSecpBand_iff] at hnot
      have heq : xy.2 ^ 2 = xy.1 ^ 3 + 7 := by
        have := (mem_ellipticAffSub.mp hxyS).1; simpa using this
      dsimp only [secpLiftXEvenMSB]
      rw [hproj_dec xy hxyS, ← heq, canonicalEvenSqrt_sq (by omega) xy.2]
      exact decide_eq_decide.mpr (secp_bit255_iff_of_not_band _ hnot))
    hband_agr hband_min
  have hm_small := paired_sine_master_mc_and_maj hp5 S_idx proj Prod.snd
    (by positivity) (by positivity) (le_refl 0)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    secpLiftXSmallLSB
    (fun x => ∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7)
    (fun xy hxy hy0 => ⟨xy.2, hy0, by
      rw [hproj_dec xy hxy]; have := (mem_ellipticAffSub.mp hxy).1; simpa using this⟩)
    S_idx (Finset.Subset.refl _)
    (fun xy hxy hy0 => by
      have heq : xy.2 ^ 2 = xy.1 ^ 3 + 7 := by
        have := (mem_ellipticAffSub.mp hxy).1; simpa using this
      dsimp only [secpLiftXSmallLSB]
      rw [hproj_dec xy hxy, ← heq, canonicalSmallSqrt_sq (by omega) xy.2]
      exact decide_eq_decide.mpr (evenTwin_hi_iff_smallTwin_odd hodd hy0).symm)
    (sum_sdiff_self_eq_zero _ _).le (sum_sdiff_self_eq_zero _ _).le
  have hmc_even : ∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ C.mcSize := by
    intro C hC
    have hle := hm_even.1 C (fun xy hxy hy0 => hC (proj xy) ⟨xy.2, hy0, by
      rw [hproj_dec xy hxy]; have := (mem_ellipticAffSub.mp hxy).1; simpa using this⟩)
    refine mcSize_ge_of_pow_le (m := 255) (E := 231) (k := 19)
      (C := 27 * (21503 / 10000 : ℝ) + 9 / 1000000) (by omega) (by norm_num) (by omega) ?_
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ C.mcSize := by positivity
    nlinarith
  have hmc_small : ∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod Secp256k1.p, y ≠ 0 ∧ y ^ 2 = (Track33.bitDecode x : ZMod Secp256k1.p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ C.mcSize := by
    intro C hC
    have hle := hm_small.1 C (fun xy hxy hy0 => hC (proj xy) ⟨xy.2, hy0, by
      rw [hproj_dec xy hxy]; have := (mem_ellipticAffSub.mp hxy).1; simpa using this⟩)
    refine mcSize_ge_of_pow_le (m := 255) (E := 231) (k := 19)
      (C := 27 * (21503 / 10000 : ℝ) + 1 / 1000000) (by omega) (by norm_num) (by omega) (by linarith)
  refine ⟨hmc_even,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_even _ (fun x hx => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x hx),
    fun s hs => ?_,
    hmc_small,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_small _ (fun x hx => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x hx),
    fun s hs => ?_⟩
  · have hle := hm_even.2 s hs
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    refine maj_ge_of_linear_ineq (m := 255) (E := 231) (lb := 480_000)
      (DC := 1 / 4) (Ca := 4 * (21503 / 10000) + 1 / 1000000)
      (Cm := (11 / 4) * (21503 / 10000) + 2 / 1000000)
      (by omega) (by norm_num) (by norm_num) (by omega) ?_
    nlinarith
  · have hle := hm_small.2 s hs
    exact maj_ge_of_linear_ineq (m := 255) (E := 231) (lb := 480_000)
      (DC := 1 / 4) (Ca := 4 * (21503 / 10000))
      (Cm := (11 / 4) * (21503 / 10000) + 1 / 1000000)
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith)

/-- **[FLAGSHIP B4b — Literal Forward `NIST P-521` Point Decompression (`y² = x³ - 3x + b₅₂₁ mod p521_p`) (`MC, B₂ NL ≥ 44`, Promise-Only `MAJ ∘ XOR ≥ 22,000,000,000,000`)]:**
Applies to BOTH `x ↦ bit_520(y_even(x))` AND `x ↦ LSB(y_small(x))` on all valid `x`-coordinates
`x < 2^520` with `y² = x³ - 3x + b₅₂₁` solvable (`y ≠ 0`) (arbitrary circuit behavior allowed off
the promise domain, including for `MAJ ∘ XOR`)! -/
theorem p521_forward_decompress_floors :
    (∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
        then Track33.z2SignR (Track25.boolToZ2 (p521DecompressEvenMSB x)) else 0) →
      22_000_000_000_000 ≤ s) ∧
    (∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, Track33.ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
        then Track33.z2SignR (Track25.boolToZ2 (p521DecompressSmallLSB x)) else 0) →
      22_000_000_000_000 ≤ s) := by
  have hp5 : 5 ≤ p521_p := p521_p_basic_bounds.1
  have hodd : Odd p521_p := p521_p_prime.odd_of_ne_two (by omega)
  let S_idx : Finset (ZMod p521_p × ZMod p521_p) :=
    ellipticAffSub p521_p 520 (-3 : ZMod p521_p) (p521_b : ZMod p521_p)
  let proj : ZMod p521_p × ZMod p521_p → Fin 520 → Bool :=
    fun xy => Track34.bitEncode 520 xy.1.val
  have hproj_dec : ∀ xy ∈ S_idx, (Track33.bitDecode (proj xy) : ZMod p521_p) = xy.1 := fun xy hxy => by
    have hlt : xy.1.val < 2 ^ 520 := (mem_ellipticAffSub.mp hxy).2
    rw [track33_bitDecode_eq_track34, Track34.bitDecode_bitEncode hlt, ZMod.natCast_zmod_val]
  have hB : Real.sqrt (p521_p : ℝ) * p521L1_2term ≤ (6127 / 2000 : ℝ) * (2 : ℝ) ^ 470 :=
    p521_sqrt_mul_L1_2term_le
  have h2sqrt : 2 * Real.sqrt (p521_p : ℝ) ≤ (1 / 1000000 : ℝ) * (2 : ℝ) ^ 470 := by
    have h1 := sqrt_p521_p_le
    have hpow : (2 : ℝ) ^ 470 = (2 : ℝ) ^ 210 * (2 : ℝ) ^ 260 := by rw [← pow_add]
    rw [hpow]
    have h210 : (3000000 : ℝ) ≤ (2 : ℝ) ^ 210 :=
      (by norm_num : (3000000 : ℝ) ≤ (2 : ℝ) ^ 22).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ 260 by positivity]
  have htw : ∀ u : Fin 520 → Bool,
      (∀ η : ZMod p521_p, η ≠ 0 →
        ‖∑ xy ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj xy)) : ℂ) *
          (ZMod.stdAddChar (η * xy.2) : ℂ)‖ ≤ 4 * (6127 / 2000 : ℝ) * (2 : ℝ) ^ 470) ∧
      ‖(∑ xy ∈ S_idx, (Track33.z2SignR (Track33.bitInner u (proj xy)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ 520 : ℕ) : ℂ) else 0)‖ ≤
        (3 * (6127 / 2000 : ℝ) + 1 / 1000000) * (2 : ℝ) ^ 470 := fun u => by
    have he := elliptic_aff_walsh_twist_le hp5 p521_p_basic_bounds.2.1 p521_curve_Δ_ne_zero
      p521_aff_card_eq p521_p_basic_bounds.2.2.2.2.1 p521_p_basic_bounds.2.2.2.2.2
      (by decide) p521_p_walsh_L1_2term_le u
    exact ⟨fun η hη => (he.1 η hη).trans (by linarith), he.2.trans (by linarith)⟩
  have hm_even := paired_sine_master_mc_and_maj hp5 S_idx proj Prod.snd
    (by positivity) (by positivity) (le_refl 0)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    p521DecompressEvenMSB
    (fun x => ∃ y : ZMod p521_p, y ≠ 0 ∧
      y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p))
    (fun xy hxy hy0 => ⟨xy.2, hy0, by rw [hproj_dec xy hxy]; exact (mem_ellipticAffSub.mp hxy).1⟩)
    S_idx (Finset.Subset.refl _)
    (fun xy hxy _ => by
      have heq := (mem_ellipticAffSub.mp hxy).1
      dsimp only [p521DecompressEvenMSB]
      rw [hproj_dec xy hxy, ← heq, canonicalEvenSqrt_sq (by omega) xy.2]
      exact decide_eq_decide.mpr (p521_bit520_iff_two_mul_gt _))
    (sum_sdiff_self_eq_zero _ _).le (sum_sdiff_self_eq_zero _ _).le
  have hm_small := paired_sine_master_mc_and_maj hp5 S_idx proj Prod.snd
    (by positivity) (by positivity) (le_refl 0)
    (fun u η hη => (htw u).1 η hη) (fun u => (htw u).2)
    p521DecompressSmallLSB
    (fun x => ∃ y : ZMod p521_p, y ≠ 0 ∧
      y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
        (p521_b : ZMod p521_p))
    (fun xy hxy hy0 => ⟨xy.2, hy0, by rw [hproj_dec xy hxy]; exact (mem_ellipticAffSub.mp hxy).1⟩)
    S_idx (Finset.Subset.refl _)
    (fun xy hxy hy0 => by
      have heq := (mem_ellipticAffSub.mp hxy).1
      dsimp only [p521DecompressSmallLSB]
      rw [hproj_dec xy hxy, ← heq, canonicalSmallSqrt_sq (by omega) xy.2]
      exact decide_eq_decide.mpr (evenTwin_hi_iff_smallTwin_odd hodd hy0).symm)
    (sum_sdiff_self_eq_zero _ _).le (sum_sdiff_self_eq_zero _ _).le
  have hmc_even : ∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ C.mcSize := fun C hC => by
    have hle := hm_even.1 C (fun xy hxy hy0 => hC (proj xy) ⟨xy.2, hy0, by
      rw [hproj_dec xy hxy]; exact (mem_ellipticAffSub.mp hxy).1⟩)
    exact mcSize_ge_of_pow_le (m := 520) (E := 470) (k := 44)
      (C := 27 * (6127 / 2000 : ℝ) + 1 / 1000000) (by omega) (by norm_num) (by omega) (by linarith)
  have hmc_small : ∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (Track33.bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (Track33.bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ C.mcSize := fun C hC => by
    have hle := hm_small.1 C (fun xy hxy hy0 => hC (proj xy) ⟨xy.2, hy0, by
      rw [hproj_dec xy hxy]; exact (mem_ellipticAffSub.mp hxy).1⟩)
    exact mcSize_ge_of_pow_le (m := 520) (E := 470) (k := 44)
      (C := 27 * (6127 / 2000 : ℝ) + 1 / 1000000) (by omega) (by norm_num) (by omega) (by linarith)
  refine ⟨hmc_even,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_even _ (fun x hx => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x hx),
    fun s hs => maj_ge_of_linear_ineq (m := 520) (E := 470) (lb := 22_000_000_000_000)
      (DC := 1 / 4) (Ca := 4 * (6127 / 2000))
      (Cm := (11 / 4) * (6127 / 2000) + 1 / 1000000)
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith [hm_even.2 s hs]),
    hmc_small,
    fun B hB => by rw [← b2Circuit_to_mcCircuit_mcSize B]; exact hmc_small _ (fun x hx => by rw [b2Circuit_to_mcCircuit_eval]; exact hB x hx),
    fun s hs => maj_ge_of_linear_ineq (m := 520) (E := 470) (lb := 22_000_000_000_000)
      (DC := 1 / 4) (Ca := 4 * (6127 / 2000))
      (Cm := (11 / 4) * (6127 / 2000) + 1 / 1000000)
      (by omega) (by norm_num) (by norm_num) (by omega) (by linarith [hm_small.2 s hs])⟩

end Section6ConcreteFlagships

end RhoFloor.Frontier.Track38
