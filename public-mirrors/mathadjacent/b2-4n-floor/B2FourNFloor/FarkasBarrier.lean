module

public import B2FourNFloor.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Universal `c`-Invariant Beyond-`4n` Farkas Barrier and Triplet / Extended-Potential Dichotomy (`B2FourNFloor.FarkasBarrier`)
-/

@[expose] public section

namespace B2FourNFloor

section Beyond4nFarkasBarrier

/-- **UNIVERSAL `c`-INVARIANT `4n` FARKAS BARRIER (`universal_pair_farkas_le_4`):**
For EVERY rational entropy-loss `c : ℚ` (including affine `c = 1`, quadratic-variety `c ≈ 0.4150375`,
and even `c = 0`!), the `c`-independent Farkas dual `1 * case1b + 1 * case4` cancels `c`, `α`, and `β`
IDENTICALLY and proves **`γ ≤ 4`**!! -/
theorem universal_pair_farkas_le_4 {c γ α β : ℚ} (h : UniversalPairPotential c γ α β) :
    γ ≤ 4 := by
  linarith [h.case1b, h.case4]

/-- **UNIVERSAL `c`-INVARIANT PENALTY FLOOR (`universal_pair_farkas_alpha_ge_4`):**
Extending Mishra–Santhanam Remark 4.3's slope-4 ceiling observation: at fixed slope `γ = 4`, for
every rational `c : ℚ`, the `c`-independent Farkas dual `2 * case4 + 1 * case5_k2` cancels `c` and
`β` identically and proves `4 ≤ α`, hence the disperser penalty `Γ = γ + α` satisfies `8 ≤ 4 + α`
(so `4n - 8d` is LP-optimal within `UniversalPairPotential` at fixed slope `γ = 4`). -/
theorem universal_pair_farkas_alpha_ge_4 {c α β : ℚ} (h : UniversalPairPotential c 4 α β) :
    4 ≤ α ∧ 8 ≤ 4 + α := by
  have hα : 4 ≤ α := by linarith [h.case4, h.case5_k2]
  exact ⟨hα, by linarith⟩

/-- **EXACT UNIVERSAL PRIMAL OPTIMUM (`universal_pair_primal_optimal`):**
For EVERY `c : ℚ`, the closed-form point `(γ, α, β) = (4, 4, 10 - 8c)` satisfies ALL 7
constraints of `UniversalPairPotential c` simultaneously (with `c`-independent slacks
`2, 0, 3, 0, 0, 1, 0`!), achieving exact `γ = 4` and `Γ = γ + α = 8`! -/
theorem universal_pair_primal_optimal (c : ℚ) :
    UniversalPairPotential c 4 4 (10 - 8 * c) where
  case1a := by linarith
  case1b := by linarith
  case2 := by linarith
  case3 := by linarith
  case4 := by linarith
  case5_k1 := by linarith
  case5_k2 := by linarith

/-- **Quadratic-Disperser Rational Specialization (`quadratic_disperser_farkas_barrier_4n`):**
For any rational `c ∈ [415/1000, 416/1000]` (bracketing `log₂(4/3)`), every feasible solution of
`UniversalPairPotential c γ α β` satisfies `γ ≤ 4`, with tight primal `(4, 4, 10 - 8c)` where
`10 - 8c ∈ [6.672, 6.680]`. -/
theorem quadratic_disperser_farkas_barrier_4n {c γ α β : ℚ}
    (hc_lo : (415 : ℚ) / 1000 ≤ c) (hc_hi : c ≤ (416 : ℚ) / 1000)
    (h : UniversalPairPotential c γ α β) :
    γ ≤ 4 ∧ UniversalPairPotential c 4 4 (10 - 8 * c) ∧
    (6672 : ℚ) / 1000 ≤ 10 - 8 * c ∧ 10 - 8 * c ≤ (6680 : ℚ) / 1000 :=
  ⟨universal_pair_farkas_le_4 h, universal_pair_primal_optimal c, by linarith, by linarith⟩


/-- **Pure-`AND`-Chain Triplet LP Optimum (`triplet_pure_and_chain_5n_tight`):**
Exact rational LP optimum for `PureANDChainTripletPotential`: `(γ, α, β₃) = (5, 5, 8)` is feasible,
every feasible solution satisfies `γ ≤ 5`, and at `γ = 5` every feasible solution satisfies `5 ≤ α`.
(Connecting this LP to a separate pure-`AND` circuit gate-elimination proof is outside this module.) -/
theorem triplet_pure_and_chain_5n_tight :
    PureANDChainTripletPotential 5 5 8 ∧
    (∀ γ α β₃, PureANDChainTripletPotential γ α β₃ → γ ≤ 5) ∧
    (∀ α β₃, PureANDChainTripletPotential 5 α β₃ → 5 ≤ α) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro γ α β₃ h; linarith [h.t3_case1b, h.t3_case4]
  · intro α β₃ h; linarith [h.t3_case4, h.t3_case5_k2]


/-- **Pure-`AND`-Chain 4-Tuple (`k = 4`) Promise LP (`PureANDChainQuadPotential`):**
Rational transition-inequality system whose exact LP optimum is `(γ, α, β₄) = (6, 6, 16)`. -/
structure PureANDChainQuadPotential (γ α β₄ : ℚ) : Prop where
  t4_case1b : 3 * α - β₄ ≤ 2
  t4_case4 : γ - 3 * α + β₄ ≤ 4
  t4_case5_k1 : γ + 2 * α - β₄ ≤ 3
  t4_case5_k2 : γ + 5 * α - 2 * β₄ ≤ 4

theorem quad_pure_and_chain_6n_tight :
    PureANDChainQuadPotential 6 6 16 ∧
    (∀ γ α β₄, PureANDChainQuadPotential γ α β₄ → γ ≤ 6) ∧
    (∀ α β₄, PureANDChainQuadPotential 6 α β₄ → 6 ≤ α) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro γ α β₄ h; linarith [h.t4_case1b, h.t4_case4]
  · intro α β₄ h; linarith [h.t4_case4, h.t4_case5_k2]


/-- **Full-`B_2` Hybrid Pair + Triplet LP Barrier (`full_b2_hybrid_triplet_barrier_4n`):**
Exact rational LP optimum for `FullB2HybridPairTripletPotential`: `(γ, α, β₂, β₃) = (4, 4, 2, 6)`
is feasible, every feasible solution satisfies `γ ≤ 4`, and at `γ = 4` every feasible solution
satisfies `4 ≤ α`. -/
theorem full_b2_hybrid_triplet_barrier_4n :
    FullB2HybridPairTripletPotential 4 4 2 6 ∧
    (∀ γ α β₂ β₃, FullB2HybridPairTripletPotential γ α β₂ β₃ → γ ≤ 4) ∧
    (∀ α β₂ β₃, FullB2HybridPairTripletPotential 4 α β₂ β₃ → 4 ≤ α) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro γ α β₂ β₃ h; linarith [h.p2_case1b, h.p2_case4_xor]
  · intro α β₂ β₃ h; linarith [h.p2_case4_xor, h.p2_case5_k2]


/-- **EXTENDED LOCAL-POTENTIAL `4n` FARKAS BARRIER (`extended_local_potential_barrier_4n`):**
Even with split `AND`/`XOR` gate weights `(wA, wX)`, degree-1 input bonus `δ`, AND hybrid pair +
triplet promises `(β₂, β₃)`, **`γ ≤ 4`** is DOUBLE-LOCKED by TWO independent Farkas duals:
1. `XOR`-gadget dual (`case4_xor_deg3 + case1b_2eqs_deg2 + norm_wA + 3 * norm_wX` ⇒ `γ ≤ 4`);
2. `AND`-gadget dual (`case4_oppAND_deg3 + case1b_1eq_1AND_deg2 + 3 * norm_wA + norm_wX` ⇒ `γ ≤ 4`);
and is tight at `(γ, wA, wX, α, β₂, β₃, δ) = (4, 1, 1, 4, 2, 6, 0)`! -/
theorem extended_local_potential_barrier_4n :
    ExtendedLocalPotential 4 1 1 4 2 6 0 ∧
    (∀ γ wA wX α β₂ β₃ δ, ExtendedLocalPotential γ wA wX α β₂ β₃ δ → γ ≤ 4) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro γ wA wX α β₂ β₃ δ h
  linarith [h.case4_xor_deg3, h.case1b_2eqs_deg2, h.norm_wA, h.norm_wX]

/-- Independent second Farkas certificate for `ExtendedLocalPotential` combining
`case4_oppAND_deg3`, `case1b_1eq_1AND_deg2`, `norm_wA`, and `norm_wX`. -/
theorem extended_local_potential_barrier_4n_and_dual {γ wA wX α β₂ β₃ δ : ℚ}
    (h : ExtendedLocalPotential γ wA wX α β₂ β₃ δ) : γ ≤ 4 := by
  linarith [h.case4_oppAND_deg3, h.case1b_1eq_1AND_deg2, h.norm_wA, h.norm_wX]


end Beyond4nFarkasBarrier

end B2FourNFloor
