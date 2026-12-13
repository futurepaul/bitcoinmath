module

public import RhoFloor.WalshDivisibilityMCFloor

/-!
# Wave 25D — Graded Degree-`d` Quotient `MC` Floor (`r_d + d - 1 ≤ C.mcSize`) & Smashing Past `MC = 256` on Bitcoin's `secp256k1` (`267 / 268 ≤ MC`)

This module promotes **Sketch 17 Experiment 2** (`Graded Degree-d Quotient MC Floor`) to break
strictly past the `MC = 256` output-dimension barrier on real 256-bit Bitcoin `secp256k1` curve
arithmetic (`secpCube7Bits`, `(secpCube7Bits, isValidSecpXBool)`, and `mulModPBits 256 Secp256k1.p`),
for EVERY unbounded-depth `MCCircuit` (unlimited free `XOR`/`XNOR`/`NOT`) and EVERY full-16-gate
`B2Circuit`:

1. **Section 1 — Graded Degree-`d` Quotient `MC` Floor (`r_d + d - 1 ≤ C.mcSize`), `B_2` Transfer,
   & Coordinate-Subcube ANF Functional Engine:**
   * Proves the prefix-gate degree bound (`mcProgram_prefix_gate_f2Degree_le`,
     `mcCircuit_prefix_gate_f2Degree_le`): in ANY unrestricted `MCCircuit n m`, the `t`-th `AND`
     gate (`0 ≤ t < C.mcSize`) has `f2Degree ≤ t + 2`, so the earliest `min (d - 1) C.mcSize`
     `AND` gates ALL lie inside `polySubspace n d` (`Poly_{≤ d}`).
   * Proves the core **Graded Degree-`d` Quotient `MC` Floor** on both arbitrary subsets
     `Ω ⊆ {0, 1}^n` (`multiOutput_mc_ge_graded_quotient_on`) and total Boolean domains
     (`multiOutput_mc_ge_graded_quotient`), together with full-`B_2` transfer
     (`multiOutput_b2_nonlinear_ge_graded_quotient`) and 1-line biorthogonal witnesses
     (`multiOutput_mc_ge_of_graded_biorthogonal`,
     `multiOutput_b2_nonlinear_ge_of_graded_biorthogonal`):
     whenever `d ≥ 1` and `Φ` kills `Poly_{≤ d}` with `r_d ≥ 1`, unconditionally
     **`r_d + d - 1 ≤ C.mcSize`** and **`r_d + d - 1 ≤ B2.nonlinearGateCount`**!
   * Defines exact Möbius/ANF linear functionals `anfCoeffAt S` and subcube pullbacks
     `subcubeAnfFunc base emb S`, proves `f2Degree_subcubeEmbed_le`, and packages the subcube ANF
     rank wrapper (`multiOutput_mc_ge_of_subcube_anf_rank`,
     `multiOutput_b2_nonlinear_ge_of_subcube_anf_rank`).

2. **Section 2 — Bit-Packed Binary-Tree Möbius + `outerProd256` Verification Engine & Concrete
   Bitcoin `secp256k1` Records (`267 / 268 / 267 ≤ MC`):**
   * Formalizes `IsMobiusPacked W k f M`, base-4 unrolled finite-difference binary-tree Möbius
     evaluators (`mobiusCube7_4`, `mobiusMulGx_4`, `mobiusLowCube_4`), the 15-step bit-parallel
     Boolean Möbius butterfly (`mobiusBitLoop`), and the bit-parallel `outerProd256` inverse
     checker — computing and kernel-verifying every `secp256k1` value directly inside Lean with
     zero unverified tables.
   * **Bitcoin `secp256k1` `x ↦ (x³ + 7) mod p` (`256 → 256`):** `k = 16` `Gx`-aligned subcube,
     `256` ANF monomials of weight `≥ 13` (`d = 12`) with full `256 × 256` `𝔽₂`-rank ⇒
     **`267 ≤ C.mcSize`** (`secp256k1_cube7_mc_ge_267`) and **`267 ≤ C.nonlinearGateCount`**
     (`secp256k1_cube7_b2_nonlinear_ge_267`) — **`+11` strictly past `n = m = 256`**!
   * **Augmented `x ↦ ((x³ + 7) mod p, isValidSecpXBool x)` (`256 → 257`):** block-triangular
     augmentation with a 12-mask weight-`≥ 13` `Low15` functional verified against
     `Low16Cert.tt16LowVal` ⇒ **`268 ≤ C.mcSize`** (`secp256k1_cube7_with_valid_mc_ge_268`) and
     **`268 ≤ C.nonlinearGateCount`** (`secp256k1_cube7_with_valid_b2_nonlinear_ge_268`) —
     **`+11` past `m = 257` and `+12` past `n = 256`**!
   * **Bitcoin `secp256k1` Prime-Field Multiplication `(a, b) ↦ (a * b) mod p` (`512 → 256`):**
     `k = 16` `(Gx, Gy_aligned + u)` subcube with `256` weight-`≥ 13` (`d = 12`) ANF monomials ⇒
     **`267 ≤ C.mcSize`** (`secp256k1_mulModP_mc_ge_267`) and **`267 ≤ C.nonlinearGateCount`**
     (`secp256k1_mulModP_b2_nonlinear_ge_267`) — smashing Wave 23C's `256` by **`+11` AND gates**!

3. **Section 3 — Exact Sharpness, Unconditional Asymptotic `MC > max(n, m)` Separation, &
   Exact Contrast With Pure Degree-2 `polyMulF2`:**
   * `gradedMonomials d m` (`d + m → m`): matching lower and upper bounds proving exact sharpness
     **`EXACT MC = m + d - 1`** for every `d ≥ 1, m ≥ 1` (`gradedMonomials_mc_exact`).
   * `cyclicMonomials n d` (`n → n`, `2 ≤ d`, `d + 2 ≤ n`): proves `n + d - 1 ≤ C.mcSize`,
     simultaneously beating `max(n, m) = n` by `d - 1` and `anfDeg - 1 = d` by `n - 1`
     (`graded_quotient_beats_output_dim`).
   * `polyMulF2_graded_deg2_zero`: proves every output of `polyMulF2 k` has `f2Degree ≤ 2`, so
     EVERY `Φ` killing `Poly_{≤ d}` (`d ≥ 2`) yields `r_d = 0`, formally establishing why Morse's
     `N3` rational-place syzygies (`WalshDivisibilityMCFloor.polyMulF2_3_mc_ge_6`) are strictly
     complementary to Graded Degree-`d` Quotient Rank.

4. **Section 4 — Unified Wave 25D Capstone (`wave25d_graded_quotient_mc_master`).**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.GradedQuotientMCFloor

open scoped BigOperators Matrix
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BeyondDegreeMCFloor
open RhoFloor.WalshDivisibilityMCFloor
open RhoFloor.Low16Cert
open RhoFloor.MAJ3SpectralPush

/-! ## Section 1: Graded Degree-`d` Quotient `MC` Floor (`r_d + d - 1 ≤ C.mcSize`), `B_2` Transfer, & Subcube ANF Engine -/

/-! ### 1.1 Prefix-Gate `𝔽₂`-Degree Bound (`f2Degree (evalGate · t) ≤ t + 2`) -/

/-- Boolean-valued function computed by each `AND` gate `t : Fin g` of an `MCProgram n g`. -/
def mcProgramGateBool {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Fin g → (Fin n → Bool) → Bool
  | 0, .empty => Fin.elim0
  | _ + 1, .gate prev line =>
      Fin.snoc (mcProgramGateBool prev)
        (fun x => line.lhs.eval (prev.allWires x) && line.rhs.eval (prev.allWires x))

/-- Boolean-valued function computed by `AND` gate `t : Fin C.mcSize` of an `MCCircuit n m`. -/
def _root_.RhoFloor.LayerSliceMCFloor.MCCircuit.evalGate {n m : ℕ} (C : MCCircuit n m)
    (x : Fin n → Bool) (t : Fin C.mcSize) : Bool :=
  mcProgramGateBool C.program t x

theorem boolFunToZ2_mcProgramGateBool {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
      boolFunToZ2 (mcProgramGateBool P t) = mcProgramGateFuns P t
  | 0, .empty, t => Fin.elim0 t
  | g + 1, .gate prev line, t => by
      refine Fin.lastCases ?_ ?_ t
      · funext x
        simp [boolFunToZ2, mcProgramGateBool, mcProgramGateFuns]
      · intro t'
        funext x
        have ih := congrFun (boolFunToZ2_mcProgramGateBool prev t') x
        simpa [boolFunToZ2, mcProgramGateBool, mcProgramGateFuns] using ih

/-- **Prefix-Gate `𝔽₂`-Degree Bound (`mcProgram_prefix_gate_f2Degree_le`):**
Gate `t` (`0`-indexed) of any `MCProgram n g` is computed by the `(t + 1)`-gate prefix subprogram,
hence by `LayerSliceMCFloor.f2Degree_le_mcSize_add_one` satisfies `f2Degree ≤ t.val + 2`. -/
theorem mcProgram_prefix_gate_f2Degree_le {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
      f2Degree (mcProgramGateBool P t) ≤ t.val + 2
  | 0, .empty, t => Fin.elim0 t
  | g + 1, .gate prev line, t => by
      refine Fin.lastCases ?_ ?_ t
      · let C' : MCCircuit n 1 :=
          ⟨g + 1, .gate prev line, fun _ => MCAffine.var (Fin.last (n + g))⟩
        have hev : (fun x => C'.eval x 0) = mcProgramGateBool (.gate prev line) (Fin.last g) := by
          funext x
          unfold C' MCCircuit.eval
          dsimp only
          rw [MCAffine.eval_var]
          simp [MCProgram.allWires, mcProgramGateBool]
        have hdeg := f2Degree_le_mcSize_add_one C'
        rw [hev] at hdeg
        simpa [C', Fin.val_last] using hdeg
      · intro t'
        simpa [mcProgramGateBool] using mcProgram_prefix_gate_f2Degree_le prev t'

/-- **Circuit Prefix-Gate `𝔽₂`-Degree Bound (`mcCircuit_prefix_gate_f2Degree_le`):**
For ANY unrestricted `C : MCCircuit n m` and EVERY gate index `t : Fin C.mcSize`,
`f2Degree (fun x => C.evalGate x t) ≤ t.val + 2`. -/
theorem mcCircuit_prefix_gate_f2Degree_le {n m : ℕ} (C : MCCircuit n m) (t : Fin C.mcSize) :
    f2Degree (fun x => C.evalGate x t) ≤ t.val + 2 :=
  mcProgram_prefix_gate_f2Degree_le C.program t

/-! ### 1.2 Degree-`≤ d` Polynomial Subspace (`polySubspace n d`) -/

/-- The subspace `Poly_{≤ d}(n) ⊆ F2Fun n` spanned by Boolean monomials of degree `≤ d`. -/
def polySubspace (n d : ℕ) : Submodule (ZMod 2) (F2Fun n) :=
  Submodule.span (ZMod 2)
    { f : F2Fun n | ∃ S : Finset (Fin n), S.card ≤ d ∧ f = monomialEvalZ2 S }

theorem monomialEvalZ2_mem_polySubspace {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ d) :
    monomialEvalZ2 S ∈ polySubspace n d :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- Every Boolean function of `f2Degree ≤ d` lies in `polySubspace n d`. -/
theorem boolFunToZ2_mem_polySubspace_of_f2Degree_le {n d : ℕ} {g : (Fin n → Bool) → Bool}
    (hdeg : f2Degree g ≤ d) :
    boolFunToZ2 g ∈ polySubspace n d := by
  have hexp : boolFunToZ2 g =
      ∑ S : Finset (Fin n), f2MonomialCoeff g S • monomialEvalZ2 S := by
    funext x
    unfold boolFunToZ2
    rw [f2_anf_expansion g x]
    simp [Finset.sum_apply, Pi.smul_apply]
  rw [hexp]
  refine Submodule.sum_mem _ fun S _ => ?_
  by_cases h0 : f2MonomialCoeff g S = 0
  · simp [h0]
  · have hcard : S.card ≤ d := f2Degree_le_iff.mp hdeg S h0
    exact Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace hcard)

/-- For every `d ≥ 1`, `affineSubspace n ≤ polySubspace n d`. -/
theorem affineSubspace_le_polySubspace {n d : ℕ} (hd : 1 ≤ d) :
    affineSubspace n ≤ polySubspace n d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨idx, rfl⟩
  refine Fin.cases ?_ ?_ idx
  · have h1 : affineBasis n 0 = monomialEvalZ2 (∅ : Finset (Fin n)) := by
      funext x; simp [affineBasis, monomialEvalZ2]
    rw [h1]
    exact monomialEvalZ2_mem_polySubspace (by simp)
  · intro i
    have hi : affineBasis n i.succ = monomialEvalZ2 ({i} : Finset (Fin n)) := by
      funext x; simp [affineBasis, monomialEvalZ2]
    rw [hi]
    exact monomialEvalZ2_mem_polySubspace (by simp [hd])

private theorem f2Degree_monomialBool_le {n : ℕ} (S : Finset (Fin n)) :
    f2Degree (fun x : Fin n → Bool => decide (S ⊆ boolSupp x)) ≤ S.card := by
  rw [f2Degree_le_iff]
  intro T hne
  have hfn : ∀ x : Fin n → Bool,
      boolToZ2 (decide (S ⊆ boolSupp x)) =
        ∑ A : Finset (Fin n), (if A = S then (1 : ZMod 2) else 0) * monomialEvalZ2 A x := fun x => by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      monomialEvalZ2_eq_ite]
    by_cases h : S ⊆ boolSupp x <;> simp [h, boolToZ2]
  have hc := f2MonomialCoeff_of_anf_sum (fun A => if A = S then 1 else 0)
    (fun x => decide (S ⊆ boolSupp x)) hfn T
  rw [hc] at hne
  by_cases hTS : T = S
  · subst hTS; exact le_rfl
  · simp [hTS] at hne

/-- Killing `polySubspace n d` is equivalent to killing every Boolean function of `f2Degree ≤ d`. -/
theorem polySubspace_le_ker_iff_kills_f2Degree {n d : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Φ : F2Fun n →ₗ[ZMod 2] V) :
    polySubspace n d ≤ LinearMap.ker Φ ↔
      ∀ g : (Fin n → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0 := by
  constructor
  · intro hker g hdeg
    exact LinearMap.mem_ker.mp (hker (boolFunToZ2_mem_polySubspace_of_f2Degree_le hdeg))
  · intro hkill
    apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hmon : monomialEvalZ2 S = boolFunToZ2 (fun x : Fin n → Bool => decide (S ⊆ boolSupp x)) := by
      funext x
      unfold boolFunToZ2
      rw [monomialEvalZ2_eq_ite]
      by_cases h : S ⊆ boolSupp x <;> simp [h, boolToZ2]
    rw [hmon]
    exact hkill _ ((f2Degree_monomialBool_le S).trans hS)

private theorem finrank_span_range_le_gq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ m := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
  have hrange : Submodule.span (ZMod 2) (Set.range v) = LinearMap.range ψ := by
    ext x
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    rfl
  rw [hrange]
  calc Module.finrank (ZMod 2) (LinearMap.range ψ)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = m := by simp

private theorem module_finite_span_range_gq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_smul, Finset.smul_sum] }
  have hrange : Submodule.span (ZMod 2) (Set.range v) = LinearMap.range ψ := by
    ext x
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    rfl
  rw [hrange]
  exact Module.Finite.range ψ

/-! ### 1.3 Core Graded Degree-`d` Quotient `MC` Floor (`r_d + d - 1 ≤ C.mcSize`) & `B_2` Transfer -/

/-- **Partial-Domain Graded Degree-`d` Quotient `MC` Floor (`multiOutput_mc_ge_graded_quotient_on`):**
Let `d ≥ 1`, let `Φ : F2Fun n →ₗ[ZMod 2] V` kill every Boolean function of `f2Degree ≤ d` and
depend only on values inside a subset `Ω ⊆ {0, 1}^n`, and let `C : MCCircuit n m` agree with `F`
on `Ω`. Whenever `r_d := finrank (span {Φ(F_j)}) ≥ 1`, unconditionally **`r_d + d - 1 ≤ C.mcSize`**! -/
theorem multiOutput_mc_ge_graded_quotient_on {n m d : ℕ} (hd : 1 ≤ d)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Φ : F2Fun n →ₗ[ZMod 2] V)
    (hKill : ∀ g : (Fin n → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0)
    (Ω : Set (Fin n → Bool))
    (hSupp : ∀ f g : F2Fun n, (∀ x ∈ Ω, f x = g x) → Φ f = Φ g)
    (F : (Fin n → Bool) → (Fin m → Bool))
    (C : MCCircuit n m) (hC : ∀ x ∈ Ω, ∀ j, C.eval x j = F x j)
    (hpos : 1 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))
      + d - 1 ≤ C.mcSize := by
  have hkerPoly : polySubspace n d ≤ LinearMap.ker Φ :=
    (polySubspace_le_ker_iff_kills_f2Degree Φ).mpr hKill
  have hkerAff : affineSubspace n ≤ LinearMap.ker Φ :=
    (affineSubspace_le_polySubspace hd).trans hkerPoly
  let tailGates : Fin (C.mcSize - (d - 1)) → V := fun s =>
    Φ (mcProgramGateFuns C.program ⟨(d - 1) + s.val, by omega⟩)
  have hle :
      Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)) ≤
      Submodule.span (ZMod 2) (Set.range tailGates) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hΦeq : Φ (boolFunToZ2 fun x => F x j) = Φ (boolFunToZ2 fun x => C.eval x j) :=
      hSupp _ _ fun x hx => by simp [boolFunToZ2, hC x hx j]
    dsimp only
    rw [hΦeq]
    have hmem : boolFunToZ2 (fun x => C.eval x j) ∈ mcProgramWireSpace C.program :=
      mcCircuit_outputs_mem_wireSpace C j
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, g, hg, hag⟩
    rw [← hag, map_add, LinearMap.mem_ker.mp (hkerAff ha), zero_add]
    rcases (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp hg with ⟨coeff, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    by_cases ht : t.val < d - 1
    · have hdeg : f2Degree (mcProgramGateBool C.program t) ≤ d :=
        (mcProgram_prefix_gate_f2Degree_le C.program t).trans (by omega)
      rw [← boolFunToZ2_mcProgramGateBool, hKill _ hdeg, smul_zero]
      exact Submodule.zero_mem _
    · have hs : t.val - (d - 1) < C.mcSize - (d - 1) := by omega
      have hidx : (⟨(d - 1) + (t.val - (d - 1)), by omega⟩ : Fin C.mcSize) = t :=
        Fin.ext (by dsimp only; omega)
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t.val - (d - 1), hs⟩, ?_⟩)
      dsimp only [tailGates]
      rw [hidx]
  have _ : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (Set.range tailGates)) :=
    module_finite_span_range_gq tailGates
  have hfin : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j))) ≤
      C.mcSize - (d - 1) :=
    (Submodule.finrank_mono hle).trans (finrank_span_range_le_gq tailGates)
  omega

/-- **Total-Domain Graded Degree-`d` Quotient `MC` Floor (`multiOutput_mc_ge_graded_quotient`):**
For ANY `d ≥ 1` and ANY `Φ : F2Fun n →ₗ[ZMod 2] V` killing every Boolean function of
`f2Degree ≤ d`, if `r_d := finrank (span {Φ(F_j)}) ≥ 1`, then every unrestricted `MCCircuit n m`
computing `F` satisfies **`r_d + d - 1 ≤ C.mcSize`**! -/
theorem multiOutput_mc_ge_graded_quotient {n m d : ℕ} (hd : 1 ≤ d)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Φ : F2Fun n →ₗ[ZMod 2] V)
    (hKill : ∀ g : (Fin n → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0)
    (F : (Fin n → Bool) → (Fin m → Bool))
    (C : MCCircuit n m) (hC : ∀ x j, C.eval x j = F x j)
    (hpos : 1 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))
      + d - 1 ≤ C.mcSize :=
  multiOutput_mc_ge_graded_quotient_on hd Φ hKill Set.univ
    (fun _ _ h => by congr 1; funext x; exact h x trivial) F C (fun x _ j => hC x j) hpos

/-- **Full-`B_2` Transfer of the Graded Degree-`d` Quotient `MC` Floor:**
Every unrestricted full-16-gate `B2Circuit n m` computing `F` satisfies
**`r_d + d - 1 ≤ C.nonlinearGateCount`**! -/
theorem multiOutput_b2_nonlinear_ge_graded_quotient {n m d : ℕ} (hd : 1 ≤ d)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Φ : F2Fun n →ₗ[ZMod 2] V)
    (hKill : ∀ g : (Fin n → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0)
    (F : (Fin n → Bool) → (Fin m → Bool))
    (C : B2Circuit n m) (hC : ∀ x j, C.eval x j = F x j)
    (hpos : 1 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))
      + d - 1 ≤ C.nonlinearGateCount := by
  let M : MCCircuit n m := b2Circuit_to_mcCircuit C
  have hM : ∀ x j, M.eval x j = F x j := fun x j =>
    (congrFun (b2Circuit_to_mcCircuit_eval C x) j).trans (hC x j)
  have h := multiOutput_mc_ge_graded_quotient hd Φ hKill F M hM hpos
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- **Graded Degree-`d` Biorthogonal-Witness `MC` Floor (`multiOutput_mc_ge_of_graded_biorthogonal`):**
Given `r ≥ 1`, `d ≥ 1`, `r` linear functionals `L_0, ..., L_{r-1}` each vanishing on every Boolean
function of `f2Degree ≤ d`, and `outIdx : Fin r → Fin m` satisfying `L i (F_{outIdx j}) = δ_{i, j}`,
every unrestricted `MCCircuit n m` computing `F` satisfies **`r + d - 1 ≤ C.mcSize`**! -/
theorem multiOutput_mc_ge_of_graded_biorthogonal {n m r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (L : Fin r → (F2Fun n →ₗ[ZMod 2] ZMod 2))
    (hKill : ∀ (i : Fin r) (g : (Fin n → Bool) → Bool), f2Degree g ≤ d → L i (boolFunToZ2 g) = 0)
    (F : (Fin n → Bool) → (Fin m → Bool)) (outIdx : Fin r → Fin m)
    (hbiorth : ∀ i j : Fin r,
      L i (boolFunToZ2 (fun x => F x (outIdx j))) = if i = j then 1 else 0)
    (C : MCCircuit n m) (hC : ∀ x j, C.eval x j = F x j) :
    r + d - 1 ≤ C.mcSize := by
  let Φ : F2Fun n →ₗ[ZMod 2] (Fin r → ZMod 2) := LinearMap.pi L
  have hKillΦ : ∀ g : (Fin n → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0 := by
    intro g hdeg
    funext i
    exact hKill i g hdeg
  have hspan_top :
      (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) ≤
      Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)) := by
    intro v _
    have hv : v = ∑ c : Fin r, v c • Φ (boolFunToZ2 fun x => F x (outIdx c)) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ c : Fin r, v c * Φ (boolFunToZ2 fun x => F x (outIdx c)) i =
          if c = i then v i else 0 := fun c => by
        change v c * L i (boolFunToZ2 fun x => F x (outIdx c)) = _
        rw [hbiorth i c]
        by_cases hci : c = i
        · subst hci; simp
        · have hic : i ≠ c := Ne.symm hci
          simp [hci, hic]
      simp_rw [hterm]
      simp
    rw [hv]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨outIdx c, rfl⟩)
  have _ : Module.Finite (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j))) :=
    module_finite_span_range_gq _
  have hrle : r ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j))) := by
    have h1 := Submodule.finrank_mono hspan_top
    simpa using h1
  have hq := multiOutput_mc_ge_graded_quotient hd Φ hKillΦ F C hC (hr.trans hrle)
  omega

/-- **Full-`B_2` Transfer of `multiOutput_mc_ge_of_graded_biorthogonal`:**
Every unrestricted `B2Circuit n m` computing `F` satisfies **`r + d - 1 ≤ C.nonlinearGateCount`**! -/
theorem multiOutput_b2_nonlinear_ge_of_graded_biorthogonal {n m r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (L : Fin r → (F2Fun n →ₗ[ZMod 2] ZMod 2))
    (hKill : ∀ (i : Fin r) (g : (Fin n → Bool) → Bool), f2Degree g ≤ d → L i (boolFunToZ2 g) = 0)
    (F : (Fin n → Bool) → (Fin m → Bool)) (outIdx : Fin r → Fin m)
    (hbiorth : ∀ i j : Fin r,
      L i (boolFunToZ2 (fun x => F x (outIdx j))) = if i = j then 1 else 0)
    (C : B2Circuit n m) (hC : ∀ x j, C.eval x j = F x j) :
    r + d - 1 ≤ C.nonlinearGateCount := by
  let M : MCCircuit n m := b2Circuit_to_mcCircuit C
  have hM : ∀ x j, M.eval x j = F x j := fun x j =>
    (congrFun (b2Circuit_to_mcCircuit_eval C x) j).trans (hC x j)
  have h := multiOutput_mc_ge_of_graded_biorthogonal hr hd L hKill F outIdx hbiorth M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ### 1.4 Exact Subcube Möbius-Sum Functional (`anfCoeffAt`, `subcubeAnfFunc`) & Subcube Wrapper -/

/-- Exact `ZMod 2`-linear Möbius/ANF coefficient functional `f ↦ ∑_{u ∈ f2Cube S} f(u)`. -/
def anfCoeffAt {k : ℕ} (S : Finset (Fin k)) : F2Fun k →ₗ[ZMod 2] ZMod 2 where
  toFun := fun f => ∑ x ∈ f2Cube S, f x
  map_add' := fun f g => by simp [Finset.sum_add_distrib]
  map_smul' := fun r f => by simp [Finset.mul_sum]

@[simp] theorem anfCoeffAt_boolFunToZ2 {k : ℕ} (S : Finset (Fin k)) (g : (Fin k → Bool) → Bool) :
    anfCoeffAt S (boolFunToZ2 g) = f2MonomialCoeff g S := rfl

/-- `anfCoeffAt S` vanishes identically on every Boolean function of `f2Degree ≤ d < S.card`. -/
theorem anfCoeffAt_eq_zero_of_f2Degree_le {k d : ℕ} {S : Finset (Fin k)} (hS : d < S.card)
    {g : (Fin k → Bool) → Bool} (hdeg : f2Degree g ≤ d) :
    anfCoeffAt S (boolFunToZ2 g) = 0 := by
  by_contra hne
  have hle : S.card ≤ d := f2Degree_le_iff.mp hdeg S hne
  omega

/-- Linear restriction map pulling back `F2Fun N` along the coordinate subcube `(base, emb)`. -/
noncomputable def subcubePullback {N k : ℕ} (base : Fin N → Bool) (emb : Fin k ↪ Fin N) :
    F2Fun N →ₗ[ZMod 2] F2Fun k where
  toFun := fun f y => f (subcubeEmbed base emb y)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Coordinate-subcube restriction never increases `f2Degree`. -/
theorem f2Degree_subcubeEmbed_le {N k : ℕ} (base : Fin N → Bool) (emb : Fin k ↪ Fin N)
    (g : (Fin N → Bool) → Bool) :
    f2Degree (fun y : Fin k → Bool => g (subcubeEmbed base emb y)) ≤ f2Degree g := by
  classical
  rw [f2Degree_le_iff]
  intro S hne
  have hmon : ∀ (A : Finset (Fin N)) (y : Fin k → Bool),
      monomialEvalZ2 A (subcubeEmbed base emb y) =
        (∏ i ∈ A.filter (fun i => ¬ ∃ j : Fin k, emb j = i), boolToZ2 (base i)) *
        monomialEvalZ2 (A.preimage emb (fun _ _ _ _ h => emb.injective h)) y := fun A y => by
    unfold monomialEvalZ2
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun i => ∃ j : Fin k, emb j = i)]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hnot := (Finset.mem_filter.mp hi).2
      simp [subcubeEmbed, hnot]
    · refine Finset.prod_bij (fun i hi => (Finset.mem_filter.mp hi).2.choose) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        exact Finset.mem_preimage.mpr (by rw [hi'.2.choose_spec]; exact hi'.1)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2.choose_spec
        have h2 := (Finset.mem_filter.mp hi₂).2.choose_spec
        rw [← h1, ← h2, heq]
      · intro j hj
        have hmem : emb j ∈ A := Finset.mem_preimage.mp hj
        have hex : ∃ j' : Fin k, emb j' = emb j := ⟨j, rfl⟩
        refine ⟨emb j, Finset.mem_filter.mpr ⟨hmem, hex⟩, ?_⟩
        exact emb.injective hex.choose_spec
      · intro i hi
        have hex := (Finset.mem_filter.mp hi).2
        simp [subcubeEmbed, hex]
  have hcoeff : f2MonomialCoeff (fun y => g (subcubeEmbed base emb y)) S =
      ∑ A : Finset (Fin N),
        f2MonomialCoeff g A *
        (∏ i ∈ A.filter (fun i => ¬ ∃ j : Fin k, emb j = i), boolToZ2 (base i)) *
        (if A.preimage emb (fun _ _ _ _ h => emb.injective h) = S then 1 else 0) := by
    unfold f2MonomialCoeff
    have hexp : ∀ y : Fin k → Bool,
        boolToZ2 (g (subcubeEmbed base emb y)) =
          ∑ A : Finset (Fin N),
            (f2MonomialCoeff g A *
              (∏ i ∈ A.filter (fun i => ¬ ∃ j : Fin k, emb j = i), boolToZ2 (base i))) *
            monomialEvalZ2 (A.preimage emb (fun _ _ _ _ h => emb.injective h)) y := fun y => by
      rw [f2_anf_expansion g (subcubeEmbed base emb y)]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hmon A y]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.mul_sum, f2MonomialCoeff_monomial]
    rfl
  rw [hcoeff] at hne
  by_contra hgt
  apply hne
  refine Finset.sum_eq_zero fun A _ => ?_
  by_cases hA0 : f2MonomialCoeff g A = 0
  · simp [hA0]
  · have hAdeg : A.card ≤ f2Degree g := f2Degree_le_iff.mp le_rfl A hA0
    have hpre_le : (A.preimage emb (fun _ _ _ _ h => emb.injective h)).card ≤ A.card := by
      have himg : (A.preimage emb (fun _ _ _ _ h => emb.injective h)).image emb ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact Finset.mem_preimage.mp hj
      rw [← Finset.card_image_of_injective _ emb.injective]
      exact Finset.card_le_card himg
    have hneS : A.preimage emb (fun _ _ _ _ h => emb.injective h) ≠ S := by
      intro heq
      rw [heq] at hpre_le
      omega
    simp [hneS]

/-- Subcube ANF coefficient functional on `F2Fun N`: restricts to `(base, emb)` then takes
`anfCoeffAt S`. -/
noncomputable def subcubeAnfFunc {N k : ℕ} (base : Fin N → Bool) (emb : Fin k ↪ Fin N)
    (S : Finset (Fin k)) : F2Fun N →ₗ[ZMod 2] ZMod 2 :=
  (anfCoeffAt S).comp (subcubePullback base emb)

@[simp] theorem subcubeAnfFunc_apply {N k : ℕ} (base : Fin N → Bool) (emb : Fin k ↪ Fin N)
    (S : Finset (Fin k)) (f : F2Fun N) :
    subcubeAnfFunc base emb S f = anfCoeffAt S (fun y => f (subcubeEmbed base emb y)) := rfl

/-- Every subcube ANF functional of degree `S.card > d` vanishes on EVERY `N`-variable Boolean
function of `f2Degree ≤ d`. -/
theorem subcubeAnfFunc_eq_zero_of_f2Degree_le {N k d : ℕ} (base : Fin N → Bool)
    (emb : Fin k ↪ Fin N) {S : Finset (Fin k)} (hS : d < S.card)
    {g : (Fin N → Bool) → Bool} (hdeg : f2Degree g ≤ d) :
    subcubeAnfFunc base emb S (boolFunToZ2 g) = 0 := by
  change anfCoeffAt S (boolFunToZ2 fun y => g (subcubeEmbed base emb y)) = 0
  exact anfCoeffAt_eq_zero_of_f2Degree_le hS ((f2Degree_subcubeEmbed_le base emb g).trans hdeg)

/-- High-degree (`> d`) subcube ANF projection map on `F2Fun N`. -/
noncomputable def subcubeHighDegAnfMap {N k : ℕ} (base : Fin N → Bool) (emb : Fin k ↪ Fin N)
    (d : ℕ) : F2Fun N →ₗ[ZMod 2] ({ S : Finset (Fin k) // d < S.card } → ZMod 2) :=
  LinearMap.pi fun S => subcubeAnfFunc base emb S.val

/-- **Subcube-Restriction Graded ANF-Rank `MC` Floor (`multiOutput_mc_ge_of_subcube_anf_rank`):**
If the high-degree (`> d`) ANF matrix of `F` restricted to ANY `k`-dimensional coordinate subcube
`(base, emb)` has `𝔽₂`-rank `r ≥ 1` (with `d ≥ 1`), then **`r + d - 1 ≤ C.mcSize`**! -/
theorem multiOutput_mc_ge_of_subcube_anf_rank {N k m d : ℕ} (hd : 1 ≤ d)
    (base : Fin N → Bool) (emb : Fin k ↪ Fin N)
    (F : (Fin N → Bool) → (Fin m → Bool))
    (C : MCCircuit N m) (hC : ∀ x j, C.eval x j = F x j)
    (hpos : 1 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range fun j : Fin m => subcubeHighDegAnfMap base emb d (boolFunToZ2 fun x => F x j)))) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range fun j : Fin m => subcubeHighDegAnfMap base emb d (boolFunToZ2 fun x => F x j)))
      + d - 1 ≤ C.mcSize :=
  multiOutput_mc_ge_graded_quotient hd (subcubeHighDegAnfMap base emb d)
    (fun g hdeg => by
      funext S
      exact subcubeAnfFunc_eq_zero_of_f2Degree_le base emb S.property hdeg)
    F C hC hpos

/-- Full-`B_2` nonlinear-gate corollary of `multiOutput_mc_ge_of_subcube_anf_rank`. -/
theorem multiOutput_b2_nonlinear_ge_of_subcube_anf_rank {N k m d : ℕ} (hd : 1 ≤ d)
    (base : Fin N → Bool) (emb : Fin k ↪ Fin N)
    (F : (Fin N → Bool) → (Fin m → Bool))
    (C : B2Circuit N m) (hC : ∀ x j, C.eval x j = F x j)
    (hpos : 1 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range fun j : Fin m => subcubeHighDegAnfMap base emb d (boolFunToZ2 fun x => F x j)))) :
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range fun j : Fin m => subcubeHighDegAnfMap base emb d (boolFunToZ2 fun x => F x j)))
      + d - 1 ≤ C.nonlinearGateCount :=
  multiOutput_b2_nonlinear_ge_graded_quotient hd (subcubeHighDegAnfMap base emb d)
    (fun g hdeg => by
      funext S
      exact subcubeAnfFunc_eq_zero_of_f2Degree_le base emb S.property hdeg)
    F C hC hpos

/-! ## Section 2: Bit-Packed Binary-Tree Möbius + `outerProd256` Engine & Bitcoin `secp256k1` `MC ≥ 267 / 268` Breakthroughs -/

/-! ### 2.1 Bit-Packed Möbius Invariant (`IsMobiusPacked`), Subcube Coordinates, & Bit-Parallel `outerProd256` -/

/-- Convert a `k`-bit bitmask `mask : ℕ` into its subset `Finset (Fin k)`. -/
def maskToFinset (k mask : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k => mask.testBit i.val = true

/-- Computable Hamming weight (popcount) of the low `k` bits of `mask`. -/
def natPopcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, mask => natPopcount k mask + if mask.testBit k then 1 else 0

theorem card_maskToFinset (k mask : ℕ) : (maskToFinset k mask).card = natPopcount k mask := by
  induction k with
  | zero => simp [maskToFinset, natPopcount]
  | succ k ih =>
      unfold maskToFinset natPopcount
      rw [← ih]
      unfold maskToFinset
      have hcard :
          ((Finset.univ : Finset (Fin (k + 1))).filter fun i => mask.testBit i.val = true).card =
          ∑ i : Fin (k + 1), if mask.testBit i.val then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard' :
          ((Finset.univ : Finset (Fin k)).filter fun i => mask.testBit i.val = true).card =
          ∑ i : Fin k, if mask.testBit i.val then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      rw [hcard, hcard', Fin.sum_univ_castSucc]
      simp

private theorem z2_add_self_gq (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem testBit_add_two_pow_of_lt (a k i : ℕ) (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit i = if i = k then true else a.testBit i := by
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq,
      show a + 2 ^ i = a + 1 * 2 ^ i by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt ha]
    decide
  · simp only [hik, ↓reduceIte]
    by_cases hlt : i < k
    · have hpow : 2 ^ k = (2 * 2 ^ (k - i - 1)) * 2 ^ i := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
    · have hgt : k + 1 ≤ i := by omega
      have hlt1 : a + 2 ^ k < 2 ^ i := by
        have h1 : a + 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hgt)
      have hlt2 : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem testBit_and_mask_eq_self_iff (u mask : ℕ) :
    (u &&& mask) = u ↔ ∀ i : ℕ, u.testBit i = true → mask.testBit i = true := by
  constructor
  · intro h i hui
    have hb := congrArg (fun n => n.testBit i) h
    rw [Nat.testBit_and, hui, Bool.true_and] at hb
    exact hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hu : u.testBit i
    · simp
    · simp [h i hu]

private theorem le_of_and_eq_self {u mask : ℕ} (h : (u &&& mask) = u) : u ≤ mask := by
  rw [← h]
  exact Nat.and_le_right

/-- Bit-packed `k`-variable Möbius transform invariant with slot width `W`:
`M < 2 ^ (W * 2 ^ k)` and slot `mask` (`0 ≤ mask < 2^k`) holds the `W`-bit XOR of `f u` over all
submasks `u ⊆ mask` (`(u &&& mask) == u`). -/
def IsMobiusPacked (W k : ℕ) (f : ℕ → ℕ) (M : ℕ) : Prop :=
  M < 2 ^ (W * 2 ^ k) ∧
  ∀ (mask b : ℕ), mask < 2 ^ k → b < W →
    boolToZ2 (M.testBit (W * mask + b)) =
      ∑ u ∈ (Finset.range (2 ^ k)).filter (fun u => (u &&& mask) == u),
        boolToZ2 ((f u).testBit b)

theorem isMobiusPacked_zero (W : ℕ) (f : ℕ → ℕ) (hf : f 0 < 2 ^ W) :
    IsMobiusPacked W 0 f (f 0) := by
  refine ⟨by simpa using hf, fun mask b hmask _ => ?_⟩
  have hm0 : mask = 0 := by simpa using hmask
  subst hm0
  have hfilt : (Finset.range (2 ^ 0)).filter (fun u => (u &&& 0) == u) = {0} := by decide
  rw [hfilt]
  simp

theorem isMobiusPacked_step (W k : ℕ) (f : ℕ → ℕ) (mLo mHi : ℕ)
    (hLo : IsMobiusPacked W k (fun u => f u) mLo)
    (hHi : IsMobiusPacked W k (fun u => f (u + 2 ^ k)) mHi) :
    IsMobiusPacked W (k + 1) f (mLo ||| ((mLo ^^^ mHi) <<< (W * 2 ^ k))) := by
  have hxor_lt : mLo ^^^ mHi < 2 ^ (W * 2 ^ k) := Nat.xor_lt_two_pow hLo.1 hHi.1
  have hpow2 : W * 2 ^ (k + 1) = W * 2 ^ k + W * 2 ^ k := by rw [pow_succ]; ring
  have hlo_lt2 : mLo < 2 ^ (W * 2 ^ (k + 1)) :=
    lt_of_lt_of_le hLo.1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hsh_lt2 : (mLo ^^^ mHi) <<< (W * 2 ^ k) < 2 ^ (W * 2 ^ (k + 1)) := by
    rw [Nat.shiftLeft_eq, hpow2, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hxor_lt (Nat.two_pow_pos _)
  refine ⟨Nat.or_lt_two_pow hlo_lt2 hsh_lt2, fun mask b hmask hb => ?_⟩
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hlt : mask < 2 ^ k
  · have hpos : W * mask + b < W * 2 ^ k := by
      have : W * (mask + 1) ≤ W * 2 ^ k := Nat.mul_le_mul_left W hlt
      nlinarith
    have hge_false : ¬ (W * 2 ^ k ≤ W * mask + b) := by omega
    simp only [hge_false, decide_false, Bool.false_and, Bool.or_false]
    rw [hLo.2 mask b hlt hb]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hu, hand⟩
      exact ⟨lt_trans hu (by rw [pow_succ]; have := Nat.two_pow_pos k; omega), hand⟩
    · rintro ⟨_, hand⟩
      have hule : u ≤ mask := le_of_and_eq_self hand
      exact ⟨by omega, hand⟩
  · set mask' := mask - 2 ^ k
    have hm_eq : mask = mask' + 2 ^ k := by omega
    have hm'_lt : mask' < 2 ^ k := by rw [pow_succ, mul_two] at hmask; omega
    have hge : W * 2 ^ k ≤ W * mask + b := by
      have : W * 2 ^ k ≤ W * mask := Nat.mul_le_mul_left W (by omega)
      omega
    have hlo_bit : mLo.testBit (W * mask + b) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hLo.1 (Nat.pow_le_pow_right (by decide) hge))
    have hsub : W * mask + b - W * 2 ^ k = W * mask' + b := by
      rw [hm_eq]; have : W * (mask' + 2 ^ k) = W * mask' + W * 2 ^ k := by ring
      omega
    simp only [hlo_bit, hge, decide_true, Bool.true_and, Bool.false_or, hsub, Nat.testBit_xor,
      boolToZ2_xor]
    rw [hLo.2 mask' b hm'_lt hb, hHi.2 mask' b hm'_lt hb]
    have hrange_split : Finset.range (2 ^ (k + 1)) =
        Finset.range (2 ^ k) ∪ (Finset.range (2 ^ k)).image (fun u => u + 2 ^ k) := by
      ext u
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hu
        by_cases huk : u < 2 ^ k
        · exact Or.inl huk
        · exact Or.inr ⟨u - 2 ^ k, by rw [pow_succ, mul_two] at hu; omega, by omega⟩
      · rintro (hu | ⟨u', hu', rfl⟩)
        · rw [pow_succ, mul_two]; omega
        · rw [pow_succ, mul_two]; omega
    have hdisj : Disjoint (Finset.range (2 ^ k))
        ((Finset.range (2 ^ k)).image (fun u => u + 2 ^ k)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_range, Finset.mem_image] at hu1 hu2
      rcases hu2 with ⟨_, _, rfl⟩; omega
    rw [hrange_split, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
    congr 1
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hu, hand⟩
        refine ⟨hu, (testBit_and_mask_eq_self_iff u mask).mpr fun i hui => ?_⟩
        rw [hm_eq, testBit_add_two_pow_of_lt mask' k i hm'_lt]
        split_ifs
        · rfl
        · exact (testBit_and_mask_eq_self_iff u mask').mp hand i hui
      · rintro ⟨hu, hand⟩
        refine ⟨hu, (testBit_and_mask_eq_self_iff u mask').mpr fun i hui => ?_⟩
        have hmi := (testBit_and_mask_eq_self_iff u mask).mp hand i hui
        rw [hm_eq, testBit_add_two_pow_of_lt mask' k i hm'_lt] at hmi
        by_cases hik : i = k
        · subst hik
          rw [Nat.testBit_lt_two_pow hu] at hui
          cases hui
        · simpa [hik] using hmi
    · rw [Finset.filter_image]
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hu, hand⟩
        refine ⟨hu, (testBit_and_mask_eq_self_iff (u + 2 ^ k) mask).mpr fun i hui => ?_⟩
        rw [testBit_add_two_pow_of_lt u k i hu] at hui
        rw [hm_eq, testBit_add_two_pow_of_lt mask' k i hm'_lt]
        split_ifs with hik
        · rfl
        · exact (testBit_and_mask_eq_self_iff u mask').mp hand i (by simpa [hik] using hui)
      · rintro ⟨hu, hand⟩
        refine ⟨hu, (testBit_and_mask_eq_self_iff u mask').mpr fun i hui => ?_⟩
        have hui' : (u + 2 ^ k).testBit i = true := by
          rw [testBit_add_two_pow_of_lt u k i hu]
          by_cases hik : i = k
          · simp [hik]
          · simp [hik, hui]
        have hmi := (testBit_and_mask_eq_self_iff (u + 2 ^ k) mask).mp hand i hui'
        rw [hm_eq, testBit_add_two_pow_of_lt mask' k i hm'_lt] at hmi
        by_cases hik : i = k
        · subst hik
          rw [Nat.testBit_lt_two_pow hu] at hui
          cases hui
        · simpa [hik] using hmi

private theorem decodeNat_lt_two_pow_gq {w : ℕ} (x : Fin w → Bool) : decodeNat x < 2 ^ w := by
  induction w with
  | zero => simp [decodeNat]
  | succ w ih =>
      unfold decodeNat
      rw [Fin.sum_univ_castSucc]
      have hprev : (∑ i : Fin w, if x i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ w :=
        ih (fun i => x i.castSucc)
      have hlast : (if x (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
        split_ifs <;> simp
      rw [pow_succ, mul_two]
      omega

private theorem encodeNat_decodeNat_gq {w : ℕ} (x : Fin w → Bool) :
    encodeNat w (decodeNat x) = x := by
  have hinj : Function.Injective (fun t : Fin (2 ^ w) => encodeNat w t.val) := by
    intro a b hab; dsimp only at hab
    exact Fin.ext (by rw [← decodeNat_encodeNat w a.val a.isLt, ← decodeNat_encodeNat w b.val b.isLt, hab])
  have hbij : Function.Bijective (fun t : Fin (2 ^ w) => encodeNat w t.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  obtain ⟨t, ht⟩ := hbij.2 x
  rw [← ht, decodeNat_encodeNat w t.val t.isLt]

/-- **Bridge from `IsMobiusPacked` to `anfCoeffAt`:**
Slot `(mask, b)` of any `IsMobiusPacked W k f M` equals the exact `ZMod 2` Möbius/ANF coefficient
`anfCoeffAt (maskToFinset k mask)` of `y ↦ (f (decodeNat y)).testBit b`. -/
theorem isMobiusPacked_eq_anfCoeffAt {W k : ℕ} {f : ℕ → ℕ} {M : ℕ}
    (hM : IsMobiusPacked W k f M) (mask b : ℕ) (hmask : mask < 2 ^ k) (hb : b < W) :
    boolToZ2 (M.testBit (W * mask + b)) =
      anfCoeffAt (maskToFinset k mask)
        (boolFunToZ2 fun y : Fin k → Bool => (f (decodeNat y)).testBit b) := by
  rw [hM.2 mask b hmask hb]
  unfold anfCoeffAt boolFunToZ2
  dsimp only
  refine Finset.sum_bij (fun u _ => encodeNat k u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq] at hu
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, maskToFinset]
    intro j hj
    cases hb_j : u.testBit j.val
    · exact hb_j
    · exfalso
      apply hj
      exact (testBit_and_mask_eq_self_iff u mask).mp hu.2 j.val hb_j
  · intro u₁ hu₁ u₂ hu₂ heq
    have h1 : u₁ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hu₁).1
    have h2 : u₂ < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hu₂).1
    rw [← decodeNat_encodeNat k u₁ h1, ← decodeNat_encodeNat k u₂ h2, heq]
  · intro y hy
    refine ⟨decodeNat y, ?_, encodeNat_decodeNat_gq y⟩
    simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
    refine ⟨decodeNat_lt_two_pow_gq y, (testBit_and_mask_eq_self_iff _ _).mpr fun i hi => ?_⟩
    by_cases hik : i < k
    · have hy_i : y ⟨i, hik⟩ = true := by
        have h1 := congrFun (encodeNat_decodeNat_gq y) ⟨i, hik⟩
        simpa [encodeNat, hi] using h1.symm
      by_contra hnot
      have hmem : (⟨i, hik⟩ : Fin k) ∉ maskToFinset k mask := by
        simp [maskToFinset, hnot]
      have hfalse := (Finset.mem_filter.mp hy).2 ⟨i, hik⟩ hmem
      rw [hy_i] at hfalse
      cases hfalse
    · have hlt : decodeNat y < 2 ^ i :=
        lt_of_lt_of_le (decodeNat_lt_two_pow_gq y) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hi
      cases hi
  · intro u hu
    have hlt : u < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    rw [decodeNat_encodeNat k u hlt]

/-! #### Coordinate-Subcube Embeddings (`lowBitsEmb` & `rightLowBitsEmb`) -/

/-- Embedding of the lowest `k` coordinates into `Fin N` (`k ≤ N`). -/
def lowBitsEmb (N k : ℕ) (hk : k ≤ N) : Fin k ↪ Fin N :=
  ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩

/-- Embedding of the lowest `k` bits of the RIGHT operand into `Fin (256 + 256)` (`k ≤ 256`). -/
def rightLowBitsEmb (k : ℕ) (hk : k ≤ 256) : Fin k ↪ Fin (256 + 256) :=
  ⟨fun j => Fin.natAdd 256 ⟨j.val, by omega⟩, fun a b h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)⟩

theorem decodeNat_subcubeEmbed_lowBits (N k : ℕ) (hk : k ≤ N) (x₀ : ℕ)
    (hx₀_lt : x₀ < 2 ^ N) (hx₀_low : ∀ j : Fin k, x₀.testBit j.val = false)
    (y : Fin k → Bool) :
    decodeNat (subcubeEmbed (encodeNat N x₀) (lowBitsEmb N k hk) y) = x₀ + decodeNat y := by
  classical
  have hx₀_eq : decodeNat (encodeNat N x₀) = x₀ := decodeNat_encodeNat N x₀ hx₀_lt
  conv_rhs => rw [← hx₀_eq]
  unfold decodeNat
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < k)]
  have hRHS_x :
      (∑ i : Fin N, if encodeNat N x₀ i = true then 2 ^ i.val else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < k),
        if encodeNat N x₀ i = true then 2 ^ i.val else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < k)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k),
        if encodeNat N x₀ i = true then 2 ^ i.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i.val < k := (Finset.mem_filter.mp hi).2
      have hb : encodeNat N x₀ i = false := hx₀_low ⟨i.val, hik⟩
      simp [hb]
    rw [hzero, zero_add]
  rw [hRHS_x]
  rw [add_comm (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k), _)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hnot : ¬ i.val < k := (Finset.mem_filter.mp hi).2
    have hnex : ¬ ∃ j : Fin k, lowBitsEmb N k hk j = i := by
      rintro ⟨j, hj⟩
      have hv : j.val = i.val := congrArg (Fin.val : Fin N → ℕ) hj
      have := j.isLt; omega
    simp [subcubeEmbed, hnex]
  · refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
    · intro i hi
      have hik : i.val < k := (Finset.mem_filter.mp hi).2
      have hex : ∃ j : Fin k, lowBitsEmb N k hk j = i := ⟨⟨i.val, hik⟩, Fin.ext rfl⟩
      have hch : hex.choose = ⟨i.val, hik⟩ :=
        (lowBitsEmb N k hk).injective hex.choose_spec
      simp [subcubeEmbed, hex, hch]

theorem subcubeEmbed_lowBits_zero_eq_encodeNat (N k : ℕ) (hk : k ≤ N) (y : Fin k → Bool) :
    subcubeEmbed (encodeNat N 0) (lowBitsEmb N k hk) y = encodeNat N (decodeNat y) := by
  have hdec := decodeNat_subcubeEmbed_lowBits N k hk 0 (Nat.two_pow_pos N)
    (fun j => Nat.zero_testBit j.val) y
  rw [zero_add] at hdec
  rw [← hdec, encodeNat_decodeNat_gq]

theorem mulModPBits_subcubeEmbed_rightLowBits (k : ℕ) (hk : k ≤ 256) (a y₀ : ℕ)
    (ha_lt : a < 2 ^ 256) (hy₀_lt : y₀ < 2 ^ 256)
    (hy₀_low : ∀ j : Fin k, y₀.testBit j.val = false) (y : Fin k → Bool) (c : Fin 256) :
    mulModPBits 256 Secp256k1.p
      (subcubeEmbed (Fin.append (encodeNat 256 a) (encodeNat 256 y₀)) (rightLowBitsEmb k hk) y) c =
      ((a * (y₀ + decodeNat y)) % Secp256k1.p).testBit c.val := by
  classical
  unfold mulModPBits
  have hL : leftHalf 256
      (subcubeEmbed (Fin.append (encodeNat 256 a) (encodeNat 256 y₀)) (rightLowBitsEmb k hk) y) =
      encodeNat 256 a := by
    funext i
    unfold leftHalf subcubeEmbed
    have hnex : ¬ ∃ j : Fin k, rightLowBitsEmb k hk j = Fin.castAdd 256 i := by
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      simp [rightLowBitsEmb] at hv; omega
    simp [hnex]
  have hR : rightHalf 256
      (subcubeEmbed (Fin.append (encodeNat 256 a) (encodeNat 256 y₀)) (rightLowBitsEmb k hk) y) =
      subcubeEmbed (encodeNat 256 y₀) (lowBitsEmb 256 k hk) y := by
    funext i
    unfold rightHalf subcubeEmbed
    by_cases hik : i.val < k
    · have hex1 : ∃ j : Fin k, rightLowBitsEmb k hk j = Fin.natAdd 256 i :=
        ⟨⟨i.val, hik⟩, Fin.ext (by simp [rightLowBitsEmb])⟩
      have hex2 : ∃ j : Fin k, lowBitsEmb 256 k hk j = i := ⟨⟨i.val, hik⟩, Fin.ext rfl⟩
      have hc1 : hex1.choose = ⟨i.val, hik⟩ :=
        (rightLowBitsEmb k hk).injective (hex1.choose_spec.trans (Fin.ext (by simp [rightLowBitsEmb])))
      have hc2 : hex2.choose = ⟨i.val, hik⟩ :=
        (lowBitsEmb 256 k hk).injective hex2.choose_spec
      simp only [hex1, hex2, ↓reduceDIte, hc1, hc2]
    · have hnex1 : ¬ ∃ j : Fin k, rightLowBitsEmb k hk j = Fin.natAdd 256 i := by
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        simp [rightLowBitsEmb] at hv; have := j.isLt; omega
      have hnex2 : ¬ ∃ j : Fin k, lowBitsEmb 256 k hk j = i := by
        rintro ⟨j, hj⟩
        have hv : j.val = i.val := congrArg (Fin.val : Fin 256 → ℕ) hj
        have := j.isLt; omega
      simp only [hnex1, hnex2, ↓reduceDIte, Fin.append_right]
  rw [hL, hR, decodeNat_encodeNat 256 a ha_lt,
    decodeNat_subcubeEmbed_lowBits 256 k hk y₀ hy₀_lt hy₀_low y]

/-! #### Bit-Parallel `blockMask`, 15-Step Boolean Möbius Butterfly, & `outerProd256` Engine -/

/-- Repeats a `B`-bit block of 1s at stride `S`, `2^d` times. -/
private def blockMask (B S : ℕ) : ℕ → ℕ
  | 0 => (1 <<< B) - 1
  | d + 1 =>
      let m := blockMask B S d
      m ||| (m <<< ((1 <<< d) * S))

private theorem blockMask_testBit (B S : ℕ) (hBS : B ≤ S) (hB : 0 < B) :
    ∀ (d t : ℕ), (blockMask B S d).testBit t = (decide (t % S < B) && decide (t / S < 2 ^ d))
  | 0, t => by
      have hS : 0 < S := lt_of_lt_of_le hB hBS
      unfold blockMask
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      by_cases htB : t < B
      · have htS : t < S := lt_of_lt_of_le htB hBS
        simp [htB, Nat.mod_eq_of_lt htS, Nat.div_eq_of_lt htS]
      · simp only [htB, decide_false]
        by_cases htS : t < S
        · simp [Nat.mod_eq_of_lt htS, htB]
        · have hge : 1 ≤ t / S := (Nat.le_div_iff_mul_le hS).mpr (by omega)
          simp [show ¬ (t / S < 1) by omega]
  | d + 1, t => by
      have hS : 0 < S := lt_of_lt_of_le hB hBS
      unfold blockMask
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, blockMask_testBit B S hBS hB d t,
        Nat.shiftLeft_eq, one_mul]
      by_cases hlt : t < 2 ^ d * S
      · have hge : ¬ (2 ^ d * S ≤ t) := by omega
        have hq : t / S < 2 ^ d := (Nat.div_lt_iff_lt_mul hS).mpr (by simpa [mul_comm] using hlt)
        have hq2 : t / S < 2 ^ (d + 1) := lt_trans hq (by rw [pow_succ]; have := Nat.two_pow_pos d; omega)
        simp [hge, hq, hq2]
      · have hge : 2 ^ d * S ≤ t := by omega
        have hq_ge : 2 ^ d ≤ t / S := (Nat.le_div_iff_mul_le hS).mpr (by simpa [mul_comm] using hge)
        have hq_not : ¬ (t / S < 2 ^ d) := by omega
        rw [blockMask_testBit B S hBS hB d (t - 2 ^ d * S)]
        have hmod : (t - 2 ^ d * S) % S = t % S := by
          have h1 : t = (t - 2 ^ d * S) + 2 ^ d * S := by omega
          conv_rhs => rw [h1]; rw [Nat.add_mul_mod_self_right]
        have hdiv : (t - 2 ^ d * S) / S = t / S - 2 ^ d := by
          have h1 : t = (t - 2 ^ d * S) + 2 ^ d * S := by omega
          have h2 : t / S = (t - 2 ^ d * S) / S + 2 ^ d := by
            conv_lhs => rw [h1]; rw [Nat.add_mul_div_right _ _ hS]
          omega
        rw [hmod, hdiv]
        have hiff : (t / S - 2 ^ d < 2 ^ d) ↔ (t / S < 2 ^ (d + 1)) := by rw [pow_succ]; omega
        simp [hge, hq_not, hiff]

/-- Bit-parallel `j`-step Boolean Möbius butterfly on a `2^k`-bit packed truth table. -/
private def mobiusBitLoop (k : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x =>
      let x' := mobiusBitLoop k j x
      let m := blockMask (1 <<< j) (1 <<< (j + 1)) (k - 1 - j)
      x' ^^^ ((x' &&& m) <<< (1 <<< j))

private def MobiusBitInv (k t : ℕ) (f : ℕ → Bool) (x : ℕ) : Prop :=
  x < 2 ^ (2 ^ k) ∧
  ∀ u < 2 ^ k,
    boolToZ2 (x.testBit u) =
      ∑ v ∈ (Finset.range (2 ^ k)).filter (fun v =>
          (∀ i : Fin k, t ≤ i.val → v.testBit i.val = u.testBit i.val) ∧
          (∀ i : Fin k, i.val < t → v.testBit i.val = true → u.testBit i.val = true)),
        boolToZ2 (f v)

private theorem testBit_eq_decide_mod_lt (u j : ℕ) :
    u.testBit j = false ↔ u % 2 ^ (j + 1) < 2 ^ j := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [pow_succ]
  have hmod_div : u % (2 ^ j * 2) = u % 2 ^ j + (u / 2 ^ j % 2) * 2 ^ j := by
    have h1 := (Nat.div_add_mod u (2 ^ j)).symm
    have h2 := (Nat.div_add_mod (u / 2 ^ j) 2).symm
    have h3 : u = (u % 2 ^ j + (u / 2 ^ j % 2) * 2 ^ j) + (u / 2 ^ j / 2) * (2 ^ j * 2) := by
      have : 2 ^ j * (u / 2 ^ j) = 2 ^ j * (2 * (u / 2 ^ j / 2) + u / 2 ^ j % 2) := by rw [← h2]
      linarith
    conv_lhs => rw [h3]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have hm1 : u % 2 ^ j < 2 ^ j := Nat.mod_lt u hpos
    have hm2 : u / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by decide)
    nlinarith
  rw [hpow, hmod_div]
  have hm1 : u % 2 ^ j < 2 ^ j := Nat.mod_lt u hpos
  rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with h0 | h1
  · simp [h0, hm1]
  · simp [h1]

private theorem mobiusBitMask_testBit (k j u : ℕ) (hj : j < k) :
    (blockMask (1 <<< j) (1 <<< (j + 1)) (k - 1 - j)).testBit u =
      (decide (u < 2 ^ k) && !u.testBit j) := by
  have hB : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
  have hS : 1 <<< (j + 1) = 2 ^ (j + 1) := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hB, hS, blockMask_testBit (2 ^ j) (2 ^ (j + 1))
    (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos j) (k - 1 - j) u]
  have hpow : 2 ^ (k - 1 - j) * 2 ^ (j + 1) = 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hdiv_iff : (u / 2 ^ (j + 1) < 2 ^ (k - 1 - j)) ↔ (u < 2 ^ k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (j + 1)), hpow]
  have hmod_iff : (u % 2 ^ (j + 1) < 2 ^ j) ↔ (!u.testBit j = true) := by
    rw [← testBit_eq_decide_mod_lt u j]; cases u.testBit j <;> simp
  rw [Bool.and_comm]
  congr 1
  · exact decide_eq_decide.mpr hdiv_iff
  · cases h : u.testBit j
    · simp [(testBit_eq_decide_mod_lt u j).mp h]
    · have hnot : ¬ (u % 2 ^ (j + 1) < 2 ^ j) := fun hc => by
        have := (testBit_eq_decide_mod_lt u j).mpr hc; rw [h] at this; cases this
      simp [hnot]

private theorem testBit_sub_two_pow (u j : ℕ) (hge : 2 ^ j ≤ u) :
    (u - 2 ^ j).testBit j = !u.testBit j := by
  have heq : u = (u - 2 ^ j) + 1 * 2 ^ j := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  conv_rhs => rw [heq]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  rcases Nat.mod_two_eq_zero_or_one ((u - 2 ^ j) / 2 ^ j) with h0 | h1
  · simp [Nat.add_mod, h0]
  · simp [Nat.add_mod, h1]

private theorem testBit_sub_two_pow_ne (u j i : ℕ) (hj : u.testBit j = true) (hne : i ≠ j) :
    (u - 2 ^ j).testBit i = u.testBit i := by
  have hge : 2 ^ j ≤ u := by
    by_contra hlt
    rw [Nat.testBit_lt_two_pow (by omega)] at hj
    cases hj
  have hlt_or_gt := Nat.lt_or_gt_of_ne hne
  rcases hlt_or_gt with hij | hji
  · have hpow : 2 ^ j = (2 * 2 ^ (j - i - 1)) * 2 ^ i := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have heq : u = (u - 2 ^ j) + (2 * 2 ^ (j - i - 1)) * 2 ^ i := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    conv_rhs => rw [heq]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
  · have hdiv_eq : (u - 2 ^ j) / 2 ^ i = u / 2 ^ i := by
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hrem : 2 ^ j ≤ u % 2 ^ i := by
        have hb : (u % 2 ^ i).testBit j = true := by
          rw [Nat.testBit_mod_two_pow]; simp [hji, hj]
        by_contra hlt
        rw [Nat.testBit_lt_two_pow (by omega)] at hb; cases hb
      have hmod_lt : u % 2 ^ i < 2 ^ i := Nat.mod_lt u hpos
      have hm : (u / 2 ^ i) * 2 ^ i + u % 2 ^ i = u := by
        rw [mul_comm]; exact Nat.div_add_mod u (2 ^ i)
      have hsplit : u - 2 ^ j = (u % 2 ^ i - 2 ^ j) + (u / 2 ^ i) * 2 ^ i := by omega
      rw [hsplit, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hmod_lt), zero_add]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]

private theorem testBit_log2_self_gq {n : ℕ} (hn : n ≠ 0) : n.testBit n.log2 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlo : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn
  have hhi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hpos : 0 < 2 ^ n.log2 := Nat.two_pow_pos _
  have hq1 : 1 ≤ n / 2 ^ n.log2 := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
  have hq2 : n / 2 ^ n.log2 < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ, mul_comm] at hhi; exact hhi)
  have hq : n / 2 ^ n.log2 = 1 := by omega
  simp [hq]

private theorem mobiusBitLoop_preserves (k : ℕ) (f : ℕ → Bool) (x₀ : ℕ)
    (hx₀ : MobiusBitInv k 0 f x₀) :
    ∀ j ≤ k, MobiusBitInv k j f (mobiusBitLoop k j x₀)
  | 0, _ => hx₀
  | j + 1, hj => by
      have ih := mobiusBitLoop_preserves k f x₀ hx₀ j (by omega)
      set x' := mobiusBitLoop k j x₀
      set m := blockMask (1 <<< j) (1 <<< (j + 1)) (k - 1 - j)
      have hsh_eq : 1 <<< j = 2 ^ j := by rw [Nat.shiftLeft_eq, one_mul]
      have hsh_lt : (x' &&& m) <<< (1 <<< j) < 2 ^ (2 ^ k) := by
        have hlt_all : ∀ u, 2 ^ k ≤ u → ((x' &&& m) <<< (1 <<< j)).testBit u = false := fun u hu => by
          rw [Nat.testBit_shiftLeft, hsh_eq]
          by_cases hge : 2 ^ j ≤ u
          · rw [Nat.testBit_and, mobiusBitMask_testBit k j (u - 2 ^ j) (by omega)]
            by_cases hsub : u - 2 ^ j < 2 ^ k
            · have hbit_true : (u - 2 ^ j).testBit j = true := by
                rw [Nat.testBit_eq_decide_div_mod_eq]
                have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
                have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
                have h2kj : 2 ≤ 2 ^ (k - j) := by
                  calc 2 = 2 ^ 1 := by decide
                    _ ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by decide) (by omega)
                have hlo : (2 ^ (k - j) - 1) * 2 ^ j ≤ u - 2 ^ j := by
                  have h1 : (2 ^ (k - j) - 1) * 2 ^ j + 2 ^ j = 2 ^ k := by
                    calc (2 ^ (k - j) - 1) * 2 ^ j + 2 ^ j
                        = (2 ^ (k - j) - 1 + 1) * 2 ^ j := by ring
                      _ = 2 ^ (k - j) * 2 ^ j := by rw [Nat.sub_add_cancel (by omega)]
                      _ = 2 ^ k := hpow.symm
                  omega
                have hhi : u - 2 ^ j < 2 ^ (k - j) * 2 ^ j := by rwa [← hpow]
                have hq_ge : 2 ^ (k - j) - 1 ≤ (u - 2 ^ j) / 2 ^ j :=
                  (Nat.le_div_iff_mul_le hpos).mpr hlo
                have hq_lt : (u - 2 ^ j) / 2 ^ j < 2 ^ (k - j) :=
                  (Nat.div_lt_iff_lt_mul hpos).mpr hhi
                have hq_eq : (u - 2 ^ j) / 2 ^ j = 2 ^ (k - j) - 1 := by omega
                rw [hq_eq]
                have heven : 2 ^ (k - j) % 2 = 0 := by
                  have h1 : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
                    rw [← pow_succ']; congr 1; omega
                  omega
                have hodd : (2 ^ (k - j) - 1) % 2 = 1 := by omega
                simp [hodd]
              simp [hbit_true]
            · simp [hsub]
          · simp [hge]
        by_contra hnot
        have hge : 2 ^ (2 ^ k) ≤ (x' &&& m) <<< (1 <<< j) := by omega
        have hpos : (x' &&& m) <<< (1 <<< j) ≠ 0 := by
          have := Nat.two_pow_pos (2 ^ k); omega
        have htop_ge : 2 ^ k ≤ Nat.log2 ((x' &&& m) <<< (1 <<< j)) := by
          rw [Nat.le_log2 hpos]
          exact hge
        have htop_true := testBit_log2_self_gq hpos
        rw [hlt_all _ htop_ge] at htop_true
        cases htop_true
      refine ⟨Nat.xor_lt_two_pow ih.1 hsh_lt, fun u hu => ?_⟩
      change boolToZ2 ((x' ^^^ ((x' &&& m) <<< (1 <<< j))).testBit u) = _
      rw [Nat.testBit_xor, boolToZ2_xor, Nat.testBit_shiftLeft, hsh_eq]
      by_cases huj : u.testBit j = false
      · have hsh_false : (decide (2 ^ j ≤ u) && (x' &&& m).testBit (u - 2 ^ j)) = false := by
          by_cases hge : 2 ^ j ≤ u
          · rw [Nat.testBit_and, mobiusBitMask_testBit k j (u - 2 ^ j) (by omega),
              testBit_sub_two_pow u j hge, huj]
            simp
          · simp [hge]
        rw [hsh_false]
        have hz : boolToZ2 false = 0 := rfl
        rw [hz, add_zero, ih.2 u hu]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨hv, h1, h2⟩ => ⟨hv, fun i hi => h1 i (by omega), fun i hi hvi => ?_⟩,
                fun ⟨hv, h1, h2⟩ => ⟨hv, fun i hi => ?_, fun i hi hvi => h2 i (by omega) hvi⟩⟩
        · by_cases hij : i.val = j
          · rw [h1 i (by omega)] at hvi; exact hvi
          · exact h2 i (by omega) hvi
        · by_cases hij : i.val = j
          · cases hvi : v.testBit i.val
            · rw [hij, huj]
            · exfalso; have := h2 i (by omega) hvi; rw [hij, huj] at this; cases this
          · exact h1 i (by omega)
      · have huj' : u.testBit j = true := by cases h : u.testBit j <;> simp_all
        have hge : 2 ^ j ≤ u := by
          by_contra hlt
          rw [Nat.testBit_lt_two_pow (by omega)] at huj'; cases huj'
        have hu'_lt : u - 2 ^ j < 2 ^ k := lt_of_le_of_lt (Nat.sub_le u (2 ^ j)) hu
        have hu'_j : (u - 2 ^ j).testBit j = false := by
          rw [testBit_sub_two_pow u j hge, huj']; rfl
        rw [Nat.testBit_and, mobiusBitMask_testBit k j (u - 2 ^ j) (by omega)]
        simp only [hge, decide_true, hu'_lt, hu'_j, Bool.not_false, Bool.and_true, Bool.true_and]
        rw [ih.2 u hu, ih.2 (u - 2 ^ j) hu'_lt]
        set S := (Finset.range (2 ^ k)).filter (fun v =>
          (∀ i : Fin k, j + 1 ≤ i.val → v.testBit i.val = u.testBit i.val) ∧
          (∀ i : Fin k, i.val < j + 1 → v.testBit i.val = true → u.testBit i.val = true))
        rw [← Finset.sum_filter_add_sum_filter_not S (fun v => v.testBit j = true)]
        congr 1
        · congr 1
          ext v
          simp only [S, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hv, h1, h2⟩
            exact ⟨⟨hv, fun i hi => h1 i (by omega), fun i hi hvi => by
              by_cases hij : i.val = j
              · rw [hij, huj']
              · exact h2 i (by omega) hvi⟩, by rw [h1 ⟨j, by omega⟩ le_rfl, huj']⟩
          · rintro ⟨⟨hv, h1, h2⟩, hvj⟩
            exact ⟨hv, fun i hi => by
              by_cases hij : i.val = j
              · rw [hij, hvj, huj']
              · exact h1 i (by omega),
              fun i hi hvi => h2 i (by omega) hvi⟩
        · congr 1
          ext v
          simp only [S, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hv, h1, h2⟩
            refine ⟨⟨hv, fun i hi => ?_, fun i hi hvi => ?_⟩, ?_⟩
            · rw [h1 i (by omega), testBit_sub_two_pow_ne u j i.val huj' (by omega)]
            · by_cases hij : i.val = j
              · rw [hij, huj']
              · have := h2 i (by omega) hvi
                rwa [testBit_sub_two_pow_ne u j i.val huj' hij] at this
            · rw [h1 ⟨j, by omega⟩ le_rfl, hu'_j]; decide
          · rintro ⟨⟨hv, h1, h2⟩, hnvj⟩
            have hvj : v.testBit j = false := by cases h : v.testBit j <;> simp_all
            refine ⟨hv, fun i hi => ?_, fun i hi hvi => ?_⟩
            · by_cases hij : i.val = j
              · rw [hij, hvj, hu'_j]
              · rw [h1 i (by omega), testBit_sub_two_pow_ne u j i.val huj' hij]
            · rw [testBit_sub_two_pow_ne u j i.val huj' (by omega)]
              exact h2 i (by omega) hvi

private theorem mobiusBitLoop_isMobiusPacked (k : ℕ) (raw : ℕ) :
    IsMobiusPacked 1 k (fun u => if raw.testBit u then 1 else 0)
      (mobiusBitLoop k k (raw &&& ((1 <<< (2 ^ k)) - 1))) := by
  have hmask_eq : raw &&& ((1 <<< (2 ^ k)) - 1) = raw % 2 ^ (2 ^ k) := by
    apply Nat.eq_of_testBit_eq; intro u
    rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Bool.and_comm]
  have hinit : MobiusBitInv k 0 (fun u => raw.testBit u) (raw &&& ((1 <<< (2 ^ k)) - 1)) := by
    rw [hmask_eq]
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), fun u hu => ?_⟩
    rw [Nat.testBit_mod_two_pow]
    simp only [hu, decide_true, Bool.true_and]
    have hfilt : (Finset.range (2 ^ k)).filter (fun v =>
        (∀ i : Fin k, 0 ≤ i.val → v.testBit i.val = u.testBit i.val) ∧
        (∀ i : Fin k, i.val < 0 → v.testBit i.val = true → u.testBit i.val = true)) = {u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, h1, _⟩
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hik : i < k
        · exact h1 ⟨i, hik⟩ (Nat.zero_le _)
        · have hlt_v : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
          have hlt_u : u < 2 ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hlt_v, Nat.testBit_lt_two_pow hlt_u]
      · rintro rfl
        exact ⟨hu, fun _ _ => rfl, fun _ hi => by omega⟩
    rw [hfilt]; simp
  have hfin := mobiusBitLoop_preserves k (fun u => raw.testBit u) _ hinit k le_rfl
  refine ⟨by simpa using hfin.1, fun mask b hmask hb => ?_⟩
  have hb0 : b = 0 := by omega
  subst hb0
  simp only [one_mul, add_zero]
  rw [hfin.2 mask hmask]
  have hfilt_eq :
      (Finset.range (2 ^ k)).filter (fun v =>
        (∀ i : Fin k, k ≤ i.val → v.testBit i.val = mask.testBit i.val) ∧
        (∀ i : Fin k, i.val < k → v.testBit i.val = true → mask.testBit i.val = true)) =
      (Finset.range (2 ^ k)).filter (fun u => (u &&& mask) == u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hv, _, h2⟩
      refine ⟨hv, (testBit_and_mask_eq_self_iff v mask).mpr fun i hvi => ?_⟩
      by_cases hik : i < k
      · exact h2 ⟨i, hik⟩ hik hvi
      · have hlt_v : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hlt_v] at hvi; cases hvi
    · rintro ⟨hv, hand⟩
      exact ⟨hv, fun i hi => by omega,
        fun i _ hvi => (testBit_and_mask_eq_self_iff v mask).mp hand i.val hvi⟩
  rw [hfilt_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only
  cases raw.testBit u <;> decide

/-! #### Bit-Parallel `outerProd256` (`W = 256, offset = 0`) Soundness Engine -/

private def spreadStep256 (k x : ℕ) : ℕ :=
  let B := 2 ^ k
  let S := B * 256
  let loM := blockMask B (2 * S) (7 - k)
  (x &&& loM) ||| ((x &&& (loM <<< B)) <<< (B * 255))

private def spreadAux256 : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => spreadAux256 k (spreadStep256 k x)

private def SpreadInv256 (k c x : ℕ) : Prop :=
  ∀ t : ℕ, x.testBit t =
    (decide (t % (2 ^ k * 256) < 2 ^ k) &&
     decide (t / (2 ^ k * 256) < 2 ^ (8 - k)) &&
     c.testBit ((t / (2 ^ k * 256)) * 2 ^ k + t % (2 ^ k * 256)))

private theorem spreadStep256_preserves (k c x : ℕ) (hk : k ≤ 7)
    (hx : SpreadInv256 (k + 1) c x) :
    SpreadInv256 k c (spreadStep256 k x) := by
  intro t
  unfold spreadStep256
  set B := 2 ^ k
  set S := B * 256
  have hB_pos : 0 < B := Nat.two_pow_pos k
  have hBS : B ≤ S := by omega
  have hB2S : B ≤ 2 * S := by omega
  have hS_pos : 0 < S := by omega
  have h2S_pos : 0 < 2 * S := by omega
  have hB2 : 2 ^ (k + 1) = 2 * B := by rw [pow_succ]; ring
  have h2SW : 2 ^ (k + 1) * 256 = 2 * S := by rw [hB2]; ring
  have h8k : 8 - (k + 1) = 7 - k := by omega
  have h8k' : 8 - k = (7 - k) + 1 := by omega
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftLeft, blockMask_testBit B (2 * S) hB2S hB_pos (7 - k)]
  set q := t / S
  set r := t % S
  have hr_lt : r < S := Nat.mod_lt t hS_pos
  have ht_eq : t = q * S + r := by rw [mul_comm q S]; exact (Nat.div_add_mod t S).symm
  rcases Nat.mod_two_eq_zero_or_one q with heven | hodd
  · set q₀ := q / 2
    have hq_eq : q = 2 * q₀ := by omega
    have ht_2S : t = q₀ * (2 * S) + r := by rw [ht_eq, hq_eq]; ring
    have hmod_2S : t % (2 * S) = r := by
      rw [ht_2S, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv_2S : t / (2 * S) = q₀ := by
      rw [ht_2S, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_div_right _ _ h2S_pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hhi_false : (decide (B * 255 ≤ t) &&
        (x.testBit (t - B * 255) &&
         (decide (B ≤ t - B * 255) &&
          (blockMask B (2 * S) (7 - k)).testBit (t - B * 255 - B)))) = false := by
      by_cases h1 : B * 255 ≤ t
      · by_cases h2 : B ≤ t - B * 255
        · have hsub : t - B * 255 - B = t - S := by
            have hBS' : B * 255 + B = S := by dsimp [S]; ring
            rw [Nat.sub_sub, hBS']
          rw [hsub, blockMask_testBit B (2 * S) hB2S hB_pos (7 - k)]
          have hq0_pos : 0 < q₀ := by
            by_contra h0
            have hq00 : q₀ = 0 := by omega
            rw [hq00, zero_mul, zero_add] at ht_2S; omega
          have hts : t - S = (q₀ - 1) * (2 * S) + (S + r) := by
            have h1 : (q₀ - 1) * (2 * S) + 2 * S = q₀ * (2 * S) := by
              calc (q₀ - 1) * (2 * S) + 2 * S
                  = (q₀ - 1 + 1) * (2 * S) := by ring
                _ = q₀ * (2 * S) := by rw [Nat.sub_add_cancel hq0_pos]
            omega
          have hmod' : (t - S) % (2 * S) = S + r := by
            rw [hts, show (q₀ - 1) * (2 * S) + (S + r) = (S + r) + (q₀ - 1) * (2 * S) by ring,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          simp [show ¬ ((t - S) % (2 * S) < B) by rw [hmod']; omega]
        · simp [h2]
      · simp [h1]
    rw [hhi_false, Bool.or_false, hmod_2S, hdiv_2S]
    have hq_iff : (q₀ < 2 ^ (7 - k)) ↔ (q < 2 ^ (8 - k)) := by rw [hq_eq, h8k', pow_succ]; omega
    by_cases hrB : r < B
    · by_cases hqlt : q₀ < 2 ^ (7 - k)
      · have hxt := hx t
        rw [h2SW, hB2, h8k, hmod_2S, hdiv_2S] at hxt
        simp only [show r < 2 * B by omega, decide_true, hqlt, Bool.true_and] at hxt
        have hidx : q₀ * (2 * B) + r = q * B + r := by rw [hq_eq]; ring
        simp [hrB, hqlt, hq_iff.mp hqlt, hxt, hidx]
      · simp [hrB, hqlt, show ¬ (q < 2 ^ (8 - k)) from fun h => hqlt (hq_iff.mpr h)]
    · simp [hrB]
  · set q₀ := q / 2
    have hq_eq : q = 2 * q₀ + 1 := by omega
    have ht_2S : t = q₀ * (2 * S) + (S + r) := by rw [ht_eq, hq_eq]; ring
    have hmod_2S : t % (2 * S) = S + r := by
      rw [ht_2S, show q₀ * (2 * S) + (S + r) = (S + r) + q₀ * (2 * S) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    simp only [show ¬ (t % (2 * S) < B) by rw [hmod_2S]; omega, decide_false, Bool.false_and,
      Bool.and_false, Bool.false_or]
    have h1 : B * 255 ≤ t := by omega
    set t' := t - B * 255
    have ht'_eq : t' = q₀ * (2 * S) + (B + r) := by omega
    have h2 : B ≤ t' := by omega
    have ht''_eq : t' - B = q₀ * (2 * S) + r := by omega
    rw [blockMask_testBit B (2 * S) hB2S hB_pos (7 - k)]
    have hmod'' : (t' - B) % (2 * S) = r := by
      rw [ht''_eq, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv'' : (t' - B) / (2 * S) = q₀ := by
      rw [ht''_eq, show q₀ * (2 * S) + r = r + q₀ * (2 * S) by ring,
        Nat.add_mul_div_right _ _ h2S_pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hmod'', hdiv'']
    have hq_iff : (q₀ < 2 ^ (7 - k)) ↔ (q < 2 ^ (8 - k)) := by rw [hq_eq, h8k', pow_succ]; omega
    by_cases hrB : r < B
    · by_cases hqlt : q₀ < 2 ^ (7 - k)
      · have hmod' : t' % (2 * S) = B + r := by
          rw [ht'_eq, show q₀ * (2 * S) + (B + r) = (B + r) + q₀ * (2 * S) by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdiv' : t' / (2 * S) = q₀ := by
          rw [ht'_eq, show q₀ * (2 * S) + (B + r) = (B + r) + q₀ * (2 * S) by ring,
            Nat.add_mul_div_right _ _ h2S_pos, Nat.div_eq_of_lt (by omega), zero_add]
        have hxt' := hx t'
        rw [h2SW, hB2, h8k, hmod', hdiv'] at hxt'
        simp only [show B + r < 2 * B by omega, decide_true, hqlt, Bool.true_and] at hxt'
        have hidx : q₀ * (2 * B) + (B + r) = q * B + r := by rw [hq_eq]; ring
        simp [h1, h2, hrB, hqlt, hq_iff.mp hqlt, hxt', hidx]
      · simp [h1, h2, hrB, hqlt, show ¬ (q < 2 ^ (8 - k)) from fun h => hqlt (hq_iff.mpr h)]
    · simp [h1, h2, hrB]

private theorem spreadAux256_preserves (c : ℕ) :
    ∀ (k x : ℕ), k ≤ 8 → SpreadInv256 k c x → SpreadInv256 0 c (spreadAux256 k x)
  | 0, x, _, hx => hx
  | k + 1, x, hk, hx =>
      spreadAux256_preserves c k (spreadStep256 k x) (by omega)
        (spreadStep256_preserves k c x (by omega) hx)

private theorem spreadAux256_eight_testBit (c t : ℕ) :
    (spreadAux256 8 c).testBit t =
      (decide (t % 256 = 0) && decide (t / 256 < 256) && c.testBit (t / 256)) := by
  have hstep7 : spreadStep256 7 c = spreadStep256 7 (c % 2 ^ 256) := by
    unfold spreadStep256
    have hm : blockMask (2 ^ 7) (2 * (2 ^ 7 * 256)) (7 - 7) = 2 ^ 128 - 1 := by
      change blockMask 128 65536 0 = 2 ^ 128 - 1
      unfold blockMask; rw [Nat.shiftLeft_eq, one_mul]
    have hlo : c &&& blockMask (2 ^ 7) (2 * (2 ^ 7 * 256)) (7 - 7) =
        (c % 2 ^ 256) &&& blockMask (2 ^ 7) (2 * (2 ^ 7 * 256)) (7 - 7) := by
      apply Nat.eq_of_testBit_eq; intro u
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, hm, Nat.testBit_two_pow_sub_one]
      by_cases hu : u < 128
      · simp [hu, show u < 256 by omega]
      · simp [hu]
    have hhi : c &&& (blockMask (2 ^ 7) (2 * (2 ^ 7 * 256)) (7 - 7) <<< 2 ^ 7) =
        (c % 2 ^ 256) &&& (blockMask (2 ^ 7) (2 * (2 ^ 7 * 256)) (7 - 7) <<< 2 ^ 7) := by
      apply Nat.eq_of_testBit_eq; intro u
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hm,
        Nat.testBit_two_pow_sub_one]
      by_cases hu : u < 256
      · simp [hu]
      · have hnot : ¬ (u - 2 ^ 7 < 128) := by omega
        simp only [hu, decide_false, Bool.false_and, hnot, Bool.and_false]
    dsimp only; rw [hlo, hhi]
  have hinv8 : SpreadInv256 8 c (c % 2 ^ 256) := by
    intro u
    rw [Nat.testBit_mod_two_pow]
    change (decide (u < 256) && c.testBit u) =
      (decide (u % 65536 < 256) && decide (u / 65536 < 1) && c.testBit (u / 65536 * 256 + u % 65536))
    by_cases hu : u < 256
    · have huW : u < 65536 := by omega
      rw [Nat.mod_eq_of_lt huW, Nat.div_eq_of_lt huW]
      simp [hu]
    · by_cases huW : u < 65536
      · rw [Nat.mod_eq_of_lt huW, Nat.div_eq_of_lt huW]
        simp [hu]
      · have hge : 1 ≤ u / 65536 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        have hnot : ¬ (u / 65536 < 1) := by omega
        simp [hu, hnot]
  have h0 := spreadAux256_preserves c 7 (spreadStep256 7 c) (by omega)
    (by rw [hstep7]; exact spreadStep256_preserves 7 c (c % 2 ^ 256) (by omega) hinv8) t
  change (spreadAux256 8 c).testBit t = _
  unfold spreadAux256
  rw [h0]
  simp only [pow_zero, one_mul, mul_one, Nat.sub_zero]
  by_cases h0' : t % 256 = 0
  · simp [h0']
  · simp [h0', show ¬ (t % 256 < 1) by omega]

private theorem sum_mul_two_pow_256_lt (f : ℕ → ℕ) (hf : ∀ m, f m < 2 ^ 256) :
    ∀ N : ℕ, (∑ m ∈ Finset.range N, f m * 2 ^ (m * 256)) < 2 ^ (N * 256)
  | 0 => by simp
  | N + 1 => by
      rw [Finset.sum_range_succ]
      have ih := sum_mul_two_pow_256_lt f hf N
      have hpow : 2 ^ ((N + 1) * 256) = 2 ^ 256 * 2 ^ (N * 256) := by rw [← pow_add]; congr 1; ring
      have hmul : f N * 2 ^ (N * 256) + 2 ^ (N * 256) ≤ 2 ^ 256 * 2 ^ (N * 256) := by
        calc f N * 2 ^ (N * 256) + 2 ^ (N * 256) = (f N + 1) * 2 ^ (N * 256) := by ring
          _ ≤ 2 ^ 256 * 2 ^ (N * 256) := Nat.mul_le_mul_right _ (hf N)
      omega

private theorem sum_mul_two_pow_256_testBit (f : ℕ → ℕ) (hf : ∀ m, f m < 2 ^ 256) :
    ∀ (N j b : ℕ), b < 256 →
      (∑ m ∈ Finset.range N, f m * 2 ^ (m * 256)).testBit (j * 256 + b) =
        if j < N then (f j).testBit b else false
  | 0, _, _, _ => by simp
  | N + 1, j, b, hb => by
      rw [Finset.sum_range_succ]
      have hlt := sum_mul_two_pow_256_lt f hf N
      by_cases hj : j < N
      · simp only [show j < N + 1 by omega, ↓reduceIte]
        have hdvd : 2 ^ (j * 256 + b + 1) ∣ 2 ^ (N * 256) := Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨q, hq⟩
        rw [Nat.testBit_eq_decide_div_mod_eq, hq, pow_succ]
        have heq : (∑ m ∈ Finset.range N, f m * 2 ^ (m * 256)) + f N * (2 ^ (j * 256 + b) * 2 * q) =
            (∑ m ∈ Finset.range N, f m * 2 ^ (m * 256)) + (2 * (f N * q)) * 2 ^ (j * 256 + b) := by ring
        rw [heq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left,
          ← Nat.testBit_eq_decide_div_mod_eq, sum_mul_two_pow_256_testBit f hf N j b hb]
        simp [hj]
      · by_cases hjeq : j = N
        · subst hjeq
          simp only [lt_add_iff_pos_right, Nat.zero_lt_one, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            pow_add, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, zero_add]
        · simp only [show ¬ (j < N + 1) by omega, ↓reduceIte]
          have htot := sum_mul_two_pow_256_lt f hf (N + 1)
          rw [Finset.sum_range_succ] at htot
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le htot (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem spreadAux256_eight_mul_testBit (c r j b : ℕ)
    (hr : r < 2 ^ 256) (hj : j < 256) (hb : b < 256) :
    (spreadAux256 8 c * r).testBit (j * 256 + b) = (c.testBit j && r.testBit b) := by
  have hsum_eq : spreadAux256 8 c =
      ∑ m ∈ Finset.range 256, (if c.testBit m then 1 else 0) * 2 ^ (m * 256) := by
    have hf : ∀ m, (if c.testBit m then 1 else 0) < 2 ^ 256 := fun m => by
      cases c.testBit m <;> decide
    apply Nat.eq_of_testBit_eq; intro t
    rw [spreadAux256_eight_testBit c t]
    have ht : t = (t / 256) * 256 + (t % 256) := by have := Nat.div_add_mod t 256; linarith
    conv_rhs => rw [ht]
    rw [sum_mul_two_pow_256_testBit _ hf 256 (t / 256) (t % 256) (Nat.mod_lt t (by decide))]
    by_cases hq : t / 256 < 256
    · simp only [hq, decide_true, Bool.and_true, ↓reduceIte]
      cases c.testBit (t / 256)
      · simp
      · simp only [↓reduceIte, Bool.and_true]
        by_cases hr0 : t % 256 = 0
        · simp [hr0]
        · simp only [hr0, decide_false]
          exact (Nat.testBit_lt_two_pow (by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (t % 256) := Nat.pow_le_pow_right (by decide) (by omega))).symm
    · simp [hq]
  rw [hsum_eq, Finset.sum_mul]
  have heq : (∑ m ∈ Finset.range 256, (if c.testBit m then 1 else 0) * 2 ^ (m * 256) * r) =
      ∑ m ∈ Finset.range 256, (if c.testBit m then r else 0) * 2 ^ (m * 256) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    cases c.testBit m <;> simp [mul_comm]
  rw [heq]
  have hf : ∀ m, (if c.testBit m then r else 0) < 2 ^ 256 := fun m => by
    cases c.testBit m
    · exact Nat.two_pow_pos 256
    · exact hr
  rw [sum_mul_two_pow_256_testBit _ hf 256 j b hb]
  simp only [hj, ↓reduceIte]
  cases c.testBit j <;> simp

private def spread256 (m7 m6 m5 m4 m3 m2 m1 m0 c : ℕ) : ℕ :=
  let step (B m x : ℕ) : ℕ := (x &&& m) ||| ((x &&& (m <<< B)) <<< (B * 255))
  let x := step 128 m7 c
  let x := step 64  m6 x
  let x := step 32  m5 x
  let x := step 16  m4 x
  let x := step 8   m3 x
  let x := step 4   m2 x
  let x := step 2   m1 x
  step 1 m0 x

private theorem spread256_eq_spreadAux256 (c : ℕ) :
    spread256
      (blockMask 128 65536 0) (blockMask 64 32768 1)
      (blockMask 32  16384 2) (blockMask 16 8192  3)
      (blockMask 8   4096  4) (blockMask 4  2048  5)
      (blockMask 2   1024  6) (blockMask 1  512   7) c =
    spreadAux256 8 c := rfl

private def outerProd256Loop (m7 m6 m5 m4 m3 m2 m1 m0 : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | c :: cs, r :: rs, acc =>
      outerProd256Loop m7 m6 m5 m4 m3 m2 m1 m0 cs rs
        (acc ^^^ (spread256 m7 m6 m5 m4 m3 m2 m1 m0 c * r))
  | _, _, acc => acc

private def outerProd256 (cols rows : List ℕ) : ℕ :=
  outerProd256Loop
    (blockMask 128 65536 0) (blockMask 64 32768 1)
    (blockMask 32  16384 2) (blockMask 16 8192  3)
    (blockMask 8   4096  4) (blockMask 4  2048  5)
    (blockMask 2   1024  6) (blockMask 1  512   7)
    cols rows 0

private def targetIdAux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc => targetIdAux j (acc ||| (1 <<< (j * 256 + j)))

private def targetId256 : ℕ := targetIdAux 256 0

private theorem outerProd256Loop_testBit (j b : ℕ) (hj : j < 256) (hb : b < 256) :
    ∀ (cols rows : List ℕ) (acc : ℕ) (hlen : cols.length = rows.length),
      (∀ r ∈ rows, r < 2 ^ 256) →
      boolToZ2 ((outerProd256Loop
        (blockMask 128 65536 0) (blockMask 64 32768 1)
        (blockMask 32  16384 2) (blockMask 16 8192  3)
        (blockMask 8   4096  4) (blockMask 4  2048  5)
        (blockMask 2   1024  6) (blockMask 1  512   7)
        cols rows acc).testBit (j * 256 + b)) =
      boolToZ2 (acc.testBit (j * 256 + b)) +
      ∑ i : Fin rows.length,
        boolToZ2 ((cols[i.val]'(hlen.symm ▸ i.isLt)).testBit j) * boolToZ2 (rows[i.val].testBit b)
  | [], [], acc, _, _ => by simp [outerProd256Loop]
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | c :: cs, r :: rs, acc, hlen, hlt => by
      have hlen' : cs.length = rs.length := by simpa using hlen
      have hr : r < 2 ^ 256 := hlt r (by simp)
      have hlt' : ∀ r' ∈ rs, r' < 2 ^ 256 := fun r' hr' => hlt r' (by simp [hr'])
      unfold outerProd256Loop
      rw [outerProd256Loop_testBit j b hj hb cs rs _ hlen' hlt',
        Nat.testBit_xor, boolToZ2_xor, spread256_eq_spreadAux256,
        spreadAux256_eight_mul_testBit c r j b hr hj hb, boolToZ2_and]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      ring

private theorem targetIdAux_testBit :
    ∀ (m acc j b : ℕ), m ≤ 256 → j < 256 → b < 256 →
      (targetIdAux m acc).testBit (j * 256 + b) =
        (acc.testBit (j * 256 + b) || (decide (j < m) && decide (b = j)))
  | 0, acc, _, _, _, _, _ => by simp [targetIdAux]
  | m + 1, acc, j, b, hm, hj, hb => by
      unfold targetIdAux
      rw [targetIdAux_testBit m _ j b (by omega) hj hb, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1bit : ∀ u : ℕ, (1 : ℕ).testBit u = decide (u = 0) := fun u => by
        cases u with
        | zero => decide
        | succ k =>
            exact Nat.testBit_lt_two_pow (by
              calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega))
      rw [h1bit]
      have heq_iff : (m * 256 + m ≤ j * 256 + b ∧ j * 256 + b - (m * 256 + m) = 0) ↔
          (j = m ∧ b = j) := by omega
      have hterm : (decide (m * 256 + m ≤ j * 256 + b) &&
          decide (j * 256 + b - (m * 256 + m) = 0)) =
          (decide (j = m) && decide (b = j)) :=
        Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact heq_iff)
      rw [hterm]
      by_cases hjm : j = m
      · subst hjm; simp [Nat.lt_succ_self j]
      · simp [hjm, show (j < m + 1) ↔ (j < m) by omega]

private theorem outerProd256_targetId_sound (cols rows : List ℕ)
    (hlen : cols.length = rows.length) (hlt : ∀ r ∈ rows, r < 2 ^ 256)
    (hok : outerProd256 cols rows = targetId256) (j b : ℕ) (hj : j < 256) (hb : b < 256) :
    (∑ i : Fin rows.length,
      boolToZ2 ((cols[i.val]'(by omega)).testBit j) * boolToZ2 (rows[i.val].testBit b)) =
      if b = j then 1 else 0 := by
  have hL := outerProd256Loop_testBit j b hj hb cols rows 0 hlen hlt
  change boolToZ2 ((outerProd256 cols rows).testBit (j * 256 + b)) =
      boolToZ2 ((0 : ℕ).testBit (j * 256 + b)) + _ at hL
  rw [Nat.zero_testBit] at hL
  have hz : boolToZ2 false = 0 := rfl
  rw [hz, zero_add, hok] at hL
  have hR := targetIdAux_testBit 256 0 j b (le_refl 256) hj hb
  change (targetId256).testBit (j * 256 + b) = _ at hR
  simp only [Nat.zero_testBit, Bool.false_or, hj, decide_true, Bool.true_and] at hR
  rw [hR] at hL
  rw [← hL]
  by_cases h : b = j <;> simp [h, boolToZ2]

/-! #### Sorted Slot Extractors (`extractSortedSlots`, `xorSortedSlots`, `xorBitsAt`) -/

private def isSortedFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, m :: ms => decide (prev ≤ m) && isSortedFrom m ms

private def extractSortedSlots (W : ℕ) (M : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, m :: ms =>
      let M' := M >>> (W * (m - prev))
      (M' &&& ((1 <<< W) - 1)) :: extractSortedSlots W M' m ms

private def xorSortedSlots (W : ℕ) (M : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | prev, m :: ms, acc =>
      let M' := M >>> (W * (m - prev))
      xorSortedSlots W M' m ms (acc ^^^ (M' &&& ((1 <<< W) - 1)))

private def xorBitsAt (M : ℕ) : List ℕ → Bool → Bool
  | [], acc => acc
  | m :: ms, acc => xorBitsAt M ms (xor acc (M.testBit m))

private theorem extractSortedSlots_length (W M : ℕ) :
    ∀ (prev : ℕ) (ms : List ℕ), (extractSortedSlots W M prev ms).length = ms.length
  | _, [] => rfl
  | prev, m :: ms => by
      simp [extractSortedSlots, extractSortedSlots_length W (M >>> (W * (m - prev))) m ms]

private theorem shiftRight_shiftRight_gq (M a b : ℕ) : (M >>> a) >>> b = M >>> (a + b) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  congr 1; omega

private theorem isSortedFrom_le :
    ∀ (prev : ℕ) (ms : List ℕ) (i : ℕ) (hi : i < ms.length),
      isSortedFrom prev ms = true → prev ≤ ms[i]
  | _, [], _, hi, _ => by simp at hi
  | prev, m :: ms, 0, _, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
  | prev, m :: ms, i + 1, hi, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      exact le_trans h.1 (isSortedFrom_le m ms i (by simp at hi; omega) h.2)

private theorem extractSortedSlots_getElem (W : ℕ) :
    ∀ (M prev : ℕ) (ms : List ℕ) (i : ℕ) (hi : i < ms.length),
      isSortedFrom prev ms = true →
      (extractSortedSlots W M prev ms)[i]'(by rw [extractSortedSlots_length]; exact hi) =
        (M >>> (W * (ms[i] - prev))) &&& ((1 <<< W) - 1)
  | _, _, [], _, hi, _ => by simp at hi
  | M, prev, m :: ms, 0, _, _ => rfl
  | M, prev, m :: ms, i + 1, hi, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      have hi' : i < ms.length := by simp at hi; omega
      have hle : m ≤ ms[i] := isSortedFrom_le m ms i hi' h.2
      have ih := extractSortedSlots_getElem W (M >>> (W * (m - prev))) m ms i hi' h.2
      change (extractSortedSlots W (M >>> (W * (m - prev))) m ms)[i]'(by rw [extractSortedSlots_length]; exact hi') = _
      rw [ih, shiftRight_shiftRight_gq]
      have hsum : W * (m - prev) + W * (ms[i] - m) = W * (ms[i] - prev) := by
        have h1 : (m - prev) + (ms[i] - m) = ms[i] - prev := by omega
        rw [← mul_add, h1]
      rw [hsum]
      rfl

private theorem and_low_mask_lt (x W : ℕ) : (x &&& ((1 <<< W) - 1)) < 2 ^ W := by
  have heq : x &&& ((1 <<< W) - 1) = x % 2 ^ W := by
    apply Nat.eq_of_testBit_eq; intro u
    rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, Bool.and_comm]
  rw [heq]
  exact Nat.mod_lt x (Nat.two_pow_pos W)

private theorem and_low_mask_testBit (x W b : ℕ) (hb : b < W) :
    (x &&& ((1 <<< W) - 1)).testBit b = x.testBit b := by
  rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp [hb]

private theorem xorSortedSlots_testBit (W b : ℕ) (hb : b < W) :
    ∀ (M prev : ℕ) (ms : List ℕ) (acc : ℕ),
      isSortedFrom prev ms = true →
      boolToZ2 ((xorSortedSlots W M prev ms acc).testBit b) =
        boolToZ2 (acc.testBit b) +
        ∑ i : Fin ms.length, boolToZ2 (M.testBit (W * (ms[i.val] - prev) + b))
  | _, _, [], acc, _ => by simp [xorSortedSlots]
  | M, prev, m :: ms, acc, h => by
      simp only [isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      unfold xorSortedSlots
      rw [xorSortedSlots_testBit W b hb (M >>> (W * (m - prev))) m ms _ h.2,
        Nat.testBit_xor, boolToZ2_xor, and_low_mask_testBit _ W b hb, Nat.testBit_shiftRight]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      have htail :
          (∑ x : Fin ms.length,
            boolToZ2 ((M >>> (W * (m - prev))).testBit (W * (ms[x.val] - m) + b))) =
          ∑ x : Fin ms.length, boolToZ2 (M.testBit (W * (ms[x.val] - prev) + b)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Nat.testBit_shiftRight]
        have hle : m ≤ ms[x.val] := isSortedFrom_le m ms x.val x.isLt h.2
        have hidx : W * (m - prev) + (W * (ms[x.val] - m) + b) = W * (ms[x.val] - prev) + b := by
          have h1 : (m - prev) + (ms[x.val] - m) = ms[x.val] - prev := by omega
          calc W * (m - prev) + (W * (ms[x.val] - m) + b)
              = W * ((m - prev) + (ms[x.val] - m)) + b := by ring
            _ = W * (ms[x.val] - prev) + b := by rw [h1]
        rw [hidx]
      rw [htail]
      ring

private theorem xorBitsAt_eq (M : ℕ) :
    ∀ (ms : List ℕ) (acc : Bool),
      boolToZ2 (xorBitsAt M ms acc) =
        boolToZ2 acc + ∑ i : Fin ms.length, boolToZ2 (M.testBit ms[i.val])
  | [], acc => by simp [xorBitsAt]
  | m :: ms, acc => by
      unfold xorBitsAt
      rw [xorBitsAt_eq M ms (xor acc (M.testBit m)), boolToZ2_xor]
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      ring

/-! ### 2.2 Base-4 Finite-Difference Binary-Tree Möbius Evaluators (`mobiusCube7_4`, `mobiusMulGx_4`, `mobiusLowCube_4`) -/

private def addModFast (a b : ℕ) : ℕ :=
  let s := a + b
  match Nat.ble Secp256k1.p s with
  | true => s - Secp256k1.p
  | false => s

private theorem addModFast_eq {a b : ℕ} (ha : a < Secp256k1.p) (hb : b < Secp256k1.p) :
    addModFast a b = (a + b) % Secp256k1.p := by
  unfold addModFast
  dsimp only
  cases hble : Nat.ble Secp256k1.p (a + b)
  · have hlt : a + b < Secp256k1.p := by
      have : ¬ (Secp256k1.p ≤ a + b) := by
        intro hle
        have := Nat.ble_eq.mpr hle
        rw [hble] at this; cases this
      omega
    exact (Nat.mod_eq_of_lt hlt).symm
  · have hle : Secp256k1.p ≤ a + b := Nat.ble_eq.mp hble
    have hsub_lt : a + b - Secp256k1.p < Secp256k1.p := by omega
    have heq : a + b = (a + b - Secp256k1.p) + 1 * Secp256k1.p := by omega
    conv_rhs => rw [heq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]

private structure CubeAcc where
  m : ℕ
  rhs : ℕ
  d1 : ℕ
  d2 : ℕ

private def mobiusCube7_4 : ℕ → ℕ → ℕ → ℕ → CubeAcc
  | 0, r0, a0, b0 =>
      let r1 := addModFast r0 a0; let a1 := addModFast a0 b0; let b1 := addModFast b0 6
      let r2 := addModFast r1 a1; let a2 := addModFast a1 b1; let b2 := addModFast b1 6
      let r3 := addModFast r2 a2; let a3 := addModFast a2 b2; let b3 := addModFast b2 6
      let r4 := addModFast r3 a3; let a4 := addModFast a3 b3; let b4 := addModFast b3 6
      let lo := r0 ||| ((r0 ^^^ r1) <<< 256)
      let hi := r2 ||| ((r2 ^^^ r3) <<< 256)
      ⟨lo ||| ((lo ^^^ hi) <<< 512), r4, a4, b4⟩
  | d + 1, rhs, d1, d2 =>
      let lo := mobiusCube7_4 d rhs d1 d2
      let hi := mobiusCube7_4 d lo.rhs lo.d1 lo.d2
      ⟨lo.m ||| ((lo.m ^^^ hi.m) <<< (1024 <<< d)), hi.rhs, hi.d1, hi.d2⟩

private def cube7D1 (x : ℕ) : ℕ := (3 * x * x + 3 * x + 1) % Secp256k1.p
private def cube7D2 (x : ℕ) : ℕ := (6 * x + 6) % Secp256k1.p

private theorem secpCube7Nat_lt_two_pow_gq (x : ℕ) : secpCube7Nat x < 2 ^ 256 := by
  unfold secpCube7Nat
  exact lt_trans (Nat.mod_lt _ Secp256k1.p_prime.pos) (by decide)

private theorem cube7_step (x : ℕ) :
    addModFast (secpCube7Nat x) (cube7D1 x) = secpCube7Nat (x + 1) ∧
    addModFast (cube7D1 x) (cube7D2 x) = cube7D1 (x + 1) ∧
    addModFast (cube7D2 x) 6 = cube7D2 (x + 1) := by
  have hp := Secp256k1.p_prime.pos
  have hr : secpCube7Nat x < Secp256k1.p := Nat.mod_lt _ hp
  have hd1 : cube7D1 x < Secp256k1.p := Nat.mod_lt _ hp
  have hd2 : cube7D2 x < Secp256k1.p := Nat.mod_lt _ hp
  have h6 : 6 < Secp256k1.p := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [addModFast_eq hr hd1]; unfold secpCube7Nat cube7D1
    rw [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; ring
  · rw [addModFast_eq hd1 hd2]; unfold cube7D1 cube7D2
    rw [Nat.add_mod_mod, Nat.mod_add_mod]; congr 1; ring
  · rw [addModFast_eq hd2 h6]; unfold cube7D2
    rw [Nat.mod_add_mod]; congr 1

private theorem mobiusCube7_4_sound :
    ∀ (d off : ℕ),
      IsMobiusPacked 256 (d + 2) (fun u => secpCube7Nat (off + u))
        (mobiusCube7_4 d (secpCube7Nat off) (cube7D1 off) (cube7D2 off)).m ∧
      (mobiusCube7_4 d (secpCube7Nat off) (cube7D1 off) (cube7D2 off)).rhs = secpCube7Nat (off + 2 ^ (d + 2)) ∧
      (mobiusCube7_4 d (secpCube7Nat off) (cube7D1 off) (cube7D2 off)).d1 = cube7D1 (off + 2 ^ (d + 2)) ∧
      (mobiusCube7_4 d (secpCube7Nat off) (cube7D1 off) (cube7D2 off)).d2 = cube7D2 (off + 2 ^ (d + 2))
  | 0, off => by
      unfold mobiusCube7_4
      dsimp only
      obtain ⟨hr1, ha1, hb1⟩ := cube7_step off
      obtain ⟨hr2, ha2, hb2⟩ := cube7_step (off + 1)
      obtain ⟨hr3, ha3, hb3⟩ := cube7_step (off + 2)
      obtain ⟨hr4, ha4, hb4⟩ := cube7_step (off + 3)
      rw [hr1, ha1, hb1, hr2, ha2, hb2, hr3, ha3, hb3, hr4, ha4, hb4]
      have h0 : IsMobiusPacked 256 0 (fun u => secpCube7Nat (off + u)) (secpCube7Nat off) :=
        isMobiusPacked_zero 256 _ (by simpa using secpCube7Nat_lt_two_pow_gq off)
      have h1 : IsMobiusPacked 256 0 (fun u => secpCube7Nat (off + (u + 2 ^ 0))) (secpCube7Nat (off + 1)) :=
        isMobiusPacked_zero 256 _ (by simpa using secpCube7Nat_lt_two_pow_gq (off + 1))
      have h2 : IsMobiusPacked 256 0 (fun u => secpCube7Nat (off + (u + 2 ^ 1))) (secpCube7Nat (off + 2)) :=
        isMobiusPacked_zero 256 _ (by simpa using secpCube7Nat_lt_two_pow_gq (off + 2))
      have h3 : IsMobiusPacked 256 0 (fun u => secpCube7Nat (off + ((u + 2 ^ 0) + 2 ^ 1))) (secpCube7Nat (off + 3)) :=
        isMobiusPacked_zero 256 _ (by simpa using secpCube7Nat_lt_two_pow_gq (off + 3))
      have hlo := isMobiusPacked_step 256 0 (fun u => secpCube7Nat (off + u)) _ _ h0 h1
      have hhi := isMobiusPacked_step 256 0 (fun u => secpCube7Nat (off + (u + 2 ^ 1))) _ _ h2 h3
      have hall := isMobiusPacked_step 256 1 (fun u => secpCube7Nat (off + u)) _ _ hlo hhi
      exact ⟨hall, by rfl, by rfl, by rfl⟩
  | d + 1, off => by
      obtain ⟨hlo_m, hlo_r, hlo_1, hlo_2⟩ := mobiusCube7_4_sound d off
      obtain ⟨hhi_m, hhi_r, hhi_1, hhi_2⟩ := mobiusCube7_4_sound d (off + 2 ^ (d + 2))
      unfold mobiusCube7_4
      dsimp only
      rw [hlo_r, hlo_1, hlo_2]
      have hshift : 1024 <<< d = 256 * 2 ^ (d + 2) := by
        rw [Nat.shiftLeft_eq]; ring
      rw [hshift]
      have hhi_m' : IsMobiusPacked 256 (d + 2)
          (fun u => secpCube7Nat (off + (u + 2 ^ (d + 2))))
          (mobiusCube7_4 d (secpCube7Nat (off + 2 ^ (d + 2)))
            (cube7D1 (off + 2 ^ (d + 2))) (cube7D2 (off + 2 ^ (d + 2)))).m := by
        have hfun : (fun u => secpCube7Nat (off + (u + 2 ^ (d + 2)))) =
            (fun u => secpCube7Nat (off + 2 ^ (d + 2) + u)) := funext fun u => by congr 1; omega
        rw [hfun]; exact hhi_m
      have hall := isMobiusPacked_step 256 (d + 2) (fun u => secpCube7Nat (off + u)) _ _ hlo_m hhi_m'
      have hoff : off + 2 ^ (d + 2) + 2 ^ (d + 2) = off + 2 ^ (d + 1 + 2) := by
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]; omega
      exact ⟨hall, by rw [hhi_r, hoff], by rw [hhi_1, hoff], by rw [hhi_2, hoff]⟩

private structure MulAcc where
  m : ℕ
  cur : ℕ

private def mobiusMulGx_4 : ℕ → ℕ → MulAcc
  | 0, c0 =>
      let c1 := addModFast c0 Secp256k1.Gx
      let c2 := addModFast c1 Secp256k1.Gx
      let c3 := addModFast c2 Secp256k1.Gx
      let c4 := addModFast c3 Secp256k1.Gx
      let lo := c0 ||| ((c0 ^^^ c1) <<< 256)
      let hi := c2 ||| ((c2 ^^^ c3) <<< 256)
      ⟨lo ||| ((lo ^^^ hi) <<< 512), c4⟩
  | d + 1, cur =>
      let lo := mobiusMulGx_4 d cur
      let hi := mobiusMulGx_4 d lo.cur
      ⟨lo.m ||| ((lo.m ^^^ hi.m) <<< (1024 <<< d)), hi.cur⟩

private def mulGxMod (x : ℕ) : ℕ := (Secp256k1.Gx * x) % Secp256k1.p

private theorem mulGxMod_lt_two_pow (x : ℕ) : mulGxMod x < 2 ^ 256 := by
  unfold mulGxMod
  exact lt_trans (Nat.mod_lt _ Secp256k1.p_prime.pos) (by decide)

private theorem mulGx_step (x : ℕ) :
    addModFast (mulGxMod x) Secp256k1.Gx = mulGxMod (x + 1) := by
  have hp := Secp256k1.p_prime.pos
  have hx : mulGxMod x < Secp256k1.p := Nat.mod_lt _ hp
  have hGx : Secp256k1.Gx < Secp256k1.p := by decide
  rw [addModFast_eq hx hGx]
  unfold mulGxMod
  rw [Nat.mod_add_mod]
  congr 1

private theorem mobiusMulGx_4_sound :
    ∀ (d off : ℕ),
      IsMobiusPacked 256 (d + 2) (fun u => mulGxMod (off + u))
        (mobiusMulGx_4 d (mulGxMod off)).m ∧
      (mobiusMulGx_4 d (mulGxMod off)).cur = mulGxMod (off + 2 ^ (d + 2))
  | 0, off => by
      unfold mobiusMulGx_4
      dsimp only
      rw [mulGx_step off, mulGx_step (off + 1), mulGx_step (off + 2), mulGx_step (off + 3)]
      have h0 := isMobiusPacked_zero 256 (fun u => mulGxMod (off + u)) (by simpa using mulGxMod_lt_two_pow off)
      have h1 := isMobiusPacked_zero 256 (fun u => mulGxMod (off + (u + 2 ^ 0))) (by simpa using mulGxMod_lt_two_pow (off + 1))
      have h2 := isMobiusPacked_zero 256 (fun u => mulGxMod (off + (u + 2 ^ 1))) (by simpa using mulGxMod_lt_two_pow (off + 2))
      have h3 := isMobiusPacked_zero 256 (fun u => mulGxMod (off + ((u + 2 ^ 0) + 2 ^ 1))) (by simpa using mulGxMod_lt_two_pow (off + 3))
      have hlo := isMobiusPacked_step 256 0 (fun u => mulGxMod (off + u)) _ _ h0 h1
      have hhi := isMobiusPacked_step 256 0 (fun u => mulGxMod (off + (u + 2 ^ 1))) _ _ h2 h3
      exact ⟨isMobiusPacked_step 256 1 (fun u => mulGxMod (off + u)) _ _ hlo hhi, rfl⟩
  | d + 1, off => by
      obtain ⟨hlo_m, hlo_c⟩ := mobiusMulGx_4_sound d off
      obtain ⟨hhi_m, hhi_c⟩ := mobiusMulGx_4_sound d (off + 2 ^ (d + 2))
      unfold mobiusMulGx_4
      dsimp only
      rw [hlo_c]
      have hshift : 1024 <<< d = 256 * 2 ^ (d + 2) := by rw [Nat.shiftLeft_eq]; ring
      rw [hshift]
      have hhi_m' : IsMobiusPacked 256 (d + 2)
          (fun u => mulGxMod (off + (u + 2 ^ (d + 2))))
          (mobiusMulGx_4 d (mulGxMod (off + 2 ^ (d + 2)))).m := by
        have hfun : (fun u => mulGxMod (off + (u + 2 ^ (d + 2)))) =
            (fun u => mulGxMod (off + 2 ^ (d + 2) + u)) := funext fun u => by congr 1; omega
        rw [hfun]; exact hhi_m
      have hall := isMobiusPacked_step 256 (d + 2) (fun u => mulGxMod (off + u)) _ _ hlo_m hhi_m'
      have hoff : off + 2 ^ (d + 2) + 2 ^ (d + 2) = off + 2 ^ (d + 1 + 2) := by
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]; omega
      exact ⟨hall, by rw [hhi_c, hoff]⟩

private def mobiusLowCube_4 : ℕ → ℕ → ℕ → ℕ → CubeAcc
  | 0, r0, a0, b0 =>
      let r1 := r0 + a0; let a1 := a0 + b0; let b1 := b0 + 6
      let r2 := r1 + a1; let a2 := a1 + b1; let b2 := b1 + 6
      let r3 := r2 + a2; let a3 := a2 + b2; let b3 := b2 + 6
      let r4 := r3 + a3; let a4 := a3 + b3; let b4 := b3 + 6
      let lo := r0 ||| ((r0 ^^^ r1) <<< 48)
      let hi := r2 ||| ((r2 ^^^ r3) <<< 48)
      ⟨lo ||| ((lo ^^^ hi) <<< 96), r4, a4, b4⟩
  | d + 1, rhs, d1, d2 =>
      let lo := mobiusLowCube_4 d rhs d1 d2
      let hi := mobiusLowCube_4 d lo.rhs lo.d1 lo.d2
      ⟨lo.m ||| ((lo.m ^^^ hi.m) <<< (192 <<< d)), hi.rhs, hi.d1, hi.d2⟩

private def lowCubeNat (x : ℕ) : ℕ := x * x * x + 7
private def lowCubeD1 (x : ℕ) : ℕ := 3 * x * x + 3 * x + 1
private def lowCubeD2 (x : ℕ) : ℕ := 6 * x + 6

private theorem lowCubeNat_lt_two_pow_48 {x : ℕ} (hx : x < 32768) : lowCubeNat x < 2 ^ 48 := by
  unfold lowCubeNat
  have h1 : x * x ≤ 32768 * 32768 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : x * x * x ≤ 32768 * 32768 * 32768 := Nat.mul_le_mul h1 (by omega)
  omega

private theorem secpCube7Nat_eq_lowCubeNat {x : ℕ} (hx : x < 32768) :
    secpCube7Nat x = lowCubeNat x := by
  unfold secpCube7Nat lowCubeNat
  have hlt : x * x * x + 7 < Secp256k1.p :=
    lt_trans (lowCubeNat_lt_two_pow_48 hx) (by decide)
  exact Nat.mod_eq_of_lt hlt

private theorem mobiusLowCube_4_sound :
    ∀ (d off : ℕ), off + 2 ^ (d + 2) ≤ 32768 →
      IsMobiusPacked 48 (d + 2) (fun u => lowCubeNat (off + u))
        (mobiusLowCube_4 d (lowCubeNat off) (lowCubeD1 off) (lowCubeD2 off)).m ∧
      (mobiusLowCube_4 d (lowCubeNat off) (lowCubeD1 off) (lowCubeD2 off)).rhs = lowCubeNat (off + 2 ^ (d + 2)) ∧
      (mobiusLowCube_4 d (lowCubeNat off) (lowCubeD1 off) (lowCubeD2 off)).d1 = lowCubeD1 (off + 2 ^ (d + 2)) ∧
      (mobiusLowCube_4 d (lowCubeNat off) (lowCubeD1 off) (lowCubeD2 off)).d2 = lowCubeD2 (off + 2 ^ (d + 2))
  | 0, off, hbound => by
      unfold mobiusLowCube_4
      dsimp only
      have hr : ∀ x : ℕ, lowCubeNat x + lowCubeD1 x = lowCubeNat (x + 1) := fun x => by
        unfold lowCubeNat lowCubeD1; ring
      have ha : ∀ x : ℕ, lowCubeD1 x + lowCubeD2 x = lowCubeD1 (x + 1) := fun x => by
        unfold lowCubeD1 lowCubeD2; ring
      have hb : ∀ x : ℕ, lowCubeD2 x + 6 = lowCubeD2 (x + 1) := fun x => by
        unfold lowCubeD2; ring
      rw [hr off, ha off, hb off, hr (off + 1), ha (off + 1), hb (off + 1),
        hr (off + 2), ha (off + 2), hb (off + 2), hr (off + 3), ha (off + 3), hb (off + 3)]
      have h0 := isMobiusPacked_zero 48 (fun u => lowCubeNat (off + u))
        (by simpa using lowCubeNat_lt_two_pow_48 (by omega : off < 32768))
      have h1 := isMobiusPacked_zero 48 (fun u => lowCubeNat (off + (u + 2 ^ 0)))
        (by simpa using lowCubeNat_lt_two_pow_48 (by omega : off + 1 < 32768))
      have h2 := isMobiusPacked_zero 48 (fun u => lowCubeNat (off + (u + 2 ^ 1)))
        (by simpa using lowCubeNat_lt_two_pow_48 (by omega : off + 2 < 32768))
      have h3 := isMobiusPacked_zero 48 (fun u => lowCubeNat (off + ((u + 2 ^ 0) + 2 ^ 1)))
        (by simpa using lowCubeNat_lt_two_pow_48 (by omega : off + 3 < 32768))
      have hlo := isMobiusPacked_step 48 0 (fun u => lowCubeNat (off + u)) _ _ h0 h1
      have hhi := isMobiusPacked_step 48 0 (fun u => lowCubeNat (off + (u + 2 ^ 1))) _ _ h2 h3
      exact ⟨isMobiusPacked_step 48 1 (fun u => lowCubeNat (off + u)) _ _ hlo hhi, rfl, rfl, rfl⟩
  | d + 1, off, hbound => by
      have h2pow : 2 ^ (d + 1 + 2) = 2 ^ (d + 2) + 2 ^ (d + 2) := by
        rw [show d + 1 + 2 = (d + 2) + 1 by omega, pow_succ]; omega
      have hoff : off + 2 ^ (d + 2) + 2 ^ (d + 2) = off + 2 ^ (d + 1 + 2) := by omega
      have hbound_lo : off + 2 ^ (d + 2) ≤ 32768 := by
        have hle : off + 2 ^ (d + 2) ≤ off + 2 ^ (d + 1 + 2) := by
          rw [h2pow]; exact Nat.add_le_add_left (Nat.le_add_right _ _) off
        exact Nat.le_trans hle hbound
      obtain ⟨hlo_m, hlo_r, hlo_1, hlo_2⟩ := mobiusLowCube_4_sound d off hbound_lo
      obtain ⟨hhi_m, hhi_r, hhi_1, hhi_2⟩ := mobiusLowCube_4_sound d (off + 2 ^ (d + 2)) (by rw [hoff]; exact hbound)
      unfold mobiusLowCube_4
      dsimp only
      rw [hlo_r, hlo_1, hlo_2]
      have hshift : 192 <<< d = 48 * 2 ^ (d + 2) := by rw [Nat.shiftLeft_eq]; ring
      rw [hshift]
      have hhi_m' : IsMobiusPacked 48 (d + 2)
          (fun u => lowCubeNat (off + (u + 2 ^ (d + 2))))
          (mobiusLowCube_4 d (lowCubeNat (off + 2 ^ (d + 2)))
            (lowCubeD1 (off + 2 ^ (d + 2))) (lowCubeD2 (off + 2 ^ (d + 2)))).m := by
        have hfun : (fun u => lowCubeNat (off + (u + 2 ^ (d + 2)))) =
            (fun u => lowCubeNat (off + 2 ^ (d + 2) + u)) := funext fun u => by congr 1; omega
        rw [hfun]; exact hhi_m
      have hall := isMobiusPacked_step 48 (d + 2) (fun u => lowCubeNat (off + u)) _ _ hlo_m hhi_m'
      exact ⟨hall, by rw [hhi_r, hoff], by rw [hhi_1, hoff], by rw [hhi_2, hoff]⟩

/-! ### 2.3 Verified `k = 16` Bitcoin `secp256k1` Subcube ANF Witnesses & Flagship `MC ≥ 267 / 268` Theorems -/
private def cube16Masks : List ℕ := [
  0x1fff, 0x2fff, 0x37ff, 0x3bff, 0x3dff, 0x3eff, 0x3f7f, 0x3fbf, 0x3fdf, 0x3fef, 0x3ff7, 0x3ffb, 0x3ffd, 0x3ffe, 0x3fff, 0x4fff,
  0x57ff, 0x5bff, 0x5dff, 0x5eff, 0x5f7f, 0x5fbf, 0x5fdf, 0x5fef, 0x5ff7, 0x5ffb, 0x5ffd, 0x5ffe, 0x5fff, 0x67ff, 0x6bff, 0x6dff,
  0x6eff, 0x6f7f, 0x6fbf, 0x6fdf, 0x6fef, 0x6ff7, 0x6ffb, 0x6ffd, 0x6ffe, 0x6fff, 0x73ff, 0x75ff, 0x76ff, 0x777f, 0x77bf, 0x77df,
  0x77ef, 0x77f7, 0x77fb, 0x77fd, 0x77fe, 0x77ff, 0x79ff, 0x7aff, 0x7b7f, 0x7bbf, 0x7bdf, 0x7bef, 0x7bf7, 0x7bfb, 0x7bfd, 0x7bfe,
  0x7bff, 0x7cff, 0x7d7f, 0x7dbf, 0x7ddf, 0x7def, 0x7df7, 0x7dfb, 0x7dfd, 0x7dfe, 0x7dff, 0x7e7f, 0x7ebf, 0x7edf, 0x7eef, 0x7ef7,
  0x7efb, 0x7efd, 0x7efe, 0x7eff, 0x7f3f, 0x7f5f, 0x7f6f, 0x7f77, 0x7f7b, 0x7f7d, 0x7f7e, 0x7f7f, 0x7f9f, 0x7faf, 0x7fb7, 0x7fbb,
  0x7fbd, 0x7fbe, 0x7fbf, 0x7fcf, 0x7fd7, 0x7fdb, 0x7fdd, 0x7fde, 0x7fdf, 0x7fe7, 0x7feb, 0x7fed, 0x7fee, 0x7fef, 0x7ff3, 0x7ff5,
  0x7ff6, 0x7ff7, 0x7ff9, 0x7ffa, 0x7ffb, 0x7ffc, 0x7ffd, 0x7ffe, 0x7fff, 0x8fff, 0x97ff, 0x9bff, 0x9dff, 0x9eff, 0x9f7f, 0x9fbf,
  0x9fdf, 0x9fef, 0x9ff7, 0x9ffb, 0x9ffd, 0x9fff, 0xa7ff, 0xadff, 0xafff, 0xb7ff, 0xbbff, 0xbdff, 0xbeff, 0xbf7f, 0xbfbf, 0xbfdf,
  0xbfef, 0xbff7, 0xbffb, 0xbffd, 0xbffe, 0xbfff, 0xcfff, 0xd7ff, 0xdbff, 0xddff, 0xdeff, 0xdf7f, 0xdfbf, 0xdfdf, 0xdfef, 0xdff7,
  0xdffb, 0xdffd, 0xdffe, 0xdfff, 0xe7ff, 0xebff, 0xedff, 0xeeff, 0xef7f, 0xefbf, 0xefdf, 0xefef, 0xeff7, 0xeffb, 0xeffd, 0xeffe,
  0xefff, 0xf3ff, 0xf5ff, 0xf6ff, 0xf77f, 0xf7bf, 0xf7df, 0xf7ef, 0xf7f7, 0xf7fb, 0xf7fd, 0xf7fe, 0xf7ff, 0xf9ff, 0xfaff, 0xfb7f,
  0xfbbf, 0xfbdf, 0xfbef, 0xfbf7, 0xfbfb, 0xfbfd, 0xfbfe, 0xfbff, 0xfcff, 0xfd7f, 0xfdbf, 0xfddf, 0xfdef, 0xfdf7, 0xfdfb, 0xfdfd,
  0xfdfe, 0xfdff, 0xfe7f, 0xfebf, 0xfedf, 0xfeef, 0xfef7, 0xfefb, 0xfefd, 0xfefe, 0xfeff, 0xff3f, 0xff5f, 0xff6f, 0xff77, 0xff7b,
  0xff7d, 0xff7e, 0xff7f, 0xff9f, 0xffaf, 0xffb7, 0xffbb, 0xffbd, 0xffbe, 0xffbf, 0xffcf, 0xffd7, 0xffdb, 0xffdd, 0xffde, 0xffdf,
  0xffe7, 0xffeb, 0xffed, 0xffee, 0xffef, 0xfff3, 0xfff5, 0xfff6, 0xfff7, 0xfff9, 0xfffa, 0xfffb, 0xfffc, 0xfffd, 0xfffe, 0xffff
]

private def cube16Cols : List ℕ := [
  0x294704eb4e71f04d09409600292a8a4d5dd2015517df3b3b8e90907ee9312d9, 0x8ae72165a54d7fd5d80d0333c2940b982967c2f77c28e50419794bc9d109a0f2,
  0xe284bafa36b55e7968861d138cde4cbc71afee0701fb47496603fa032536a99b, 0xd155c2ca32ea9cca329bf4c47f036aa139ba3222f9df84b56f00787d0114850b,
  0xe3a73bf8783f32fd6fba261e81e7a9feeda5b9c960c20d9ee20dfcf334954cc7, 0x9bb6331fd66007d05770079664fb72cab92dd472dea79f3805d19b3e77c9f8fd,
  0x962ec718230d9e2b828041768e5784828d46582aacc549a896c5bb0f2e249c8a, 0xfa3544cdcbe84692d48fb8568a48732eff26a7f52768fcb96f6e7b72c7d249c0,
  0x6ed6a2ea4d4e9cef8d44e2b14a0e2e98abc45347e450d9fb0e0c7688d7a7418d, 0x6f9fd34dae6f7aa58507278e915e2f945df7dedd45a083418f395441b5df68bc,
  0x5852dc6b82ec388b699c9ec1acb40db393972e4fa269f84b05199ce23ce24a17, 0xa09f8f46736e17ade5529c6932a7fc96ff13a49edd0fbd565573721476a86f2e,
  0x9f2f785589a80b58a4a9bc62a6a5e55c2a1b6754e5d7a32afcb76dd1ee2c6993, 0xaf8987c9694376dcfaef2a90b8a94193e9f030f7368170c334c796b959d96336,
  0xdf30b4da17cb03fcc84cf97ead4e7f4b0ad8492ce3e65a2071826fdf282d1d53, 0x1bcb07bd262a3906d239bd81c587a1384bbf6f628d48e83c97d0434c37747b99,
  0x35ec028bb0e376824ac92f22cbf1fa9690f4fd5981ee1a20da5aaa5b127ff9e7, 0xfe0c685ab2d198a0652c3d0d1fa92ff38cb0e72c4aee1cf1d433142c18e22c9a,
  0x145799421edf02234eaa08d7710119110d97a2273a18c0b7e9ebbf5eb85d9107, 0x1a9f1a1e223f33b4c654f23809c42b59d93483d54bdb9a2570ba02fb72c6dbb8,
  0x29db0a8d58ecaceea9dd9549731b512f2c485f404c12dce788230fb5161c12b3, 0x6b2a87e3f0e1ff1ca5b6018652327a9a0762125171ffe5ceb15129319cd8e8ee,
  0xd8cd097f000624a29744d5328ad7cd09e33db224069ed5305e3e01f457084355, 0xcfa2ccf43892293708ad23bb6543ce34c36460e2d9c32cf684e77ca041731f00,
  0xfbca073d7c4bad35416e2d3c22f067883248f5e0875e81f6f6fc5a24ea19f55c, 0x184ba212e7c6c47b7cbe5da2ca6ac58ab068b8fd265fcf350147a399488f39c4,
  0xfb2adf0c9856ac0db9b0a914cecf7d3a079fda55ac7332049a4f0043d0f57fbb, 0xda84f6e7aadf05976d5ffcd5587af0451d35b73192c08d9b71342e82e21bd32e,
  0xfb2571a011541c4625cf296fe0ea2a9be0275996d2181bf49e1d3cfcef100e00, 0xdb7e81a73c6d88037132102e8ccd0035c58a77bdf10996f33e0cc2c62f427741,
  0xb68633bb1cf9bca2a142e230115792bbd514f2eb76e1127fff5c4eefb8d70ab1, 0x56a0729e66c95a1c366026b60837c48eaaf89cb54c39249bcdcf06af62db1717,
  0xb502b7ab3e9466a3b754355791000c103554cc44ed5b425fbafcd5d4baa16f8e, 0xc4744338ec2c33d3ee6d66426a0771deec56ee6f94c66f9cfbe0f86943cf13ed,
  0xb1bfea4b60fbcd18ddbc85ea2d994830626c625d1e68e7431e388f438fdf7173, 0x40cd10eeb9395507056d16d476476016ee1c514561b44ef93582d10df020f649,
  0x7821da07802b067d534830abc89520a1d6965be028ab8a6b5a7a0e1f8af5a71c, 0xbc626de841440cd82cb440535f501512f9d228ae0271056a10cde48bf8ecb961,
  0x16c13cbd637606fdecaa0f3a4008008f035f4aba8e05b09802b60c00bbfbd9dc, 0x50b6256143a2bcc598a2fbbbcf83e982cba2c1a6e7fd51b1fead9420f29aa1bc,
  0xa3bc517469c13e7094f7b610a51923d2f74fc5df56af69fbbe6134ad0caf4b2c, 0xd2059da960ac8c966994e6cde770c016e404de4fe5bb6fe4c777669a63c5f7e0,
  0x31f912a9268eb21e094c6ecf8c8c65b85e5cbbc9e9d42be43663a6c4be14e0e8, 0x9289f25edf48b20545be6edbcf470196feb87e46a87b3f461971745058d36e9,
  0xeadb37ebb164a2dc8da5a0639af25fcc5fee5b7ed9325655163de382bc7e5623, 0xa8b1412f97cd0a29f180f4b16deaeffd7b47398a5a4e0f298a8acc9371d416f7,
  0x8a84c1c9235aed435e5ae7afab01a6fe37880b41c6eefbafdff3e15b6b3d1ccc, 0x39a707007275c4d77ea8d7db333a639cde0a266127e0ff4f201a8890991e49c0,
  0xa7000b3a897b65d15a2cdd05689a9bfab7c318019593e021865f0c95e7e8bf12, 0x39be1bf3d631e10e85053f4e86aafb58edd06f7954fed91f185bab00cafd26e1,
  0xf4c4ff24d983c146c8689a974f61fc966543d74d6091d37902a91288f17a201f, 0x20b4a54c90fb3ccf24ee247ad7291040947f039e74947e178c45cacacf404eef,
  0xcd9dab29018879f21f8d8cf8ba7500ee3dd29479b90f43a18023a49837bfdb52, 0x4448c087cbee094da9a6a35a75889d66388e9663db26fb8cd839cc4991404755,
  0x4bc49f6e5b725c42cbd46a89f1c15812c6676768755f1d206843f425ed881f54, 0x4d86f45a390c0aa6c3fd28585c10abd2f396f12c5ae72b162588056006b5bf53,
  0xde18aa9e13afc4f158f797f34299b6e7e424aacc37235b95bb22ced113829e16, 0x4dc540ec8321ed8a69bc95cbb8818de353bdabccaf4fac32d6ccd4c68b34327f,
  0xdd9eb8de701569a4d6fa5341b5e0cfff371b9adb9fa64a2f7237cafdffed636e, 0xd3cea2b3b1ac94d0246abc69dcf68e61322b0e9ad20c20c95becb9f705f6460f,
  0xfa5ecb665e6359d49dac281fbf57ec6259155baa5f6b7d209ffc895da456213e, 0x4cf8e5b6c66c06f64e32a8ea07162ecee4e8d21cd0f02a4340679210d6ffa180,
  0xc2d0b7882ebada200820db54721dc7384dc9b5d3a736673db7be5e313e95d14, 0x766cec9a4f75bbbb552357d1fb1388dcada887776ca13cfc2cae673f4e163a48,
  0xb7cb49ac85d869a74661ba1f24eb545b27182ffcacc9ad38fbb4b571622e452e, 0xbe21b2f22c28def7209604af291df9d61f65baea45e73616a04099d4fb42d158,
  0x6d11cad8b9776285dcb5e62cba56fcd7a714883b3579c86185627120c6fb6c93, 0xf39a7032f8fc99f6639df0f029cc21cad1f77607728733f45447c235aa999df9,
  0x22a8fb547a4170bfa8698b00adcfa1b34132a04e891ddeec96a2b632720dcbd1, 0xe4ce6dc215a1ce00915c83aaa771d2ddc553a0cc963dfc5dc18022f9664a9c0e,
  0x771d31bd8578d21a17c9a9bd43e4363178d849a2775fb4cbdb17f011ee81c653, 0x9538f5fd01a4ade384bfe69bfbc534ca4f55064e8878546d2521de31794197f3,
  0x1d850bce055627fa9ae5a00a121a7a0d84f335b56b7ea922035e4155fd1bf5c0, 0x58994dd6d41ee440731c2d771240641292b9ae36cd4833064c5fef509be86ddb,
  0xc5e8593935ea73c06ce85fe0cc4af4c3f2295acab5d17d0b84dbc7687821ca1c, 0x2308c9dca50a1a798859e2d9f74264dd20b2e41af0f66bcc613b6747ae8ca4a,
  0x1e0bdb66a3a3df306511c61cb383e526bae477b993d70499a11cd15e35d94d7b, 0x65e0216188d01107f7c33793b9fd558b5c29734e5070134d08559038f1a06829,
  0x2debe0e8f7dccd70fa9bcd5a7ad742328c07c83e38017449e8cba466b673a3e9, 0xb2209d9d333ab1a7ff6dc5ea8b4d83c9c229191b41c8fcc4187e51ee73c64475,
  0x551be09ff4d959ed79b5d31311fa5e2a2b341cb57d35d43afa7e749e2cfc8586, 0x20104a2e1c7b38f6bb7d326494151606418179256beb30f9914428daa4726200,
  0x837d10bc2d1fd2cb53714a19255b2bb06d3e81fa688d3bec5c53d5a00abb9381, 0xe65a9ff14ed8e5248b9e7d2e385e1449f05f283e5cc4fbb387421785ea653399,
  0x2a30f54d5bf5455911e1931b9e29ff933900b8e59cf33c9376bc5cb737e9f170, 0xf185ca36781bfddbb32a5242dd2f7072be04de08a01189cc7df271664805e91,
  0x3ca3699c919c8cc618c2afc1f0c98bfdd20d1f95cd720fd508d46d5b6d858d5c, 0xa77ab1edd2a54c277e0215fa92f45038ecd3c6f06cc03a0042dcc36337c78fd0,
  0x715e255283a9be67f6c7e3d065b1ea8ccf09d08c90775deab807c2e0276dda44, 0x22a0f1ed50e218b75065d637bcfb73e6f20d24e863b5f464f08ee978adf46a2c,
  0xb15acfa99afcf8fa42bd209f32f45c0bcd3de4d8191d090249460b729324fa23, 0x60be4c9ba70d137ab7261b104591470f46846bcaf68afdc61c5ae38616603afd,
  0x73956e6123c83d24beba72f57332352233414b3f8518f1728932c1669a0c975a, 0x19c92aa97c652f287af8fb23e22065e4b952646b396898daada6b8c5034eed2d,
  0xa7678c0218575ad807c7c460a93c8bc0ff9d602c20b50963c67c39e771fab50d, 0x5f7359c48d0816db64c7eb19ad7377e9710b879a5ebf976183f5637859f0b9b,
  0xd11232e1265db03a98bc00fa998aa147cc377efe8497982cf4df1022055fe705, 0x9acc6ebdf82f5dceed6c78f9e9cf1012f109b8cf947a70a58f17da125b4061eb,
  0x812c944481096c6738682ac330fcb69734e675a5f060a880e300903efce874c1, 0xc75380faff9a548ae5b5c6fbc80f67c7fc656a007c37b7161ee0d9b4dce206dc,
  0xb7d7efebe51c4827856e10df9e13e2de908fc69fbbcf62952baa0ba6d255e11, 0xef4892cda3eeb6ccd7d047c74b334c097a24bae782fc19e1e4f3e356e84f4e6e,
  0x50a4c5423d0c0f83840af5d673b00082b7bf04ed37a333def90f6c4c16f85df, 0x8b9e39a8f87bde518d2fc62af628fdcb0f71585dbb2610f7b5556ef7dd83c82c,
  0x132a00a1f6177dd848d49ae442f05ffd045e691d0fbd01acc25a4a9b0f7acd60, 0x394943e70cac115970c046c528a5c114a4eb6e6fed2ab26f42b39605d7af2606,
  0x9309712f0144f59de98da4d96cb539a7fc3d056afe608cc3e7e3b2b675b2a648, 0x61c65383707066f7a0afc8d7bd7bb7bfe1db7a0afbb4697bcb6e8a8d25066164,
  0x4e73291c8831369b48a33a470821deaa8ea6a9ccb76daa0898eeaac0b5212275, 0x78dd0170eb1689b0a3636eb4770e0a864f3f30f6fa4d3cae093f326e578c2bde,
  0xb370828b02c9bf1192bf6d17f2e33af2c1d8647e3b34e5808c7b9a3927e1754c, 0xfd198be62914e08d01ff6c5ec25d07f008ab58351bed31cfc3b66273c0283b00,
  0xab5bbfeeff799311a2ca513f0db7adc0f72b5bb6cf2a7c176cf970f7782f7889, 0xd2ac896ae85232d6ffe549ea9efb7f7f8d7b4742968d8a924c60242e759cc0e3,
  0xcf84f02efc157fe14ac30e0317ca41125861eb788f4cd478af0aaa78470c076f, 0xd7f7cedab25921a5dcb7f64e6dd9eafadcc33caa52b62f48833f27a4d791544d,
  0x2a1518cb749ee74c31c621536604f5de31869680c71261899f2960df60f74fdd, 0x4c8a0539ac57b640f6633445127903ee0ac800d164a82502591e5c95595385ba,
  0xe119892e64f9375f0d44f3e239b91430ff1daad600a56523d1cfbe50350276db, 0x4feea452256984a1a20b1e0bda43080f907715bef02f592cd97f1ea7f85794d9,
  0xec96c96361c15cf7effb26580f59dabbf49fa49d7f067ee07cd28d50a1ab4642, 0x8f60b784e8585f0cfc9fbaf88270ce7141f8f8922f1f92f34a927eae0d7adc07,
  0xae1a2a8534d7e5e0fb395b101d62487a564c77cb70da9d35f4ab43445cf9e54b, 0x20dec9f4421b602fe29a009d9c9eb4632d531213bec58b4063c7ba045628f47b,
  0xbcae4753899747573ffe95ad58ba1371546dd27faafeecf96f8311052f40fedf, 0x22453d227bffd5b3db7df03215ec51b7ccfa167b0efb6a8a518f97c7215dc296,
  0xe13a4fd826ed09251e45ed1d2adef9909a9693f1ac86667efe62d568f14a6e1, 0x9a7ebcf5aac97a28a79dbd3ebbd09cf4a6e2f48d47f50f87839f2308ebe714ee,
  0xe797aa5741221972078e24bc58064c344a8f22b32359bd2178ffcd2a41a9900a, 0x86b0f4c5f79197555db3b805c2ce8d4976efbe4cc8d122bd60beeaca877601b,
  0x52f2beec7207368645c4df831a5854086dd3d025fa2a22404973f03999c9c527, 0xaf32386ba870c32276541cd9945a1a3205639f89c4c08dc6489c403c7dad779,
  0xccdb9030fcff52e95a21eeb8489dacf97e2817a702776e39764d86026b4a0dde, 0xfd0540ee4c00b054b3b977c7f98b60999c5db86f7031211d78440007c44ca07f,
  0x5b0b16127ec502c3d572dc6087d68c4ac40c396d363b186b84b3d9a2f4978c06, 0xb36fac01aa749ece02367c0ade38ee0822059b978dc01b07cf79611bd5a9a781,
  0x5f2d8e80e6649777934846aa3943ca9b8b53d4a295fc6d88ae746fae3dbed2f1, 0xfcbde9239f7583a382e7a3cfad8c13171b4120a00c92ce1da8e539931f92c9d3,
  0xd98542e043463f071e10fe1c4363c352b9b55749b81fe5b0c4caa234a85d1a5, 0x4a490bde28de82e683d86a549ac43de0fef3fb2995530d27c413d514d2616bed,
  0xdca074d670abcce4434f6ab767fef78f5abd284c5ee0d925e9bf4f1ecb780dba, 0x479256c4d9d90376a76cb14812b462af59c40fc68334aea7129af738d47e5502,
  0x3e22ddd482d9deb1b0937380152a6f870f3e3c18276cc7ee97d520fa3adaa356, 0x7fdd43a39b166e924ddce795168f02bfb236a5b744c7f6dbb5c81378f9bebf22,
  0x877ee671ad93d239eba54af0110337de2f617076cade3e2ee61ec59b15a0eb4b, 0x9166cc408feb56b09bb372f0444e29bf52478d63856deb750ff7ded1ac7bb1ed,
  0xf0fa91e90d5ac3a486de065f19326e56761c994af103fe36859d7a250c54fa23, 0x2e329ce330126a4289da096502d11a5a2188c98cf331d190fd8c37c050256114,
  0x5cb198e8e963fde2bd99b3ef440ac1e046204dd8f2765943ee608fd1a16dc7fb, 0x3099fcf8be9cdff24d5baa8a82931dbc95c3f24a4b28f68672d3c787c5d94e21,
  0xdd6728473a14e270605e79d3a14ef8becaa279bb40dc0566ecbd3e909ea3721d, 0x1fe7821a4139c40d1f5f1e7eef1299e5a37164b8c4ecf172cb74a61505f221d6,
  0x124bb75057b8a79273a977195631cf76cc29afc7824f0f0cfd9a3edfc15b2d62, 0x59a53bd8ca9dc72022f8596d89c7e124201a220b93e1018bf3115cb3fad89ee2,
  0xc8fd7474ceb56df1b2655c2b8a04ebed7238fa7dea0cb5ac370ad4d358e4d4b5, 0xcd4839f8042938e0eca54dc72bbb1ad1cdd31dbab80bf9b4d3df28978561023c,
  0x3ba3b1ee0a6b2d725a4c187d62ce3efe392cfcd4a3c8c7c76362e8c05d992eb9, 0xa095b5585440db34013937ab3ab26c46690ba5a055613cdd13c5443b92202128,
  0x619615afce48e25d65f27c53f2ccb0c4eba2252226befe11e7459c92cdc596d6, 0xa742877823596b8f15ab4ca692b987d9c7a5dcec6ac848add8d9ac439cf293da,
  0x70f0c63e187e75ec413471c2a394c3804b6621145b6c254d70676d32cd0a6488, 0xf34297d1f575adb2f1a3aa94dfee3a7cc21eb5e6a4e542129bbf5c33e3ed9d1f,
  0xd2f2804f3c7d525176cf2b49aa7ccade45a0dfa499912aa71724e863122a9ec1, 0xaef6aa8d6a9bcf33fc9215eaf0c50b40740ef55849d9c96a2a7d95a62a088635,
  0x9275080d43f17a5c809e35193a810dac01fad3d622b2d472bc3b99b8c2f849a7, 0x9743b988e62bbe29ff01d82712484b1d345be280598fffbd28bacd37c5dfe556,
  0x2021caed34864eb5668d070b7540301829f2697088f2c2655fab532963736f79, 0x411545cab33757a27e28307032ea762cf0a9c2847dfbffe316c404861f5328c,
  0xc5d4bf10af59be8dd1bbb60091eebe4364e4222871f3a614b48c9411ddf5081, 0x31bf11daf3a8b81d6a757a1cf4e35995132966bf7a2aa2f65ac8fdbb70667450,
  0x6b4e3f5253cd6aac7b9be802b826cc06605d91decb53f55464d5b0e17163d035, 0x4471a433feefbe120cc8d67e0fe4624573c54dd310e8679ed53992486f635b5b,
  0x9d21edfb7ad7223afd9d018f209cf4e17c9c1b5936109d1f801acaf68d4fef5f, 0x94cc8a044c3b91ab4d74d7d16ffd488f2dac00a1ce246863e200779db598fcd4,
  0x44459e0eaddc058dd9bcce4be01d7b3fe53c8c809454587467d5f3514d219fa7, 0x55208ed0d109fc2bef9364ddc1d21d2d11f91e14837e37d47891048fcec3ae4e,
  0xf1996a6eef3a51ba14b1a33affa80ea379e6a68e80cfee7e563848e5bf5c94fd, 0x7e561fab12a75d48ad7b05407571f074f10a48d6ba85c81f3787f28f42209587,
  0x7e2047a96dd28108113d3f9bac3f45807a7f9a8fbe9e1519d9fc9689d429b1a1, 0x4356149918efdbdfa702058591fec3da38f60ad61e663953bee0da90849d7bce,
  0x872050d270e79ec927f5a53216b6d90b44b66b0d4b4f69c533927965f1caa84c, 0xc90c33637e9ec1aa59a7e5ab5ea7f6b5eca0a460e86947c72c3af4979366ba92,
  0xcc9eeb020ae3aefdf895bcf95d9225903725602843c2275ccdabf0b5050a9c0b, 0xdf79e444877dbda79f99bad12150faa2d44f193293bd0d0ae4f2d05c110a998d,
  0x202dfebc3254693a5ed8bdc5b60e71343f966a02f6de86f151fe3e32d0b776ed, 0x9a554eb0fdcf9d08644bd38f90294b7aa834f73c7099838a485c4b5ba7d76981,
  0xb0a4b4b4b32e4b6251d59e1f36567a870e7bbdad6118c408657e8d984e171f67, 0x93845cc53315a9524d085b2babfd4f6eaf514bab34bafcb8b21174e7d13f71ce,
  0xfd3d8dfd966c133d842cf7bde7011abb8261745f5ad2da4ec37178cfaa9ecb49, 0x40dde8bc10237a55dcdbc80f6a7535c65abde54708ef4fdece72ec95c3485ce6,
  0x20bb55216302a82a3ab34eca77f5f8f9eefb2e6cdc9500c5d60817ddd4dace65, 0x640fad7951df13ab37f7d0986312aed0bf05fd86e576babb0c8c8651b896858b,
  0x52389bcc062d028f5899a13f7a7a5f9f39276389fe95336d4a64a2e18d4a9820, 0x17258141ab2ef6e93631a2ecdef1b7a3133e44b5bd11c7c8216f8a6cddce7e1f,
  0x850bc5c229190fdfc535db5f2b708157a4b322b4e7a575aa578957627ee57603, 0xfd508f24874efdffc65dbb586a23c1cee600b19c25fefb5172083aa54092daab,
  0xc02807187fb10962fdaf28e1c60f9d6d23c597f75bc3ce1429f9e3418e5f23a8, 0x7f34fe6584506edafaf1726cb6a07108b0f640d27dc0631ea832e466b0c79ed8,
  0x570bd86d4277f352bf99c8e5ae79864524bb30172791d6788627768a84968634, 0x16130d96176166d1d2e6060daa6f831f31f7415b0bd231211310520211790acd,
  0xf7be60b5bc7f9036d276b1b0b81ff965f9467a2e778ffc85d6f2579840cecbb2, 0x6b92c55c5977152e9d7e9085d972d00fc63ba15fa21d2924acdae153ac10421e,
  0xcb465b5aaa3f7e1d0a0be428af15010bd527b64cef0c693e8ad6e9b58da94d4e, 0x27d4749d199941a29eaee642e66e2ec080cea2c9041e752ac1ef8f6bfdea042e,
  0x3cf18b9c21f107daa5cced234da28a9819962380bb436e1190e62405e712fbe2, 0x2d144926d77f25c1ef6ba2909e74f135ab1fee1b0ac116dc7971759a65572bcb,
  0xf103e902ca469152247289325e73ca7c0e4c4309c0a2cd71e334d7f34e8b67c3, 0x44baeac6d139eecbecd77f8c7e9a0d7828fdd1f7e572d2be637e454da4471598,
  0xcdf3efbe5d3bbb16bcf384a586f1b55d728d9dd2ad6a9bdeb0ee1bf6c50ca0f5, 0xc84b8f60ca07e303e3a3fa11c6f234a7ebe7984542b689b34e55f029b54b5be9,
  0xba86c32faea4b7ba3012440ef39b3f898c8bc317244054abef6ee3b173087ac6, 0x839606c89354ec2274349c30fabf1a16dff67dce967271751a1985485b746e2,
  0x80a16ef4943fc3490e81b3d4dac01a234a2f5f7f2fe2be0c1697cbc55de69110, 0xd2f13001efd4f6af25795efc0b90d8df13db5b65a565127e03da488673bfc3f,
  0x9c0be808a8a1d1d793d70a5aedf341970e2d6fbf348693acc397e032afff38fd, 0x41d87bdbc924d0d4726b200e8223d9a4535ba0864d0c391c9aef1c40e0fa2b7,
  0x2e1c0594f77cbf7d1a8df4841d12a0107c504e8d6a6a049621b2a227b37abd74, 0x8dc1bad194175adcecfb47aa66e8a073052f3027a23be80ab2bb74069512bacb,
  0x17a51510af9c76504b0ae4afaa402ceedf9b2c3be654df1c0e83eeb42112bf57, 0x9573132636ba21420327367da7487e1f5745a2dff627ba216f7f0e25c1f42d0d,
  0x7ee421484baa1d49a2fddf43240b7d3486b99457245300e769e16be6ecc5a7c3, 0x5fd2a8d33fd4fcc3be771662d27a0578a1d8bb44b9b82490c8036a477083e5f3,
  0xee425345018f29890f0a544174f7d34be6224313a369b026b7c0970e05306ca3, 0xeb8861b9133e84fcd1a33f20f4917f44592f5f876cbd4f42e99b7f61cf9a79fb,
  0xe646a608f33013aad3148f7f90055e98f4c2e4f65b2cadc6afa528c5cac7f30b, 0x200aa6122b1422f26a6d05eb4eb7369d8cf1de206b047401e4ab149a579e98d9,
  0x24ebc693ec5fa55be518c31ca70f5abe501750fd728d1693f859dd39f26d3e29, 0xb074567ea134c133a91bfe98775620f6c0b3e0bc94c086c23f5796a85b9f224f,
  0xeea0c1b309769d9e7023ec518cd9ad30f0fe006254daa1ae1d04ea68d8d05e1f, 0x76e50b2f24c8c12f9802faeeda031f5a83b3c53221bf4f28873938f09af2a11a,
  0xca4f6fa7fe6b86b8d1d84dd9d531d370d268dd1c976fc4b21388c842c1461864, 0xf655a0a02d4fca4d49dc75135850ac9d88bd787def2fd3b1c71b645fedd84e86,
  0x3c5aaff5b804499e9e24242ef7b207680663d821a66dcf7708ce79a8d91fcce4, 0x632d04e72a6ef3273f787beb38fa6b0e8c779d823963acd2e3fc79e2bf23f893,
  0x3f5465c45e5215a47144b14b1f42cf68a281e1c5f5f6387bca9306de35aff452, 0xefafa9630781164d0b5b28e0b181767e2d5b9f48638a156677fb79555aa2ffee,
  0x4c723d83fe0bc28a98ab08f92346f2d7bc0849f7df4449f8317cd91c8e696c9c, 0xf6ed46626bfd01ed48fbf3fb8fb41ab328508d9a3f8e88e1778f2ddf7ee78947,
  0x42998453abdaf60f1694cd59d76e5ac51cae33cceaac8966331941924c598a3e, 0x7f0f923b1910e4f23a667f140e2ad36ada4286ee2ca8f329d7036bcc5c3d812d,
  0x9c2cc7b854580e2d44ad8db5553a62ae0fe42c443444954bd3644fc4b69f1f, 0x3e10a1963adf70e665e63703913fcd49c40ccd012aef706fdb7621e6b44bf271,
  0x1f34543427281f69a35a0640cfcc7134b9a63ae19b9fec8dd68e757c501dd30c, 0xb7e61cd7f5413fe83a3de4b1d92b0c9aaa2c845d17f852cd6a572d7f4df0ed24,
  0x1b40b4038d7ea099a82d62f958da63eb44c7b565e3d3327961ca6390b98fca9b, 0x1d8644ab9fb2ffb1f5ad8d13eee1447fff9b30789a411feddeaeb66d870b2dbb,
  0x74e1a724f90611ae68b8021b9edb7c510241c1025f7834e982d1025b48fd83b, 0x639f6058368c85da3d6ae94c06e2e6d0fcf22291cbba91f5d45d8b950c3e381e,
  0x1f3b33a96c2d93804ef0dcbccf21dda72120dae680a3beb0d0706c19c69bf179, 0xd0673ec8246ab22b89f8aaaf5d53e3e857b4e4546255d9a49b8a7a64658824de,
  0xeaee615f9c4c546b80ab328e87fb3864ab45041ed705967894af80ebf7192a62, 0xc67c84ff713f3ada9ae7b47bd0b888355a49eeaf43d3037f62e4fd52b7dee34e,
  0x58bf8aec3e2d27596edef2583945b50c738cdff7ab1cc99d7e969baad31911e0, 0xe069f09cba21353347a0dd44804ad479f697d9f9c3fb09f5a021e4c3d8421932,
  0x93d3c9bd4e5f11dc005222cc1adb1267047d07eea6f941f7b36ca25b4c75c8a8, 0x9c486141b31a54100584dcbc0060a8b547b2836ea259fb44d27a0bc51a7b9f77
]

private def mul16Masks : List ℕ := [
  0x1fff, 0x2fff, 0x37ff, 0x3bff, 0x3dff, 0x3eff, 0x3f7f, 0x3fbf, 0x3fdf, 0x3fef, 0x3ff7, 0x3ffb, 0x3ffd, 0x3ffe, 0x3fff, 0x4fff,
  0x57ff, 0x5bff, 0x5dff, 0x5eff, 0x5f7f, 0x5fbf, 0x5fdf, 0x5fef, 0x5ff7, 0x5ffb, 0x5ffd, 0x5ffe, 0x5fff, 0x67ff, 0x6bff, 0x6dff,
  0x6eff, 0x6f7f, 0x6fbf, 0x6fdf, 0x6fef, 0x6ff7, 0x6ffb, 0x6ffd, 0x6ffe, 0x6fff, 0x73ff, 0x75ff, 0x76ff, 0x777f, 0x77bf, 0x77df,
  0x77ef, 0x77f7, 0x77fb, 0x77fd, 0x77fe, 0x77ff, 0x79ff, 0x7aff, 0x7b7f, 0x7bbf, 0x7bdf, 0x7bef, 0x7bf7, 0x7bfb, 0x7bfd, 0x7bfe,
  0x7bff, 0x7cff, 0x7d7f, 0x7dbf, 0x7ddf, 0x7def, 0x7df7, 0x7dfb, 0x7dfd, 0x7dfe, 0x7dff, 0x7e7f, 0x7ebf, 0x7edf, 0x7eef, 0x7ef7,
  0x7efb, 0x7efd, 0x7efe, 0x7eff, 0x7f3f, 0x7f5f, 0x7f6f, 0x7f77, 0x7f7b, 0x7f7d, 0x7f7e, 0x7f7f, 0x7f9f, 0x7faf, 0x7fb7, 0x7fbb,
  0x7fbd, 0x7fbe, 0x7fbf, 0x7fcf, 0x7fd7, 0x7fdb, 0x7fdd, 0x7fde, 0x7fdf, 0x7fe7, 0x7feb, 0x7fed, 0x7fee, 0x7fef, 0x7ff3, 0x7ff5,
  0x7ff6, 0x7ff7, 0x7ff9, 0x7ffa, 0x7ffb, 0x7ffc, 0x7ffd, 0x7ffe, 0x7fff, 0x8fff, 0x97ff, 0x9bff, 0x9dff, 0x9eff, 0x9f7f, 0x9fbf,
  0x9fdf, 0x9fef, 0x9ff7, 0x9ffb, 0x9ffd, 0x9ffe, 0x9fff, 0xabff, 0xafff, 0xb7ff, 0xbbff, 0xbdff, 0xbeff, 0xbf7f, 0xbfbf, 0xbfdf,
  0xbfef, 0xbff7, 0xbffb, 0xbffd, 0xbffe, 0xbfff, 0xcfff, 0xd7ff, 0xdbff, 0xddff, 0xdeff, 0xdf7f, 0xdfbf, 0xdfdf, 0xdfef, 0xdff7,
  0xdffb, 0xdffd, 0xdffe, 0xdfff, 0xe7ff, 0xebff, 0xedff, 0xeeff, 0xef7f, 0xefbf, 0xefdf, 0xefef, 0xeff7, 0xeffb, 0xeffd, 0xeffe,
  0xefff, 0xf3ff, 0xf5ff, 0xf6ff, 0xf77f, 0xf7bf, 0xf7df, 0xf7ef, 0xf7f7, 0xf7fb, 0xf7fd, 0xf7fe, 0xf7ff, 0xf9ff, 0xfaff, 0xfb7f,
  0xfbbf, 0xfbdf, 0xfbef, 0xfbf7, 0xfbfb, 0xfbfd, 0xfbfe, 0xfbff, 0xfcff, 0xfd7f, 0xfdbf, 0xfddf, 0xfdef, 0xfdf7, 0xfdfb, 0xfdfd,
  0xfdfe, 0xfdff, 0xfe7f, 0xfebf, 0xfedf, 0xfeef, 0xfef7, 0xfefb, 0xfefd, 0xfefe, 0xfeff, 0xff3f, 0xff5f, 0xff6f, 0xff77, 0xff7b,
  0xff7d, 0xff7e, 0xff7f, 0xff9f, 0xffaf, 0xffb7, 0xffbb, 0xffbd, 0xffbe, 0xffbf, 0xffcf, 0xffd7, 0xffdb, 0xffdd, 0xffde, 0xffdf,
  0xffe7, 0xffeb, 0xffed, 0xffee, 0xffef, 0xfff3, 0xfff5, 0xfff6, 0xfff7, 0xfff9, 0xfffa, 0xfffb, 0xfffc, 0xfffd, 0xfffe, 0xffff
]

private def mul16Cols : List ℕ := [
  0x1f3e46697c05279b20033a77510f0113c5afafefd9fb96581d36c484d6153d18, 0x87cd5d137627188492b2892cf179bae84dfd713d644e2fe916182be7981b9b90,
  0x554f78efccd7560f40104999708256d602ab1072b3202e1b5587ecdec5127bf9, 0x168daf0bc48637bfc806c2a38d69281b3fc219f1a20660c3a61fbf51d1cf6e1e,
  0x2bcd25898263f5c0a65d0010369a750969acc45767f2a55d671911907b4b0452, 0x93ae2c4672c65e583182f7d8b0b78a66bf5634aa8bb05a7905eb8603eb18e0e9,
  0xfe440df1c69590f2757a6926ed3277086e6f0cf6be959d3c230140b794f20d57, 0xebce1c7d5ac292c4aff396be91b46db5a755ab29051a92b5e012450d5aecaf0b,
  0xdbe3a423a7ec5142ca16cf6d4106ba16e766ab04a032af187e2341adffc6b62d, 0xe6ed8206071f0ae19acc97d98f5019bfc055dce8d6cbde4ab18cdb762eb8eee5,
  0xd8d740c1cce8685cf65d0ab5f253623e4af47fff538616aa34c8f52681b2132b, 0xfb1f61df9e8a713b323c5fde38470d4762da4db83a4d9bcf81a14d6161334041,
  0x2028cd178ecce1af7fa8bd2945184ae8b4d6088279a0c1aa6723921b2b0957f0, 0x951fa2252d9eec627660c1b9e0e521218f775182c090b55bceb09001dab71537,
  0x3395ccc9f03acfe92f3a8cfb993fd2f6d6d8e3479753b18070f0aab4853cf15d, 0x5776bf7ae5545c515e0ee990547a7ffe880dabf5af4b8cc5d99b2a577ced877f,
  0x6c7ecd36e5a94722195aceb4b03e640d895841590b0e6c42026ac0b65083fba7, 0x3093560065ad6a70af216ed0520a77ac3918821fb6caf7b3bfef7d73e675e80,
  0x2cfce4bdfd873b16670d2b23b794949d56ba837019582774e17a78f6c3c6db39, 0xfe3d7716785e111ecb4969e2b0fc26ec7da9477f1c2eced475dfdb57af1dcf3c,
  0xce3d4b5dc8584751789bcc852a2c454cd80305c0150c91ea3dec2d72f4eaef16, 0x1aa639ae14dce54d7981e233c34385fc20b273caf4c17968745ca16315751297,
  0x24b36e83b61b4fa1f1edc5782f494b704f1b7aadc20a02f28b7eb21e8cfc3dac, 0xc5981fed8b7076e3d7d2a1ea8172eb94d17415bf4cc2b1e353ea6572fc13f393,
  0xf05809c7c2458f5ded83023af6162ceb5564cce9799763315b48854127f061b9, 0x126cd723628ec2dd79bc30762255dc921c88ef6a25eb765ca50d61ab27680615,
  0xd51be503d76cc66c3834a4d560293c3fff7b9e81574be9e9dcfaf3776942ab2d, 0xa4ad73ff54eb580127b856b608d82e43a2b76fc8971f81ce416fc203ce2f23b8,
  0x52b298326930af0a0d75f40abf4a15e3759ca0f618f548e77c68acfe26bc41d, 0x70a1fcf987ea7622fab4fbfc7338f8d02f39bfce0ba8c29a880a92aebd087849,
  0x936dc9e1d2fe647abf6d59923deeec3c3830a2a6594799a1a9c9955a413c3e85, 0x5f4b023c655a686c19a52e1394ae5ab23208ae11459ee91062c463136355ca43,
  0xc259049044793de2149fda49c568e78a0c44b92414a8fb97cf24806a7d54669c, 0x3a5208ab7f1b4cf732238dfb5964f462c414156960b2d751ef2413f25e677585,
  0xd45bd925a9c62483d0b54b9334cfb3fa475cd3d4fe2cbb60b8363d46e6aa8938, 0x314380e12c774f2e4416b90a1446b96f25cea2fe933533fa56f5be94f0dd7e3b,
  0xdd7593ad9ba64b49b38c87292b5bd026b74dd11f3e6351fc0408072228f849f9, 0xbdad008051fffc5e50a552d259dfd3339b0f9dc14f85b9d568750781ef35671f,
  0xf45200330a5e5fca613f0af415b17bf4c3ba8c151aa7ffe0f3620f7488ff0096, 0xc84f11a9067d3f9c73fe02925b2dbc34ffb5b4364443de68cc06b80364b94d41,
  0x3f55a1047aace18ef8cdfb0cbbbd12900e089cc89cd94cd76f439234825b6ef8, 0x10a7a7be99e9bed9865eb6dbbf7580645edb8595200b9cc922594ab42b82ba8,
  0xc54f1492bb499c49bc9f9718a1ad3b2e9349fe3be8936df4418d83f5e7940645, 0xef57b9fba0b6e4de5bc8011bcfac48ef58d638b9beaa5ac42f4716980c7ea8e4,
  0xc38bc83dc01db3cd00b462e5b741630a97e0e98e945678725d29c4c1a6128235, 0xf2e0532f79dee5a3dc56123098682ef43d3b724707391f36d8bf2552760a3e73,
  0x47abf7066f8438b17a2bbf2ab926fa9668bb2569783f40562ef040b49300bc05, 0xb5d9b324edab03c35d614dea33571b03d5c234761e46dcaaa0da6b136e3dd0c,
  0x7836d5e40a4411c51676328dcb7f913f2485c66d20b601f3e09482a934f5c385, 0xa2830d32cd7b79ba732d04ed71c9aff7da5b749763d48c182503c3d28526d6cb,
  0xc1575dcf1e75c989bbb466c46f4e358bf47e145c5eb4eacc73ccad788449e39, 0x1790b7bf1e1fc3e655393a1a5a6db9b8e94e8733de84576995581595229bf703,
  0x9c9bb5bbd8a0763a0e6ff339ec9f0a024e9fb8ea3c1085a115be6cc9922464d0, 0xa53afd2ee8e8a1bd96393f8b093a84572e2c5abec82d48b4ff02336de38c4d89,
  0xc84380cef45e2c151cefdb405db1c389e557b5fb646f4d1d4e3d6272b49d2ad, 0x899375b61b9cbbc325a4a1dffe39ef98e0333a662a3d024913db2e08eddbdcdb,
  0x86d2200675963f23e5a04bca1d6b5720ac14d754d1e6fd75af551ddd52e6de44, 0x6cd4e3de6319640b94b195e1346f0e93c89d6a76444add06ed7f668d69b8f1c,
  0x6f16e54265a1a0fe0fe443b7a69c17963c680551e9d96d99c7ae089856e08ea1, 0x97a439893d56bbc51e83affdc166127c868d7a9598a56d789043e5cdcbe64606,
  0x19a25c947afc817abd3e8b0df5772e09892915a580102a7f3944f2673185e665, 0xffd952fa67e3df0d8e35e88dc94fb850cdef0f3205f7290a9d1c525f7b004567,
  0x11411bd69744d172a46c45fc4854c02cde52ffb76c8a1592dc648ec046b1bfd, 0x385f24560015fcb5f56ae3f7560d3c06da6fb8431bcfbc157a4108ec9ebf3db5,
  0x1884341430064a7fb62d9c47897fb44a27e3b18f9fb16cbd33622bcc96af7bc4, 0xd4ebf21fa7cd5d8ccad303c334add40ce26e5f0125f2693ded84285460ba1059,
  0x1e9ae4f5a67a477478c3b9c42da6fec256c140b373e006034e1809eff805b67b, 0x50c6ce822f9178d0403ec03b768b0a909f031eb17b5dc9ad8c67e0a644671935,
  0xc27350fdb9d26f17fd2161a834763be6491173dd8347ade5508582b0fb438e22, 0x3cabb4bc8ec3362af5f11341a2be9f5246add27ebde2c509f964a91b8c19452f,
  0xa5539c1abe253b0f3348673acc770700ad8ffce1fdfc10568924a9d8cd79562e, 0x1eed9b92e1ebf345e01f5773f47e47d7d6b508743019b5e71476b440d2aac08f,
  0x61ea598fea0660fbda37191814ea9a92956167ef63804a1321ee9f618bbb13c2, 0xc905201d58b5d8cff2a0f9d4a9e59a892e9785d14233eeb7cb7bdab7fc7a2ebb,
  0x77be975143479b39b94fe66c9ebf8aee0a58cea0b3b210efd3c7d987243e1136, 0xd76aaab511767a060fddfa17e28d50994dc7add348595210d89a06e0f06cda44,
  0xde7bec23d48ab140035d8462379b4e51dfee6cdb6d0b8d13e3dc0d381eff2722, 0xfdbfac012e1b0af13bc82eb3b2119b3eb9ac3e1a8562d40b6a66f7317bc6b642,
  0x9d4d3b360a857dc24aac621a62365da7c624a0181f7a3783101f355dca9dd8fe, 0x1189121ff5985bd649649a6cc949785f633924693f000a2c9e6a7c326beff588,
  0xee2a9c1feee3759b14505b534ae55385ae592354c3a35a4505064df2ba681c0, 0x3772d17f481a52e0f7761a8a88a2721dd3728206cb06b34562e98b6b1f1d5ed7,
  0x8865f02e9bd79985a9f34a3ad6a5e3080b71726f8b85090ccadf6269c3c21b30, 0x3477ad9f8729b0b24bb1632a742032e1eaefd13ef1857744dc00c565f4c8066f,
  0x7ead382f9a51ab6071677f2cbc94e721f3a5d8c4bde344798b6ceebebc9e6d13, 0xf8277c187fba1adaf676c8dacb09fe9ce93a6f49b68e2cebde24c4d4d9fad00,
  0x179b48d58d0c6c0cd3989b1186809752cb4ebef40bbde25ba6148da2f6bf3e19, 0xf6f5c321de03e2a97fb8b26a27c239b04558145d75ac457e2eee01f29b8dacd4,
  0x877d101a99800e02a944f9e0f2564375c90fd5c5d2546aaf55ac462c968dbdbd, 0x3f8750ec3007e7a62b8e9f90b1cd0a67afe64e381386ba3479dce40d603c4f8f,
  0xc9cc0b52de255cab08e1abfd9a2cf5128d60f2d60e77df4e9b1951a1428a2d03, 0x86e00a85e10c7a94ec308388c6fe64a2ef2f12aef2911bbc46bee6da113a4b93,
  0x9c533553ac0bf1593d8433821bd955fa166160b9cffe4ddc04c0b9cfba1b8af7, 0xfd46aa67343df06e481e9d70ddab7220bed538a8bf92f234c2f80daaba7b43ea,
  0xf1cb07ac0e99663f667e4f9740043967b27bab7d0623671e2c0362b45a695c4f, 0xb3099c2cd5b42910c983fa13039703ac33f8394c95a6c455946b6ff0c24689b5,
  0xa99e335d6280f77274a68d24213e505ac19a591648fa99e3c55412a93271ebfa, 0x3715b247fff36e563a61003d72249271cab518ef106bafca0fe69eda70fd6797,
  0xb4dad0e564de3c4e245829336c16f5b18b0e812382a20ef0fef59bd279011018, 0xfbe1c87be7f4f51dc9b5522a74931a3999caf120afa114db9dcc0f103805e320,
  0x65f300b76be302ae2ebd8719224443aee76303768193e0110c74a1a87932e847, 0x60ff7c048a4625078b1337bf6460f232ff41bcbdbca4d61bef6f3711dab5c900,
  0x78ca31bf8b71b59c207127aa2624f920cd5b9908cfbda0fd2fb7b20088ac6cdc, 0xc53aa1b90d8c5d908b5feaaf9134803810e2739eba87dd82622cec2979d8f13a,
  0xd897ce14415aac29c1ea01ca2ce2fa813d5d9085d76b33ad8607929a7eef7ec5, 0x116534d70bfa127d9563a8a7a3954e5144ea816d9ce218906c0208773a86adff,
  0xc94a27a52dcf67c17d18338e12b50bd2478f1edf8bbc397e2045f17854579ade, 0x3aff025bd3d6d49076e05756816c6b01da67aaee7212e9ace558171381a95be7,
  0x2aaeb09bbfae679ab447622d68f58f2ee7b473b87e2e2912bf059b61b7b55b0a, 0x43c3557d2abab556aafaf0bffa289d7d35122626ff9100c0a9767a67f6ccddb8,
  0x2564c314e51c385f21893a06a144c14e408ab1a130242e6e40ac556a7bb6c346, 0x933e97603929918a1a8695a8a73f2fb0638ba4e34214fb5fd86e7744820eb06f,
  0x98d267019af1fab1c0902f6679fb69543cd7ef4d581d50b074e61fd7efbb17f4, 0xf652702bf7e2502088ff644524402d766ab1d8ab3dfa281d441b4fe8c2989b5d,
  0xfc869c0eb1f9c44eb488313d5d3fd821fbe8bbace694e7c4df14c11b3567ffd9, 0x974276913fb288a3b5e3808f22d94931909ad51ff5c2f5b506a0293115f6af7e,
  0x2c4644aad01c4624aa140580310f4db5571f976550dc7f79151c9ff126e46d21, 0xa42d3b73f21772c14fd4974ff80e841cc5a95e7a40778f5b32491cf20b419346,
  0x2c5a10c6d9e53a72b777aeadb6faa4bba28f24f0abc6b986c722fb670f3286d2, 0x562bdf304be6f154e3c380aeecab46ee82b7f0f88add470fc2391e5d5d2081d4,
  0xa3de85e92cf8e78a2f58e8666741e3793c162f3758c41c06b99b85e58b5ff3e5, 0xdb4b397a48ce78aff891dde549ba19a823b6d54455d11bacb88b991d78deed4b,
  0x9d58ee6c5d924aa85330aaeee1fbfa8f9deefd9db8e34df86b189aaf8863e21a, 0x5a44105f52a42ff7108c36dc3b1241c8c1417c67d698b4d7b060e8c4da7b95db,
  0x5309dd114c17a3625d4e1b23ea02b7851175b9d4aed1688a0ababe2bf3a868d5, 0x115d83ee364909352106b163ec28634a8d3e6ad60c5b0afe15c7f58e981ed4ee,
  0x2a09cc2683369a1e05d1ed9415e83a69e0dda534715051d430ade74e592cc926, 0xe7e0b1fd43dc913d0f6ba7353db4cb22dbd3ea378a5ad70754db827c53905ac6,
  0x89b8d00c736b2a170ab73ab63926e247c384967fc51b56824119d755e585cda5, 0x22ea539a2c798cd15cce3317aedb52d6485bb84624150fb81293e8184fb2c7c7,
  0xbad761cafdd00f59a80eeec85d106d7eb8b70887d4f403ad2952d0187668c9c8, 0xc4f70cd65598cc33cae474e6a892e75cca0494a6df9ade4fca419df8046e6416,
  0x3cfa40c41f2c25c03b669aaf2507906dd6cbbea67425fb0d01f1b01d6e798d43, 0xd8a786a05f73fadc6e67da17b8ae405aa27ec87f732fd964378a969ba0ddc0da,
  0x51f456a14be5231189e0b384e7ff4252a5b733c66f7283401d3ff19ef6b46ea8, 0xb3f0e37747890763ae00fc9f25c9696f74f4202830ec184cb26c0c10c9e679e2,
  0x642ba1007776d629b9340fab36d0443c4b3ef530bacd1c958aae375364865a87, 0x7204b8ccb6c681e1750924369db9bae1a994a28a008646e4ec4c8fc3228b96de,
  0x420687e4aec7873c3c0af645ddc7a3ab8f50d309901a71ba43ddd9b92f0d9ca7, 0x5962525cdde1dfe3910884366fbb83cc84a4338780cf52c71de9e057b997b63f,
  0x9428f35097adf47d2b79335d65fc6ce847097f9cac61cdcb2ec4ed716a4b72bf, 0xb55d034f5110e54ab50e8f48867a2f390eece0866ff47bb6a9bb66af1fb39b25,
  0xbdfa6cdb504329b13dfd9425153781f58a1fe6886d77fabdccce233ced19a186, 0x7d583111121cc9195e84eedee2b4f63cebfdc0df212d182726af258e53ffb1e3,
  0x9193329a46d6e81fc4944214f431b01573a40d1aed971b3b25b9765f5c748bdd, 0xd96fd1f88d8c0fdb74ffbe98c87c14fdf20525ff6e7df01d781781a04d2a8784,
  0x117bf9161c1673289f151270fa514ef2c7be71267fb7ea1e59a7d4f7ef0f1626, 0x5d40a29b943d4797fefdb37bd3e08bb75d00841a97de069c17f5861b394cee8d,
  0x4a9f5f8afa51f09631cdafbe689bfbf8f3b7a51f578bf79b42f6ba653621750d, 0x4b66234fbdb2876beb1a3cd2a0b29b6656b4f7d6d531aa4e09184b48657d1ba3,
  0x6ddd83b381cbbf12336bd2eddb3a5e6c2d40c1367b878ebe52fd070fcca62502, 0x9a8238e4eed266532fba1cf95af7453a3844715d2336b8d61a740184dc1bb7bb,
  0xda22ef0d1f627b0a27a71907188664d0ae3026797d524d2ebe783a54c8d8c7e, 0x8e88d505c2e495a0375f51f73b18b78afe97afe85aa541f0f04c4a442d4497b3,
  0x2bd2dd28d1daa3f8f235c04dd2023ff3046f16e6b95370054adf677471874a8c, 0x25085e324bdc8c3c3037a26f17e7a847b747670756dc9a836fb272a22ed5422e,
  0x9eeccb7df51f3e63ed2bce33192e44790069bf4ceabb0092728e275755b58585, 0xedcee5e90bb66e13f0b5c0429a6ed1598e4188af123b1f14997b7780eb828ce6,
  0x9b0ac1fb3bfd70b86583a576025f4145ab774ef64161e547735c1df9f74ff75, 0x6ec0820c53925d218c25ccba956c1d7cb9cd3541012e0e7c3a869a8aafe41a02,
  0x7ee706124c6cfef8b61b90662f694c787600a8b767261464277666e4c4abaab, 0xdc13251cb12ab0490d0b72fcada934971445ab816dbfa6a5fafc11f2a9ae3fe7,
  0xd211e42fcbb1281f580edff57a6af630e0ef14d309719203eff196341a9781c3, 0xa430f4c497a3dc1f245108132599332dbc40af7d25a13929d040cef4886a632c,
  0x9a4e473ed5d983b7d6a94ee3630550c7b720e75e2b51cf66344b8bdd6692d463, 0xf7bdeda13d6cff98a35b6a33e9c911f7b84ca7bdae1d7a59265bc9ebf180b0f1,
  0x4569f95776c7d896d8201bdf0e91af722d3e932920cac6fa4204e9643d345994, 0xa67f9daf7e00557d835042a5d65d5e205bbcd610bfed467bd141937368dd4121,
  0x9b11118fffa1a6e41f3228d99714b9932c41d46013fade5a0691d3373ca8ecff, 0xd677ddd7f200d65e91f4b71da2d09745b19f38bc3d1bbfb21200064e2b960edc,
  0x29315789b6fd3ba00b16b05f4d44d1276c1b54ec71770f1c014cd0cefcf4d08a, 0xa37ff4b58f2f6020b4862c548d142752bcb2789bb2b3ba6ac5d64b70acfed8cc,
  0xca163ddb44ad8966ca93d4e3fa79188f82b71d89f1a9e81b4098e92584c42fe6, 0xa15c026f1eee49614e4f22ccc75acd1b93f8f8602286e91494bf8a6b910f7f41,
  0x5c3613583c02a7f50bfad9229ded68fef0dde9e0e6000286c2ae78354860b0ab, 0xe1afb20b1f890698cd26628fc4f706bd129ed591f08771a11875434b8303dadd,
  0xc8bfcde6d75bbe016176a38c36dc76c679431918d2324f434cd73e46ec23a7ec, 0xc3ad581e83568a4156f88ca1958c1183758337cb7c72878ebb4ea2dd2a94cb7,
  0xe9ca64381a45e121165f4d56f1a33ba76e075e7e6234e02feeb139eb30087e7, 0xc80ff252d051e7a3d394db0a81248c9dd58fc3aac4957567f1e58d47b12a6e9c,
  0x423b0b4a9a642cefb10ef5b4b5527095332de7c4ca3616482b5c1a7a4fd8923a, 0x25147f0aa7a11bd82a39e0a4a2751f1fc02ec123ecb11ce6e5d3198f842a2776,
  0x21deffb83ce7a933fe74030327f165889e1d6d203352f0e67f870b3e909eb19e, 0xd6d9473e46df354a84b87c8a1e9f6596bdab410618a6a0c01fb2ad43dac5121f,
  0xbbe047ec0c8d4eaee4d1a20cfb40215eaf8aa72e9c853979ad8f4357554a5cc, 0x977af509b0eada673568b59fb2fe0896301739f20a8eac5fd19965bb03332300,
  0x1d9fa73f3d37e1c52d3b0e51a0b1c42c4b0ce199c810a8181eeda77e2b21fd24, 0xb835feeeb669c26227f7786b7a9ae20a668c2eea8dc6db9fe262d70b6e55ce66,
  0xc652a1c81097e683d9f77551a4064c38b361f306f70e666437b8f11daec76f63, 0xf698d0d2a3672dcab6937f51041e705b9aaa7e504b0b174e6c67697b1554fba,
  0xc9431180295db776be8d8d86c142f27d87f835defff917ca99625d5328955a82, 0x60e6341ba2e1f7aa74ebe29a3c44ea800822c9fbf0a59bf9cabb291b3933046f,
  0x855fcab3460e36754b0731dc40628e64277b435a45346dbddc105e229144a053, 0x14969b1a072a3591bba490273789c1892bb2347ccc54312bc550a03c8f6df916,
  0x18238f086bc52b2d0c2ebc6e7d63e1dd75e07904ebac3c2a28004fab2e393ee5, 0xcb348773622fc62f1636204ab6422aaaf02edce860e7a151eb923a9bb0e881b6,
  0xb9176061229289e907ef8473d15a87409ef7bcbe54d45f0ba4eaf6f01f0c2804, 0x5287033e506082ce4a5a048b90e8bb5950676e5e4733bdeb63d34d74aebe919,
  0x2839a1546837248af98ca40c068b84b16219befd90b2e730ef94e992f9c0718c, 0xd1d22916ce545baabb7b47fa26a8568a9ed32aa1ddab7dfa7ab5b125540b77ae,
  0xe8292ee18378fae11fb5f70e332fa39429873cd52e6cdd7bf0529ac47cc4f724, 0x7adea3d184219c35de5390692bee9ccb8d994cd8a923a89a8c62b977f5d96eeb,
  0x75963a73190026d75b91751107b4ebe4c63a80d7a5593bf26295fbd1f1409741, 0xe048b9c08f783fe3ecefc5cc1ba2ad7b8f629026fb8fb9df59bfb8e6ce28ea90,
  0x14599067261502d8e275f615a37b4e7cb3070502db542533e14107091427d90d, 0x3d6fc09b9bc33edf77d71a264265b9f1e39cc254c18abb7db1d08633f0e2b197,
  0x74b4b7b02811f39d837006b06c2bdd2573a21e32d48f613b41e564e83d854539, 0x21e1f04ab98cf33ed718848c0e35480c6ae636506915b4f138a951d9ca4663e7,
  0xf9daeaf83cbf711e746de3cc290fb3d7e8eaa0c7aadf84970aff9460489e6822, 0x4065a9f9905ddb4d6934c0e8e318f83ecea3a98c79f1ce83566b5773c19fcbe,
  0x647825e781f4aab8b4c39051234a1159af408263f1ceea958e461e8d6a7b1493, 0x13419e0c488ffae2f6252ae90225d9a987b033c8ad3f0777df47bec7f857928e,
  0x4f81332118bfb08036186d25ce72312725dd17a26a6bff16415ce326513da909, 0xf793656ff1716426795e728ac404cdf11c5d03966478aedffd07e7410e7db4bb,
  0x30c1690e97ba5b4bb02057121ef1132218f69281879c15c9eb9a9bc3f9becb86, 0xcef816ea6e64c635c2f04da67408fb8481d1df7498865cbb7a0e0a6c29b795dc,
  0xb960807031d26c9bdcc336f7b72dbd2c935a653b4b32ed047efdbe4afb5b993, 0xd0febc81d7e980fd43395e8cc3babb36f4fd32a58f2cd4e97de7552dd6c8d860,
  0x25df27401bc0c1e28bc834936bb16123f1fd3916f96138b085537d08cc4bf1ee, 0x934edeb01779baeb46537fbf381f895a7a6a48d5f042516b8bfa9cadf942b4a9,
  0x9a4daa6a33ebb01d5961894ccbb47ed44c3ae1494c18ea4fda43cb938b4a4495, 0x2048dec455cc015caf13766aa3d3ab2ae605404cf6f27d858aac59d8fac212ac,
  0xe6ee5fe97bc10ce0a33a5effb05fefb88a070f816153161bb42085ac50b43fbe, 0x7d036cf30b1296a00fb770c4a16fa541134c5ab701d973baa68dc0508893076a,
  0xdb30825673de8606f8b66f8c64e4e30d635ff0c70646b54d92cfef5d88c1e28a, 0xdce1a9e9439cdff2e67714ab38c7c95599db9ec68d24be6d6bd8cb5bb9a722a5,
  0x1b86674a42030cda7da89fcdbca88ffd62976e8d4e6792a4e6e3fd91e39c1b82, 0xa7ed1f3b92f7bf8ee9b4acd28e7ea9b07460f82d9822f23e5fa2cb80f0af4772,
  0xc739e03ad5e8b9e724a88438e51e0d88c90dd0148263d1bc37a140ae78b92936, 0x39822651cbd321ced777c7274fb6f04b8b741287884f66fa7fce9bc72cee2719,
  0x31937dcd975dbece2be4feb455ee1b6f410acc73712fcf8c366e15d222f563af, 0xc29d4cfb87a8b4f025d20ab998e496cb95111d089e1c723921ebbf0c314dd6b2,
  0xa84d32c0fb528fcdeadc3b8e0eebc33478c7a4b230a0fa468e9108184b504c39, 0xef7b3f8a2af0cac6fa5c5ab5eb4e6fc21746dd3d33b8b4f2943dfd6edf51926e,
  0x7799c08d450ab7d962a54d4f8a8166e3c9ab97ad4c9e588f7c51dcda35b613dc, 0x17cc516953bbc93a1e088158d860d0f963a5646d8b72d32f60e01f98a2d00ba7,
  0xeefa05738f828131b30e74c7db11af18549f8f0d5a3dc6d6640c85284b6fb4aa, 0x9f98695f81c365e2523854a454a0cbc826a3cfd9fd9275d4ab5f8353cdb171bc,
  0x75ff033c3e31f4cd62ef58dcd2fdb260087a19247c8d613082643cd0d61fe8ac, 0x44b40290635a1567a72b7cdd77c53450cb34acfab8006515d26f8088ff2e2206,
  0xa0e2865b9c938e490773826fd6090a7b6c0b5ff2756845d03bf6748fa756e9fa, 0x770002dd915237ec621dfa09a3254160fb2034ec9fa21ea109c379c7ca20ef77,
  0x346d7518fbc08b631eb81260c217e86036ce65cc066a5358ccadc68983171f12, 0xb7dab06476a328c5921b2a4b9d071ff3c265855d8fd7e1566187811342fec81f,
  0x9e9da0f064e146b161db25daa9f915035f1110fbdce6a50d8b7f7dca6c6e38bb, 0xa95fc0593960b17a2f771f2241eb98df7379bb62dd6bac2f6017af2313a0a476,
  0x23007c14c493498c4d0e0416dc9a5d5df7a48d12d7fa44c59e1684a778c9dcce, 0xc750d025283c97a0dead0f50a26b93f775c6ba50a1d966802b3a2d9ce481b43e,
  0x69dcdc2455f9cbf9baca8d077222181e209caddb25d352263b73444f99a4216c, 0x1d5a499f3c3c700c30091acf5e0b914b5a46c20b172bacf899a737b3a3cf3f7f,
  0xf44704fac5c9be87ca2a93610cc79a8e53e4c7a3e4687afedbaeac0a5abc9fb4, 0x6fbdac1115ccb325c97d8c38a0ee7460510006f48c61a5b54fbe415632597c2b,
  0xaf96cc7672ec7cc57005e4d75873fa2cbefc86a6097c75b051401384a04622fd, 0x43698f377579d25697019f24fa97b5845c8d31a46dc9152743e1fe1ec6e8d11f,
  0x2fd9fb995cbd4ecbf203c024375ec060d9c091c995000b1d30ce85cca971d30e, 0xfd1a9bb3397d26d76d3584c9ba0d043172734333d24ef03b7b03b7e9263df7f6
]

private def low15Masks : List ℕ := [
  0x1fff, 0x37ff, 0x3dff, 0x3f7f, 0x3fef, 0x3ff7, 0x3ffb, 0x3ffe, 0x3fff, 0x5fbf, 0x5ffd, 0x75ff
]

private def gxAligned16 : ℕ := (Secp256k1.Gx >>> 16) <<< 16
private def gyAligned16 : ℕ := (Secp256k1.Gy >>> 16) <<< 16

private theorem gxAligned16_lt : gxAligned16 < 2 ^ 256 := by decide +kernel
private theorem gyAligned16_lt : gyAligned16 < 2 ^ 256 := by decide +kernel
private theorem gx_lt_two_pow_256 : Secp256k1.Gx < 2 ^ 256 := by decide +kernel

private theorem gxAligned16_low : ∀ j : Fin 16, gxAligned16.testBit j.val = false := by decide +kernel
private theorem gyAligned16_low : ∀ j : Fin 16, gyAligned16.testBit j.val = false := by decide +kernel

private theorem cube16Masks_len : cube16Masks.length = 256 := by decide +kernel
private theorem cube16Cols_len : cube16Cols.length = 256 := by decide +kernel
private theorem cube16Masks_sorted : isSortedFrom 0 cube16Masks = true := by decide +kernel
private theorem cube16Masks_lt : cube16Masks.all (fun m => decide (m < 2 ^ 16)) = true := by decide +kernel
private theorem cube16Masks_wt : cube16Masks.all (fun m => decide (12 < natPopcount 16 m)) = true := by decide +kernel

private theorem mul16Masks_len : mul16Masks.length = 256 := by decide +kernel
private theorem mul16Cols_len : mul16Cols.length = 256 := by decide +kernel
private theorem mul16Masks_sorted : isSortedFrom 0 mul16Masks = true := by decide +kernel
private theorem mul16Masks_lt : mul16Masks.all (fun m => decide (m < 2 ^ 16)) = true := by decide +kernel
private theorem mul16Masks_wt : mul16Masks.all (fun m => decide (12 < natPopcount 16 m)) = true := by decide +kernel

private theorem low15Masks_sorted : isSortedFrom 0 low15Masks = true := by decide +kernel
private theorem low15Masks_lt : low15Masks.all (fun m => decide (m < 2 ^ 15)) = true := by decide +kernel
private theorem low15Masks_wt : low15Masks.all (fun m => decide (12 < natPopcount 15 m)) = true := by decide +kernel

private theorem cube16_outer_ok :
    outerProd256 cube16Cols
      (extractSortedSlots 256
        (mobiusCube7_4 14 (secpCube7Nat gxAligned16) (cube7D1 gxAligned16) (cube7D2 gxAligned16)).m
        0 cube16Masks) = targetId256 := by
  decide +kernel

private theorem mul16_outer_ok :
    outerProd256 mul16Cols
      (extractSortedSlots 256
        (mobiusMulGx_4 14 (mulGxMod gyAligned16)).m
        0 mul16Masks) = targetId256 := by
  decide +kernel

private theorem low15_cube_zero :
    xorSortedSlots 48
      (mobiusLowCube_4 13 (lowCubeNat 0) (lowCubeD1 0) (lowCubeD2 0)).m
      0 low15Masks 0 = 0 := by
  decide +kernel

private theorem low15_valid_one :
    xorBitsAt (mobiusBitLoop 15 15 (tt16LowVal &&& ((1 <<< 32768) - 1))) low15Masks false = true := by
  decide +kernel

private theorem list_all_getElem_decide {L : List ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : L.all (fun m => decide (P m)) = true) (i : ℕ) (hi : i < L.length) :
    P L[i] := by
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hall := List.all_eq_true.mp h L[i] hmem
  exact of_decide_eq_true hall

/-- Generic biorthogonality bridge from `IsMobiusPacked 256 16` + `outerProd256 = targetId256`
(parameterized by opaque `M : ℕ` so elaboration never unfolds the 65,536-point tree). -/
private theorem biorth_of_mobius256_outerProd {N : ℕ}
    (base : Fin N → Bool) (emb : Fin 16 ↪ Fin N)
    (F : (Fin N → Bool) → Fin 256 → Bool) (fNat : ℕ → ℕ)
    (hF : ∀ (c : Fin 256) (y : Fin 16 → Bool),
      F (subcubeEmbed base emb y) c = (fNat (decodeNat y)).testBit c.val)
    (masks cols : List ℕ) (M : ℕ)
    (hmasks_len : masks.length = 256) (hcols_len : cols.length = 256)
    (hmasks_sorted : isSortedFrom 0 masks = true)
    (hmasks_lt : masks.all (fun m => decide (m < 2 ^ 16)) = true)
    (hmob : IsMobiusPacked 256 16 fNat M)
    (hok : outerProd256 cols (extractSortedSlots 256 M 0 masks) = targetId256)
    (r c : Fin 256) :
    (∑ i : Fin 256,
      boolToZ2 ((cols[i.val]'(by rw [hcols_len]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc base emb
          (maskToFinset 16 (masks[i.val]'(by rw [hmasks_len]; exact i.isLt))))
      (boolFunToZ2 fun x => F x c) =
    if r = c then 1 else 0 := by
  let rows := extractSortedSlots 256 M 0 masks
  have hrows_len : rows.length = 256 := by
    dsimp [rows]; rw [extractSortedSlots_length, hmasks_len]
  have hrows_lt : ∀ v ∈ rows, v < 2 ^ 256 := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
    have hidx' : idx < masks.length := by
      dsimp [rows] at hidx; rwa [extractSortedSlots_length] at hidx
    rw [extractSortedSlots_getElem 256 M 0 masks idx hidx' hmasks_sorted]
    exact and_low_mask_lt _ 256
  rw [LinearMap.sum_apply]
  have hterm : ∀ i : Fin 256,
      (boolToZ2 ((cols[i.val]'(by rw [hcols_len]; exact i.isLt)).testBit r.val) •
        subcubeAnfFunc base emb
          (maskToFinset 16 (masks[i.val]'(by rw [hmasks_len]; exact i.isLt))))
        (boolFunToZ2 fun x => F x c) =
      boolToZ2 ((cols[i.val]'(by rw [hcols_len]; exact i.isLt)).testBit r.val) *
        boolToZ2 ((rows[i.val]'(by rw [hrows_len]; exact i.isLt)).testBit c.val) := fun i => by
    rw [LinearMap.smul_apply, smul_eq_mul]
    apply congrArg (boolToZ2 ((cols[i.val]'(by rw [hcols_len]; exact i.isLt)).testBit r.val) * ·)
    have hmi_lt : masks[i.val]'(by rw [hmasks_len]; exact i.isLt) < 2 ^ 16 :=
      list_all_getElem_decide hmasks_lt i.val (by rw [hmasks_len]; exact i.isLt)
    have hsub : (fun y : Fin 16 → Bool => boolFunToZ2 (fun x => F x c) (subcubeEmbed base emb y)) =
        boolFunToZ2 (fun y : Fin 16 → Bool => (fNat (decodeNat y)).testBit c.val) := by
      funext y; simp only [boolFunToZ2, hF c y]
    rw [subcubeAnfFunc_apply, hsub, ← isMobiusPacked_eq_anfCoeffAt hmob _ c.val hmi_lt c.isLt]
    dsimp [rows]
    rw [extractSortedSlots_getElem 256 M 0 masks i.val
      (by rw [hmasks_len]; exact i.isLt) hmasks_sorted,
      and_low_mask_testBit _ 256 c.val c.isLt, Nat.testBit_shiftRight, Nat.sub_zero]
  simp_rw [hterm]
  have hsound := outerProd256_targetId_sound cols rows
    (by rw [hcols_len, hrows_len]) hrows_lt hok r.val c.val r.isLt c.isLt
  have hcast :
      (∑ i : Fin 256,
        boolToZ2 ((cols[i.val]'(by rw [hcols_len]; exact i.isLt)).testBit r.val) *
        boolToZ2 ((rows[i.val]'(by rw [hrows_len]; exact i.isLt)).testBit c.val)) =
      ∑ i : Fin rows.length,
        boolToZ2 ((cols[i.val]'(by rw [hcols_len, ← hrows_len]; exact i.isLt)).testBit r.val) *
        boolToZ2 (rows[i.val].testBit c.val) :=
    Finset.sum_equiv (finCongr hrows_len.symm) (by simp) (fun _ _ => rfl)
  rw [hcast, hsound]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : c.val ≠ r.val := fun h => hrc (Fin.ext h.symm)
    simp [hrc, hne]

/-! #### Bitcoin `secp256k1` `secpCube7Bits` (`256 → 256`): **`267 ≤ C.mcSize`** (`+11` Past `256`!) -/

private noncomputable def cube16Func (r : Fin 256) : F2Fun 256 →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin 256,
    boolToZ2 ((cube16Cols[i.val]'(by rw [cube16Cols_len]; exact i.isLt)).testBit r.val) •
      subcubeAnfFunc (encodeNat 256 gxAligned16) (lowBitsEmb 256 16 (by decide))
        (maskToFinset 16 (cube16Masks[i.val]'(by rw [cube16Masks_len]; exact i.isLt)))

private theorem cube16Func_kills_deg12 (r : Fin 256) (g : (Fin 256 → Bool) → Bool)
    (hdeg : f2Degree g ≤ 12) :
    cube16Func r (boolFunToZ2 g) = 0 := by
  unfold cube16Func
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hwt : 12 < (maskToFinset 16 (cube16Masks[i.val]'(by rw [cube16Masks_len]; exact i.isLt))).card := by
    rw [card_maskToFinset]
    exact list_all_getElem_decide cube16Masks_wt i.val (by rw [cube16Masks_len]; exact i.isLt)
  rw [LinearMap.smul_apply, subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt hdeg, smul_zero]

private theorem cube16Func_biorth (r c : Fin 256) :
    cube16Func r (boolFunToZ2 fun x => secpCube7Bits x c) = if r = c then 1 else 0 :=
  biorth_of_mobius256_outerProd (encodeNat 256 gxAligned16) (lowBitsEmb 256 16 (by decide))
    secpCube7Bits (fun u => secpCube7Nat (gxAligned16 + u))
    (fun c' y => by
      unfold secpCube7Bits
      rw [decodeNat_subcubeEmbed_lowBits 256 16 (by decide) gxAligned16 gxAligned16_lt gxAligned16_low y])
    cube16Masks cube16Cols
      (mobiusCube7_4 14 (secpCube7Nat gxAligned16) (cube7D1 gxAligned16) (cube7D2 gxAligned16)).m
      cube16Masks_len cube16Cols_len cube16Masks_sorted
      cube16Masks_lt (mobiusCube7_4_sound 14 gxAligned16).1 cube16_outer_ok r c

/-- **Bitcoin `secp256k1` `x ↦ (x³ + 7) mod p` (`256 → 256`) Smashing Past `MC = 256` to `267 ≤ C.mcSize`:**
Every unrestricted `MCCircuit 256 256` (unbounded depth, unlimited free `XOR`/`XNOR`/`NOT`)
computing Bitcoin's 256-bit `secp256k1` cubic curve RHS `secpCube7Bits` requires at least
**`267` `AND` gates** — beating `n = m = 256` by **`+11`**! -/
theorem secp256k1_cube7_mc_ge_267 (C : MCCircuit 256 256)
    (hC : ∀ x j, C.eval x j = secpCube7Bits x j) :
    267 ≤ C.mcSize :=
  multiOutput_mc_ge_of_graded_biorthogonal (r := 256) (d := 12) (by decide) (by decide)
    cube16Func cube16Func_kills_deg12 secpCube7Bits id cube16Func_biorth C hC

/-- Full-`B_2` nonlinear-gate corollary on `secpCube7Bits`: **`267 ≤ C.nonlinearGateCount`**! -/
theorem secp256k1_cube7_b2_nonlinear_ge_267 (C : B2Circuit 256 256)
    (hC : ∀ x j, C.eval x j = secpCube7Bits x j) :
    267 ≤ C.nonlinearGateCount :=
  multiOutput_b2_nonlinear_ge_of_graded_biorthogonal (r := 256) (d := 12) (by decide) (by decide)
    cube16Func cube16Func_kills_deg12 secpCube7Bits id cube16Func_biorth C hC

/-! #### Augmented Bitcoin `secp256k1` `(secpCube7Bits, isValidSecpXBool)` (`256 → 257`): **`268 ≤ C.mcSize`**! -/

private noncomputable def low15ValidFunc : F2Fun 256 →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin low15Masks.length,
    subcubeAnfFunc (encodeNat 256 0) (lowBitsEmb 256 15 (by decide))
      (maskToFinset 15 (low15Masks[i.val]'i.isLt))

private theorem low15ValidFunc_kills_deg12 (g : (Fin 256 → Bool) → Bool) (hdeg : f2Degree g ≤ 12) :
    low15ValidFunc (boolFunToZ2 g) = 0 := by
  unfold low15ValidFunc
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hwt : 12 < (maskToFinset 15 (low15Masks[i.val]'i.isLt)).card := by
    rw [card_maskToFinset]
    exact list_all_getElem_decide low15Masks_wt i.val i.isLt
  exact subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt hdeg

private theorem low15_kills_cube7_aux (M : ℕ)
    (hmob : IsMobiusPacked 48 15 (fun u => lowCubeNat (0 + u)) M)
    (hzeroM : xorSortedSlots 48 M 0 low15Masks 0 = 0) (c : Fin 256) :
    low15ValidFunc (boolFunToZ2 fun x => secpCube7Bits x c) = 0 := by
  unfold low15ValidFunc
  rw [LinearMap.sum_apply]
  by_cases hc : c.val < 48
  · have hterm : ∀ i : Fin low15Masks.length,
        subcubeAnfFunc (encodeNat 256 0) (lowBitsEmb 256 15 (by decide))
          (maskToFinset 15 (low15Masks[i.val]'i.isLt)) (boolFunToZ2 fun x => secpCube7Bits x c) =
        boolToZ2 (M.testBit (48 * (low15Masks[i.val]'i.isLt) + c.val)) := fun i => by
      have hmi_lt : (low15Masks[i.val]'i.isLt) < 2 ^ 15 :=
        list_all_getElem_decide low15Masks_lt i.val i.isLt
      have hsub : (fun y : Fin 15 → Bool =>
          boolFunToZ2 (fun x => secpCube7Bits x c)
            (subcubeEmbed (encodeNat 256 0) (lowBitsEmb 256 15 (by decide)) y)) =
          boolFunToZ2 (fun y : Fin 15 → Bool => (lowCubeNat (0 + decodeNat y)).testBit c.val) := by
        funext y
        unfold boolFunToZ2 secpCube7Bits
        dsimp only
        rw [decodeNat_subcubeEmbed_lowBits 256 15 (by decide) 0 (by decide)
          (fun j => Nat.zero_testBit j.val) y, zero_add,
          secpCube7Nat_eq_lowCubeNat (decodeNat_lt_two_pow_gq y)]
      rw [subcubeAnfFunc_apply, hsub, ← isMobiusPacked_eq_anfCoeffAt hmob (low15Masks[i.val]'i.isLt) c.val hmi_lt hc]
    simp_rw [hterm]
    have hxor := xorSortedSlots_testBit 48 c.val hc M 0 low15Masks 0 low15Masks_sorted
    rw [hzeroM, Nat.zero_testBit] at hxor
    have hz : boolToZ2 false = 0 := rfl
    simp only [hz, zero_add, Nat.sub_zero] at hxor
    exact hxor.symm
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hzero : (fun y : Fin 15 → Bool =>
        boolFunToZ2 (fun x => secpCube7Bits x c)
          (subcubeEmbed (encodeNat 256 0) (lowBitsEmb 256 15 (by decide)) y)) =
        (0 : F2Fun 15) := by
      funext y
      unfold boolFunToZ2 secpCube7Bits
      dsimp only
      rw [decodeNat_subcubeEmbed_lowBits 256 15 (by decide) 0 (by decide)
        (fun j => Nat.zero_testBit j.val) y, zero_add,
        secpCube7Nat_eq_lowCubeNat (decodeNat_lt_two_pow_gq y),
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (lowCubeNat_lt_two_pow_48 (decodeNat_lt_two_pow_gq y))
            (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
    rw [subcubeAnfFunc_apply, hzero, map_zero]

private theorem low15ValidFunc_kills_cube7 (c : Fin 256) :
    low15ValidFunc (boolFunToZ2 fun x => secpCube7Bits x c) = 0 :=
  low15_kills_cube7_aux
    (mobiusLowCube_4 13 (lowCubeNat 0) (lowCubeD1 0) (lowCubeD2 0)).m
    (mobiusLowCube_4_sound 13 0 (by decide)).1 low15_cube_zero c

private theorem low15_valid_one_aux (M raw : ℕ)
    (hraw : ∀ t < 65536, raw.testBit t = isValidSecpXBool (encodeNat 256 t))
    (hmob : IsMobiusPacked 1 15 (fun u => if raw.testBit u then 1 else 0) M)
    (hone : xorBitsAt M low15Masks false = true) :
    low15ValidFunc (boolFunToZ2 isValidSecpXBool) = 1 := by
  unfold low15ValidFunc
  rw [LinearMap.sum_apply]
  have hterm : ∀ i : Fin low15Masks.length,
      subcubeAnfFunc (encodeNat 256 0) (lowBitsEmb 256 15 (by decide))
        (maskToFinset 15 (low15Masks[i.val]'i.isLt)) (boolFunToZ2 isValidSecpXBool) =
      boolToZ2 (M.testBit (low15Masks[i.val]'i.isLt)) := fun i => by
    have hmi_lt : (low15Masks[i.val]'i.isLt) < 2 ^ 15 :=
      list_all_getElem_decide low15Masks_lt i.val i.isLt
    have hsub : (fun y : Fin 15 → Bool =>
        boolFunToZ2 isValidSecpXBool
          (subcubeEmbed (encodeNat 256 0) (lowBitsEmb 256 15 (by decide)) y)) =
        boolFunToZ2 (fun y : Fin 15 → Bool => (if raw.testBit (decodeNat y) then 1 else 0).testBit 0) := by
      funext y
      unfold boolFunToZ2
      rw [subcubeEmbed_lowBits_zero_eq_encodeNat 256 15 (by decide) y]
      have hlt : decodeNat y < 65536 := lt_trans (decodeNat_lt_two_pow_gq y) (by decide)
      rw [← hraw (decodeNat y) hlt]
      dsimp only
      cases raw.testBit (decodeNat y) <;> rfl
    rw [subcubeAnfFunc_apply, hsub]
    have h1 := isMobiusPacked_eq_anfCoeffAt hmob (low15Masks[i.val]'i.isLt) 0 hmi_lt (by decide)
    simpa only [one_mul, add_zero] using h1.symm
  simp_rw [hterm]
  have hxor := xorBitsAt_eq M low15Masks false
  rw [hone] at hxor
  have hz : boolToZ2 false = 0 := rfl
  have ho : boolToZ2 true = 1 := rfl
  rw [hz, ho, zero_add] at hxor
  exact hxor.symm

private theorem low15ValidFunc_valid_eq_one :
    low15ValidFunc (boolFunToZ2 isValidSecpXBool) = 1 :=
  low15_valid_one_aux
    (mobiusBitLoop 15 15 (tt16LowVal &&& ((1 <<< 32768) - 1)))
    tt16LowVal tt16LowVal_testBit_eq
    (mobiusBitLoop_isMobiusPacked 15 tt16LowVal) low15_valid_one

private noncomputable def cube16WithValidFunc (r : Fin 257) : F2Fun 256 →ₗ[ZMod 2] ZMod 2 :=
  if h : r.val < 256 then
    cube16Func ⟨r.val, h⟩ +
      (cube16Func ⟨r.val, h⟩ (boolFunToZ2 isValidSecpXBool)) • low15ValidFunc
  else
    low15ValidFunc

private theorem cube16WithValidFunc_kills_deg12 (r : Fin 257) (g : (Fin 256 → Bool) → Bool)
    (hdeg : f2Degree g ≤ 12) :
    cube16WithValidFunc r (boolFunToZ2 g) = 0 := by
  unfold cube16WithValidFunc
  split_ifs with h
  · rw [LinearMap.add_apply, LinearMap.smul_apply,
      cube16Func_kills_deg12 ⟨r.val, h⟩ g hdeg, low15ValidFunc_kills_deg12 g hdeg,
      smul_zero, add_zero]
  · exact low15ValidFunc_kills_deg12 g hdeg

private theorem cube16WithValidFunc_biorth (r c : Fin 257) :
    cube16WithValidFunc r (boolFunToZ2 fun x => secpCube7WithValidBits x c) =
      if r = c then 1 else 0 := by
  unfold cube16WithValidFunc
  by_cases hc : c.val < 256
  · have hfn : boolFunToZ2 (fun x => secpCube7WithValidBits x c) =
        boolFunToZ2 (fun x => secpCube7Bits x ⟨c.val, hc⟩) := by
      funext x; unfold boolFunToZ2 secpCube7WithValidBits; simp [hc]
    rw [hfn]
    by_cases hr : r.val < 256
    · simp only [hr, ↓reduceDIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        low15ValidFunc_kills_cube7, mul_zero, add_zero, cube16Func_biorth]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (⟨r.val, hr⟩ : Fin 256) ≠ ⟨c.val, hc⟩ := fun h =>
          hrc (Fin.ext (congrArg (Fin.val : Fin 256 → ℕ) h))
        simp [hrc, hne]
    · simp only [hr, ↓reduceDIte, low15ValidFunc_kills_cube7]
      have hne : r ≠ c := fun h => hr (by rw [h]; exact hc)
      simp [hne]
  · have hfn : boolFunToZ2 (fun x => secpCube7WithValidBits x c) =
        boolFunToZ2 isValidSecpXBool := by
      funext x; unfold boolFunToZ2 secpCube7WithValidBits; simp [hc]
    rw [hfn]
    by_cases hr : r.val < 256
    · simp only [hr, ↓reduceDIte, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        low15ValidFunc_valid_eq_one, mul_one, z2_add_self_gq]
      have hne : r ≠ c := fun h => hc (by rw [← h]; exact hr)
      simp [hne]
    · simp only [hr, ↓reduceDIte, low15ValidFunc_valid_eq_one]
      have heq : r = c := Fin.ext (by omega)
      simp [heq]

/-- **Augmented Bitcoin `secp256k1` `(secpCube7Bits, isValidSecpXBool)` (`256 → 257`): `268 ≤ C.mcSize`!**
Every unrestricted `MCCircuit 256 257` computing `x ↦ ((x³ + 7) mod p, isValidSecpXBool x)` on
Bitcoin's `secp256k1` requires at least **`268` `AND` gates** — beating `m = 257` by **`+11`**
and beating `n = 256` by **`+12`**! -/
theorem secp256k1_cube7_with_valid_mc_ge_268 (C : MCCircuit 256 257)
    (hC : ∀ x j, C.eval x j = secpCube7WithValidBits x j) :
    268 ≤ C.mcSize :=
  multiOutput_mc_ge_of_graded_biorthogonal (r := 257) (d := 12) (by decide) (by decide)
    cube16WithValidFunc cube16WithValidFunc_kills_deg12 secpCube7WithValidBits id
    cube16WithValidFunc_biorth C hC

/-- Full-`B_2` nonlinear-gate corollary on `secpCube7WithValidBits`: **`268 ≤ C.nonlinearGateCount`**! -/
theorem secp256k1_cube7_with_valid_b2_nonlinear_ge_268 (C : B2Circuit 256 257)
    (hC : ∀ x j, C.eval x j = secpCube7WithValidBits x j) :
    268 ≤ C.nonlinearGateCount :=
  multiOutput_b2_nonlinear_ge_of_graded_biorthogonal (r := 257) (d := 12) (by decide) (by decide)
    cube16WithValidFunc cube16WithValidFunc_kills_deg12 secpCube7WithValidBits id
    cube16WithValidFunc_biorth C hC

/-! #### Bitcoin `secp256k1` Prime-Field Multiplication `mulModPBits` (`512 → 256`): **`267 ≤ C.mcSize`**! -/

private noncomputable def mul16Func (r : Fin 256) : F2Fun (256 + 256) →ₗ[ZMod 2] ZMod 2 :=
  ∑ i : Fin 256,
    boolToZ2 ((mul16Cols[i.val]'(by rw [mul16Cols_len]; exact i.isLt)).testBit r.val) •
      subcubeAnfFunc
        (Fin.append (encodeNat 256 Secp256k1.Gx) (encodeNat 256 gyAligned16))
        (rightLowBitsEmb 16 (by decide))
        (maskToFinset 16 (mul16Masks[i.val]'(by rw [mul16Masks_len]; exact i.isLt)))

private theorem mul16Func_kills_deg12 (r : Fin 256) (g : (Fin (256 + 256) → Bool) → Bool)
    (hdeg : f2Degree g ≤ 12) :
    mul16Func r (boolFunToZ2 g) = 0 := by
  unfold mul16Func
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hwt : 12 < (maskToFinset 16 (mul16Masks[i.val]'(by rw [mul16Masks_len]; exact i.isLt))).card := by
    rw [card_maskToFinset]
    exact list_all_getElem_decide mul16Masks_wt i.val (by rw [mul16Masks_len]; exact i.isLt)
  rw [LinearMap.smul_apply, subcubeAnfFunc_eq_zero_of_f2Degree_le _ _ hwt hdeg, smul_zero]

private theorem mul16Func_biorth (r c : Fin 256) :
    mul16Func r (boolFunToZ2 fun z => mulModPBits 256 Secp256k1.p z c) =
      if r = c then 1 else 0 :=
  biorth_of_mobius256_outerProd
    (Fin.append (encodeNat 256 Secp256k1.Gx) (encodeNat 256 gyAligned16))
    (rightLowBitsEmb 16 (by decide))
    (mulModPBits 256 Secp256k1.p) (fun u => mulGxMod (gyAligned16 + u))
    (fun c' y => mulModPBits_subcubeEmbed_rightLowBits 16 (by decide) Secp256k1.Gx gyAligned16
      gx_lt_two_pow_256 gyAligned16_lt gyAligned16_low y c')
    mul16Masks mul16Cols
      (mobiusMulGx_4 14 (mulGxMod gyAligned16)).m
      mul16Masks_len mul16Cols_len mul16Masks_sorted
      mul16Masks_lt (mobiusMulGx_4_sound 14 gyAligned16).1 mul16_outer_ok r c

/-- **Bitcoin `secp256k1` Field Multiplication `(a, b) ↦ (a * b) mod p` (`512 → 256`): `267 ≤ C.mcSize`!**
Smashes Wave 23C's `256` output-dimension floor by **`+11` `AND` gates** for EVERY unrestricted
`MCCircuit (256 + 256) 256` computing `mulModPBits 256 Secp256k1.p`! -/
theorem secp256k1_mulModP_mc_ge_267 (C : MCCircuit (256 + 256) 256)
    (hC : ∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) :
    267 ≤ C.mcSize :=
  multiOutput_mc_ge_of_graded_biorthogonal (r := 256) (d := 12) (by decide) (by decide)
    mul16Func mul16Func_kills_deg12 (mulModPBits 256 Secp256k1.p) id mul16Func_biorth C hC

/-- Full-`B_2` nonlinear-gate corollary on `secp256k1` field multiplication: **`267 ≤ C.nonlinearGateCount`**! -/
theorem secp256k1_mulModP_b2_nonlinear_ge_267 (C : B2Circuit (256 + 256) 256)
    (hC : ∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) :
    267 ≤ C.nonlinearGateCount :=
  multiOutput_b2_nonlinear_ge_of_graded_biorthogonal (r := 256) (d := 12) (by decide) (by decide)
    mul16Func mul16Func_kills_deg12 (mulModPBits 256 Secp256k1.p) id mul16Func_biorth C hC

/-! ## Section 3: Exact Sharpness, Asymptotic `MC > max(n, m)` Separation, & Pure Degree-2 `polyMulF2` Contrast -/

/-! ### 3.1 Exact Sharpness (`gradedMonomials d m`: `EXACT MC = m + d - 1`) -/

/-- Support subset `{0, ..., d - 1} ∪ {d + j}` of the `j`-th output of `gradedMonomials d m`. -/
def gradedMonomialSupp (d m : ℕ) (j : Fin m) : Finset (Fin (d + m)) :=
  (Finset.univ.image (Fin.castAdd m)) ∪ {Fin.natAdd d j}

theorem card_gradedMonomialSupp (d m : ℕ) (j : Fin m) :
    (gradedMonomialSupp d m j).card = d + 1 := by
  unfold gradedMonomialSupp
  have hdisj : Disjoint (Finset.univ.image (Fin.castAdd m)) ({Fin.natAdd d j} : Finset (Fin (d + m))) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have hv := congrArg Fin.val hi
    simp at hv; omega
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.castAdd_injective d m),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

theorem gradedMonomialSupp_injective (d m : ℕ) :
    Function.Injective (gradedMonomialSupp d m) := by
  intro r c hrc
  have hmem : Fin.natAdd d r ∈ gradedMonomialSupp d m c := by
    rw [← hrc]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  unfold gradedMonomialSupp at hmem
  rcases Finset.mem_union.mp hmem with hleft | hright
  · rcases Finset.mem_image.mp hleft with ⟨i, _, hi⟩
    have hv := congrArg Fin.val hi
    simp at hv; omega
  · have heq := Finset.mem_singleton.mp hright
    exact Fin.natAdd_injective m d heq

/-- Shared-stem degree-`(d + 1)` monomial family `F_{d, m}(x, y)_j = (⋀_{i < d} x_i) ∧ y_j`
on `d + m` inputs and `m` outputs. -/
def gradedMonomials (d m : ℕ) (z : Fin (d + m) → Bool) (j : Fin m) : Bool :=
  decide (gradedMonomialSupp d m j ⊆ boolSupp z)

theorem boolFunToZ2_gradedMonomials (d m : ℕ) (j : Fin m) :
    boolFunToZ2 (fun z => gradedMonomials d m z j) = monomialEvalZ2 (gradedMonomialSupp d m j) := by
  funext z
  unfold boolFunToZ2 gradedMonomials
  rw [monomialEvalZ2_eq_ite]
  by_cases h : gradedMonomialSupp d m j ⊆ boolSupp z <;> simp [h, boolToZ2]

theorem gradedMonomials_mc_ge (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (C : MCCircuit (d + m) m) (hC : ∀ z j, C.eval z j = gradedMonomials d m z j) :
    m + d - 1 ≤ C.mcSize := by
  refine multiOutput_mc_ge_of_graded_biorthogonal hm hd
    (fun r => anfCoeffAt (gradedMonomialSupp d m r))
    (fun r g hdeg => anfCoeffAt_eq_zero_of_f2Degree_le (by rw [card_gradedMonomialSupp]; omega) hdeg)
    (gradedMonomials d m) id ?_ C hC
  intro r c
  rw [boolFunToZ2_gradedMonomials]
  change ∑ x ∈ f2Cube (gradedMonomialSupp d m r), monomialEvalZ2 (gradedMonomialSupp d m c) x = _
  rw [f2MonomialCoeff_monomial]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : gradedMonomialSupp d m c ≠ gradedMonomialSupp d m r :=
      fun h => hrc ((gradedMonomialSupp_injective d m h).symm)
    simp [hrc, hne]

theorem gradedMonomials_b2_nonlinear_ge (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (C : B2Circuit (d + m) m) (hC : ∀ z j, C.eval z j = gradedMonomials d m z j) :
    m + d - 1 ≤ C.nonlinearGateCount := by
  let M : MCCircuit (d + m) m := b2Circuit_to_mcCircuit C
  have hM : ∀ z j, M.eval z j = gradedMonomials d m z j := fun z j =>
    (congrFun (b2Circuit_to_mcCircuit_eval C z) j).trans (hC z j)
  have h := gradedMonomials_mc_ge d m hd hm M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- Prefix chain of `k` `AND` gates multiplying inputs `0, 1, ..., k` inside `Fin n` (`k + 1 ≤ n`). -/
private def stemAndProg (n : ℕ) : ∀ (k : ℕ), k + 1 ≤ n → MCProgram n k
  | 0, _ => .empty
  | 1, h =>
      .gate .empty
        ⟨MCAffine.var ⟨0, by omega⟩, MCAffine.var ⟨1, by omega⟩⟩
  | k + 2, h =>
      .gate (stemAndProg n (k + 1) (by omega))
        ⟨MCAffine.var ⟨n + k, by omega⟩, MCAffine.var ⟨k + 2, by omega⟩⟩

private theorem stemAndProg_allWires_input (n : ℕ) :
    ∀ (k : ℕ) (hk : k + 1 ≤ n) (z : Fin n → Bool) (i : Fin n),
      (stemAndProg n k hk).allWires z ⟨i.val, by omega⟩ = z i := by
  intro k hk z i
  exact MCProgram.allWires_input (stemAndProg n k hk) z i

private theorem stemAndProg_last_wire (n : ℕ) :
    ∀ (k : ℕ) (hk : k + 1 ≤ n) (z : Fin n → Bool),
      (stemAndProg n k hk).allWires z (if hk0 : k = 0 then ⟨0, by omega⟩ else ⟨n + (k - 1), by omega⟩) =
        decide (∀ t : Fin (k + 1), z ⟨t.val, by omega⟩ = true)
  | 0, hk, z => by
      simp only [↓reduceDIte, stemAndProg, MCProgram.allWires]
      cases hz : z ⟨0, by omega⟩
      · simp only [Bool.false_eq, decide_eq_false_iff_not, not_forall]
        exact ⟨⟨0, by omega⟩, by simp [hz]⟩
      · simp only [Bool.true_eq, decide_eq_true_eq]
        intro t
        have ht0 : t.val = 0 := by have := t.isLt; omega
        simpa [ht0] using hz
  | 1, hk, z => by
      simp only [one_ne_zero, ↓reduceDIte, Nat.sub_self, add_zero,
        stemAndProg, MCProgram.allWires, MCAffine.eval_var]
      have hlast : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [hlast]
      have hsnoc : Fin.snoc (α := fun _ => Bool) z (z ⟨0, by omega⟩ && z ⟨1, by omega⟩) (Fin.last n) =
          (z ⟨0, by omega⟩ && z ⟨1, by omega⟩) := by simp
      rw [hsnoc]
      cases h0 : z ⟨0, by omega⟩ <;> cases h1 : z ⟨1, by omega⟩
      · simp only [Bool.false_and, Bool.false_eq, decide_eq_false_iff_not, not_forall]
        exact ⟨⟨0, by omega⟩, by simp [h0]⟩
      · simp only [Bool.false_and, Bool.false_eq, decide_eq_false_iff_not, not_forall]
        exact ⟨⟨0, by omega⟩, by simp [h0]⟩
      · simp only [Bool.true_and, Bool.false_eq, decide_eq_false_iff_not, not_forall]
        exact ⟨⟨1, by omega⟩, by simp [h1]⟩
      · simp only [Bool.true_and, Bool.true_eq, decide_eq_true_eq]
        intro t
        have ht : t.val = 0 ∨ t.val = 1 := by have := t.isLt; omega
        rcases ht with ht0 | ht1
        · simpa [ht0] using h0
        · simpa [ht1] using h1
  | k + 2, hk, z => by
      have ih := stemAndProg_last_wire n (k + 1) (by omega) z
      have hne1 : k + 1 ≠ 0 := by omega
      have hne2 : k + 2 ≠ 0 := by omega
      simp only [hne1, ↓reduceDIte, Nat.add_sub_cancel] at ih
      simp only [hne2, ↓reduceDIte]
      have hlast : (⟨n + (k + 2 - 1), by omega⟩ : Fin (n + (k + 2))) = Fin.last (n + (k + 1)) :=
        Fin.ext (by simp)
      rw [hlast]
      simp only [stemAndProg, MCProgram.allWires, MCAffine.eval_var]
      have hsnoc : Fin.snoc (α := fun _ => Bool)
          ((stemAndProg n (k + 1) (by omega)).allWires z)
          ((stemAndProg n (k + 1) (by omega)).allWires z ⟨n + k, by omega⟩ &&
           (stemAndProg n (k + 1) (by omega)).allWires z ⟨k + 2, by omega⟩)
          (Fin.last (n + (k + 1))) =
          ((stemAndProg n (k + 1) (by omega)).allWires z ⟨n + k, by omega⟩ &&
           (stemAndProg n (k + 1) (by omega)).allWires z ⟨k + 2, by omega⟩) := by simp
      rw [hsnoc, ih, stemAndProg_allWires_input n (k + 1) (by omega) z ⟨k + 2, by omega⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hprev, hlast_z⟩ t
        by_cases hlt : t.val < k + 2
        · exact hprev ⟨t.val, hlt⟩
        · have heq : t.val = k + 2 := by omega
          simpa [heq] using hlast_z
      · intro hall
        exact ⟨fun t => hall ⟨t.val, by omega⟩, hall ⟨k + 2, by omega⟩⟩

/-- Append `m` fan-out `AND` gates multiplying a fixed wire `stemIdx` with inputs `d + 0, ..., d + (m - 1)`. -/
private def appendLeafGates {n g : ℕ} (baseProg : MCProgram n g) (stemIdx : Fin (n + g)) (d : ℕ) :
    ∀ (m : ℕ), d + m ≤ n → MCProgram n (g + m)
  | 0, _ => baseProg
  | m + 1, hm =>
      .gate (appendLeafGates baseProg stemIdx d m (by omega))
        ⟨MCAffine.var ⟨stemIdx.val, by have := stemIdx.isLt; change stemIdx.val < n + (g + m); omega⟩,
         MCAffine.var ⟨d + m, by change d + m < n + (g + m); omega⟩⟩

private theorem appendLeafGates_prev_wire {n g : ℕ} (baseProg : MCProgram n g)
    (stemIdx : Fin (n + g)) (d : ℕ) :
    ∀ (m : ℕ) (hm : d + m ≤ n) (z : Fin n → Bool) (w : Fin (n + g)),
      (appendLeafGates baseProg stemIdx d m hm).allWires z ⟨w.val, by omega⟩ =
        baseProg.allWires z w
  | 0, _, _, _ => rfl
  | m + 1, hm, z, w => by
      have hcs : (⟨w.val, by omega⟩ : Fin (n + (g + (m + 1)))) =
          (⟨w.val, by omega⟩ : Fin (n + (g + m))).castSucc := Fin.ext rfl
      rw [hcs]
      simp only [appendLeafGates, MCProgram.allWires, Fin.snoc_castSucc]
      exact appendLeafGates_prev_wire baseProg stemIdx d m (by omega) z w

private theorem appendLeafGates_leaf_wire {n g : ℕ} (baseProg : MCProgram n g)
    (stemIdx : Fin (n + g)) (d : ℕ) :
    ∀ (m : ℕ) (hm : d + m ≤ n) (z : Fin n → Bool) (j : Fin m),
      (appendLeafGates baseProg stemIdx d m hm).allWires z ⟨n + g + j.val, by omega⟩ =
        (baseProg.allWires z stemIdx && z ⟨d + j.val, by omega⟩)
  | 0, _, _, j => Fin.elim0 j
  | m + 1, hm, z, j => by
      refine Fin.lastCases ?_ ?_ j
      · have hlast : (⟨n + g + (Fin.last m).val, by omega⟩ : Fin (n + (g + (m + 1)))) =
            Fin.last (n + (g + m)) := Fin.ext (by simp; omega)
        rw [hlast]
        simp only [appendLeafGates, MCProgram.allWires, MCAffine.eval_var]
        have hsnoc : Fin.snoc (α := fun _ => Bool)
            ((appendLeafGates baseProg stemIdx d m (by omega)).allWires z)
            ((appendLeafGates baseProg stemIdx d m (by omega)).allWires z
                ⟨stemIdx.val, by have := stemIdx.isLt; change stemIdx.val < n + (g + m); omega⟩ &&
             (appendLeafGates baseProg stemIdx d m (by omega)).allWires z
                ⟨d + m, by omega⟩)
            (Fin.last (n + (g + m))) =
            ((appendLeafGates baseProg stemIdx d m (by omega)).allWires z
                ⟨stemIdx.val, by have := stemIdx.isLt; change stemIdx.val < n + (g + m); omega⟩ &&
             (appendLeafGates baseProg stemIdx d m (by omega)).allWires z
                ⟨d + m, by omega⟩) := by simp
        rw [hsnoc, appendLeafGates_prev_wire baseProg stemIdx d m (by omega) z stemIdx,
          MCProgram.allWires_input (appendLeafGates baseProg stemIdx d m (by omega)) z ⟨d + m, by omega⟩]
        simp
      · intro j'
        have hcs : (⟨n + g + j'.castSucc.val, by omega⟩ : Fin (n + (g + (m + 1)))) =
            (⟨n + g + j'.val, by omega⟩ : Fin (n + (g + m))).castSucc := Fin.ext rfl
        rw [hcs]
        simp only [appendLeafGates, MCProgram.allWires, Fin.snoc_castSucc]
        exact appendLeafGates_leaf_wire baseProg stemIdx d m (by omega) z j'

/-- **Matching `(m + d - 1)`-Gate Upper Bound (`gradedMonomials_mc_upper`):**
For EVERY `d ≥ 1` and `m ≥ 1`, `gradedMonomials d m` is computed by an explicit `MCCircuit (d + m) m`
of exact size `m + d - 1` (`d - 1` stem gates + `m` leaf gates). -/
theorem gradedMonomials_mc_upper (d m : ℕ) (hd : 1 ≤ d) :
    ∃ C : MCCircuit (d + m) m,
      C.mcSize = m + d - 1 ∧ ∀ z j, C.eval z j = gradedMonomials d m z j := by
  let g := d - 1
  have hg : g = d - 1 := rfl
  have hgn : g + 1 ≤ d + m := by omega
  let baseProg := stemAndProg (d + m) g hgn
  let stemIdx : Fin ((d + m) + g) :=
    if hg0 : g = 0 then ⟨0, by omega⟩ else ⟨(d + m) + (g - 1), by omega⟩
  let prog := appendLeafGates baseProg stemIdx d m le_rfl
  let C : MCCircuit (d + m) m :=
    ⟨g + m, prog, fun j => MCAffine.var ⟨(d + m) + g + j.val, by omega⟩⟩
  refine ⟨C, by dsimp [C]; omega, fun z j => ?_⟩
  unfold C MCCircuit.eval
  dsimp only
  rw [MCAffine.eval_var, appendLeafGates_leaf_wire baseProg stemIdx d m le_rfl z j]
  have hstem := stemAndProg_last_wire (d + m) g hgn z
  have hst_eq : baseProg.allWires z stemIdx =
      decide (∀ t : Fin d, z ⟨t.val, by omega⟩ = true) := by
    change (stemAndProg (d + m) g hgn).allWires z
      (if hg0 : g = 0 then ⟨0, by omega⟩ else ⟨(d + m) + (g - 1), by omega⟩) = _
    rw [hstem]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h t => h ⟨t.val, by have := t.isLt; omega⟩, fun h t => h ⟨t.val, by have := t.isLt; omega⟩⟩
  rw [hst_eq]
  unfold gradedMonomials gradedMonomialSupp
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.subset_iff, mem_boolSupp]
  constructor
  · rintro ⟨hall, hj⟩ idx hidx
    rcases Finset.mem_union.mp hidx with hleft | hright
    · rcases Finset.mem_image.mp hleft with ⟨t, _, rfl⟩
      exact hall t
    · rw [Finset.mem_singleton.mp hright]
      exact hj
  · intro hall
    refine ⟨fun t => hall (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)),
      hall (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩

/-- **Exact Sharpness Theorem (`gradedMonomials_mc_exact`):**
For EVERY `d ≥ 1` and `m ≥ 1`, the Graded Degree-`d` Quotient `MC` Floor `m + d - 1` is
**100% TIGHT** on `gradedMonomials d m`! -/
theorem gradedMonomials_mc_exact (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (∀ C : MCCircuit (d + m) m, (∀ z j, C.eval z j = gradedMonomials d m z j) → m + d - 1 ≤ C.mcSize) ∧
    (∃ C : MCCircuit (d + m) m, C.mcSize = m + d - 1 ∧ ∀ z j, C.eval z j = gradedMonomials d m z j) :=
  ⟨fun C hC => gradedMonomials_mc_ge d m hd hm C hC, gradedMonomials_mc_upper d m hd⟩

/-! ### 3.2 Unconditional Asymptotic Separation (`cyclicMonomials n d`: Beating `max(n, m)` & `anfDeg - 1` Simultaneously!) -/

/-- Cyclic consecutive `(d + 1)`-element support `{ (j + t) % n | t < d + 1 } ⊆ Fin n`. -/
def cyclicMonomialSupp (n d : ℕ) (hn : 0 < n) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun t : Fin (d + 1) => (⟨(j.val + t.val) % n, Nat.mod_lt _ hn⟩ : Fin n)

theorem card_cyclicMonomialSupp (n d : ℕ) (hdn : d + 1 ≤ n) (j : Fin n) :
    (cyclicMonomialSupp n d (by omega) j).card = d + 1 := by
  unfold cyclicMonomialSupp
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hv := congrArg Fin.val hab
    dsimp only at hv
    have hlt : a.val < n := by omega
    have hlt' : b.val < n := by omega
    by_cases h1 : j.val + a.val < n <;> by_cases h2 : j.val + b.val < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
      exact Fin.ext (by omega)
    · have hb_ge : n ≤ j.val + b.val := by omega
      have hb_lt : j.val + b.val < 2 * n := by omega
      have hmb : (j.val + b.val) % n = j.val + b.val - n := by
        have heq : j.val + b.val = (j.val + b.val - n) + 1 * n := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, hmb] at hv
      omega
    · have ha_ge : n ≤ j.val + a.val := by omega
      have hma : (j.val + a.val) % n = j.val + a.val - n := by
        have heq : j.val + a.val = (j.val + a.val - n) + 1 * n := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hma, Nat.mod_eq_of_lt h2] at hv
      omega
    · have hma : (j.val + a.val) % n = j.val + a.val - n := by
        have heq : j.val + a.val = (j.val + a.val - n) + 1 * n := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hmb : (j.val + b.val) % n = j.val + b.val - n := by
        have heq : j.val + b.val = (j.val + b.val - n) + 1 * n := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hma, hmb] at hv
      exact Fin.ext (by omega)

theorem cyclicMonomialSupp_injective (n d : ℕ) (hdn : d + 2 ≤ n) :
    Function.Injective (cyclicMonomialSupp n d (by omega)) := by
  have hn : 0 < n := by omega
  -- Helper: `(j + n - 1) % n ∉ cyclicMonomialSupp n d hn j` because `d + 1 < n`!
  have hpred_not_mem : ∀ j : Fin n,
      (⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) ∉ cyclicMonomialSupp n d hn j := by
    intro j hmem
    unfold cyclicMonomialSupp at hmem
    rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
    have hv := congrArg Fin.val ht
    dsimp only at hv
    -- `(j + t) ≡ j + n - 1 (mod n)` forces `t + 1 ≡ 0 (mod n)`, impossible since `1 ≤ t + 1 ≤ d + 1 < n`!
    have hmod : (j.val + (t.val + 1)) % n = (j.val + n) % n := by
      rw [show j.val + (t.val + 1) = (j.val + t.val) + 1 by omega,
          show j.val + n = (j.val + n - 1) + 1 by omega,
          Nat.add_mod, Nat.add_mod (j.val + n - 1) 1, hv]
    have h1 : (j.val + n) % n = j.val % n := Nat.add_mod_right j.val n
    rw [h1, Nat.mod_eq_of_lt j.isLt] at hmod
    by_cases hlt : j.val + (t.val + 1) < n
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hlt2 : j.val + (t.val + 1) < 2 * n := by omega
      have hsub : (j.val + (t.val + 1)) % n = j.val + (t.val + 1) - n := by
        have heq : j.val + (t.val + 1) = (j.val + (t.val + 1) - n) + 1 * n := by omega
        conv_lhs => rw [heq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hmod; omega
  intro r c hrc
  have hr_in_c : r ∈ cyclicMonomialSupp n d hn c := by
    rw [← hrc]
    unfold cyclicMonomialSupp
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [Nat.mod_eq_of_lt r.isLt])⟩
  unfold cyclicMonomialSupp at hr_in_c
  rcases Finset.mem_image.mp hr_in_c with ⟨t, _, ht⟩
  by_cases ht0 : t.val = 0
  · have hv := congrArg Fin.val ht
    dsimp only at hv
    rw [ht0, add_zero, Nat.mod_eq_of_lt c.isLt] at hv
    exact Fin.ext hv.symm
  · -- If `t ≥ 1`, then `(r + n - 1) % n = (c + (t - 1)) % n ∈ cyclicMonomialSupp c = cyclicMonomialSupp r`!
    exfalso
    apply hpred_not_mem r
    rw [hrc]
    unfold cyclicMonomialSupp
    refine Finset.mem_image.mpr ⟨⟨t.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    have hv := congrArg Fin.val ht
    dsimp only at hv
    have h1 : (r.val + n - 1) % n = ((c.val + t.val) % n + (n - 1)) % n := by
      rw [hv, show r.val + n - 1 = r.val + (n - 1) by omega]
    rw [h1, Nat.mod_add_mod]
    have heq : c.val + t.val + (n - 1) = (c.val + (t.val - 1)) + 1 * n := by omega
    rw [heq, Nat.add_mul_mod_self_right]

/-- Square `n → n` cyclic degree-`(d + 1)` monomial family `G_{n, d}(x)_j = ∏_{t = 0}^{d} x_{(j + t) % n}`. -/
def cyclicMonomials (n d : ℕ) (hn : 0 < n) (x : Fin n → Bool) (j : Fin n) : Bool :=
  decide (cyclicMonomialSupp n d hn j ⊆ boolSupp x)

theorem boolFunToZ2_cyclicMonomials (n d : ℕ) (hn : 0 < n) (j : Fin n) :
    boolFunToZ2 (fun x => cyclicMonomials n d hn x j) = monomialEvalZ2 (cyclicMonomialSupp n d hn j) := by
  funext x
  unfold boolFunToZ2 cyclicMonomials
  rw [monomialEvalZ2_eq_ite]
  by_cases h : cyclicMonomialSupp n d hn j ⊆ boolSupp x <;> simp [h, boolToZ2]

theorem cyclicMonomials_f2Degree_le (n d : ℕ) (hdn : d + 1 ≤ n) (j : Fin n) :
    f2Degree (fun x => cyclicMonomials n d (by omega) x j) ≤ d + 1 := by
  have h := f2Degree_monomialBool_le (cyclicMonomialSupp n d (by omega) j)
  rwa [card_cyclicMonomialSupp n d hdn j] at h

theorem cyclicMonomials_mc_ge (n d : ℕ) (hd : 1 ≤ d) (hdn : d + 2 ≤ n)
    (C : MCCircuit n n) (hC : ∀ x j, C.eval x j = cyclicMonomials n d (by omega) x j) :
    n + d - 1 ≤ C.mcSize := by
  refine multiOutput_mc_ge_of_graded_biorthogonal (r := n) (d := d) (by omega) hd
    (fun r => anfCoeffAt (cyclicMonomialSupp n d (by omega) r))
    (fun r g hdeg => anfCoeffAt_eq_zero_of_f2Degree_le
      (by rw [card_cyclicMonomialSupp n d (by omega)]; omega) hdeg)
    (cyclicMonomials n d (by omega)) id ?_ C hC
  intro r c
  rw [boolFunToZ2_cyclicMonomials]
  change ∑ x ∈ f2Cube (cyclicMonomialSupp n d (by omega) r),
      monomialEvalZ2 (cyclicMonomialSupp n d (by omega) c) x = _
  rw [f2MonomialCoeff_monomial]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : cyclicMonomialSupp n d (by omega) c ≠ cyclicMonomialSupp n d (by omega) r :=
      fun h => hrc ((cyclicMonomialSupp_injective n d hdn h).symm)
    simp [hrc, hne]

theorem cyclicMonomials_b2_nonlinear_ge (n d : ℕ) (hd : 1 ≤ d) (hdn : d + 2 ≤ n)
    (C : B2Circuit n n) (hC : ∀ x j, C.eval x j = cyclicMonomials n d (by omega) x j) :
    n + d - 1 ≤ C.nonlinearGateCount := by
  let M : MCCircuit n n := b2Circuit_to_mcCircuit C
  have hM : ∀ x j, M.eval x j = cyclicMonomials n d (by omega) x j := fun x j =>
    (congrFun (b2Circuit_to_mcCircuit_eval C x) j).trans (hC x j)
  have h := cyclicMonomials_mc_ge n d hd hdn M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-- **Unconditional Asymptotic Separation (`graded_quotient_beats_output_dim`):**
For EVERY `d ≥ 2` and `n ≥ d + 2`, the square `n → n` map `cyclicMonomials n d` has every output
of `f2Degree ≤ d + 1` (so single-output `f2Degree - 1 ≤ d` and affine-quotient `r_1 ≤ m = n`),
yet the Graded Degree-`d` Quotient `MC` Floor forces **`n + d - 1 ≤ C.mcSize`** — strictly beating
BOTH `max n n = n` (by `d - 1`, arbitrarily large!) AND `f2Degree - 1 = d` (by `n - 1`)
simultaneously! -/
theorem graded_quotient_beats_output_dim (n d : ℕ) (hd : 2 ≤ d) (hdn : d + 2 ≤ n) :
    (∀ j : Fin n, f2Degree (fun x => cyclicMonomials n d (by omega) x j) - 1 ≤ d) ∧
    max n n < n + d - 1 ∧
    d < n + d - 1 ∧
    (∀ C : MCCircuit n n, (∀ x j, C.eval x j = cyclicMonomials n d (by omega) x j) →
      n + d - 1 ≤ C.mcSize) ∧
    (∀ C : B2Circuit n n, (∀ x j, C.eval x j = cyclicMonomials n d (by omega) x j) →
      n + d - 1 ≤ C.nonlinearGateCount) := by
  refine ⟨fun j => ?_, by omega, by omega,
    fun C hC => cyclicMonomials_mc_ge n d (by omega) hdn C hC,
    fun C hC => cyclicMonomials_b2_nonlinear_ge n d (by omega) hdn C hC⟩
  have hdeg := cyclicMonomials_f2Degree_le n d (by omega) j
  omega

/-! ### 3.3 Exact Contrast With Pure Degree-2 `polyMulF2` (`polyMulF2_graded_deg2_zero`) -/

/-- Every output bit of binary polynomial multiplication `polyMulF2 k` has `f2Degree ≤ 2`. -/
theorem f2Degree_polyMulF2_le_two (k : ℕ) (r : Fin (2 * k - 1)) :
    f2Degree (fun z => polyMulF2 k z r) ≤ 2 := by
  rw [f2Degree_le_iff]
  intro S hne
  have hpoly : ∀ z : Fin (k + k) → Bool,
      boolToZ2 (polyMulF2 k z r) =
        ∑ i : Fin k, ∑ j : Fin k,
          if i.val + j.val = r.val then
            monomialEvalZ2 ({Fin.castAdd k i, Fin.natAdd k j} : Finset (Fin (k + k))) z
          else 0 := fun z => by
    unfold polyMulF2
    rw [boolToZ2_z2ToBool]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hne_ij : Fin.castAdd k i ≠ Fin.natAdd k j := fun h => by
        have hv := congrArg Fin.val h; simp at hv; omega
      unfold monomialEvalZ2
      rw [Finset.prod_pair hne_ij]
    · rfl
  have hcoeff : f2MonomialCoeff (fun z => polyMulF2 k z r) S =
      ∑ i : Fin k, ∑ j : Fin k,
        if i.val + j.val = r.val then
          if ({Fin.castAdd k i, Fin.natAdd k j} : Finset (Fin (k + k))) = S then (1 : ZMod 2) else 0
        else 0 := by
    unfold f2MonomialCoeff
    simp_rw [hpoly]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i.val + j.val = r.val
    · simp only [hij, ↓reduceIte]
      exact f2MonomialCoeff_monomial _ S
    · simp only [hij, ↓reduceIte, Finset.sum_const_zero]
  rw [hcoeff] at hne
  by_contra hgt
  apply hne
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij hEq
  · exfalso
    have hle : ({Fin.castAdd k i, Fin.natAdd k j} : Finset (Fin (k + k))).card ≤ 2 :=
      Finset.card_le_two
    rw [hEq] at hle
    omega
  · rfl
  · rfl

/-- **Exact Degree-2 Vanishing Contrast (`polyMulF2_graded_deg2_zero`):**
For EVERY `k : ℕ`, EVERY `d ≥ 2`, EVERY `ZMod 2`-vector space `V`, and EVERY linear map
`Φ : F2Fun (k + k) →ₗ[ZMod 2] V` killing `polySubspace (k + k) d` (equivalently, killing all
Boolean functions of `f2Degree ≤ d`), every output of `polyMulF2 k` maps to `0`, so the graded
degree-`d` quotient rank vanishes identically (`r_d = 0`). -/
theorem polyMulF2_graded_deg2_zero (k d : ℕ) (hd : 2 ≤ d)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Φ : F2Fun (k + k) →ₗ[ZMod 2] V)
    (hKill : ∀ g : (Fin (k + k) → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0) :
    (∀ r : Fin (2 * k - 1), Φ (boolFunToZ2 fun z => polyMulF2 k z r) = 0) ∧
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        (Set.range fun r : Fin (2 * k - 1) => Φ (boolFunToZ2 fun z => polyMulF2 k z r))) = 0 := by
  have hall : ∀ r : Fin (2 * k - 1), Φ (boolFunToZ2 fun z => polyMulF2 k z r) = 0 := fun r =>
    hKill _ ((f2Degree_polyMulF2_le_two k r).trans hd)
  refine ⟨hall, ?_⟩
  have hbot :
      Submodule.span (ZMod 2)
        (Set.range fun r : Fin (2 * k - 1) => Φ (boolFunToZ2 fun z => polyMulF2 k z r)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun a _ _ hx => by simp [hx]) hv
    rintro _ ⟨r, rfl⟩
    exact hall r
  rw [hbot, finrank_bot]

/-- **Formal Complementarity With Morse's `N3` Rational-Place Obstruction:**
On `polyMulF2 3` (`6 → 5`), EVERY graded degree-`2` quotient map `Φ` killing `Poly_{≤ 2}` yields
`r_2 = 0`, YET `WalshDivisibilityMCFloor.polyMulF2_3_mc_ge_6` proves **`6 ≤ C.mcSize`** (strictly
beating output dimension `5`) via Morse's `N3` rational-place syzygies! -/
theorem polyMulF2_3_morse_complementary_to_graded :
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (Φ : F2Fun 6 →ₗ[ZMod 2] V),
      (∀ g : (Fin 6 → Bool) → Bool, f2Degree g ≤ 2 → Φ (boolFunToZ2 g) = 0) →
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2)
          (Set.range fun r : Fin 5 => Φ (boolFunToZ2 fun z => polyMulF2 3 z r))) = 0) ∧
    (∀ C : MCCircuit 6 5, (∀ z r, C.eval z r = polyMulF2 3 z r) → 6 ≤ C.mcSize) :=
  ⟨fun _ _ _ Φ hKill => (polyMulF2_graded_deg2_zero 3 2 le_rfl Φ hKill).2,
   polyMulF2_3_mc_ge_6⟩

/-! ## Section 4: Unified Wave 25D Capstone (`wave25d_graded_quotient_mc_master`) -/

/-- **Wave 25D Unified Master Capstone (`wave25d_graded_quotient_mc_master`):**
Unites:
1. Universal Graded Degree-`d` Quotient `MC` Floor (`r_d + d - 1 ≤ C.mcSize` and `B2.nonlinearGateCount`);
2. Concrete Bitcoin `secp256k1` `secpCube7Bits` (`256 → 256`): **`267 ≤ MC`** (`+11` past `256`!);
3. Concrete Bitcoin `secp256k1` `(secpCube7Bits, isValidSecpXBool)` (`256 → 257`): **`268 ≤ MC`** (`+12` past `n = 256`!);
4. Concrete Bitcoin `secp256k1` `mulModPBits 256 Secp256k1.p` (`512 → 256`): **`267 ≤ MC`** (`+11` past Wave 23C's `256`!);
5. Exact sharpness on `gradedMonomials d m` (`EXACT MC = m + d - 1`) and unconditional asymptotic
   `MC > max(n, m)` separation on `cyclicMonomials n d` (`n + d - 1 ≤ MC`);
6. Exact complementarity with Morse's `N3` rational-place syzygies on pure degree-2 `polyMulF2`. -/
theorem wave25d_graded_quotient_mc_master :
    (∀ (n m d : ℕ), 1 ≤ d → ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
      (Φ : F2Fun n →ₗ[ZMod 2] V),
      (∀ g : (Fin n → Bool) → Bool, f2Degree g ≤ d → Φ (boolFunToZ2 g) = 0) →
      ∀ (F : (Fin n → Bool) → (Fin m → Bool)),
      1 ≤ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j))) →
      (∀ C : MCCircuit n m, (∀ x j, C.eval x j = F x j) →
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))
          + d - 1 ≤ C.mcSize) ∧
      (∀ C : B2Circuit n m, (∀ x j, C.eval x j = F x j) →
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun j : Fin m => Φ (boolFunToZ2 fun x => F x j)))
          + d - 1 ≤ C.nonlinearGateCount)) ∧
    (∀ C : MCCircuit 256 256, (∀ x j, C.eval x j = secpCube7Bits x j) → 267 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 256 256, (∀ x j, C.eval x j = secpCube7Bits x j) → 267 ≤ C.nonlinearGateCount) ∧
    (∀ C : MCCircuit 256 257, (∀ x j, C.eval x j = secpCube7WithValidBits x j) → 268 ≤ C.mcSize) ∧
    (∀ C : B2Circuit 256 257, (∀ x j, C.eval x j = secpCube7WithValidBits x j) → 268 ≤ C.nonlinearGateCount) ∧
    (∀ C : MCCircuit (256 + 256) 256, (∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) → 267 ≤ C.mcSize) ∧
    (∀ C : B2Circuit (256 + 256) 256, (∀ z j, C.eval z j = mulModPBits 256 Secp256k1.p z j) → 267 ≤ C.nonlinearGateCount) ∧
    (∀ d m : ℕ, 1 ≤ d → 1 ≤ m →
      (∀ C : MCCircuit (d + m) m, (∀ z j, C.eval z j = gradedMonomials d m z j) → m + d - 1 ≤ C.mcSize) ∧
      (∃ C : MCCircuit (d + m) m, C.mcSize = m + d - 1 ∧ ∀ z j, C.eval z j = gradedMonomials d m z j)) ∧
    (∀ (n d : ℕ), 2 ≤ d → (hdn : d + 2 ≤ n) →
      ∀ C : MCCircuit n n, (∀ x j, C.eval x j = cyclicMonomials n d (by omega) x j) → n + d - 1 ≤ C.mcSize) ∧
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (Φ : F2Fun 6 →ₗ[ZMod 2] V),
      (∀ g : (Fin 6 → Bool) → Bool, f2Degree g ≤ 2 → Φ (boolFunToZ2 g) = 0) →
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2)
          (Set.range fun r : Fin 5 => Φ (boolFunToZ2 fun z => polyMulF2 3 z r))) = 0) :=
  ⟨fun _ _ _ hd _ _ _ Φ hKill F hpos =>
    ⟨fun C hC => multiOutput_mc_ge_graded_quotient hd Φ hKill F C hC hpos,
     fun C hC => multiOutput_b2_nonlinear_ge_graded_quotient hd Φ hKill F C hC hpos⟩,
   secp256k1_cube7_mc_ge_267,
   secp256k1_cube7_b2_nonlinear_ge_267,
   secp256k1_cube7_with_valid_mc_ge_268,
   secp256k1_cube7_with_valid_b2_nonlinear_ge_268,
   secp256k1_mulModP_mc_ge_267,
   secp256k1_mulModP_b2_nonlinear_ge_267,
   fun d m hd hm => gradedMonomials_mc_exact d m hd hm,
   fun n d hd hdn C hC => cyclicMonomials_mc_ge n d (by omega) hdn C hC,
   polyMulF2_3_morse_complementary_to_graded.1⟩

end RhoFloor.GradedQuotientMCFloor
