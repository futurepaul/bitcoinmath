module

public import MMBeyondNSq

/-!
# Solution Module for `mm-beyond-nsq-coset-dickson`

Exports complete, kernel-checked proofs of all 31 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`MMBeyondNSq`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondNSq

open scoped BigOperators Matrix

/-! ### Section 1 — Coset Dickson Cross-Polar Rank Theorem & Coupled Splits -/

/-- Coset Dickson cross-polar rank theorem: on any product `E₁ × E₂` of finite-dimensional
`𝔽₂`-spaces, every quarter-weight function `F(x, y) = G(x, y) + H(y)` with `IsDegLe 2 G` and
arbitrary-degree `H : E₂ → 𝔽₂` has cross-polar `𝔽₂` bilinear rank `≤ 2` with zero cuts. -/
theorem coset_dickson_cross_polar_rank_le_two
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁] [FiniteDimensional (ZMod 2) E₁] [Fintype E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] [FiniteDimensional (ZMod 2) E₂] [Fintype E₂]
    {F G : E₁ × E₂ → ZMod 2} {H : E₂ → ZMod 2}
    (hG : IsDegLe 2 G)
    (hF : ∀ x y, F (x, y) = G (x, y) + H y)
    (hwt : 4 * wtZ2 F ≤ Fintype.card (E₁ × E₂)) :
    ∃ (u : Fin 2 → E₁ → ZMod 2) (v : Fin 2 → E₂ → ZMod 2),
      ∀ x y, polarForm F (x, 0) (0, y) = ∑ r : Fin 2, u r x * v r y :=
  Proofs.coset_dickson_cross_polar_rank_le_two hG hF hwt

/-- Coupled `B`-anchored Coset Dickson theorem: on any subspace `V ≤ 𝔽₂^{2n²}` with any
`B`-anchored coupled split `p₁(A) = (A, 0)`, `p₂(B) = (Λ B, B)`, every quarter-weight function in
`Deg_≤2(V) + Pure_B(V)` has cross-polar separable rank `≤ 2` on `V_A × V_B` with zero cuts. -/
theorem coset_dickson_coupled_B {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : Module.finrank (ZMod 2) V_A + Module.finrank (ZMod 2) V_B = Module.finrank (ZMod 2) V)
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureBSubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A → ZMod 2) (v : Fin 2 → V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm f ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B :=
  Proofs.coset_dickson_coupled_B V V_A V_B Λ hsum hVA hVB hf_mem hwt

/-- Coupled `A`-anchored Coset Dickson theorem: symmetric counterpart for `Deg_≤2(V) + Pure_A(V)`
under any `A`-anchored coupled split `p₁(A) = (A, Λ' A)`, `p₂(B) = (0, B)`. -/
theorem coset_dickson_coupled_A {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : Module.finrank (ZMod 2) V_A' + Module.finrank (ZMod 2) V_B' = Module.finrank (ZMod 2) V)
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureASubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A' → ZMod 2) (v : Fin 2 → V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm f ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B :=
  Proofs.coset_dickson_coupled_A V V_A' V_B' Λ' hsum hVA' hVB' hf_mem hwt

/-- Any arbitrary-degree pure-`B` function on `V` has identically zero `B`-anchored coupled
cross-polar form for every coupling map `Λ`. -/
theorem pureB_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureB V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, 0) ∈ V) (hB : packMatPair n (Λ B₂, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, 0), hA⟩ ⟨packMatPair n (Λ B₂, B₂), hB⟩ = 0 :=
  Proofs.pureB_cross_polar_zero V Λ hf hA hB

/-- Any arbitrary-degree pure-`A` function on `V` has identically zero `A`-anchored coupled
cross-polar form for every coupling map `Λ'`. -/
theorem pureA_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureA V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, Λ' A₁) ∈ V) (hB : packMatPair n (0, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, Λ' A₁), hA⟩ ⟨packMatPair n (0, B₂), hB⟩ = 0 :=
  Proofs.pureA_cross_polar_zero V Λ' hf hA hB

/-- Any single `Aff(A, B) · Pure_B(B)` gate (arbitrary-degree `Pure_B`) has `B`-anchored coupled
cross-polar separable rank `≤ 1` with zero cuts for every coupling map `Λ`. -/
theorem aff_mul_pureB_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureB V v) :
    ∃ (G : V_A → ZMod 2) (H : V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ = G A * H B :=
  Proofs.aff_mul_pureB_cross_polar_rank_le_one V V_A V_B Λ hVA hVB hu hv

/-- Symmetric `A`-anchored single `Aff(A, B) · Pure_A(A)` gate cross-polar rank `≤ 1` bound. -/
theorem aff_mul_pureA_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureA V v) :
    ∃ (G : V_A' → ZMod 2) (H : V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ = G A * H B :=
  Proofs.aff_mul_pureA_cross_polar_rank_le_one V V_A' V_B' Λ' hVA' hVB' hu hv

/-! ### Section 2 — Front A: One-Sided Arbitrary-Degree Preprocessing, `d_mix`, & `≥ n²` Separation -/

/-- `B`-anchored Coset Dickson peeling for `IsDeg3OrPureBPrepOn`: cuts at most
`mixedCubicSpanDimOnB P V` dimensions so every wire's `B`-anchored coupled cross-polar form lies
in a single `3150 * m`-dimensional separable span. -/
theorem deg3_pureB_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnB P V = k →
      IsDeg3OrPureBPrepOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          Module.finrank (ZMod 2) W_A + Module.finrank (ZMod 2) W_B = Module.finrank (ZMod 2) W →
          (hWA : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W) →
          (hWB : ∀ B ∈ W_B, packMatPair n (Λ B, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A → ZMod 2) (H : Fin (3150 * m) → W_B → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) :=
  Proofs.deg3_pureB_coset_dickson_peeling P

/-- Symmetric `A`-anchored Coset Dickson peeling for `IsDeg3OrPureAPrepOn`. -/
theorem deg3_pureA_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnA P V = k →
      IsDeg3OrPureAPrepOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A' W_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          Module.finrank (ZMod 2) W_A' + Module.finrank (ZMod 2) W_B' = Module.finrank (ZMod 2) W →
          (hWA' : ∀ A ∈ W_A', packMatPair n (A, Λ' A) ∈ W) →
          (hWB' : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A' → ZMod 2) (H : Fin (3150 * m) → W_B' → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) :=
  Proofs.deg3_pureA_coset_dickson_peeling P

/-- One-sided arbitrary-degree `Pure_B` preprocessing + `Aff · Pure_B` + deg-`≤ 3` `MM_n` bound. -/
theorem track30_pureB_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureBPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track30_pureB_prep_mc_f2mm C hcomp hprep

/-- Symmetric one-sided arbitrary-degree `Pure_A` preprocessing + `Aff · Pure_A` + deg-`≤ 3` `MM_n` bound. -/
theorem track30_pureA_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureAPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track30_pureA_prep_mc_f2mm C hcomp hprep

/-- Sharpened arbitrary-depth degree-`≤ 3` `MM_n` bound via `d_mix ≤ cubicSpanDim`. -/
theorem track30_deg3_mc_f2mm_d_mix {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track30_deg3_mc_f2mm_d_mix C hcomp hdeg3

/-- Explicit `≥ n²` separation between `cubicSpanDim` and `d_mix`: for every `n ≥ 2`, there exists
a degree-`≤ 3` `MCCircuit` computing `f2MM n` with `n² ≤ cubicSpanDim` (collapsing
`n - Nat.sqrt cubicSpanDim` to `0`) while `d_mix = 0` and `f2MMTensorRank n ≤ 3150 * C.mcSize`. -/
theorem track30_pureB_separation_exceeds_nsq {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : MCCircuit (n * n + n * n) (n * n),
      C.computes (f2MM n) ∧
      IsDegLeProgram 3 C.program ∧
      n * n ≤ cubicSpanDim C.program ∧
      n - Nat.sqrt (cubicSpanDim C.program) = 0 ∧
      d_mix C.program = 0 ∧
      f2MMTensorRank n ≤ 3150 * C.mcSize :=
  ⟨Proofs.pureBSeparationCircuit n, Proofs.track30_pureB_separation_exceeds_nsq hn⟩

/-! ### Section 3 — Front A Exact Rim Walls (`30A`, `30B`, `30C`) -/

/-- Wall 30A (Part 1): coupling asymmetry on pure-`A` cubic `a₀(a₁ a₂ + a₂ a₃)` at `Λ = I` on
`𝔽₂^4 × 𝔽₂^4`: satisfies quarter-weight yet has coupled cross-polar separable rank `≥ 6`. -/
theorem wall30A_coupling_asymmetry_pureA :
    let fA : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => p.1 0 * (p.1 1 * p.1 2 + p.1 2 * p.1 3)
    4 * wtZ2 fA ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fA (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 6 ≤ R :=
  Proofs.wall30A_coupling_asymmetry_pureA

/-- Wall 30A (Part 2): coupling asymmetry on mixed `(2, 1)` cubic `(a₀ a₁ + a₂ a₃) b₀` at `Λ = I`
on `𝔽₂^4 × 𝔽₂^4`: satisfies quarter-weight yet has coupled cross-polar separable rank `≥ 4`. -/
theorem wall30A_coupling_asymmetry_quadA_linB :
    let fql : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 * p.1 1 + p.1 2 * p.1 3) * p.2 0
    4 * wtZ2 fql ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fql (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 4 ≤ R :=
  Proofs.wall30A_coupling_asymmetry_quadA_linB

/-- Wall 30B: quarter-weight `(a₀ + b₀) ∑_{i=1}^k a_i b_i` vanishes on 1 coupled hyperplane
`a₀ + b₀ = 0`, yet every single uncoupled `A`- or `B`-hyperplane leaves cross-polar rank `≥ k - 1`. -/
theorem wall30B_product_subspace_uncoupled_cut (k : ℕ) :
    let g_k : (Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 + p.2 0) * dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 g_k ≤ Fintype.card ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∀ a b, a 0 + b 0 = 0 → g_k (a, b) = 0) ∧
    (∀ (L_A : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → LinearMap.ker L_A → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ (a : LinearMap.ker L_A) (b : Fin (k + 1) → ZMod 2),
        polarForm g_k (a.1, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) ∧
    (∀ (L_B : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2) (H : Fin R → LinearMap.ker L_B → ZMod 2),
      (∀ (a : Fin (k + 1) → ZMod 2) (b : LinearMap.ker L_B),
        polarForm g_k (a, 0) (0, b.1) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) :=
  Proofs.wall30B_product_subspace_uncoupled_cut k

/-- Wall 30C: quarter-weight `b₀ ∑_{i=1}^k a_i b_i ∈ Span(Aff_A · Quad_B)` has exact cross-polar
separable rank `k` (`≤ k` and `≥ k`). -/
theorem wall30C_linear_span_trap_affA_quadB (k : ℕ) :
    let h_k : (Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => p.2 0 * dotProduct p.1 (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 h_k ≤ Fintype.card ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∃ (G : Fin k → (Fin k → ZMod 2) → ZMod 2) (H : Fin k → (Fin (k + 1) → ZMod 2) → ZMod 2),
      ∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin k, G r a * H r b) ∧
    (∀ {R : ℕ} (G : Fin R → (Fin k → ZMod 2) → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k ≤ R) :=
  Proofs.wall30C_linear_span_trap_affA_quadB k

/-! ### Section 4 — Front B1: Asymmetric `(h_A, h_B)`, Wall `30D`, Diagonal Compression (`5/4 n²` & `7/6 n²`), & `f2MatSq` -/

/-- Sharp asymmetric rectangular matrix-multiplication extraction over every field `K`. -/
theorem asymmetric_rect_extraction_sharp {K : Type*} [Field K] {n p k q w : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hk_pos : 1 ≤ k) (hk_le_w : k ≤ w) (hw_le_n : w ≤ n) (hp_le_n : p ≤ n) (hq_le_n : q ≤ n)
    (hA_codim : n * n - Module.finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - p + 1) * (n - w + 1))
    (hB_codim : n * n - Module.finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - q + 1) * (w - k + 1)) :
    ∃ (ΦA : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin p) (Fin n) K)
      (Q : Matrix (Fin n) (Fin q) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) :=
  Proofs.asymmetric_rect_extraction_sharp V hk_pos hk_le_w hw_le_n hp_le_n hq_le_n hA_codim hB_codim

/-- Sharp asymmetric square extraction over every field `K`: extracts `MM_c` whenever
`⌊h_A / D⌋ + ⌊h_B / D⌋ < D` (`D = n - c + 1`). -/
theorem asymmetric_square_extraction_sharp {K : Type*} [Field K] {n c : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hc_le : c ≤ n)
    (hfloor :
      (n * n - Module.finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) +
      (n * n - Module.finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) < n - c + 1) :
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) :=
  Proofs.asymmetric_square_extraction_sharp V hc_le hfloor

/-- Asymmetric `c = 1` extraction up to total codimension `h_A + h_B = n² + n - 2 > n²` (`n ≥ 3`). -/
theorem asymmetric_square_exceeds_nsq_at_c1 {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hA_lt : n * n - Module.finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n)
    (hB_lt : n * n - Module.finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n * n) :
    ∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin 1) (Fin n) K)
      (Q : Matrix (Fin n) (Fin 1) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) :=
  Proofs.asymmetric_square_exceeds_nsq_at_c1 hn V hA_lt hB_lt

/-- Wall 30D (Part 1 — balanced product annihilation): over every field `K` and every `r ≤ n`,
there exist `V_A, V_B ≤ Mat_n(K)` of exact codimensions `(n - r) n` and `r n` (total `n²`,
100% balanced at `n = 2 m, r = m`) satisfying `A * B = 0` identically. -/
theorem wall30D_balanced_product_annihilation (K : Type*) [Field K] {n r : ℕ} (hr : r ≤ n) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K)),
      n * n - Module.finrank K V_A = (n - r) * n ∧
      n * n - Module.finrank K V_B = r * n ∧
      (n * n + n * n) - Module.finrank K (V_A.prod V_B) = n * n ∧
      ∀ A ∈ V_A, ∀ B ∈ V_B, A * B = 0 :=
  Proofs.wall30D_balanced_product_annihilation K hr

/-- Direct block-orthogonal diagonal compression (`7/6 n²`, all fields `K`): extracts exact
`MM_{n / 2 - Nat.sqrt (3 * h₀ / 2)}` from the anticommutator on any `U ≤ Mat_n(K)` of codim `≤ h₀`
(strictly positive iff `3 * h₀ < 2 * (n / 2)^2`). -/
theorem coupled_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - Module.finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt (3 * h₀ / 2)
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) :=
  Proofs.coupled_diagonal_extraction_beyond_nsq U hcodim

/-- Sharp off-diagonal diagonal compression (`5/4 n²`, all fields `K`): extracts exact
`MM_{n / 2 - Nat.sqrt h₀}` from the anticommutator on any `U ≤ Mat_n(K)` of codim `≤ h₀`
(strictly positive iff `h₀ < (n / 2)^2`). -/
theorem offdiag_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - Module.finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt h₀
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) :=
  Proofs.offdiag_diagonal_extraction_beyond_nsq U hcodim

/-- Wall 30D (Part 2 — diagonal nilpotent annihilation): over every field `K` and every `n : ℕ`,
there exists `U_nil ≤ Mat_n(K)` of exact codimension `n² - (n / 2) * (n - n / 2)` satisfying
`A₁ * A₂ = 0` and `A₁ * A₂ + A₂ * A₁ = 0` identically. -/
theorem wall30D_diagonal_nilpotent_annihilation (K : Type*) [Field K] (n : ℕ) :
    ∃ U_nil : Submodule K (Matrix (Fin n) (Fin n) K),
      n * n - Module.finrank K U_nil = n * n - (n / 2) * (n - n / 2) ∧
      ∀ A₁ ∈ U_nil, ∀ A₂ ∈ U_nil, A₁ * A₂ = 0 ∧ A₁ * A₂ + A₂ * A₁ = 0 :=
  Proofs.wall30D_diagonal_nilpotent_annihilation K n

/-- Arbitrary-depth degree-`≤ 3` binary matrix squaring (`f2MatSq n`) tensor-rank extraction
(`5/4 n²` threshold: strictly positive iff `cubicSpanDim < (n / 2)^2`). -/
theorem track30_deg3_matsq_sharp_quarter_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize :=
  Proofs.track30_deg3_matsq_sharp_quarter_nsq C hcomp hdeg3

/-- Companion arbitrary-depth degree-`≤ 3` `f2MatSq n` bound via direct block-orthogonal compression
(`7/6 n²` threshold: strictly positive iff `3 * cubicSpanDim < 2 * (n / 2)^2`). -/
theorem track30_deg3_matsq_beyond_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (3 * cubicSpanDim C.program / 2)) ≤ 3150 * C.mcSize :=
  Proofs.track30_deg3_matsq_beyond_nsq C hcomp hdeg3

/-! ### Section 5 — Front B2: Tight Radical-Free Degree-4 Peeling (`d₂ + (r - 1) d₃`) & Wall `30E` -/

/-- Radical-free affine quadratic collapse (both Arf-0 and Arf-1): every radical-free quadratic of
symplectic half-rank `≤ r` becomes constant on an affine subspace `I + s` of codimension `≤ r`. -/
theorem radical_free_quad_affine_const_codim_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) (hrf : IsRadicalFree f) :
    ∃ (I : Submodule (ZMod 2) E) (s : E) (c : ZMod 2),
      Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) I ≤ r ∧ ∀ x ∈ I, f (x + s) = c :=
  Proofs.radical_free_quad_affine_const_codim_le hf hrf

/-- Affine restriction invariance of `HasTightSympHalfRankLe r` (`r ≥ 1`): on every affine subspace
`V + s₀`, `f` becomes constant on a sub-coset of relative codimension `≤ r`. -/
theorem tight_symp_half_rank_affine_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} (hr : 1 ≤ r) {f : E → ZMod 2}
    (hf : HasTightSympHalfRankLe r f) (V : Submodule (ZMod 2) E) (s₀ : E) :
    ∃ (K_V : Submodule (ZMod 2) V) (s_V : V) (c : ZMod 2),
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) K_V ≤ r ∧
      ∀ x ∈ K_V, f (x.1 + (s_V.1 + s₀)) = c :=
  Proofs.tight_symp_half_rank_affine_collapse hr hf V s₀

/-- Tight radical-free rank-`r` degree-4 / higher-degree peeling (`r ≥ 1`): unconditional
`MM_{n - Nat.sqrt (d₂ + (r - 1) * d₃)}` tensor-rank extraction bound. -/
theorem track30_tight_rank_bounded_deg4_beyond_track23 {n r : ℕ} (hr_pos : 1 ≤ r)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsTightRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤
      3150 * C.mcSize :=
  Proofs.track30_tight_rank_bounded_deg4_beyond_track23 hr_pos C hcomp hr

/-- Zero-`d₃`-penalty specialization (`r = 1`) for radical-free rank-2 quadratic factors above
degree `3`. -/
theorem track30_rank2_quad_factor_deg4_zero_d3_penalty {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr1 : IsTightRankBoundedAbove3 1 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize :=
  Proofs.track30_rank2_quad_factor_deg4_zero_d3_penalty C hcomp hr1

/-- Wall 30E (degree-4 quarter-weight dichotomy wall): for every `k : ℕ`, `deg4WallFn k` has
degree `≤ 4`, strictly sub-quarter weight, resists dropping to degree `≤ 3` on every affine
subspace of codimension `< k`, and has two-argument `polarForm` separable rank `≥ k²`. -/
theorem wall30E_deg4_quarter_weight_dichotomy (k : ℕ) :
    let E := ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    IsDegLe 4 (deg4WallFn k) ∧
    4 * wtZ2 (deg4WallFn k) < Fintype.card E ∧
    (∀ (W : Submodule (ZMod 2) E) (s : E),
      4 * k - Module.finrank (ZMod 2) W < k →
      ¬ IsDegLe 3 (fun z : W => deg4WallFn k (z.1 + s))) ∧
    (∀ {R : ℕ} (G H : Fin R → E → ZMod 2),
      (∀ x y : E, polarForm (deg4WallFn k) x y = ∑ r : Fin R, G r x * H r y) →
      k * k ≤ R) :=
  Proofs.wall30E_deg4_quarter_weight_dichotomy k

end MMBeyondNSq
