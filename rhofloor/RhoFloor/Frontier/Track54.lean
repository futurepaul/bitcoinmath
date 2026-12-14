module

public import RhoFloor.Frontier.Track54TopDownShapeGlue
public import RhoFloor.Frontier.Track54WireKernelAndAnnihilator
public import RhoFloor.Frontier.Track54DehnRetractionAndBS12
public import RhoFloor.Frontier.Track54BorderPerm3AndKoszulMM2

/-! Track 54. The statements retained in the master conjunction are independent of one another. -/
public section
namespace RhoFloor.Frontier.Track54
open RhoFloor.NaturalProofs RhoFloor.ComplexityBridge Module MvPolynomial Matrix
open scoped Classical

theorem track54_master_capstone :
    (∀ {n s : ℕ} {α : Type*} [Preorder α] (O : StratifiedCircuitObstruction n α)
      (f : BFun n), (¬ O.phiTgt f ≤ O.step^[s] O.baseBound) →
      ∀ C : MCCircuit n 1, C.computes1 f → s < C.mcSize) ∧
    (∀ {α : Type*} [Preorder α] (f : ∀ n, TruthTable n) (O : ∀ n, StratifiedCircuitObstruction n α),
      (∀ c d : ℕ, ∃ n, ¬ (O n).phiTgt (liftBool (f n)) ≤ (O n).step^[c*n^d+c] (O n).baseBound) →
      ¬ HasPolySizeCircuits id f) ∧
    (∀ {n} (f : BFun n) (s : ℕ),
      (flagClosure n).phiTgt f ≤ (flagClosure n).step^[s] (flagClosure n).baseBound ↔
      ∃ C : MCCircuit n 1, C.computes1 f ∧ C.mcSize ≤ s) ∧
    (¬ (flagClosure 2).phiTgt (fun x => x 0 * x 1) ≤ (flagClosure 2).baseBound) ∧
    (∀ d, (diamond d).1.totalDegree = 2^d ∧ (3 ≤ d → 2*d < 2^d)) ∧
    (∀ {n} (_ : 1 ≤ n) (f : BFun n), Fintype.card (Vec (n-1)) = 2^(n-1) ∧
      ∃ e : F × Vec (n-1) ≃ Vec n, ∃ v : Vec n, v ≠ 0 ∧ ∀ y,
        (∀ t, e (t,y) = e (0,y) + t • v) ∧ ∃ a b : F, ∀ t, f (e (t,y)) = a + b*t) ∧
    (∀ {n m} (φ : Space n → ℕ), (∀ W z, φ (extend W z) ≤ φ W + 1) →
      ∀ f : Fin m → BFun n, ∃ W, affineSubspace n ≤ W ∧ (∀ i, f i ∈ W) ∧
        φ W ≤ φ (affineSubspace n) + m) ∧
    (∀ {n} (φ : Space n → ℕ), (∀ W z, φ (extend W z) ≤ φ W + 1) →
      ∀ f : BFun n, ∃ W, affineSubspace n ≤ W ∧ f ∈ W ∧ φ W ≤ φ (affineSubspace n) + 1) ∧
    (∀ {n s} {R : Type*} [CommRing R] (C : GateSeq R n s),
      Ideal.map (sigmaC C) (gateIdeal C) =
        Ideal.span (Set.range fun j : Fin s => (X (Sum.inr j) : Poly R n s))) ∧
    (∀ {n s} {R : Type*} [CommRing R] (C : GateSeq R n s),
      Nonempty ((Poly R n s ⧸ gateIdeal C) ≃+* MvPolynomial (Fin n) R)) ∧
    (∀ {n} (C : MCCircuit n n) (e : Vec n ≃ Vec n), (∀ x, C.eval x = e x) → ∀ y,
      (∃! w, quadLift C y w) ∧ ∀ w, quadLift C y w → w = C.program.allWires (e.symm y)) ∧
    (∀ {n} (C : MCCircuit n n) (e : Vec n ≃ Vec n), (∀ x, C.eval x = e x) → ∀ y w,
      quadLift C y w → ∀ i : Fin n, w (Fin.castAdd C.mcSize i) = e.symm y i) ∧
    (∀ y : GF32, (∃! x : GF32, x^3 = y) ∧ (y^21)^3 = y ∧
      ∀ x t : GF32, (x+t)^3 - x^3 - t^3 = x^2*t + x*t^2) ∧
    (∀ {n s} {W V : Space n}, 1 ∈ W → QuadraticFlag W s V →
      3*s ≤ finrank F (LinearMap.ker (wireMulModW V))) ∧
    (∀ {n m} (C : MCCircuit n m), Nonredundant C.program → 3*C.mcSize ≤
      finrank F (LinearMap.ker (wireMulModW (wireSpace C.program)))) ∧
    (∀ {n} (G : ℕ → Mask n) (s : ℕ), (∀ i < s, (G i).card = 2) →
      (∀ i < s, ∀ j < i, Disjoint (G j) (G i)) → nullity (monSpace (stages G s)) = 3*s) ∧
    (∀ {n} (G : ℕ → Mask n) (s : ℕ), (∀ i < s, (G i).card = i+2) →
      (∀ i < s, ∀ j < i, G j ⊆ G i) → nullity (monSpace (stages G s)) = s*(s+2)) ∧
    (let W := monSpace b3Masks
     let V := extend W f1
     finrank F V = (6+1)+5 ∧ 21 ≤ nullity V ∧ 3*5 < 21 ∧ f1 ∉ W*W) ∧
    (∀ {N D} (P : BoolPoly N D), (∃ x, evalPoly P x = true) →
      2^N ≤ 2^D * weight (evalPoly P)) ∧
    (∀ {n s D} (P : BoolPoly (2^n) D), (∃ x, evalPoly P x = true) →
      (∀ f : TruthTable n, ComputableInSize s f → evalPoly P (packTruthTable f) = false) →
      IsNaturalProperty (fun f => evalPoly P (packTruthTable f) = true)
        1 (2^D) (polyEvalCircuitSize (2^n) D) s) ∧
    (∀ f : Byte3, P3_anf f = false ↔ B2Size3Le2 f) ∧
    (Finset.univ.filter fun f => P3_anf f = true).card = 104 ∧
    (∀ {X : Type*} {s} (W : Definitions X s) (R : Set (FreeGroup X)) (w : FreeGroup X)
      (P : List (Cell (FreeGroup (X ⊕ Fin s)))),
      (∀ a ∈ P, a.2.1 ∈ (old X s '' R) ∪ extRelators W) →
      (P.map cellWord).prod = old X s w →
      ∃ Q : List (Cell (FreeGroup X)), Q.length = (P.filter fun a => a.2.1 ∈ old X s '' R).length ∧
        (∀ a ∈ Q, a.2.1 ∈ R) ∧ (Q.map cellWord).prod = w) ∧
    (∀ {N S δ} (fill : Triples N → Finset (Fin S)) (κ : ℚ),
      0 ≤ κ → (∀ v, δ ≤ (fill v).card) → (∀ t, (usage fill t : ℚ) ≤ κ * N^2) →
      (N : ℚ) * δ ≤ κ * S) ∧
    (∀ {A : Type*} [AddCommGroup A] (L : ℕ) (H V D : ℕ → ℕ → A),
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        ((H i j + V (i+1) j - D i j) + (D i j - H i (j+1) - V i j))) = gridBoundary L H V) ∧
    (∀ {A : Type*} [AddCommGroup A] (L : ℕ) (H V : ℕ → ℕ → A)
      (e : Fin (4*L) ≃ (Fin 4 × Fin L)) (r : Fin (4*L) → A) (next : Equiv.Perm (Fin (4*L))),
      ∑ i, (gridEdges L H V (e i) + (r i - r (next i))) = gridBoundary L H V) ∧
    (∀ L : ℕ, 2 < L →
      (∀ t : ℕ, ∀ a : Fin t → ℤ, (∀ i, a i ≤ 1) →
        (∑ i, a i) = gridBoundary L (fun _ _ => (0 : ℤ)) (fun i _ => 2*i) → 2*L^2 ≤ t) ∧
      Fintype.card (Fin L × Fin L × Bool) = 2*L^2 ∧
      Fintype.card (Fin (4*L)) = 4*L ∧ 4*L < 2*L^2 ∧
      ∀ E r : ℕ → ℤ, r (4*L) = r 0 →
        ∑ i ∈ Finset.range (4*L), (E i + (r i - r (i+1))) = ∑ i ∈ Finset.range (4*L), E i) ∧
    (∀ {P}, BS12DagProof P → ∀ e ∈ P, affQ e.1 = affQ e.2) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ P, BS12DagProof ((commWord (tower n),1)::P) ∧
      P.length + 1 = (if n = 1 then 2 else 3*n-1)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : MvPolynomial ι ℚ), f ≠ 0 →
      ∀ {d : ℕ}, 0 < d → f.IsHomogeneous d →
      finrank ℚ (stabilizer (jacAction f) f) = finrank ℚ (LinearMap.ker (jacAction f)) + 1) ∧
    symDims (signedCubic (-1)) = (17,16) ∧
    symDims (signedCubic 1) = (5,4) ∧
    symDims fermatCubic = (1,0) ∧
    (∀ {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (H : Matrix ι ι K)
      (g x : ι → K) (d k : ℕ) (ℓ : K), ℓ ≠ 0 → (d:K)-1 ≠ 0 → H.IsSymm →
      H *ᵥ x = ((d:K)-1) • g → x ⬝ᵥ g = 0 →
      (ℓ^k • bordered H ((k:K)/ℓ) g).rank = H.rank ∧ H.rank ≤ Fintype.card ι) ∧
    (∀ {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {s}
      (A : Matrix (Fin s) (Fin s) K) (B : ι → Matrix (Fin s) (Fin s) K) (x : ι → K),
      eval x (pencil A B).det = 0 → (hessian (pencil A B).det x).rank ≤ 2*s) ∧
    (∀ {R : Type*} [CommRing R], eval (fun i => (tiny i : R)) (perm3 R) = 0) ∧
    (∀ (R : Type*) [CommRing R], (hessPerm3 (fun i => (tiny i : R))).det = 128) ∧
    (∀ {K : Type*} [Field K], ringChar K ≠ 2 →
      (hessPerm3 (fun i => (tiny i : K))).rank = 9) ∧
    (∀ {K : Type*} [Field K], ringChar K ≠ 2 → 5 ≤ borderDetComplexity (perm3 K)) ∧
    (∀ (K : Type*) [Field K], borderDetComplexity (perm3 K) ≤ 7) ∧
    (minor16 (T_MM2 ℤ)).det = 1 ∧
    (K1 (T_MM2 ℚ)).rank = 16 ∧
    (∀ {K : Type*} [Field K] (a b c : Four → K), (K1 (rankOne a b c)).rank ≤ 3) ∧
    6 ≤ borderTensorRank (T_MM2 ℚ) ∧
    (∀ T, borderTensorRank T ≤ 64) :=
  ⟨@stratified_obstruction_mc_lb, @stratified_obstruction_superpoly_not_ppoly,
    @stratified_obstruction_universal_exact, flagClosure_separates_and, diamond_formula_ceiling,
    @universal_affine_partition_le_two_pow_pred, @vector_space_functor_cap, @vector_space_single_cap,
    @gateIdeal_triangular_automorphism_eq_vars, fun C => ⟨gateIdeal_quotient_equiv C⟩,
    @quadLift_collapse_of_bijection, @quadLift_reads_inverse, gf32_inverse_quadLift,
    @wire_algebra_mul_kernel_ge_three_mul_s, @wire_kernel_mcCircuit, @wire_kernel_disjoint_exact,
    @wire_kernel_chain_exact, wire_kernel_b3_inflation_counterexample, @reed_muller_min_weight,
    @annihilator_of_circuit_range_is_natural_proof, exact_deg3_hypersurface_b2_size_le_2_n3,
    P3_exact_weight, @freeGroup_ext_retraction_preserves_relator_area, @superlinear_dehn_2d_congestion_lb,
    @grid_triangles_fill, @grid_cone_fill, free_cone_grid_collapse, @bs12_sound_affQ,
    bs12_commutator_linear_dag_proof, @lie_stabilizer_dim_eq_jacobian_betti_add_one,
    det3_stabilizer_17_16, perm3_stabilizer_5_4, generic_cubic_witness_1_0,
    @euler_padding_hessian_rank_invariant, @det_s_singular_hessian_rank_le_two_mul_s,
    @perm3_tiny_zero, perm3_tiny_witness_hessian_det_eq_128, @perm3_hessian_full_rank_9,
    @borderDetComplexity_perm3_ge_five, borderDetComplexity_perm3_le_seven, mm2_minor_integer,
    koszul_flattening_K1_mm2_rank_16, @koszul_flattening_K1_rank1_le_3,
    borderTensorRank_mm2_ge_six, borderTensorRank_le_sixty_four⟩

end RhoFloor.Frontier.Track54
