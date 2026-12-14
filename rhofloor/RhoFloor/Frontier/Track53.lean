module

public import RhoFloor.Frontier.Track53BorderPartRank
public import RhoFloor.Frontier.Track53HypercubeGersten
public import RhoFloor.Frontier.Track53Deg3AndAvoidWalls

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track53
open Module Submodule Polynomial Track23 Track30 Track35 Track36 Track39 Track42 Track47
open RhoFloor.BitTensorGauge RhoFloor.Cat0TrivalentTransfers
local notation "F" => ZMod 2

/-- Algebraic separation, cubical transport, and Boolean degree bounds. -/
theorem track53_master_capstone :
    (∀ {K : Type} [Field K] {n : ℕ} (V : Submodule (FractionRing K[X]) (Fin n → (FractionRing K[X]))),
      finrank (FractionRing K[X]) V ≤ finrank K (evalSpace V)) ∧
    (∀ {K : Type} [Field K] {n : ℕ} {t : ℕ} (w : Fin t → Fin n → K[X])
      (_ : LinearIndependent (FractionRing K[X]) (fun i => (algebraMap K[X] (FractionRing K[X])) ∘ w i)),
      t ≤ finrank K (evalSpace (span (FractionRing K[X]) (Set.range fun i => (algebraMap K[X] (FractionRing K[X])) ∘ w i)))) ∧
    (∀ {k d : ℕ} (K : Type) [Field K] (T : (Fin k → Fin d) → K) (r : ℕ),
      HasBorderSliceRank K T r ↔ HasSliceRankLe K T r) ∧
    (∀ {k d : ℕ} (Z G : (Fin k → Fin d) → ℤ) (r : ℕ)
      (_ : HasBorderSliceRank ℚ (fun a => ((Z a + 2 * G a : ℤ) : ℚ)) r),
      Track47.sliceRank (d := fun _ : Fin k => d) (liftTensor (ZMod 2) Z) ≤ r) ∧
    (∀ {k d : ℕ} (K : Type) [Field K] (T : (Fin k → Fin d) → K) (r : ℕ),
      SliceDecomposition K T r ↔ HasSliceRankLe K T r) ∧
    (∀ {k d : ℕ} (K : Type) [Field K] (T : (Fin k → Fin d) → K) (r : ℕ),
      PolynomialSliceDegeneration K T r ↔ HasBorderSliceRank K T r) ∧
    (∀ (K : Type) [Field K] (m : ℕ) (_ : 7 ≤ m),
      HasPartRank K (T_m K m) 4 ∧ ¬ HasPartRank K (T_m K m) 3) ∧
    (∀ (K : Type) [Field K] (m : ℕ) (_ : 7 ≤ m),
      HasBorderPartRank K (T_m K m) 3 ∧ ¬ HasBorderPartRank K (T_m K m) 2 ∧
      HasPartRank ℚ (fun i j k l => (Z_m m i j k l : ℚ)) 3 ∧
      ¬ HasPartRank ℚ (fun i j k l => (Z_m m i j k l : ℚ)) 2 ∧
      (∀ i j k l, (Z_m m i j k l : ZMod 2) = T_m (ZMod 2) m i j k l) ∧
      HasSliceRankLe K (entries (T_m K m)) 4) ∧
    (∀ {m : ℕ} {K : Type} [Field K] (A : Four m K) (s : ℕ)
      (_ : HasSliceRankLe K (entries A) s), HasPartRank K A s) ∧
    (∀ (K : Type) [Field K] (m : ℕ) (_ : 7 ≤ m),
      HasSliceRankLe K (entries (T_m K m)) 4 ∧ ¬ HasSliceRankLe K (entries (T_m K m)) 3) ∧
    (∀ {d k : ℕ} (v : Fin (k+2) → Vertex d) (σ : Cell d),
      cubicalBoundary d (hypercubeFillK d (k+1) v) σ =
        ∑ i, hypercubeFillK d k (skip v i) σ) ∧
    (∀ {d k : ℕ} (v : Fin (k+1) → Vertex d) (σ : Cell d)
      (_ : hypercubeFillK d k v σ ≠ 0), cellDim d σ = k) ∧
    (∀ {d : ℕ} (v : Fin 1 → Vertex d) (σ : Cell d),
      hypercubeFillK d 0 v σ = if σ = (fun j => some (v 0 j)) then 1 else 0) ∧
    (∀ {d k : ℕ} (σ : Cell d) (_ : cellDim d σ = k),
      cubeUsage d k σ = (2 ^ d) ^ k) ∧
    (∀ (d k : ℕ) (_ : 1 ≤ k) (_ : k ≤ d)
      (A : (Fin (k+1) → Vertex d) → ℝ) (w : {σ : Cell d // cellDim d σ = k} → ℝ)
      (H : ℝ) (_ : ∀ v : Fin k → Vertex d, H ≤ ∑ x : Vertex d, A (Fin.cons x v))
      (_ : ∀ v, A v ≤ ∑ σ, ((hypercubeFillK d k v σ.val).val : ℝ) * w σ),
      (∃ σ : Cell d, cellDim d σ = k) ∧
      (∀ σ : Cell d, cellDim d σ = k → (cubeUsage d k σ : ℝ) / ((2:ℝ)^d)^k = 1) ∧
      H ≤ ∑ σ, w σ) ∧
    (∀ {V X : Type} [PseudoMetricSpace X]
      {M S k : ℕ} (_ : 0 < k) (_ : 0 < M)
      (E : Fin S → V × V) (rep : Fin M → V) (q : V → X)
      (walk : Track49.Routing M S) (_ : ∀ i j, IsWalk E (rep i) (rep j) (walk i j))
      (U H : ℝ) (_ : ∀ e, (edgeUsage walk e : ℝ) ≤ U)
      (_ : ∀ o : X, H ≤ (k:ℝ) * ∑ j, dist o (q (rep j))),
      H ≤ ((k:ℝ) * U / M) * ∑ e, dist (q (E e).1) (q (E e).2)) ∧
    (∀ {V X : Type} [PseudoMetricSpace X]
      {N M S k : ℕ} (_ : 0 < k) (_ : 0 < M) (_ : 0 < S) (_ : k*M = N)
      (E : Fin S → V × V) (rep : Fin M → V) (q : V → X)
      (walk : Track49.Routing M S) (_ : ∀ i j, IsWalk E (rep i) (rep j) (walk i j))
      (D H : ℝ) (_ : ∀ e, (edgeUsage walk e : ℝ) * S ≤ (M:ℝ)^2 * D)
      (_ : ∀ o : X, H ≤ (k:ℝ) * ∑ j, dist o (q (rep j))),
      H ≤ ((N:ℝ) * D / S) * ∑ e, dist (q (E e).1) (q (E e).2)) ∧
    (LadderCert 1 16 ∧ LadderCert 2 8 ∧ LadderCert 4 4 ∧
      CubeCert 1 4 ∧ CubeCert 2 3 ∧ CubeCert 4 2) ∧
    (∀ (x y z : ℤ),
      integral beta (x,y,z) (relator 0) = -1 ∧
      integral beta (x,y,z) (relator 1) = -1 ∧
      integral beta (x,y,z) (relator 2) = 0 ∧
      ∀ a, pathEnd (x,y,z) (relator a) = (x,y,z)) ∧
    (∀ (r : ℕ),
      ((loopWord r).map (fun t => t.2.2)).sum = 10*r ∧
      pathEnd (0,0,0) (loopWord r) = (0,0,0) ∧
      integral beta (0,0,0) (loopWord r) = (r:ℤ)^3) ∧
    (∀ (r : ℕ) (c : Face →₀ ℤ) (_ : Fills c r),
      r^3 ≤ L1Area c) ∧
    (∀ {E : Type} [AddCommGroup E] [Module F E] [Fintype E] {f : E → F} (hf : IsDegLe 3 f)
      (_ : 4 * wtZ2 f ≤ Fintype.card E), Track44.sliceRank (topFormOn 3 f hf) ≤ 2) ∧
    (∀ {n : ℕ} {u v : (Fin n → F) → F}
      (hu : IsDegLe 3 u) (hv : IsDegLe 3 v) (hp : IsDegLe 3 (u*v)),
      ∃ a b : F, Track44.sliceRank (topFormOn 3 (u*v) hp + a • topFormOn 3 u hu +
        b • topFormOn 3 v hv) ≤ 2) ∧
    (∀ {n r : ℕ} (C : MCCircuit n r)
      (_ : 1 ≤ r) (_ : IsDeg3Program C.program) (f : (Fin n → F) → Fin r → F)
      (_ : circuitOutput C = f) (S : ℕ) (_ : 1 ≤ S)
      (_ : ∀ (c : Fin r → F), c ≠ 0 → ∀ h : IsDegLe 3 (combine f c),
        S ≤ Track44.sliceRank (topFormOn 3 (combine f c) h)),
      r + (S+1)/2 - 1 ≤ C.mcSize ∧ r + S - 1 ≤ C.mcSize) ∧
    (∀ (m : ℕ) (_ : 1 ≤ m)
      (e : (Fin (9*m) → F) ≃ₗ[F] Row m × Row m × Row m)
      (b : GaloisField 2 m ≃ₗ[F] (Fin m → F)) (C : MCCircuit (9*m) m)
      (_ : circuitOutput C = detOutput e b),
      (5*m+1)/2 - 1 ≤ C.mcSize ∧ 4*m - 1 ≤ C.mcSize) ∧
    (∀ {N r s : ℕ} (_ : r < N) (P : Square N → F) (_ : P ≠ 0)
      (_ : ∀ M, RigidityImage N r s M → P M = 0), r+s+1 ≤ f2Degree P) ∧
    (∀ {N : ℕ} (_ : 0 < N) (P : Square N → F) (_ : P ≠ 0)
      (_ : ∀ M, RigidityImage N (N/4) (N*N/16) M → P M = 0),
      N*N/16 + N/4 + 1 ≤ f2Degree P) ∧
    (∀ (k : ℕ), (sylvester k).rank = k) ∧
    (HasAI gatePredicate 2) ∧
    (HasAI goldreich4 2) ∧
    (HasAI maj5 3) ∧
    (∀ (k t : ℕ),
      ((k:ℚ) - t/2 < (k:ℚ) - 1 ↔ 3 ≤ t) ∧ HasAI gatePredicate 2 ∧
        HasAI goldreich4 2 ∧ HasAI maj5 3) ∧
    (∀ {ι : Type} (P : MvPolynomial ι F),
      P^2 - P ∈ booleanIdeal ι) ∧
    (∀ {ι : Type} (P : MvPolynomial ι F),
      (∀ x : ι → F, MvPolynomial.eval x (P^2) = MvPolynomial.eval x P) ∧
      (∀ i, MvPolynomial.pderiv i (P^2) = 0)) ∧
    ((∀ a b c d : F, a*b = 0 → c*d = 0 →
        let y := mod3Adder a b c d
        y.1*y.2 = 0 ∧ (y.1.val + 2*y.2.val)%3 = (a.val + 2*b.val + c.val + 2*d.val)%3) ∧
      (∀ i, IsDegLe 2 (adderComponent i) ∧ ¬ IsDegLe 1 (adderComponent i))) :=
  ⟨@dvr_poly_subspace_eval0_dim,
   @dvr_independent_rows,
   @borderSliceRank_eq_sliceRank,
   @mod2_borderSliceRank_rigidity,
   @slice_decomposition_iff,
   @polynomial_slice_iff_border,
   @plucker_sep_tensor_partRank_eq_4,
   @plucker_sep_tensor_border_partRank_eq_3,
   @part_le_slice,
   @plucker_slice_exact,
   @hypercubeFillK_boundary_eq_alt,
   @hypercubeFillK_support,
   @hypercubeFillK_vertex,
   @hypercubeFillK_exact_usage_pow,
   @hypercube_k_skeleton_congestion_eq_one,
   @superleg_usage_ceiling,
   @superleg_block_cancellation_ceiling,
   @superleg_exact_certificates,
   @heisenberg_coboundary,
   @heisenberg_loop,
   @heisenberg_gersten_cochain_cubic_area,
   @quarter_weight_sliceRank_le_two,
   @rm3_product_coset_sliceRank_le_two,
   @isDeg3Program_arbitrary_depth_sliceRank_prefix_lb,
   @galois_det3,
   @avoid_isRigidityGen_min_deg_ge,
   @valiant_min_degree,
   @sylvester_hadamard_f2_rank_eq_log,
   @gate_ai_two,
   @goldreich_ai_two,
   @maj5_ai_three,
   @ai_ge_three_submodular_threshold,
   @frobenius_mod_boolean,
   @frobenius_sq_formal_grad_zero,
   @mod3_adder_3and_deg2⟩

end RhoFloor.Frontier.Track53
