module

public import RhoFloor.Frontier.Track55DegDAnalyticRank
public import RhoFloor.Frontier.Track55CommutatorKoszulAndAbsF
public import RhoFloor.Frontier.Track55GCTMultiplicityGaps

/-! Track 55. The conjunction keeps the individual parameter scopes. -/
public section
namespace RhoFloor.Frontier.Track55
open GCT Matrix Finset
open scoped BigOperators Classical Kronecker

theorem track55_master_capstone :
    (∀ (n k : ℕ) (f : V n → ℚ), gowersG n k f ^ 2 ≤ gowersG n (k + 1) f) ∧
    (∀ {X : Type} [AddCommGroup X] {d : ℕ} [Fintype X] {h : X → F}, Deg d h → gowers d (sign ∘ h) =
      tensorBias (phiD d h)) ∧
    (∀ {X : Type} [AddCommGroup X] {d : ℕ} [Fintype X] {u v : X → F}, 1 ≤ d → Deg d u → Deg d v → Deg d
      (u * v) → ∃ a b : F, (1 / 2 : ℚ) ^ 2 ^ d ≤ tensorBias (phiD d (u * v) + a • phiD d u + b •
      phiD d v)) ∧
    (∀ {X : Type} [AddCommGroup X] [Fintype X] (f g : X → F), (∀ (x y : X), f (x + y) = f x + f y) → (∀
      (x y : X), g (x + y) = g x + g y) → 0 ≤ 𝔼 x, sign (f x + g x)) ∧
    (∀ {X : Type} [AddCommGroup X] {k : ℕ} [Fintype X] {I : Type} (s : Finset I) (T : I → Ten X (k + 1)),
      (∀ (i : I), Multi (k + 1) (T i)) → ∏ i ∈ s, tensorBias (T i) ≤ tensorBias (∑ i ∈ s, T i)) ∧
    (∀ {k n : ℕ} {T : Ten (V n) (k + 2)}, Multi (k + 2) T → (1 / 2 : ℚ) ^ n ≤ tensorBias T) ∧
    (∀ {X : Type} [AddCommGroup X] {d r : ℕ} [Fintype X] {A : ℕ} {C : Circuit X}, 2 ≤ d → 1 ≤ r → 1 ≤ A →
      IsDegDProgram d C → ∀ (f : Fin r → X → F), (∀ (i : Fin r), f i ∈ C.wires) → (∀ (c : V r), c ≠
      0 → tensorBias (phiD d (combine f c)) ≤ (1 / 2 : ℚ) ^ A) → r + (A + 2 ^ d - 1) / 2 ^ d - 1 ≤
      C.mcSize) ∧
    (∀ {d : ℕ} (y : Args (V d) d) (x : V d), derivs d (monomial d) y x = (of y).det) ∧
    (∀ (k : ℕ), tensorBias (phiD (k + 1) (monomial (k + 1))) = 1 - ∏ i : Fin k, (1 - (1/2 : ℚ)^(i.val +
      2))) ∧
    (∀ (k : ℕ), tensorBias (phiD (k + 1) (monomial (k + 1))) ≤ 1 / 2 - (1 / 2 : ℚ) ^ (k + 1) ∧ 1 / 2 - (1
      / 2 : ℚ) ^ (k + 1) < 1 / 2) ∧
    (∀ {X : Type} [AddCommGroup X] {d : ℕ} [Fintype X] {Y : Type} [AddCommGroup Y] [Fintype Y] (e : Y →+
      X) {T : Ten X d}, Multi d T → tensorBias T ≤ tensorBias (fun y : Args Y d => T (e ∘ y))) ∧
    (∀ {X : Type} [AddCommGroup X] {k : ℕ} [Fintype X] (p : Fin k → X → F) (d : ℕ), tensorBias (phiD d
      (blocks p)) = ∏ i, tensorBias (phiD d (p i))) ∧
    (∀ {X : Type} [AddCommGroup X] {k d r : ℕ} [Fintype X] {A : ℕ} {C : Circuit (Fin k → X)}, 2 ≤ d → 1 ≤
      r → 1 ≤ A → IsDegDProgram d C → ∀ (G : Fin r → Fin k → X → F), (∀ (i : Fin r), liftCode G i ∈
      C.wires) → (∀ (c : V r) (i : Fin k), Deg d (combine (fun j => G j i) c)) → (∀ (c : V r), c ≠ 0
      → ∃ S : Finset (Fin k), A ≤ #S ∧ ∀ i ∈ S, ∃ e : V d →+ X, combine (fun j => G j i) c ∘ e =
      monomial d) → r + (A + 2 ^ d - 1) / 2 ^ d - 1 ≤ C.mcSize) ∧
    (∀ {k d : ℕ} {C : Circuit (Fin k → V d)}, 2 ≤ d → 1 ≤ k → IsDegDProgram d C → (blocks fun _ =>
      monomial d) ∈ C.wires → (k + 2 ^ d - 1) / 2 ^ d ≤ C.mcSize) ∧
    (∀ {k d s : ℕ}, 2 ≤ d → 2 ^ d < k → k * d ≤ s → ∃ a : Fin (k*d*s) ↪ (Fin d → Fin s), ∀ (C : Circuit
      (Fin k → Fin d → V s)), IsDegDProgram d C → (∀ (j : Fin (k * d * s)), repeated k a j ∈
      C.wires) → k * d * s < C.mcSize) ∧
    (∀ {r l a : ℕ}, r + 2 * a < l * a → ∃ G : Fin r → Packet (2*a) l, ∀ (c : V r), c ≠ 0 → a ≤ #{i | mix G c i ≠ 0}) ∧
    (∀ {d a s : ℕ}, 2 ≤ d → 4 * d ≤ s → 2 ^ d < a → ∃ (p : Fin (4*d*s) ↪ (Fin d → Fin s))
      (G : Fin (2*a*d*s) → Packet (2*a) (4*d*s)), (∀ c ≠ 0, a ≤ #{i | mix G c i ≠ 0}) ∧
      (∀ c i, Deg d (combine (fun j => coded p G j i) c)) ∧ ∀ (C : Circuit (Fin (2 * a) → Fin d → V s)),
      IsDegDProgram d C → (∀ j, liftCode (coded p G) j ∈ C.wires) → 2 * a * d * s + (a + 2 ^ d - 1) / 2 ^ d - 1 ≤ C.mcSize ∧ 2 * a * d * s < C.mcSize) ∧
    (∀ (n : ℕ), phi4e4 n = mobius n) ∧
    (∀ (n : ℕ), HasPartRank (phi4e4 n) 7) ∧
    (∀ {k : ℕ}, 1 ≤ k → Deg 2 (qLeft k) ∧ Deg 2 (qRight k) ∧ Deg 4 (qLeft k * qRight k) ∧ k ≤ sliceRank
      (phiD 4 (qLeft k * qRight k)) ∧ partRank (phiD 4 (qLeft k * qRight k)) = 1) ∧
    (∀ {n e r : ℕ} {R : Type} [CommRing R] (A B C : Form n e) (u v w : Rows n r R), hwvEval A B C
      (sumTensor u v w) = ∑ z : Fin e → Fin r, bracket A (u ∘ z) * bracket B (v ∘ z) * bracket C (w
      ∘ z)) ∧
    (∀ {n e r : ℕ} {R : Type} [CommRing R] {A B C : Form n e} {g h k : Mat n R} {a b c : R}, covariant A
      g a → covariant B h b → covariant C k c → ∀ (u v w : Rows n r R), hwvEval A B C (sumTensor
      (transform g ∘ u) (transform h ∘ v) (transform k ∘ w)) = a * b * c * hwvEval A B C (sumTensor
      u v w)) ∧
    (∀ {n e : ℕ} {R : Type} [CommRing R] {L : Form n e} {g : Mat n R} {c : R}, covariant L g c → ∀ (p :
      Equiv.Perm (Fin e)), covariant (permForm L p) g c) ∧
    (∀ {R : Type} [CommRing R] {g : Mat 3 R}, lower g → covariant A5 g (det g * g 0 0 ^ 2) ∧ covariant C5
      g (det g * g 0 0 * g 1 1)) ∧
    (∀ {R : Type} [CommRing R] {g : Mat 4 R}, lower g → covariant A6 g (g 0 0 ^ 3 * g 1 1 ^ 2 * g 2 2) ∧
      covariant B6 g (det g * g 0 0 ^ 2) ∧ covariant A7 g (det g * g 0 0 ^ 2 * g 1 1)) ∧
    (∀ {R : Type} [CommRing R] (u v w : Rows 3 3 R), H5 p50 q50 (sumTensor u v w) + H5 p51 q51 (sumTensor
      u v w) = 0) ∧
    (∀ {R : Type} [CommRing R] (a b d : Vec 4 R), d2 d a 0 1*b 0 - d2 d b 0 1*a 0 + d2 a b 0 1*d 0 = 0) ∧
    (∀ {R : Type} [CommRing R] (u v w : Rows 4 4 R), H6 p60 q60 (sumTensor u v w) + H6 p61 q61 (sumTensor
      u v w) = 0) ∧
    (∀ {n e : ℕ} {R : Type} [CommRing R] {S : Type} [CommRing S] (g : R →+* S) (A B C : Form n e) (T :
      Cube n R), g (hwvEval A B C T) = hwvEval A B C (g ∘ T)) ∧
    (5 ≤ borderTensorRank T_MM2) ∧
    (good g32 ∧ H5 p50 q50 (unitSum g32) = -16 ∧ (minor pair5 hard3 ![g30, g31]).det = 576 ∧ evalRank
      pair5 unitSum = 1 ∧ evalRank pair5 hard3 = 2) ∧
    (good g45 ∧ H6 p60 q60 (unitSum g45) = -6 ∧ (minor pair6 hard4 ![g40, g42]).det = -64 ∧ evalRank
      pair6 unitSum = 1 ∧ evalRank pair6 hard4 = 2 ∧ 5 ≤ borderTensorRank T_MM2) ∧
    (∀ {e r : ℕ} {R : Type} [CommRing R] {d : ℕ} [IsDomain R] [CharZero R] (slots : Fin r → Fin e × Fin
      d) (f : Equiv.Perm (Fin r) → R), (∀ i j, (slots i).1 = (slots j).1 → ∀ σ, f (Equiv.swap i j *
      σ) = f σ) → alternate f ≠ 0 → r ≤ e) ∧
    ((minor four7 hard4 rows7).det = -35389440 ∧ evalRank four7 hard4 = 4) ∧
    (good g40 ∧ H7 p71 q71 (unitSum g40) = -4) ∧
    (((Int.castRingHom ℚ).mapMatrix jac32).rank = 4 ∧ ((Int.castRingHom ℚ).mapMatrix jac33).rank = 10 ∧
      ((Int.castRingHom ℚ).mapMatrix jac34).rank = 20 ∧ ((Int.castRingHom ℚ).mapMatrix jac42).rank =
      5 ∧ ((Int.castRingHom ℚ).mapMatrix jac43).rank = 15) ∧
    (∀ {s : ℕ} {R : Type} [CommRing R], 3 ≤ s → ∀ (A B : Mat s R),
      let C := RhoFloor.Frontier.Track55.comm A B
      let U := (s - 2) • C
      adj3 1 (partner A C) = adj3 A U ∧
      adj3 1 (partner B C) = adj3 B U ∧ adj3 A (partner B C) = adj3 B (partner A C)) ∧
    (∀ {R : Type} [CommRing R] (h x₁ x₂ x₃ x₄ z₁ z₂ z₃ : R), h ^ 3 * z₃ - x₁ * x₂ * x₃ * x₄ = h ^ 2 * (h
      * z₃ - z₂ * x₄) + h * x₄ * (h * z₂ - z₁ * x₃) + x₃ * x₄ * (h * z₁ - x₁ * x₂)) ∧
    (parameterBits 6 5 = 102 ∧ 2 ^ 6 < parameterBits 6 5 ∧ parameterBits 8 7 = 184 ∧ parameterBits 8 7 <
      2 ^ 8) ∧
    (∀ {I K : Type} [Fintype I] [DecidableEq I] [Field K] [CharZero K] (M : Matrix I I K), Mᵀ = -M → Even
      M.rank) ∧
    (∀ {K : Type} [Field K] (P : Five → Nine → K) (a b c : Nine → K), (K2 (rankOne a b c) P).rank ≤ 6) ∧
    (∀ {R : Type} [CommRing R], K2 (mm3 R) (P5 R) = core30 R ⊗ₖ (1 : Mat 3 R)) ∧
    (core30 ℤ * inverse30 = (2:ℤ) • (1 : Matrix Block Block ℤ)) ∧
    ((core30 ℚ).det ≠ 0) ∧
    ((K2 (mm3 ℚ) (P5 ℚ)).rank = 90 ∧ 15 ≤ borderTensorRank (mm3 ℚ)) ∧
    (∀ (A B C : M), det3 A B C = det (A + B + C) - det (A + B) - det (B + C) - det (A + C) + det A + det
      B + det C) ∧
    (∀ (V : Three → M) (E : Frame), (makeK (detH V E)).rank ≤ 24) ∧
    ((permK ℤ).submatrix sel sel * inverse26 = (2:ℤ) • (1 : Mat 26 ℤ)) ∧
    (((permK ℚ).submatrix sel sel).det ≠ 0) ∧
    ((symK1 perm3 (P_wit ℚ)).rank = 26) ∧
    (∀ (f : HCubic), orbitClosureDet3 f → ∀ (V : Three → M), (symK1 f V).rank ≤ 24) ∧
    (¬orbitClosureDet3 perm3) ∧
    (∀ {X : Type} {W : Submodule F (X → F)} {f : X → F} [Fintype X] {u v : X → F}, 1 ∈ W → u ∈ W → v ∈ W
      → f ∈ extend W (u * v) → f ∉ W → f ∈ WW W ∧ 2 ≤ absF W f) ∧
    (∀ {X : Type} {W : Submodule F (X → F)} {f : X → F} [Fintype X] [AddCommGroup X] {d m : ℕ}, Gates d m
      W → ∀ {u v : X → F}, u ∈ W → v ∈ W → f ∈ extend W (u * v) → (∀ (U : Submodule F (X → F)),
      Gates d m U → f ∉ U) → f ∈ WW W ∧ 2 ≤ absF W f) ∧
    (killTarget ∉ WW inflated ∧ absF inflated killTarget = 1) :=
  ⟨@gowersSum_step_sq_le, @gowersG_eq_tensorBias_of_deg_le, @rm_product_coset_bias_ge,
    @fourierCoeff_sliceBias_nonneg, @multilin_tensorBias_mul_le_add, @tensorBias_floor,
    @isDegDProgram_arbitrary_depth_bias_prefix_lb, @monomial_det, @block_bias, @block_bias_bound,
    @restrict_bias, @block_product, @code_lifted_floor, @disjoint_block_floor, @repeated_gt_inputs,
    @packet_distance, @linear_excess, @mobius_ten_term, @mobius_phi4_e4_partRank_le_seven,
    @quartic_product_sliceRank_blowup, @hwv_pure, @hwvEval_gl3_equivariant, @perm_cov, @weights_5,
    @weights_67, @gct_gap_G1_3x3x3_e5_exact_Z_vanish, @GCT.cramer,
    @gct_gap_G2_mm2_e6_cramer_vanish, @hwv_map, @borderTensorRank_mm2_ge_five, @gap_G1, @gap_G2,
    @row_length_pigeonhole, @gct_gap_G3_mm2_e7_det4_nonzero, @G3_occurs, @jacobian_full_rank,
    @adj3_commutator_kernel_universal, @deep_chain, @parameter_count, @skewSymm_rank_even,
    @rank_K2_rank1_le_6, @mm3_decompose, @core_inverse, @core_nonzero,
    @koszul_K2_mm3_rank_90_lb_15, @polar_det, @symK1_det3_rank_le_24, @perm_inverse, @perm_minor,
    @symK1_perm3_witness_rank_26, @orbitClosure_rank, @perm3_notin_orbitClosure_det3, @last_gate,
    @minimal_mcCircuit_absF_ge_two, @B3_inflation_kill⟩

end RhoFloor.Frontier.Track55
