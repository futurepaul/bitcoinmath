module
public import RhoFloor.Frontier.Track65CleanToffoliAndNonlinearCutComm
public import RhoFloor.Frontier.Track65MagnusDiagonalAndSectorLock
public import RhoFloor.Frontier.Track65SwappedSumCnotAndWidthNWall
import Lean

@[expose] public section
namespace RhoFloor.Track65
open Track59 Frontier.Track38 Module Equiv Equiv.Perm Finset
open AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor

/-- The three packages, retaining all parameters and hypotheses. -/
theorem track65_master_capstone :
    (∀ {n t : ℕ} {U : Space n} {F : Perm (Input n)}
    (_h : Trace (coords 1) (coords F) U t) (L : ℕ)
    (_hMC : ∀ C : MCCircuit n n, C.computes (onBits F) → L ≤ C.mcSize),
      n+1+L ≤ finrank Bit U) ∧
    (∀ {n t u : ℕ} {A B C U V : Space n} (_h : Trace A B U t) (_k : Trace B C V u)
    (_ha : finrank Bit A ≤ n+1) (_hc : finrank Bit C ≤ n+1) (L : ℕ)
    (_hw : n+1+L ≤ finrank Bit (U ⊔ V : Space n)),
      finrank Bit B ≤ n+1+(t+u-L)) ∧
    (∀ {n t : ℕ} {U : Space n} (_hn : 4 ≤ n) {F : Perm (Input n)}
    (_h : Trace (coords 1) (coords F) U t) (_hu : n+1+t ≤ finrank Bit U),
      sign F = 1) ∧
    (∀ {n a : ℕ} (_hn : 4 ≤ n)
    (F : Perm (Input n)) (_hodd : sign F = -1)
    (L : ℕ) (_hMC : ∀ C : MCCircuit n n, C.computes (onBits F) → L ≤ C.mcSize)
    (T : CleanToffoliCircuit n a) (_hT : T.computesClean F),
      L+1 ≤ T.toffoliCount) ∧
    (∀ {n : ℕ} (_hn : 2 ≤ n),
      jacobiSym (-1) (2^n-1) = -1) ∧
    (∀ {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (_hn : 2 ≤ n) (_hk : Fintype.card K = 2^n),
      (sign (invertPerm K) : ℤ) = jacobiSym (-1) (2^n-1)) ∧
    (∀ {n a : ℕ} {K : Type} [Field K] [Fintype K] [Algebra Bit K] (_hn : 4 ≤ n) (b : Basis (Fin n) Bit K)
    (T : CleanToffoliCircuit n a)
    (_ht : T.computesClean (fieldFunc b (fun x => x^(2^n-2)))),
      2*n-2 ≤ T.toffoliCount) ∧
    (∀ {n a : ℕ} {K : Type} [Field K] [Fintype K] [Algebra Bit K] (_hn : 5 ≤ n) (_ho : Odd n) (b : Basis (Fin n) Bit K)
    (T : CleanToffoliCircuit n a) (_ht : T.computesClean (fieldFunc b (·^3))),
      (3*n-1)/2 ≤ T.toffoliCount) ∧
    ((∃ b : Basis (Fin 4) Bit (GaloisField 2 4), fieldFunc b Inv.inv = fiveProducts) ∧
    (∃ C : MCCircuit 4 4, C.computes (onBits fiveProducts) ∧ C.mcSize = 5) ∧
    (∀ C : MCCircuit 4 4, C.computes (onBits fiveProducts) → 5 ≤ C.mcSize) ∧
    dirtyFive.computesDirty fiveProducts ∧ dirtyFive.toffoliCount = 5 ∧
    (∀ m (T : CleanToffoliCircuit 4 m), T.computesDirty fiveProducts → 5 ≤ T.toffoliCount) ∧
    (∀ m (T : CleanToffoliCircuit 4 m), T.computesClean fiveProducts → 6 ≤ T.toffoliCount)) ∧
    (bennett.computesClean fiveProducts ∧ bennett.toffoliCount = 20) ∧
    (∀ {V R : Type} [DecidableEq V] (g : Operation V R) (S : Finset V) (x y : V → R)
    (_h : g.msg S x = g.msg S y),
      g.apply (mix S x y) = mix S (g.apply x) (g.apply y)) ∧
    (∀ {V R : Type} [DecidableEq V] [Fintype V] (S : Finset V) (F : Data V → Data V)
    (gs : List (Operation V R)) (init : V → Bit → R) (out : V → R → Bit)
    (_he : ∀ x i, F x i = out i (simulate gs (fun j => init j (x j)) i)),
      2 ^ Fintype.card V ≤ 2 ^ costAt S gs * maxFiber F S * maxFiber F Sᶜ) ∧
    (∀ {V R : Type} [DecidableEq V] [Fintype V] (C : WeightedCutFamily V) (G : Graph V)
    (F : Data V → Data V) {gs : List (Operation V R)} {cnotCount toffoliCount : ℕ}
    (_h : LocalCircuit G gs cnotCount toffoliCount) (init : V → Bit → R) (out : V → R → Bit)
    (_he : ∀ x i, F x i = out i (simulate gs (fun j => init j (x j)) i)),
      cutCommPotential C F ≤ maxEdgeCongestion C G * (cnotCount + 2*(toffoliCount:ℝ))) ∧
    (∀ {V : Type} [DecidableEq V] [Fintype V] (C : WeightedCutFamily V) (G : Graph V)
    (F : Data V → Data V) (phi : ℝ) (_hp : 0 ≤ phi)
    (_h : ∀ S : Finset V, phi * (min S.card Sᶜ.card : ℕ) ≤ boundary G S),
      cutCommPotential C F * phi ≤ 2 * G.card * maxEdgeCongestion C G) ∧
    (∀ {V : Type} [DecidableEq V] [Fintype V]
    (C : WeightedCutFamily V) (G : Graph V) (F : Data V → Data V)
    (phi : ℝ) (_hp : 0 < phi) (_hc : 0 < maxEdgeCongestion C G)
    (_h : ∀ S : Finset V, phi * (min S.card Sᶜ.card : ℕ) ≤ boundary G S),
      cutCommPotential C F / maxEdgeCongestion C G ≤ 2 * G.card / phi) ∧
    (∀ {R : Type} {L d c t : ℕ} {gs : List (Operation (Grid L d) R)}
    (_h : LocalCircuit (dGridGraph L d) gs c t) (init : Grid L d → Bit → R)
    (out : Grid L d → R → Bit)
    (_he : ∀ x : Data (Grid L d), ∀ i, x (reverseGrid i) = out i (simulate gs (fun j => init j (x j)) i)),
      2*d*L^(d-1)*(L^2/4) ≤ c + 2*t) ∧
    (∀ {c d t L : ℕ} {R : Type} {gs : List (Operation (Grid L d) R)}
    (_hl : 2 ≤ L) (_h : LocalCircuit (dGridGraph L d) gs c t) (init : Grid L d → Bit → R)
    (out : Grid L d → R → Bit)
    (_he : ∀ x : Data (Grid L d), ∀ i, x (reverseGrid i) =
      out i (simulate gs (fun j => init j (x j)) i)),
      d*L^d*L ≤ 4*(c+2*t) ∧ Routes (dGridGraph L d) reverseGrid (6*d*L^d*L)) ∧
    (∀ (s : Base × Heis) (x y : FreeGroup (Fin 4)),
      actionFinFour s 1 = s ∧ actionFinFour (actionFinFour s x) y = actionFinFour s (x*y) ∧
      actionFinFour (actionFinFour s x) x⁻¹ = s) ∧
    (∀ (s : Base × Heis) (x : F₄),
      schreierRightAction (schreierRightAction s x) x⁻¹ = s) ∧
    (∀ {s : ℕ} (W : Definitions F2xF2Gen s)
    (P : ProofDag _ (f2xF2ExtRelators W)),
      S1 (retract W P.evalProof) ∪ diagonal (retract W P.evalProof) ⊆
      {g | covered (P.shifts.map (fun x => (dest (retract W x)).1)) g}) ∧
    (∀ {n : ℕ} (x y : F₂),
      ∑ i : Fin n, |count i (x*y) - count i x - count i y| ≤ 2) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (M e : ℕ) (_h : e < M)
    (_ha : ∀ j, ∑ i, |A i j - (if i = j then (M:ℚ) else 0)| ≤ e),
      A.rank = n) ∧
    (∀ {n : ℕ} (_hn : 2 ≤ n) (u : List F₂)
    (_h : ∀ j : Fin n, covered u (places n (2*n-3) j)),
      n ≤ u.length) ∧
    (∀ {s : ℕ} (W : Definitions F2xF2Gen s) (n : ℕ) (_hn : 2 ≤ n)
    (P : ProofDag _ (f2xF2ExtRelators W))
    (_hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2CommTargetWord n (2*n-3))),
      evalAbelian (f2xF2CommTargetWord n (2*n-3)) = 0 ∧ n+1 ≤ P.proofSize) ∧
    (∀ {s : ℕ} (D : Track56.Definitions F2xF2Gen s) (n : ℕ) (_hn : 2 ≤ n)
    (P : Track56.ProofDag _ (Track56.extRelators squareSet D))
    (_hP : P.evalProof = FreeGroup.map Sum.inl (f2xF2CommTargetWord n (2*n-3))),
      evalAbelian (f2xF2CommTargetWord n (2*n-3)) = 0 ∧ n+1 ≤ P.proofSize) ∧
    (∀ (n M : ℕ) (_hM : 0 < M),
      vanKampenArea (f2xF2CommTargetWord n M) = 2*n) ∧
    (∀ (m j : ℕ) (_hj : j ≤ m),
      (stallRead m j).map Fin.castSucc = some ((finRotate (m+1)^j) 0) ↔ j < m) ∧
    (∀ (m : ℕ) (_hm : 1 ≤ m),
      sectorA^m * sectorB^m ∉ Subgroup.closure
      {w | ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ w = sectorA^j * sectorB^j}) ∧
    (∀ {k : ℕ} {G E : Type} [Group G] [NormedAddCommGroup E] (C : (Fin k → G) → E) {D : ℝ} (_hk : 1 ≤ k)
    (_h : ∀ x y, ‖C (x*y) - C x - C y‖ ≤ D) (g : Fin k → G),
      ‖C g - ∑ i, C (Pi.mulSingle i (g i))‖ ≤ ((k-1:ℕ):ℝ)*D) ∧
    (∀ {k : ℕ} {G E : Type} [Group G] [NormedAddCommGroup E] (C : (Fin k → G) → E) {D : ℝ} [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Type} (_hk : 1 ≤ k) (s : ℕ) (_hs : 0 < s)
    (_h : ∀ x y, ‖C (x*y) - C x - C y‖ ≤ D)
    (x : I → Fin k → G) (t : Fin k → I → ℝ) (V : Fin k → ℝ)
    (_hv : ∀ i, 0 ≤ V i) (_ht : ∀ i j, t i j ∈ Set.Icc 0 (V i))
    (_hw : ∀ i j l, ‖C (Pi.mulSingle i (x j i)) - C (Pi.mulSingle i (x l i))‖ ≤
      |t i j - t i l|),
      ∃ A : I → E, finrank ℝ (Submodule.span ℝ (Set.range A)) ≤ s+k ∧
      ∀ j, ‖C (x j) - A j‖ ≤ k * ((∑ i, V i) / s) + ((k-1:ℕ):ℝ)*D) ∧
    (∀ {n : ℕ} (A : BinarySquare n),
      ∃! E : Fin n → ZMod 2, Leading (A + Matrix.diagonal E)) ∧
    (∀ {n : ℕ} (A : BinarySquare n) (E : Fin n → ZMod 2) (r : ℕ),
      matrixRigidity A r - n ≤ matrixRigidity (A + Matrix.diagonal E) r) ∧
    (∀ {N B r_min r_max K : ℕ} {c0 a0 : ℝ}
    (A : BinarySquare N) (P Q : Equiv.Perm (Fin N)) (L U : BinarySquare N)
    (_hPLU : L * U = A.submatrix P Q)
    (_ha0 : 0 < a0) (_hsq : a0 ^ 2 ≤ c0)
    (_hrig : ∀ r, r_min ≤ r → r ≤ r_max →
      c0 * (N : ℝ) ^ 2 * (B : ℝ) ^ 2 ≤ (r : ℝ) * (matrixRigidity A r : ℝ))
    (_hK : validScaleWindow N B r_min r_max a0 K),
      a0 * K * N * B < (matNnz L:ℝ) + matNnz U) ∧
    (∀ {B N : ℕ} (_hb : 128 ≤ B) (_hn : 2^B ≤ N)
    (A : BinarySquare N) (_hov : SmallOverlap A B),
      ∃ E, Leading (A + Matrix.diagonal E) ∧
    ∀ (P Q : Equiv.Perm (Fin N)) (L U : BinarySquare N),
      L * U = (A + Matrix.diagonal E).submatrix P Q →
      (N:ℝ)*B^2/150 < (matNnz L:ℝ) + matNnz U - 2*N) ∧
    (∀ {B : ℕ} {p : ℕ} [Fact p.Prime] (_hb : 128 ≤ B) (_hp : 2^B ≤ p)
    (e : Fin p ≃ ZMod p) (P Q : Equiv.Perm (Fin p)) (L U : BinarySquare p)
    (_h : L * U = ((legendreHankelF2 p).submatrix e e).submatrix P Q),
      (p:ℝ)*B^2/150 < (matNnz L:ℝ) + matNnz U - 2*p) ∧
    (∀ {n B : ℕ} (_hb : 128 ≤ B) (_hn : 2^B ≤ n)
    (A : BinarySquare n) (_hov : SmallOverlap A B),
      ∃ E, Leading (A + Matrix.diagonal E) ∧
    ∀ (P Q : Equiv.Perm (Fin n)) (S T : Sweep n),
      S.matrix * T.matrix = (A + Matrix.diagonal E).submatrix P Q →
      (n:ℝ)*B^2/150 < (S.edges.card:ℝ)+T.edges.card) ∧
    (∀ {B : ℕ} {p : ℕ} [Fact p.Prime] (_hb : 128 ≤ B) (_hp : 2^B ≤ p)
    (e : Fin p ≃ ZMod p) (P Q : Equiv.Perm (Fin p)) (S T : Sweep p)
    (_h : S.matrix * T.matrix = ((legendreHankelF2 p).submatrix e e).submatrix P Q),
      (p:ℝ)*B^2/150 < (S.edges.card:ℝ)+T.edges.card) ∧
    (∀ {B : ℕ} (_hb : 128 ≤ B) (A : BinarySquare (2^B)) {ε : ℝ}
    (_h : ParityBias A (2^upperScale B) ε) (_he : ε ≤ 2^(B/3) / Real.sqrt (2^B:ℝ)),
      ∃ E, Leading (A + Matrix.diagonal E) ∧
    ∀ (P Q : Equiv.Perm (Fin (2^B))) (S T : Sweep (2^B)),
      S.matrix * T.matrix = (A + Matrix.diagonal E).submatrix P Q →
      ((2:ℝ)^B)*B^2/150 < (S.edges.card:ℝ)+T.edges.card) ∧
    (∀ {B n : ℕ} (_hb : 128 ≤ B) (_hn : 2^B ≤ n),
      ∃ A : BinarySquare n, Leading A ∧ FillBound B A ∧
      ∀ (P Q : Equiv.Perm (Fin n)) (S T : Sweep n), S.matrix * T.matrix = A.submatrix P Q →
        (n:ℝ)*B^2/400 < (S.edges.card:ℝ) + T.edges.card) ∧
    (∀ {B r : ℕ} (_hb : 128 ≤ B) (j k : ℕ) {s : ℝ}
    (_hr : deleted B (min j k) ≤ r) (_hs : slack B (min j k) ≤ s), CutWall B r s) ∧
    (∀ {B : ℕ} (hb : 128 ≤ B),
      let L := lowerSweep hb
    let U := L.reverse
    2 * width B ≤ 2^B ∧ L.edges.card + U.edges.card + L.edges.card ≤ 132 * 2^B ∧
    (∀ i, degree i ≤ block B i) ∧
    L.matrix.IsLowerTriangular ∧ U.matrix.IsUpperTriangular ∧
    (∀ i, L.matrix i i = 1 ∧ U.matrix i i = 1) ∧
    (L.matrix * U.matrix * L.matrix).det = 1 ∧
    ∀ j k : ℕ, let m := min j k
      ((survivors B m).image (route hb)).card = paths B m ∧
      (∀ q ∈ (survivors B m).image (route hb), ThreeSteps L U L q) ∧
      CutWall B (deleted B m) (slack B m)) :=
  ⟨@cleanToffoli_span_finrank_ge_mc,
   @cleanToffoli_cutHull_finrank_le,
   @cleanToffoli_tight_zeroAncilla_even,
   @oddPerm_cleanToffoli_ge_mc_succ,
   @jacobi_mersenne_neg_one,
   @inv_sign_jacobi,
   @gf2n_inv_cleanToffoli_ge_2N_sub_2,
   @gf2n_cube_cleanToffoli_lb,
   @gf16_dirty_clean,
   @gf16_clean_upper,
   @cnotOrToffoli_crossCut_oneBit,
   @deterministic_comm_rect_lb,
   @graphLocal_cnotToffoli_cutComm_lb,
   @nonlinear_cutComm_expander_ceiling,
   @expander_ratio,
   @grid_nonlinear_lb,
   @grid_theta,
   @actionFinFour_laws,
   @schreierRightAction_inv_cancel,
   @diagSupport_union_subset_supportProduct,
   @l1_defect,
   @column_rank,
   @brooks_sharp,
   @f2xF2_commRelator_proofDag_lb_homSlp_zero,
   @track56_extension_lb,
   @f2xF2CommTargetWord_area_eq,
   @stallings_readable,
   @stallings_threeSector_not_mem_prevSubgroup,
   @fk_quasimorphism_additive_split,
   @fk_totalVariation_rank_ceiling,
   @greedyDiagInvert_exists_unique,
   @rigidity_add_diag_ge_sub_N,
   @singleBox_dyadic_twoSweepCnot_lb,
   @epsBiased2m_compositeN_plu_lb,
   @paley_singleBox_plu_lb,
   @composite_twoSweep_lb,
   @paley_twoSweep_lb,
   @bias_powerTwo_twoSweep,
   @all_sizes_singleBox,
   @widthN_cut_mono,
   @widthN_unitTriangular_wall⟩

/- Check the uninstantiated type of every component at elaboration. -/
open Lean Meta Elab Command in
run_cmd do
  liftTermElabM do
    let names := #[`RhoFloor.Track65.cleanToffoli_span_finrank_ge_mc,
      `RhoFloor.Track65.cleanToffoli_cutHull_finrank_le,
      `RhoFloor.Track65.cleanToffoli_tight_zeroAncilla_even,
      `RhoFloor.Track65.oddPerm_cleanToffoli_ge_mc_succ,
      `RhoFloor.Track65.jacobi_mersenne_neg_one,
      `RhoFloor.Track65.inv_sign_jacobi,
      `RhoFloor.Track65.gf2n_inv_cleanToffoli_ge_2N_sub_2,
      `RhoFloor.Track65.gf2n_cube_cleanToffoli_lb,
      `RhoFloor.Track65.gf16_dirty_clean,
      `RhoFloor.Track65.gf16_clean_upper,
      `RhoFloor.Track65.cnotOrToffoli_crossCut_oneBit,
      `RhoFloor.Track65.deterministic_comm_rect_lb,
      `RhoFloor.Track65.graphLocal_cnotToffoli_cutComm_lb,
      `RhoFloor.Track65.nonlinear_cutComm_expander_ceiling,
      `RhoFloor.Track65.expander_ratio,
      `RhoFloor.Track65.grid_nonlinear_lb,
      `RhoFloor.Track65.grid_theta,
      `RhoFloor.Track65.actionFinFour_laws,
      `RhoFloor.Track65.schreierRightAction_inv_cancel,
      `RhoFloor.Track65.diagSupport_union_subset_supportProduct,
      `RhoFloor.Track65.l1_defect,
      `RhoFloor.Track65.column_rank,
      `RhoFloor.Track65.brooks_sharp,
      `RhoFloor.Track65.f2xF2_commRelator_proofDag_lb_homSlp_zero,
      `RhoFloor.Track65.track56_extension_lb,
      `RhoFloor.Track65.f2xF2CommTargetWord_area_eq,
      `RhoFloor.Track65.stallings_readable,
      `RhoFloor.Track65.stallings_threeSector_not_mem_prevSubgroup,
      `RhoFloor.Track65.fk_quasimorphism_additive_split,
      `RhoFloor.Track65.fk_totalVariation_rank_ceiling,
      `RhoFloor.Track65.greedyDiagInvert_exists_unique,
      `RhoFloor.Track65.rigidity_add_diag_ge_sub_N,
      `RhoFloor.Track65.singleBox_dyadic_twoSweepCnot_lb,
      `RhoFloor.Track65.epsBiased2m_compositeN_plu_lb,
      `RhoFloor.Track65.paley_singleBox_plu_lb,
      `RhoFloor.Track65.composite_twoSweep_lb,
      `RhoFloor.Track65.paley_twoSweep_lb,
      `RhoFloor.Track65.bias_powerTwo_twoSweep,
      `RhoFloor.Track65.all_sizes_singleBox,
      `RhoFloor.Track65.widthN_cut_mono,
      `RhoFloor.Track65.widthN_unitTriangular_wall]
    let mut t := (← getConstInfo `RhoFloor.Track65.track65_master_capstone).type
    for i in [:names.size] do
      let name := names[i]!
      let last := i+1 == names.size
      unless last || t.isAppOfArity ``And 2 do throwError "missing component {name}"
      let leaf := if last then t else t.appFn!.appArg!
      unless ← isDefEq leaf (← getConstInfo name).type do throwError "type mismatch at {name}"
      unless last do t := t.appArg!

end RhoFloor.Track65
