module

public import RhoFloor.Frontier.Track50CodeRigidity
public import RhoFloor.Frontier.Track50SpectralSSS
public import RhoFloor.Frontier.Track50AlgebraicWalls

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.ExplicitRigidityFloor

open Cslib.Circuits RhoFloor.CircuitDefs RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor RhoFloor.Compression RhoFloor.Degree2RigidityAvoidFloor
open scoped BigOperators Matrix
open Finset

/-- Each conjunct is the full type of the corresponding public theorem, in module order. -/
theorem track50_master_capstone :
    -- Row codes and avoidance
    (∀ {n : ℕ} {F : Type*}
        [Zero F] [DecidableEq F] (x : Fin n → F),
      vecWeight x = ∑ i, if x i ≠ 0 then 1 else 0) ∧
    (∀ {k n : ℕ} {F : Type*}
        [Zero F] [DecidableEq F] (A : Matrix (Fin k) (Fin n) F),
      rectSparsity A = ∑ i, vecWeight (A i)) ∧
    (∀ (m t : ℕ),
      #{x : Fin m → ZMod 2 | vecWeight x ≤ t} = hammingBallVolume 2 m t) ∧
    (∀ {k m : ℕ}
        {I : Finset (Fin k)} (_h : m ≤ #I),
      ∃ e : Fin m ↪ Fin k, ∀ i, e i ∈ I) ∧
    (∀ {k n m s : ℕ} {F : Type*}
        [Zero F] [DecidableEq F] {S : Matrix (Fin k) (Fin n) F}
        (_hS : rectSparsity S ≤ s) (_hm : m ≤ k),
      m ≤ #{i | vecWeight (S i) ≤ s / (k - m + 1)}) ∧
    (∀ {k n r s d : ℕ}
        {G L S : Matrix (Fin k) (Fin n) (ZMod 2)}
        (_hCode : HasRowCodeDist d G) (_hEq : G = L + S)
        (_hL : HasRectRankLe r L) (_hS : rectSparsity S ≤ s) (_hr : r < k),
      (k - r) * d ≤ (r + 1) * s) ∧
    (∀ {k n m r s d t : ℕ}
        {G L S : Matrix (Fin k) (Fin n) (ZMod 2)}
        (_hCode : HasRowCodeDist d G) (_hEq : G = L + S)
        (_hL : HasRectRankLe r L) (_hS : rectSparsity S ≤ s)
        (_hm : m ≤ k) (_ht : 1 ≤ t) (_hVol : 2 ^ r < hammingBallVolume 2 m t),
      (k - m + 1) * d ≤ 2 * t * s) ∧
    (∀ {k n m r s d t : ℕ}
        (hk : 0 < k) {G : Matrix (Fin k) (Fin n) (ZMod 2)}
        (_hCode : HasRowCodeDist d G) (_hm : m ≤ k) (_ht : 1 ≤ t)
        (_hVol : 2 ^ r < hammingBallVolume 2 m t)
        (_hs : 2 * t * s < n / k * ((k - m + 1) * d)),
      IsRigidMatrix n r s (stackedCodeMatrix hk G)) ∧
    (∀ {n m r s : ℕ}
        {G : BoolCircuit m (n * n)}
        {M : Matrix (Fin n) (Fin n) (ZMod 2)}
        (_hExact : IsExactRigidityGen n r s m G) (_hRig : IsRigidMatrix n r s M),
      AvoidsRange G (packMatrix M)) ∧
    (∀ {n m r s : ℕ}
        (_hc : 2 ^ (2 * n * r) * hammingBallVolume 2 (n * n) s ≤ 2 ^ m),
      ∃ G : BoolCircuit m (n * n), IsRigidityGen n r s m G ∧ IsExactRigidityGen n r s m G) ∧
    (∀ (ℓ : ℕ) (_hℓ : 8 ≤ ℓ),
      hammingBallVolume 2 (2 * ℓ) (ℓ / 8) < 2 ^ (ℓ - 2)) ∧
    (∀ (ℓ : ℕ) (_hℓ : 8 ≤ ℓ),
      HasRowCodeDist (justesenDistance ℓ (2 ^ ℓ - 1)) (justesenGenMatrix ℓ)) ∧
    (∀ (ℓ : ℕ) (_hℓ : 8 ≤ ℓ),
      HasRowCodeDist (2 * ℓ * (2 ^ ℓ - 1) / 64 + 1) (justesenGenMatrix ℓ)) ∧
    (∀ {ℓ : ℕ}
        (_hℓ : 8 ≤ ℓ),
      0 < ℓ * ((2 ^ ℓ - 1) / 2)) ∧
    (∀ (ℓ r s m t : ℕ) (hℓ : 8 ≤ ℓ)
        (_hm : m ≤ ℓ * ((2 ^ ℓ - 1) / 2)) (_ht : 1 ≤ t)
        (_hVol : 2 ^ r < hammingBallVolume 2 m t)
        (_hs : 2 * t * s < 4 * ((ℓ * ((2 ^ ℓ - 1) / 2) - m + 1) * (2 * ℓ * (2 ^ ℓ - 1) / 64 + 1))),
      IsRigidMatrix (2 * ℓ * (2 ^ ℓ - 1)) r s
          (stackedCodeMatrix (justesen_dim_pos hℓ) (justesenGenMatrix ℓ))) ∧
    (∀ (ℓ r s h : ℕ) (hℓ : 8 ≤ ℓ) (_hp : 0 < h) (_hr : h ≤ r)
        (_hsize : 20 * r * 2 ^ h ≤ 2 * ℓ * (2 ^ ℓ - 1))
        (_hs : 640 * r * s < (2 * ℓ * (2 ^ ℓ - 1)) ^ 2 * h),
      IsRigidMatrix (2 * ℓ * (2 ^ ℓ - 1)) r s
          (stackedCodeMatrix (justesen_dim_pos hℓ) (justesenGenMatrix ℓ))) ∧
    (∀ (ℓ r s : ℕ) (hℓ : 8 ≤ ℓ) (_hr : 0 < r)
        (_hsize : 40 * r ≤ 2 * ℓ * (2 ^ ℓ - 1))
        (_hs : 640 * r * s < (2 * ℓ * (2 ^ ℓ - 1)) ^ 2 *
          min r (Nat.log 2 (2 * ℓ * (2 ^ ℓ - 1) / (20 * r)))),
      IsRigidMatrix (2 * ℓ * (2 ^ ℓ - 1)) r s
          (stackedCodeMatrix (justesen_dim_pos hℓ) (justesenGenMatrix ℓ))) ∧
    (∀ {N r s k p q : ℕ} (_hs : s ≤ N * N)
        (_hk : 2 ≤ 2 ^ k) (_hp : (2 ^ k) ^ p ≤ 2 * (2 ^ k - 1) ^ p)
        (_hq : N * N - s ≤ p * q),
      ∃ G : BoolCircuit (2 * N * r + (k * s + q)) (N * N),
          IsRigidityGen N r s (2 * N * r + (k * s + q)) G ∧
            IsExactRigidityGen N r s (2 * N * r + (k * s + q)) G) ∧
    (let M := stackedCodeMatrix (justesen_dim_pos (ℓ := 16) (by decide)) (justesenGenMatrix 16)
     IsRigidMatrix 2097120 1448 572742227 M ∧
       ∃ G : BoolCircuit 14299686091 (2097120 * 2097120),
         IsRigidityGen 2097120 1448 572742227 14299686091 G ∧
         IsExactRigidityGen 2097120 1448 572742227 14299686091 G ∧
         AvoidsRange G (packMatrix M)) ∧
    -- Sign lifts and general fields
    (∀ {N r : ℕ}
        {M L : Matrix (Fin N) (Fin N) (ZMod 2)} {B : ℤ}
        (_hB : RowSumBound (signMatrix M) B) (_hL : HasRankLe r L),
      ((N * N : ℤ) - 2 * matrixHammingDist M L) ^ 2 ≤ (2 : ℤ) ^ r * (N : ℤ) ^ 2 * B) ∧
    (∀ {N r : ℕ}
        {M L : Matrix (Fin N) (Fin N) (ZMod 2)}
        (_hHad : signMatrix M * (signMatrix M)ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ))
        (_hL : HasRankLe r L),
      ((N * N : ℤ) - 2 * matrixHammingDist M L) ^ 2 ≤ (2 : ℤ) ^ r * (N : ℤ) ^ 3) ∧
    (∀ (n : ℕ),
      HasRankLe n (sylvesterIPMatrix n)) ∧
    (∀ (n : ℕ),
        let M := sylvesterIPMatrix n
        let N : ℕ := 2 ^ n
        HasRankLe n M ∧ signMatrix M * (signMatrix M)ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) ∧
          ((N * N : ℤ) - 2 * matrixHammingDist M M) ^ 2 = (2 : ℤ) ^ n * (N : ℤ) ^ 3) ∧
    (∀ {N r s : ℕ} {F : Type*} [Field F]
        [DecidableEq F]
        {M L S : Matrix (Fin N) (Fin N) F} (_hTN : AllSubmatricesFullRank (r + 1) M)
        (_hEq : M = L + S) (_hL : HasRectRankLe r L) (_hS : rectSparsity S ≤ s),
      N * (N * (N - r) - 2 * s) ^ (r + 1) ≤ 2 * r * (N * (N - r)) ^ (r + 1)) ∧
    (∀ {N : ℕ} {F : Type*} [Field F]
        (x y : Fin N → F) (_hx : Function.Injective x)
        (_hy : Function.Injective y) (_hxy : ∀ i j, x i ≠ y j) (k : ℕ),
      AllSubmatricesFullRank k (cauchyMatrix x y)) ∧
    (∀ (F : Type*) [Field F] [Fintype F] (N : ℕ)
        (_hq : 2 * N ≤ Fintype.card F),
      ∃ x y : Fin N → F, ∀ k, AllSubmatricesFullRank k (cauchyMatrix x y)) ∧
    -- Extension fields, compounds, powers and tiles
    (∀ {k m n r : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
        (β : Module.Basis (Fin k) (ZMod 2) E)
        (U : Matrix (Fin m) (Fin r) E) (V : Matrix (Fin r) (Fin n) E),
      regLift β (U * V) = regLift β U * regLift β V) ∧
    (∀ {k N r s : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
        [DecidableEq E] (_hk : 1 ≤ k)
        (β : Module.Basis (Fin k) (ZMod 2) E) {A : Matrix (Fin N) (Fin N) E}
        (_hRigE : ∀ L S, HasRectRankLe r L → rectSparsity S ≤ s → A ≠ L + S),
      IsRigidMatrix (k * N) r (k * s + k - 1) (regLift β A)) ∧
    (∀ {k N r s : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
        [DecidableEq E]
        (β : Module.Basis (Fin k) (ZMod 2) E) {A L S : Matrix (Fin N) (Fin N) E}
        (_hEq : A = L + S) (_hL : HasRectRankLe r L) (_hS : rectSparsity S ≤ s),
      ∃ U V, HasRankLe (k * r) U ∧ matrixSparsity V ≤ k ^ 2 * s ∧ regLift β A = U + V) ∧
    (∀ {N : ℕ}
        [DecidableEq (GaloisField 2 2)]
        (A : Matrix (Fin N) (Fin N) (GaloisField 2 2)) (r s : ℕ),
        let B := regLift (binaryBasis 2 (by decide)) A
        ((∀ L S, HasRectRankLe r L → rectSparsity S ≤ s → A ≠ L + S) →
          IsRigidMatrix (2 * N) r (2 * s + 1) B) ∧
        ((∃ L S, HasRectRankLe r L ∧ rectSparsity S ≤ s ∧ A = L + S) →
          ¬IsRigidMatrix (2 * N) (2 * r) (4 * s) B)) ∧
    (∀ (n : ℕ),
      Fintype.card (OrderedPair n) = n.choose 2) ∧
    (∀ {m n : ℕ} {R : Type*} [CommRing R]
        {p : ℕ} (X : Matrix (Fin m) (Fin p) R) (Y : Matrix (Fin p) (Fin n) R),
      compound2 (X * Y) = compound2 X * compound2 Y) ∧
    (∀ {R : Type*} [CommRing R]
        (n : ℕ),
      compound2 (1 : Matrix (Fin n) (Fin n) R) = 1) ∧
    (∀ {d : ℕ} (_hd : 2 ≤ d)
        (A : Matrix (Fin d) (Fin d) (ZMod 2)) (k : ℕ),
      HasRankLe 1 (kroneckerPow A k) ∨ matrixSparsity (kroneckerPow A k) ≤ (d * d - 1) ^ k) ∧
    (∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod 2)) (k : ℕ),
      HasRankLe (k * A.rank) (additivePower A k)) ∧
    (∀ (n : ℕ),
      (disjMatrix n).rank = 2 ^ n) ∧
    (∀ (n t : ℕ),
      ∃ L S, disjMatrix n = L + S ∧ HasRankLe (2 * hammingBallVolume 2 n t) L ∧
          matrixSparsity S ≤ 2 ^ n * hammingBallVolume 2 n (n - (2 * t + 2))) ∧
    (∀ (n t : ℕ),
      ∃ L S, disjMatrix n = L + S ∧ HasRankLe (2 * hammingBallVolume 2 n t) L ∧
          matrixSparsity S ≤ 2 ^ n * hammingBallVolume 2 n (n - 2 * t)) ∧
    (∀ (k b r : ℕ) (_hb : 2 ≤ b)
        (_hr : r.choose 2 < k * (b - 1).choose 2),
      IsTileRankOneRigidMatrix k b r 1) ∧
    (∀ (F : Type*) [Field F] [Fintype F],
        let q := Fintype.card F
        ¬IsTileRankOneRigidMatrix ((q + 1) * q) (q + 1) (q * q) 1) ∧
    ((49 : ℕ).choose 2 = 56 * (8 - 1 : ℕ).choose 2 ∧
        (49 : ℕ) ^ 2 < 56 * (8 - 1) ^ 2 ∧ ¬IsTileRankOneRigidMatrix 56 8 49 1) ∧
    (∀ (k b r : ℕ) (_hb : 2 ≤ b)
        (_hr : r.choose 2 < k * (b - 1).choose 2),
      (tileRigidQuadPrinter k b r).Avoids
          (packF2Matrix (1 : Matrix (Fin (k * b)) (Fin (k * b)) (ZMod 2)))) := by
  exact ⟨
    @vecWeight_sum,
    @rectSparsity_rows,
    @binary_ball_card,
    @selectRows,
    @lightRows,
    @code_rigidity_rankNullity_f2,
    @code_rigidity_hammingBall_f2,
    @stackedCodeMatrix_isRigidMatrix,
    @isRigidMatrix_avoids_exactRigidityGen,
    @exists_exactRigidityGen,
    @justesen_ball_bound,
    @justesen_min_dist,
    @justesen_min_dist_ge_div64,
    @justesen_dim_pos,
    @explicit_justesen_isRigidMatrix,
    @justesen_log_floor,
    @justesen_log2_rigidity,
    @exists_exactRigidityGen_short,
    @justesen_avoidance_sample,
    @spectral_f2_rigidity_sq_le,
    @hadamard_f2_rigidity_sq_le,
    @sylvesterIP_hasRankLe,
    @sylvester_tight,
    @sss_totally_nonsingular_rigidity_nat,
    @cauchy_allSubmatricesFullRank,
    @finiteField_cauchy_witness,
    @regLift_mul,
    @fieldExtension_rigidity_lower,
    @fieldExtension_rigidity_upper,
    @f4_sandwich,
    @orderedPair_card,
    @compound2_mul,
    @compound2_one,
    @kroneckerPow_f2_collapse,
    @additivePower_rank,
    @disjMatrix_full_rank,
    @disjMatrix_alman_williams_sharp,
    @disjMatrix_alman_williams_decomp,
    @identity_isTileRankOneRigidMatrix,
    @affine_identity_failure,
    @tile_cutoff_counterexample,
    @identity_avoids_tileRigidQuadPrinter⟩

end RhoFloor.ExplicitRigidityFloor
