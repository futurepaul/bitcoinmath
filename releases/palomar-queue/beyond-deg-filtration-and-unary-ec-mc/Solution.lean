module

public import BeyondDegUnaryEC.Defs
import BeyondDegUnaryEC

/-!
# Solution Module for `beyond-deg-filtration-and-unary-ec-mc`

Exports complete, kernel-checked proofs of all 44 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`BeyondDegUnaryEC`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace BeyondDegUnaryEC

open scoped BigOperators Classical

private lemma computedByMaj_congr {m d s : ℕ} {f g : (Fin m → Bool) → ℝ}
    (hf : ComputedByMajOfPolyDeg d s f) (hfg : ∀ x, f x = g x) :
    ComputedByMajOfPolyDeg d s g :=
  funext hfg ▸ hf

/-- Every affine combination of the wires of a `g`-AND `MCProgram` agrees modulo `PolyLe N g` with a product of `g + 1` homogeneous `𝔽₂`-linear forms. -/
theorem mcProgram_affine_topDegree_blade :
    ∀ (g N : ℕ) (P : MCProgram N g) (A : MCAffine (N + g)),
      ∃ L : Fin (g + 1) → Fin N → ZMod 2,
        ((fun x => boolToZ2 (A.eval (P.evalWires x))) + linProd L) ∈ PolyLe N g :=
  Proofs.mcProgram_affine_topDegree_blade

/-- For any single-output `MCCircuit` with `mcSize ≤ D - 1` (`1 ≤ D`), there exists a `D × N` matrix over `𝔽₂` whose `D × D` minors equal the `D`-face parity sums and whose `(D + 1)`-face parity sums vanish. -/
theorem mcCircuit_topDegree_blade_det {N D : ℕ} (hD : 1 ≤ D) (C : MCCircuit N 1)
    (hsize : C.mcSize ≤ D - 1) :
    ∃ L : Fin D → Fin N → ZMod 2,
      (∀ (F : CoordFace N) (e : Fin D ≃ F.free),
        faceSum F (fun x => boolToZ2 (C.eval x 0)) = Matrix.det (Matrix.of fun r c : Fin D => L r (e c).1)) ∧
      (∀ (G : CoordFace N), D + 1 ≤ G.dim → faceSum G (fun x => boolToZ2 (C.eval x 0)) = 0) :=
  Proofs.mcCircuit_topDegree_blade_det hD C hsize

/-- Three-term Plücker identity over `𝔽₂` for any `D × N` matrix (`2 ≤ D`). -/
theorem plucker_three_term_zero {N D : ℕ} (hD : 2 ≤ D) (L : Fin D → Fin N → ZMod 2)
    (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N) :
    let minor : Fin 4 → Fin 4 → ZMod 2 := fun p q =>
      Matrix.det (Matrix.of fun r : Fin D => fun c : Fin D =>
        if h : c.1 < D - 2 then L r (a ⟨c.1, h⟩)
        else if c.1 = D - 2 then L r (v p) else L r (v q))
    minor 0 1 * minor 2 3 + minor 0 2 * minor 1 3 + minor 0 3 * minor 1 2 = 0 :=
  Proofs.plucker_three_term_zero hD L a v

/-- Every complementary `(N - 2) × (N - 2)` minor of an `(N - 2) × N` matrix over `𝔽₂` (`2 ≤ N`) factors as `u i * v j + v i * u j`. -/
theorem hodge_dual_cross_rank_le_two {N : ℕ} (hN : 2 ≤ N) (L : Fin (N - 2) → Fin N → ZMod 2) :
    ∃ u v : Fin N → ZMod 2,
      ∀ (i j : Fin N) (_hij : i ≠ j) (e : Fin (N - 2) ≃ ((Finset.univ.erase i).erase j)),
        Matrix.det (Matrix.of fun r c : Fin (N - 2) => L r (e c).1) = u i * v j + v i * u j :=
  Proofs.hodge_dual_cross_rank_le_two hN L

/-- Promise-domain multiplicative-complexity lower bound `D + m - 1 ≤ C.mcSize` under a full-span `D`-face family and a 3-term Plücker obstruction. -/
theorem mc_ge_add_sub_one_of_plucker_obstruction {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hPlucker : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, P x) →
        ∑ j : Fin m, c j * faceRow G func j = 0) →
      ∃ (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N)
        (Fpair : Fin 4 → Fin 4 → CoordFace N),
        (∀ p q : Fin 4, p < q →
          (∀ x ∈ facePoints (Fpair p q), P x) ∧
          ∃ e : Fin D ≃ (Fpair p q).free,
            ∀ idx : Fin D, (e idx).1 =
              if h : idx.1 < D - 2 then a ⟨idx.1, h⟩
              else if idx.1 = D - 2 then v p else v q) ∧
        let val : Fin 4 → Fin 4 → ZMod 2 := fun p q => ∑ j : Fin m, c j * faceRow (Fpair p q) func j
        val 0 1 * val 2 3 + val 0 2 * val 1 3 + val 0 3 * val 1 2 = 1)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    D + m - 1 ≤ C.mcSize :=
  Proofs.mc_ge_add_sub_one_of_plucker_obstruction hD hm P func faces hDim hDom hSpan hPlucker C hC

/-- Promise-domain full-`B₂` nonlinear gate lower bound `D + m - 1 ≤ B.nonlinearGateCount` under a full-span `D`-face family and a 3-term Plücker obstruction. -/
theorem b2_nl_ge_add_sub_one_of_plucker_obstruction {N m K D : ℕ} (hD : 2 ≤ D) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, D ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hPlucker : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∀ G : CoordFace N, D + 1 ≤ G.dim → (∀ x ∈ facePoints G, P x) →
        ∑ j : Fin m, c j * faceRow G func j = 0) →
      ∃ (a : Fin (D - 2) → Fin N) (v : Fin 4 → Fin N)
        (Fpair : Fin 4 → Fin 4 → CoordFace N),
        (∀ p q : Fin 4, p < q →
          (∀ x ∈ facePoints (Fpair p q), P x) ∧
          ∃ e : Fin D ≃ (Fpair p q).free,
            ∀ idx : Fin D, (e idx).1 =
              if h : idx.1 < D - 2 then a ⟨idx.1, h⟩
              else if idx.1 = D - 2 then v p else v q) ∧
        let val : Fin 4 → Fin 4 → ZMod 2 := fun p q => ∑ j : Fin m, c j * faceRow (Fpair p q) func j
        val 0 1 * val 2 3 + val 0 2 * val 1 3 + val 0 3 * val 1 2 = 1)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    D + m - 1 ≤ B.nonlinearGateCount :=
  Proofs.b2_nl_ge_add_sub_one_of_plucker_obstruction hD hm P func faces hDim hDom hSpan hPlucker B hB

/-- Promise-domain multiplicative-complexity lower bound `(N - 2) + m - 1 ≤ C.mcSize` under a full-span `(N - 2)`-face family and a `3 × 3` cross-determinant obstruction. -/
theorem mc_ge_add_sub_one_of_crossDet3_obstruction {N m K : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, N - 2 ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hCross : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin N) (Fmat : Fin 3 → Fin 3 → CoordFace N),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ x ∈ facePoints (Fmat a b), P x) ∧
        det3Z2 (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) = 1)
    (C : MCCircuit N m) (hC : C.computesOn P func) :
    (N - 2) + m - 1 ≤ C.mcSize :=
  Proofs.mc_ge_add_sub_one_of_crossDet3_obstruction hN hm P func faces hDim hDom hSpan hCross C hC

/-- Promise-domain full-`B₂` nonlinear gate lower bound `(N - 2) + m - 1 ≤ B.nonlinearGateCount` under a full-span `(N - 2)`-face family and a `3 × 3` cross-determinant obstruction. -/
theorem b2_nl_ge_add_sub_one_of_crossDet3_obstruction {N m K : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m)
    (P : (Fin N → Bool) → Prop) (func : (Fin N → Bool) → Fin m → Bool)
    (faces : Fin K → CoordFace N)
    (hDim : ∀ a : Fin K, N - 2 ≤ (faces a).dim)
    (hDom : ∀ a : Fin K, ∀ x ∈ facePoints (faces a), P x)
    (hSpan : Submodule.span (ZMod 2) (Set.range fun a => faceRow (faces a) func) = ⊤)
    (hCross : ∀ c : Fin m → ZMod 2, c ≠ 0 →
      ∃ (rs cs : Fin 3 → Fin N) (Fmat : Fin 3 → Fin 3 → CoordFace N),
        (∀ a b : Fin 3, rs a ≠ cs b ∧ (Fmat a b).free = (Finset.univ.erase (rs a)).erase (cs b) ∧
          ∀ x ∈ facePoints (Fmat a b), P x) ∧
        det3Z2 (fun a b => ∑ j : Fin m, c j * faceRow (Fmat a b) func j) = 1)
    (B : B2Circuit N m) (hB : B.computesOn P func) :
    (N - 2) + m - 1 ≤ B.nonlinearGateCount :=
  Proofs.b2_nl_ge_add_sub_one_of_crossDet3_obstruction hN hm P func faces hDim hDom hSpan hCross B hB

/-- Infinite family `beyondSharpTarget D r` (`2 ≤ D`, `2 ≤ r`): every output bit lies in `PolyLe ((D - 2) + (r + r)) D`, while every `MCCircuit` and `B2Circuit` computing it uses at least `D + r - 1` nonlinear gates. -/
theorem beyondSharpTarget_mc_ge_add_sub_one (D r : ℕ) (hD : 2 ≤ D) (hr : 2 ≤ r) :
    (∀ k : Fin r, (fun z => boolToZ2 (beyondSharpTarget D r (by omega) z k)) ∈ PolyLe ((D - 2) + (r + r)) D) ∧
    (∀ C : MCCircuit ((D - 2) + (r + r)) r, C.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ C.mcSize) ∧
    (∀ B : B2Circuit ((D - 2) + (r + r)) r, B.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ B.nonlinearGateCount) :=
  Proofs.beyondSharpTarget_mc_ge_add_sub_one D r hD hr

/-- Every `MCCircuit` computing 8-bit modular multiplication modulo `253` on canonical valid pairs `0 ≤ x, y < 253` has `21 ≤ C.mcSize`. -/
theorem modMul_253_mc_ge_21_on_valid (C : MCCircuit (8 + 8) 8)
    (hC : C.computesOn (ValidModMulPair 8 253) (modMulBits 8 253)) :
    21 ≤ C.mcSize :=
  Proofs.modMul_253_mc_ge_21_on_valid C hC

/-- Every `B2Circuit` computing 8-bit modular multiplication modulo `253` on canonical valid pairs `0 ≤ x, y < 253` has `21 ≤ B.nonlinearGateCount`. -/
theorem modMul_253_b2_nl_ge_21_on_valid (B : B2Circuit (8 + 8) 8)
    (hB : B.computesOn (ValidModMulPair 8 253) (modMulBits 8 253)) :
    21 ≤ B.nonlinearGateCount :=
  Proofs.modMul_253_b2_nl_ge_21_on_valid B hB

/-- Every `MCCircuit` computing 9-bit modular multiplication modulo `509` on canonical valid pairs `0 ≤ x, y < 509` has `24 ≤ C.mcSize`. -/
theorem modMul_509_mc_ge_24_on_valid (C : MCCircuit (9 + 9) 9)
    (hC : C.computesOn (ValidModMulPair 9 509) (modMulBits 9 509)) :
    24 ≤ C.mcSize :=
  Proofs.modMul_509_mc_ge_24_on_valid C hC

/-- Every `B2Circuit` computing 9-bit modular multiplication modulo `509` on canonical valid pairs `0 ≤ x, y < 509` has `24 ≤ B.nonlinearGateCount`. -/
theorem modMul_509_b2_nl_ge_24_on_valid (B : B2Circuit (9 + 9) 9)
    (hB : B.computesOn (ValidModMulPair 9 509) (modMulBits 9 509)) :
    24 ≤ B.nonlinearGateCount :=
  Proofs.modMul_509_b2_nl_ge_24_on_valid B hB

/-- The `521` rotated coordinate faces `p521RotFace15` span `Fin 521 → ZMod 2` under `faceRow · p521MulBits`. -/
theorem p521_k15_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun s : Fin 521 => faceRow (p521RotFace15 s) p521MulBits) = ⊤ :=
  Proofs.p521_k15_faces_full_span

/-- Every `MCCircuit` computing `NIST P-521` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^521 - 1` has `1053 ≤ C.mcSize`. -/
theorem p521_modMul_mc_ge_1053_on_valid (C : MCCircuit (521 + 521) 521)
    (hC : C.computesOn ValidP521Pair p521MulBits) :
    1053 ≤ C.mcSize :=
  Proofs.p521_modMul_mc_ge_1053_on_valid C hC

/-- Every `MCCircuit` computing `NIST P-521` modular multiplication on all `(521 + 521)`-bit inputs has `1053 ≤ C.mcSize`. -/
theorem p521_modMul_mc_ge_1053 (C : MCCircuit (521 + 521) 521)
    (hC : C.computes p521MulBits) :
    1053 ≤ C.mcSize :=
  Proofs.p521_modMul_mc_ge_1053 C hC

/-- Every `B2Circuit` computing `NIST P-521` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^521 - 1` has `1053 ≤ B.nonlinearGateCount`. -/
theorem p521_modMul_b2_nl_ge_1053_on_valid (B : B2Circuit (521 + 521) 521)
    (hB : B.computesOn ValidP521Pair p521MulBits) :
    1053 ≤ B.nonlinearGateCount :=
  Proofs.p521_modMul_b2_nl_ge_1053_on_valid B hB

/-- Every `B2Circuit` computing `NIST P-521` modular multiplication on all `(521 + 521)`-bit inputs has `1053 ≤ B.nonlinearGateCount`. -/
theorem p521_modMul_b2_nl_ge_1053 (B : B2Circuit (521 + 521) 521)
    (hB : B.computes p521MulBits) :
    1053 ≤ B.nonlinearGateCount :=
  Proofs.p521_modMul_b2_nl_ge_1053 B hB

/-- The `256` coordinate faces `secp256k1Faces12` span `Fin 256 → ZMod 2` under `faceRow · secp256k1MulBits`. -/
theorem secp256k1_k12_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun i : Fin 256 => faceRow (secp256k1Faces12 i) secp256k1MulBits) = ⊤ :=
  Proofs.secp256k1_k12_faces_full_span

/-- Every `MCCircuit` computing Bitcoin `secp256k1` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^256 - 2^32 - 977` has `518 ≤ C.mcSize`. -/
theorem secp256k1_modMul_mc_ge_518_on_valid (C : MCCircuit (256 + 256) 256)
    (hC : C.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    518 ≤ C.mcSize :=
  Proofs.secp256k1_modMul_mc_ge_518_on_valid C hC

/-- Every `MCCircuit` computing Bitcoin `secp256k1` modular multiplication on all `(256 + 256)`-bit inputs has `518 ≤ C.mcSize`. -/
theorem secp256k1_modMul_mc_ge_518 (C : MCCircuit (256 + 256) 256)
    (hC : C.computes secp256k1MulBits) :
    518 ≤ C.mcSize :=
  Proofs.secp256k1_modMul_mc_ge_518 C hC

/-- Every `B2Circuit` computing Bitcoin `secp256k1` modular multiplication on canonical valid pairs `0 ≤ x, y < 2^256 - 2^32 - 977` has `518 ≤ B.nonlinearGateCount`. -/
theorem secp256k1_modMul_b2_nl_ge_518_on_valid (B : B2Circuit (256 + 256) 256)
    (hB : B.computesOn ValidSecp256k1Pair secp256k1MulBits) :
    518 ≤ B.nonlinearGateCount :=
  Proofs.secp256k1_modMul_b2_nl_ge_518_on_valid B hB

/-- Every `B2Circuit` computing Bitcoin `secp256k1` modular multiplication on all `(256 + 256)`-bit inputs has `518 ≤ B.nonlinearGateCount`. -/
theorem secp256k1_modMul_b2_nl_ge_518 (B : B2Circuit (256 + 256) 256)
    (hB : B.computes secp256k1MulBits) :
    518 ≤ B.nonlinearGateCount :=
  Proofs.secp256k1_modMul_b2_nl_ge_518 B hB

/-- Every `MCCircuit` computing a `d`-output Boolean map whose output bits are `𝔽₂`-linearly independent modulo `affSubspace m` satisfies `d ≤ C.mcSize`. -/
theorem mc_ge_d_of_indep_mod_aff {m d : ℕ} (F : (Fin m → Bool) → Fin d → Bool)
    (hFindep : ∀ c : Fin d → ZMod 2,
      linComb c (fun i x => boolToZ2 (F x i)) ∈ affSubspace m → c = 0)
    (C : MCCircuit m d) (hC : C.computes F) :
    d ≤ C.mcSize :=
  Proofs.mc_ge_d_of_indep_mod_aff F hFindep C hC

/-- For every odd prime `p ≥ 3`, `a ≠ 0`, and `b` in `ZMod p`, the quadratic Gauss sum has exact modulus `Real.sqrt p`. -/
theorem norm_sum_stdAddChar_quadratic_eq_sqrt
    {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    ‖∑ x : ZMod p, (ZMod.stdAddChar (a * x ^ 2 + b * x) : ℂ)‖ = Real.sqrt (p : ℝ) :=
  Proofs.norm_sum_stdAddChar_quadratic_eq_sqrt hp3 ha b

/-- Walsh-twisted quadratic exponential-sum bound over `[0, 2^m)` for an odd prime `p > 2^m`. -/
theorem quad_walsh_twist_le
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    {η : ZMod p} (hη : η ≠ 0) (u : Fin m → Bool) :
    ‖∑ x : Fin m → Bool, (z2SignR (bitInner u x) : ℂ) *
        (ZMod.stdAddChar (η * (bitDecode x : ZMod p) ^ 2) : ℂ)‖ ≤
      Real.sqrt (p : ℝ) * L1 :=
  Proofs.quad_walsh_twist_le hp3 h2mp hL1 hη u

/-- Walsh-twisted quadratic-preimage exponential-sum and DC bounds over `{t ∈ ZMod p : (t^2).val < 2^m}`. -/
theorem quad_preimage_walsh_twist_le
    {p m : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (h2mp : 2 ^ m < p)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (u : Fin m → Bool) :
    (∀ η : ZMod p, η ≠ 0 →
      ‖∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (z2SignR (bitInner u (bitEncode m (t ^ 2).val)) : ℂ) *
            (ZMod.stdAddChar (η * t) : ℂ)‖ ≤ Real.sqrt (p : ℝ) * L1) ∧
    ‖(∑ t ∈ Finset.univ.filter (fun t : ZMod p => (t ^ 2).val < 2 ^ m),
          (z2SignR (bitInner u (bitEncode m (t ^ 2).val)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤
      Real.sqrt (p : ℝ) * L1 :=
  Proofs.quad_preimage_walsh_twist_le hp3 h2mp hL1 u

/-- Walsh-twisted affine elliptic-curve exponential-sum and DC bounds over `ellipticAffSub p m a b`. -/
theorem elliptic_aff_walsh_twist_le
    {p n m : ℕ} [hp : Fact p.Prime] [NeZero p] (hp5 : 5 ≤ p) (h2mp : 2 ^ m < p)
    {a b : ZMod p} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    (hcard : (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b)).card = n - 1)
    (hn_le : n ≤ p + 1) (hhasse : (p + 1 - n) ^ 2 < 4 * p) (hn1 : 1 ≤ n)
    {L1 : ℝ} (hL1 : ∀ u : Fin m → Bool,
      (p : ℝ)⁻¹ * ∑ ξ : Fin p, ‖walshRieszSum u ((ξ.val : ℝ) / (p : ℝ))‖ ≤ L1)
    (u : Fin m → Bool) :
    (∀ η : ZMod p, η ≠ 0 →
      ‖∑ xy ∈ ellipticAffSub p m a b,
          (z2SignR (bitInner u (bitEncode m xy.1.val)) : ℂ) *
            (ZMod.stdAddChar (η * xy.2) : ℂ)‖ ≤ 4 * Real.sqrt (p : ℝ) * L1) ∧
    ‖(∑ xy ∈ ellipticAffSub p m a b,
          (z2SignR (bitInner u (bitEncode m xy.1.val)) : ℂ)) -
        (if u = fun _ => false then ((2 ^ m : ℕ) : ℂ) else 0)‖ ≤
      3 * Real.sqrt (p : ℝ) * L1 + 2 * Real.sqrt (p : ℝ) :=
  Proofs.elliptic_aff_walsh_twist_le hp5 h2mp hΔ hcard hn_le hhasse hn1 hL1 u

/-- Nonnegativity, domination inequality, and exact additive-character expansions of `pairedSineAgree` and `pairedSineMinor` on `ZMod p` for odd `p ≥ 5`. -/
theorem paired_sine_minorant {p : ℕ} [NeZero p] (hp5 : 5 ≤ p) (hodd : Odd p) (t : ZMod p) :
    0 ≤ pairedSineMinor p t ∧
    (t ≠ 0 →
      pairedSineMinor p t ≤
        z2SignR (boolToZ2 (decide (p < 2 * (evenTwin t).val))) *
          pairedSineAgree p t) ∧
    ((pairedSineAgree p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((halfFreq p + 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((halfFreq p - 1) * t) : ℂ) +
      (-(1 / 4 : ℂ)) * (ZMod.stdAddChar ((-(halfFreq p) + 1) * t) : ℂ) +
      (1 / 4 : ℂ) * (ZMod.stdAddChar ((-(halfFreq p) - 1) * t) : ℂ) ∧
    ((pairedSineMinor p t : ℝ) : ℂ) =
      (1 / 4 : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((1 : ZMod p) * t) : ℂ) +
      (-(1 / 16 : ℂ)) * (ZMod.stdAddChar ((-(1 : ZMod p)) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((2 : ZMod p) * t) : ℂ) +
      (-(1 / 8 : ℂ)) * (ZMod.stdAddChar ((-(2 : ZMod p)) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((3 : ZMod p) * t) : ℂ) +
      (1 / 16 : ℂ) * (ZMod.stdAddChar ((-(3 : ZMod p)) * t) : ℂ) :=
  Proofs.paired_sine_minorant hp5 hodd t

/-- Master arbitrary-depth `MCCircuit` and promise-masked `MAJ ∘ XOR` inequalities from bounded Walsh-twisted character sums and paired-sine weights. -/
theorem paired_sine_master_mc_and_maj
    {p m : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) {ι : Type*} [DecidableEq ι]
    (S_idx : Finset ι) (proj : ι → (Fin m → Bool)) (coord : ι → ZMod p)
    {B_nondc B_dc E_band : ℝ} (hBn_nn : 0 ≤ B_nondc) (hBd_nn : 0 ≤ B_dc) (hEb_nn : 0 ≤ E_band)
    (hnondc : ∀ (u : Fin m → Bool) (η : ZMod p), η ≠ 0 →
      ‖∑ i ∈ S_idx, (z2SignR (bitInner u (proj i)) : ℂ) *
        (ZMod.stdAddChar (η * coord i) : ℂ)‖ ≤ B_nondc)
    (hdc : ∀ u : Fin m → Bool,
      ‖(∑ i ∈ S_idx, (z2SignR (bitInner u (proj i)) : ℂ)) -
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
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if promise x then z2SignR (boolToZ2 (target x)) else 0) →
      (1 / 4 : ℝ) * (2 ^ m : ℝ) - ((1 / 4 : ℝ) * B_dc + (1 / 2 : ℝ) * B_nondc) - E_band ≤
        (s : ℝ) * (B_nondc + E_band)) :=
  Proofs.paired_sine_master_mc_and_maj hp5 S_idx proj coord hBn_nn hBd_nn hEb_nn hnondc hdc target promise hprom S_good hsub hgood_eq hband_err hband_min

/-- Pointwise bound `|Real.sin (2π y / secp256k1_p)| ≤ (2 ^ 220)⁻¹` on the band `secp256k1_p < 2 * y` and `y < 2 ^ 255`. -/
theorem secp_bit255_band_sin_le {y : ℕ} (hlo : secp256k1_p < 2 * y) (hhi : y < 2 ^ 255) :
    |Real.sin (2 * Real.pi * (y : ℝ) / (secp256k1_p : ℝ))| ≤ ((2 : ℝ) ^ 220)⁻¹ :=
  Proofs.secp_bit255_band_sin_le hlo hhi

/-- Arbitrary-depth `MC ≥ 22`, `B₂ NL ≥ 22`, and `MAJ ∘ XOR ≥ 3,900,000` lower bounds for `secpQuadLSB`. -/
theorem secp256k1_quad_lsb_floors :
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (secpQuadLSB x))) → 3_900_000 ≤ s) :=
  Proofs.secp256k1_quad_lsb_floors

/-- Arbitrary-depth `MC ≥ 22`, `B₂ NL ≥ 22`, and `MAJ ∘ XOR ≥ 3,900,000` lower bounds for `secpQuadMSB`. -/
theorem secp256k1_quad_msb_floors :
    (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (secpQuadMSB x))) → 3_900_000 ≤ s) :=
  Proofs.secp256k1_quad_msb_floors

/-- Arbitrary-depth `MC ≥ 47`, `B₂ NL ≥ 47`, and `MAJ ∘ XOR ≥ 180,000,000,000,000` lower bounds for `p521QuadLSB`. -/
theorem p521_quad_lsb_floors :
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (p521QuadLSB x))) → 180_000_000_000_000 ≤ s) :=
  Proofs.p521_quad_lsb_floors

/-- Arbitrary-depth `MC ≥ 47`, `B₂ NL ≥ 47`, and `MAJ ∘ XOR ≥ 180,000,000,000,000` lower bounds for `p521QuadMSB`. -/
theorem p521_quad_msb_floors :
    (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => z2SignR (boolToZ2 (p521QuadMSB x))) → 180_000_000_000_000 ≤ s) :=
  Proofs.p521_quad_msb_floors

/-- Arbitrary-depth `MC, B₂ NL ≥ 32` lower bounds for `secpQuadLow 32` and canonical full-width `secpQuadFull` on `bitDecode x < secp256k1_p`. -/
theorem secp256k1_quad_low32_and_full_mc_ge_32 :
    (∀ C : MCCircuit 255 32, C.computes (secpQuadLow 32) → 32 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 32, B.computes (secpQuadLow 32) → 32 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit 256 256,
      (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → C.eval x = secpQuadFull x) →
      32 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 256 256,
      (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → B.eval x = secpQuadFull x) →
      32 ≤ B.nonlinearGateCount) :=
  Proofs.secp256k1_quad_low32_and_full_mc_ge_32

/-- Arbitrary-depth `MC, B₂ NL ≥ 30` lower bounds for the 27-bit low output `secpQuadLow 27`. -/
theorem secp256k1_quad_low27_track25_sharing_ge_30 :
    (∀ C : MCCircuit 255 27, C.computes (secpQuadLow 27) → 30 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 27, B.computes (secpQuadLow 27) → 30 ≤ B.nonlinearGateCount) :=
  Proofs.secp256k1_quad_low27_track25_sharing_ge_30

/-- Arbitrary-depth `MC, B₂ NL ≥ 95` lower bounds for `p521QuadLow 95` and canonical full-width `p521QuadFull` on `bitDecode x < p521_p`. -/
theorem p521_quad_low95_and_full_mc_ge_95 :
    (∀ C : MCCircuit 520 95, C.computes (p521QuadLow 95) → 95 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 95, B.computes (p521QuadLow 95) → 95 ≤ B.nonlinearGateCount) ∧
    (∀ C : MCCircuit 521 521,
      (∀ x : Fin 521 → Bool, bitDecode x < p521_p → C.eval x = p521QuadFull x) →
      95 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 521 521,
      (∀ x : Fin 521 → Bool, bitDecode x < p521_p → B.eval x = p521QuadFull x) →
      95 ≤ B.nonlinearGateCount) :=
  Proofs.p521_quad_low95_and_full_mc_ge_95

/-- Arbitrary-depth `MC, B₂ NL ≥ 91` lower bounds for the 88-bit low output `p521QuadLow 88`. -/
theorem p521_quad_low88_track25_sharing_ge_91 :
    (∀ C : MCCircuit 520 88, C.computes (p521QuadLow 88) → 91 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 88, B.computes (p521QuadLow 88) → 91 ≤ B.nonlinearGateCount) :=
  Proofs.p521_quad_low88_track25_sharing_ge_91

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 21` and promise-masked `MAJ ∘ XOR ≥ 1,900,000` lower bounds for `secpSqrtEvenMSB` and `secpSqrtSmallLSB`. -/
theorem secp256k1_qr_sqrt_floors :
    (∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
        then z2SignR (boolToZ2 (secpSqrtEvenMSB y)) else 0) → 1_900_000 ≤ s) ∧
    (∀ C : MCCircuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
        then z2SignR (boolToZ2 (secpSqrtSmallLSB y)) else 0) → 1_900_000 ≤ s) := by
  have h := Proofs.secp256k1_qr_sqrt_floors
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  · intro s hs
    refine h.2.2.1 s (computedByMaj_congr hs fun y => ?_)
    by_cases hp : ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
  · intro s hs
    refine h.2.2.2.2.2 s (computedByMaj_congr hs fun y => ?_)
    by_cases hp : ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 46` and promise-masked `MAJ ∘ XOR ≥ 90,000,000,000,000` lower bounds for `p521SqrtEvenMSB` and `p521SqrtSmallLSB`. -/
theorem p521_qr_sqrt_floors :
    (∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
        then z2SignR (boolToZ2 (p521SqrtEvenMSB y)) else 0) → 90_000_000_000_000 ≤ s) ∧
    (∀ C : MCCircuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
        B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
        then z2SignR (boolToZ2 (p521SqrtSmallLSB y)) else 0) → 90_000_000_000_000 ≤ s) := by
  have h := Proofs.p521_qr_sqrt_floors
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  · intro s hs
    refine h.2.2.1 s (computedByMaj_congr hs fun y => ?_)
    by_cases hp : ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
  · intro s hs
    refine h.2.2.2.2.2 s (computedByMaj_congr hs fun y => ?_)
    by_cases hp : ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 19` and promise-masked `MAJ ∘ XOR ≥ 480,000` lower bounds for `secpLiftXEvenMSB` and `secpLiftXSmallLSB`. -/
theorem secp256k1_forward_lift_x_floors :
    (∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
        then z2SignR (boolToZ2 (secpLiftXEvenMSB x)) else 0) → 480_000 ≤ s) ∧
    (∀ C : MCCircuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 255 1,
      (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
        then z2SignR (boolToZ2 (secpLiftXSmallLSB x)) else 0) → 480_000 ≤ s) := by
  have h := Proofs.secp256k1_forward_lift_x_floors
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  · intro s hs
    refine h.2.2.1 s (computedByMaj_congr hs fun x => ?_)
    by_cases hp : ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
  · intro s hs
    refine h.2.2.2.2.2 s (computedByMaj_congr hs fun x => ?_)
    by_cases hp : ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]

/-- Promise-domain arbitrary-depth `MC, B₂ NL ≥ 44` and promise-masked `MAJ ∘ XOR ≥ 22,000,000,000,000` lower bounds for `p521DecompressEvenMSB` and `p521DecompressSmallLSB`. -/
theorem p521_forward_decompress_floors :
    (∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
        then z2SignR (boolToZ2 (p521DecompressEvenMSB x)) else 0) →
      22_000_000_000_000 ≤ s) ∧
    (∀ C : MCCircuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ C.mcSize) ∧
    (∀ B : B2Circuit 520 1,
      (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)) →
        B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ B.nonlinearGateCount) ∧
    (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
      (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
        then z2SignR (boolToZ2 (p521DecompressSmallLSB x)) else 0) →
      22_000_000_000_000 ≤ s) := by
  have h := Proofs.p521_forward_decompress_floors
  refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  · intro s hs
    refine h.2.2.1 s (computedByMaj_congr hs fun x => ?_)
    by_cases hp : ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
  · intro s hs
    refine h.2.2.2.2.2 s (computedByMaj_congr hs fun x => ?_)
    by_cases hp : ∃ y : ZMod p521_p, y ≠ 0 ∧
        y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) +
          (p521_b : ZMod p521_p)
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]

/-- Zero-hypothesis conjunction bundling the main Front A and Front B circuit lower bounds. -/
theorem track38_master_capstone :
    (∀ (D r : ℕ) (_hD : 2 ≤ D) (hr : 2 ≤ r),
      (∀ k : Fin r, (fun z => boolToZ2 (beyondSharpTarget D r (by omega) z k)) ∈ PolyLe ((D - 2) + (r + r)) D) ∧
      (∀ C : MCCircuit ((D - 2) + (r + r)) r, C.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ C.mcSize) ∧
      (∀ B : B2Circuit ((D - 2) + (r + r)) r, B.computes (beyondSharpTarget D r (by omega)) → D + r - 1 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit (8 + 8) 8, C.computesOn (ValidModMulPair 8 253) (modMulBits 8 253) → 21 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (8 + 8) 8, B.computesOn (ValidModMulPair 8 253) (modMulBits 8 253) → 21 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit (9 + 9) 9, C.computesOn (ValidModMulPair 9 509) (modMulBits 9 509) → 24 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (9 + 9) 9, B.computesOn (ValidModMulPair 9 509) (modMulBits 9 509) → 24 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit (521 + 521) 521, C.computesOn ValidP521Pair p521MulBits → 1053 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (521 + 521) 521, B.computesOn ValidP521Pair p521MulBits → 1053 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit (256 + 256) 256, C.computesOn ValidSecp256k1Pair secp256k1MulBits → 518 ≤ C.mcSize) ∧
     (∀ B : B2Circuit (256 + 256) 256, B.computesOn ValidSecp256k1Pair secp256k1MulBits → 518 ≤ B.nonlinearGateCount)) ∧
    ((∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadLSB x) → 22 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (secpQuadLSB x))) → 3_900_000 ≤ s) ∧
     (∀ C : MCCircuit 255 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = secpQuadMSB x) → 22 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (secpQuadMSB x))) → 3_900_000 ≤ s) ∧
     (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadLSB x) → 47 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (p521QuadLSB x))) → 180_000_000_000_000 ≤ s) ∧
     (∀ C : MCCircuit 520 1, (∀ x, C.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 1, (∀ x, B.eval x ⟨0, Nat.zero_lt_one⟩ = p521QuadMSB x) → 47 ≤ B.nonlinearGateCount) ∧
     (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s (fun x => z2SignR (boolToZ2 (p521QuadMSB x))) → 180_000_000_000_000 ≤ s)) ∧
    ((∀ C : MCCircuit 255 32, C.computes (secpQuadLow 32) → 32 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 32, B.computes (secpQuadLow 32) → 32 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 256 256, (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → C.eval x = secpQuadFull x) → 32 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 256 256, (∀ x : Fin 256 → Bool, bitDecode x < secp256k1_p → B.eval x = secpQuadFull x) → 32 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 255 27, C.computes (secpQuadLow 27) → 30 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 255 27, B.computes (secpQuadLow 27) → 30 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 520 95, C.computes (p521QuadLow 95) → 95 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 95, B.computes (p521QuadLow 95) → 95 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 521 521, (∀ x : Fin 521 → Bool, bitDecode x < p521_p → C.eval x = p521QuadFull x) → 95 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 521 521, (∀ x : Fin 521 → Bool, bitDecode x < p521_p → B.eval x = p521QuadFull x) → 95 ≤ B.nonlinearGateCount) ∧
     (∀ C : MCCircuit 520 88, C.computes (p521QuadLow 88) → 91 ≤ C.mcSize) ∧
     (∀ B : B2Circuit 520 88, B.computes (p521QuadLow 88) → 91 ≤ B.nonlinearGateCount)) ∧
    (((∀ C : MCCircuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtEvenMSB y) → 21 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
          then z2SignR (boolToZ2 (secpSqrtEvenMSB y)) else 0) → 1_900_000 ≤ s) ∧
      (∀ C : MCCircuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ y : Fin 255 → Bool, (∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = secpSqrtSmallLSB y) → 21 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod secp256k1_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod secp256k1_p)
          then z2SignR (boolToZ2 (secpSqrtSmallLSB y)) else 0) → 1_900_000 ≤ s)) ∧
     ((∀ C : MCCircuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtEvenMSB y) → 46 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
          then z2SignR (boolToZ2 (p521SqrtEvenMSB y)) else 0) → 90_000_000_000_000 ≤ s) ∧
      (∀ C : MCCircuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          C.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ y : Fin 520 → Bool, (∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)) →
          B.eval y ⟨0, Nat.zero_lt_one⟩ = p521SqrtSmallLSB y) → 46 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun y => if ∃ t : ZMod p521_p, t ≠ 0 ∧ t ^ 2 = (bitDecode y : ZMod p521_p)
          then z2SignR (boolToZ2 (p521SqrtSmallLSB y)) else 0) → 90_000_000_000_000 ≤ s))) ∧
    (((∀ C : MCCircuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXEvenMSB x) → 19 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
          then z2SignR (boolToZ2 (secpLiftXEvenMSB x)) else 0) → 480_000 ≤ s) ∧
      (∀ C : MCCircuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 255 1,
        (∀ x : Fin 255 → Bool, (∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = secpLiftXSmallLSB x) → 19 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod secp256k1_p, y ≠ 0 ∧ y ^ 2 = (bitDecode x : ZMod secp256k1_p) ^ 3 + 7
          then z2SignR (boolToZ2 (secpLiftXSmallLSB x)) else 0) → 480_000 ≤ s)) ∧
     ((∀ C : MCCircuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressEvenMSB x) → 44 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)
          then z2SignR (boolToZ2 (p521DecompressEvenMSB x)) else 0) → 22_000_000_000_000 ≤ s) ∧
      (∀ C : MCCircuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          C.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ C.mcSize) ∧
      (∀ B : B2Circuit 520 1,
        (∀ x : Fin 520 → Bool, (∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)) →
          B.eval x ⟨0, Nat.zero_lt_one⟩ = p521DecompressSmallLSB x) → 44 ≤ B.nonlinearGateCount) ∧
      (∀ s : ℕ, ComputedByMajOfPolyDeg 1 s
        (fun x => if ∃ y : ZMod p521_p, y ≠ 0 ∧
          y ^ 2 = (bitDecode x : ZMod p521_p) ^ 3 + (-3 : ZMod p521_p) * (bitDecode x : ZMod p521_p) + (p521_b : ZMod p521_p)
          then z2SignR (boolToZ2 (p521DecompressSmallLSB x)) else 0) → 22_000_000_000_000 ≤ s))) :=
  ⟨fun D r hD hr => Proofs.beyondSharpTarget_mc_ge_add_sub_one D r hD hr,
   ⟨Proofs.modMul_253_mc_ge_21_on_valid, Proofs.modMul_253_b2_nl_ge_21_on_valid,
    Proofs.modMul_509_mc_ge_24_on_valid, Proofs.modMul_509_b2_nl_ge_24_on_valid⟩,
   ⟨Proofs.p521_modMul_mc_ge_1053_on_valid, Proofs.p521_modMul_b2_nl_ge_1053_on_valid⟩,
   ⟨Proofs.secp256k1_modMul_mc_ge_518_on_valid, Proofs.secp256k1_modMul_b2_nl_ge_518_on_valid⟩,
   ⟨Proofs.secp256k1_quad_lsb_floors.1, Proofs.secp256k1_quad_lsb_floors.2.1, Proofs.secp256k1_quad_lsb_floors.2.2,
    Proofs.secp256k1_quad_msb_floors.1, Proofs.secp256k1_quad_msb_floors.2.1, Proofs.secp256k1_quad_msb_floors.2.2,
    Proofs.p521_quad_lsb_floors.1, Proofs.p521_quad_lsb_floors.2.1, Proofs.p521_quad_lsb_floors.2.2,
    Proofs.p521_quad_msb_floors.1, Proofs.p521_quad_msb_floors.2.1, Proofs.p521_quad_msb_floors.2.2⟩,
   ⟨Proofs.secp256k1_quad_low32_and_full_mc_ge_32.1, Proofs.secp256k1_quad_low32_and_full_mc_ge_32.2.1,
    Proofs.secp256k1_quad_low32_and_full_mc_ge_32.2.2.1, Proofs.secp256k1_quad_low32_and_full_mc_ge_32.2.2.2,
    Proofs.secp256k1_quad_low27_track25_sharing_ge_30.1, Proofs.secp256k1_quad_low27_track25_sharing_ge_30.2,
    Proofs.p521_quad_low95_and_full_mc_ge_95.1, Proofs.p521_quad_low95_and_full_mc_ge_95.2.1,
    Proofs.p521_quad_low95_and_full_mc_ge_95.2.2.1, Proofs.p521_quad_low95_and_full_mc_ge_95.2.2.2,
    Proofs.p521_quad_low88_track25_sharing_ge_91.1, Proofs.p521_quad_low88_track25_sharing_ge_91.2⟩,
   ⟨secp256k1_qr_sqrt_floors, p521_qr_sqrt_floors⟩,
   ⟨secp256k1_forward_lift_x_floors, p521_forward_decompress_floors⟩⟩

end BeyondDegUnaryEC
