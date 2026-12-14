module

public import RhoFloor.Frontier.Track45CodeMC
public import RhoFloor.Frontier.Track45WalshUpgrade

/-!
# Track 45. Boolean multiplicative complexity
Only the Walsh statements quantify over unrestricted circuits. The other
lower bounds specify the permitted depth, operand forms and wire degrees.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track45
open Module RhoFloor.Frontier.Track38

/-- A single theorem collecting the structural lemmas, circuit bounds,
realizations and counterexamples. The free parameters are universally bound. -/
theorem track45_master_capstone :
    -- Geometry and shortening
    (∀ (k : ℕ) (T : V (3*k) → Bil (V (3*k))),
      (∀ x y z, T x y z = T y x z) → (∀ x y z, T x y z = T x z y) →
      (∀ x y, T x y y = 0) → (∀ w ≠ 0, 2*k ≤ altRank (sliceBilin T w)) →
      ∀ U : Submodule F (V (3*k)), (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, T x y z = 0) →
        finrank F U ≤ 2*k ∧ (finrank F U = 2*k → ∀ w ∉ U,
          altRank (pullBilin U.subtype (sliceBilin T w)) = 2*k)) ∧
    (∀ (m b d : ℕ) (S : Submodule F (Fin m → V b)), 1 ≤ b → 1 ≤ d →
      (∀ x ∈ S, x ≠ 0 → d ≤ wt x) →
      let q := 2^b
      let a := min m ((q*d-1)/(q-1))
      2^(finrank F S - b*(m-a)) * (q*d - (q-1)*a) ≤ q*d) ∧
    -- Bilinear-linear gates, with the full high-rank and division hypotheses separated
    (∀ (k : ℕ), 1 ≤ k → ∀ C : MCCircuit (3*k) 1,
      BilinearLinearDepth2 C → High k (output C 0) →
      20*k ≤ 6*C.mcSize + 3*Nat.log 2 (4*k) + 6) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ t : Tri k, NoZeroPairs t → ∀ C : MCCircuit (3*k) 1,
      BilinearLinearDepth2 C → output C 0 = triple t →
      20*k ≤ 6*C.mcSize + 3*Nat.log 2 (4*k) + 6 ∧ (3 ≤ k → 3*k ≤ C.mcSize)) ∧
    -- Exact minima
    ((∀ C : MCCircuit (3*3) 1, BilinearLinearDepth2 C →
      C.computes (trGF2kTripleMul 3 (by decide)) → 9 ≤ C.mcSize) ∧
     (∃ C : MCCircuit (3*3) 1, C.mcSize = 9 ∧ BilinearLinearDepth2 C ∧
      C.computes (trGF2kTripleMul 3 (by decide)))) ∧
    ((∀ C : MCCircuit (3*2) 1, mcCircuit_multDepth C ≤ 2 →
      C.computes (trGF2kTripleMul 2 (by decide)) → 5 ≤ C.mcSize) ∧
     (∃ C : MCCircuit (3*2) 1, C.mcSize = 5 ∧ BilinearLinearDepth2 C ∧
      C.computes (trGF2kTripleMul 2 (by decide)))) ∧
    -- Cubic wires and general depth two
    (∀ (n : ℕ) (f g : V n → F), Quad f → Quad g → Cubic (fun x => f x*g x) →
      ¬ Simple (pol f) → ¬ Simple (pol g) → ∀ u v x y, pf (pol (fun z => f z + g z)) u v x y = 0) ∧
    (∀ (n : ℕ) (C : MCCircuit n 1), mcCircuit_multDepth C ≤ 2 → IsDeg3Program C.prog →
      ∃ c, Collapse (layerFun C.prog 1) (output C 0) c) ∧
    (∀ (n : ℕ) (C : MCCircuit n 1), mcCircuit_multDepth C ≤ 2 → IsDeg3Program C.prog →
      ∃ a b c : Layer C.prog 1 → Form n, (∀ i, pol (layerFun C.prog 1 i) = wedge (a i) (b i)) ∧
        Quad (fun z => output C 0 z + ∑ i, a i z * b i z * c i z)) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ C : MCCircuit (3*k) 1, mcCircuit_multDepth C ≤ 2 →
      High k (output C 0) → ∀ c, Collapse (layerFun C.prog 1) (output C 0) c →
      45*k ≤ 21*progLayerCount C.prog 1 + 7*Nat.log 2 (8*k) + 21) ∧
    (∀ (k : ℕ) (C : MCCircuit (3*k) 1), mcCircuit_multDepth C ≤ 2 → High k (output C 0) →
      3*k-1 ≤ 2*progLayerCount C.prog 1) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (C : MCCircuit (3*k) 1),
      C.computes (trGF2kTripleMul k hk) → mcCircuit_multDepth C ≤ 2 →
      3*k-1 ≤ 2*progLayerCount C.prog 1 ∧
      (IsDeg3Program C.prog → 45*k ≤ 21*progLayerCount C.prog 1 + 7*Nat.log 2 (8*k) + 21) ∧
      (oneLinear C.prog → 20*k ≤ 6*C.mcSize + 3*Nat.log 2 (4*k) + 6 ∧
        (3 ≤ k → 3*k ≤ C.mcSize))) ∧
    -- Unrestricted circuits
    (∀ (n : ℕ) (C : MCCircuit n 1) (a : Bits n),
      (2:ℤ)^(n-C.mcSize) ∣ walshSum (fun x => C.eval x 0) a) ∧
    (∀ (D r : ℕ), 2 ≤ D → ∀ (_hr : 2 ≤ r) (C : MCCircuit ((D-2)+(r+r)) r),
      C.computes (beyondSharpTarget D r (by omega)) → D+2*r-3 ≤ C.mcSize) ∧
    (∀ (D r : ℕ), 2 ≤ D → ∀ (_hr : 2 ≤ r) (B : B2Circuit ((D-2)+(r+r)) r),
      B.computes (beyondSharpTarget D r (by omega)) → D+2*r-3 ≤ B.nonlinearGateCount) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (C : MCCircuit (3*k) 1),
      C.computes (trGF2kTripleMul k hk) → 2*k ≤ C.mcSize) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (B : B2Circuit (3*k) 1),
      B.computes (trGF2kTripleMul k hk) → 2*k ≤ B.nonlinearGateCount) ∧
    -- The grid quotient and the mixed-gate identity
    (∀ (k : ℕ) (hk : 1 ≤ k) (C : MCCircuit (k+k) k), mcCircuit_multDepth C ≤ 2 →
      PureVariable C → C.computes (gfMulBits k hk) →
      let S := (LinearMap.pi (maskForm C)).range
      finrank F S = k ∧ (∀ v ∈ S, v ≠ 0 → (k+1)/2 ≤ wt v) ∧
      2*k - Nat.clog 2 k - 1 ≤ progLayerCount C.prog 2) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (C : MCCircuit (k+k) k), mcCircuit_multDepth C ≤ 2 →
      PureVariable C → C.computes (gfMulBits k hk) →
      griesmer k ((k+1)/2) ≤ progLayerCount C.prog 2) ∧
    (∀ (k : ℕ) (hk : 1 ≤ k) (C : MCCircuit (k+k) k), mcCircuit_multDepth C ≤ 2 →
      C.computes (gfMulBits k hk) → ∀ W, OperandChoices C W → ∀ c ≠ 0,
      ∃ E : V (k+k) ≃ₗ[F] Dual F (V (k+k)),
        (∀ x y, E x y = pol (fun z => dot c (fun o => output C o z)) x y) ∧
        altRank (pullBilin W.dualCoannihilator.subtype E.toLinearMap) + 2*finrank F W =
          2*k + altRank (gram E W) ∧
        2*k + altRank (gram E W) ≤ 2*(wt (fun u => maskForm C u c) + finrank F W)) ∧
    -- Negative controls
    (chain.mcSize = 3 ∧ mcCircuit_multDepth chain = 3 ∧ progLayerCount chain.prog 1 = 1 ∧
      progLayerCount chain.prog 2 = 1 ∧ progLayerCount chain.prog 3 = 1 ∧
      sympRank (diff (unitVec 0) (output chain 0)) = 4) ∧
    (hidden.mcSize = 4 ∧ mcCircuit_multDepth hidden = 3 ∧ outWeight hidden = 1 ∧
      output hidden 0 = twoPairs ∧ sympRank (output hidden 0) = 4 ∧
      ∀ C : MCCircuit 5 1, output C 0 = twoPairs → 2 ≤ C.mcSize) ∧
    (∀ (k : ℕ) (a b : V k),
      let P := (Matrix.diagonal a).transpose * (1 : Matrix (Fin k) (Fin k) F) * Matrix.diagonal b
      P + P.transpose = 0) :=
  ⟨fun _ => maximal_isotropic_rigidity,
   fun _ _ _ => shortened_additive_plotkin,
   fun _ hk _ => bilinearLinearDepth2_codeMC_plotkin_all_k hk,
   fun _ hk _ ht _ => tripartite_codeMC hk ht,
   bilinearLinearDepth2_trF8_eq_9, general_depth2_trF4_eq_5,
   fun _ _ _ => pfaffian_sum_zero,
   fun _ _ => deg3_depth2_pfaffian_collapse,
   fun _ _ => trilinear_mod_quad,
   fun _ hk _ h hf _ => trilinear_rank_ge_fifteen_sevenths_k hk h hf,
   fun _ _ => general_depth2_layer1_ge_three_halves_k,
   fun _ hk _ => trace_depth2_bounds hk,
   fun _ => walsh_two_adic_divisibility_mc,
   beyondSharpTarget_unrestricted_mc_ge_D_add_2r_sub_3,
   beyondSharpTarget_unrestricted_b2_ge_D_add_2r_sub_3,
   fun _ => trGF2kTripleMul_unrestricted_mc_ge_two_k,
   fun _ => trGF2kTripleMul_unrestricted_b2_ge_two_k,
   fun _ hk _ => pureVariableIdealQuotient hk,
   fun _ hk _ => pureVariable_griesmer hk,
   fun _ hk _ h he _ hw _ => mixed_gram_code hk h he hw,
   depth3_chain_obstruction, output_weight_one_obstruction,
   fun _ => gram_zero_diagonal⟩

end RhoFloor.Frontier.Track45
