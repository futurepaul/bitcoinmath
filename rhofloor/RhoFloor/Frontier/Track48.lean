module

public import RhoFloor.Frontier.Track48PartRankUniversal
public import RhoFloor.Frontier.Track48SquareFreeQIdeal
public import RhoFloor.Frontier.Track48UnstructuredDeg8MM
public import RhoFloor.Frontier.Track48VarietyMM

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track48

open scoped BigOperators Matrix
open Module Submodule AlternatingMap
open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track30 RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36 RhoFloor.Frontier.Track39 RhoFloor.Frontier.Track42
open RhoFloor.Frontier.Track44

noncomputable section

local notation "F" => ZMod 2
local notation "dim" => Module.finrank F
local notation "V₄" => (Fin 4 → F)

universe u v

/-- The complete Track 48 statements. Each factor is the type of the
corresponding public theorem, including its own hypotheses. -/
theorem track48_master_capstone :
    -- curryIter_wedge_all_products
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {n m a b : ℕ} (_ : m < a) (_ : m < b)
    (h : a+b = n+m) (A : AltFormOn E a) (B : AltFormOn E b) (v : Fin m → E),
      HasPartRankLe (curryIter v ((wedgeAlt A B).domDomCongr (finCongr h))) (2^m)) ∧
    -- leibniz_partRank_lt
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {p k : ℕ} (_ : 1 ≤ p) (_ : p < k)
    (B : AltFormOn E k) (A : AltFormOn E p) (v : Fin p → E),
      HasPartRankLe (curryIter v (wedgeAlt B A) + A v • B) (2^p-1)) ∧
    -- leibniz_partRank_eq
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {k : ℕ} (_ : 2 ≤ k) (B U : AltFormOn E k) (v : Fin k → E),
      HasPartRankLe (curryIter v (wedgeAlt B U) + B v • U + U v • B) (2^k-2)) ∧
    -- universal_mixed_bidegree_partRank_decoupling
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {s r p k : ℕ}
    (_ : 1 ≤ p) (_ : p < k) (B : Fin s → AltFormOn E k)
    (_ : ∀ c : Fin s → F, c ≠ 0 → (2^p-1)*s+2^p*r+1 ≤ partRank (∑ i, c i • B i))
    (A : Fin s → AltFormOn E p) (D : Fin r → AltFormOn E (p+k))
    (_ : ∀ i, ∃ (a b : ℕ) (h : a+b=p+k) (X : AltFormOn E a) (Y : AltFormOn E b),
      p < a ∧ p < b ∧ D i = (wedgeAlt X Y).domDomCongr (finCongr h))
    (_ : ∑ i, wedgeAlt (A i) (B i) + ∑ i, D i = 0),
      ∀ i, A i = 0) ∧
    -- all_s_p_k_lower_deg_partRank_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {s p k : ℕ} (_ : 1 ≤ p) (_ : p < k)
    (B : Fin s → AltFormOn E k)
    (_ : ∀ c : Fin s → F, c ≠ 0 → (2^p-1)*s+1 ≤ partRank (∑ i, c i • B i))
    (A : Fin s → AltFormOn E p) (_ : ∑ i, wedgeAlt (A i) (B i) = 0),
      ∀ i, A i = 0) ∧
    -- single_form_all_k_partRank_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {k : ℕ} (_ : 2 ≤ k) (B : AltFormOn E k)
    (_ : 2^k-1 ≤ partRank B) (U : AltFormOn E k) (_ : wedgeAlt B U = 0),
      U = 0 ∨ U = B) ∧
    -- single_form_kernel_dim
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {k : ℕ} (_ : 2 ≤ k) (B : AltFormOn E k)
    (_ : 2^k-1 ≤ partRank B),
      dim (LinearMap.ker (wedgeBy B k)) = 1) ∧
    -- single_cubic_sliceRank_rigidity_7
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] (B : AltFormOn E 3) (_ : 7 ≤ sliceRank B)
    (U : AltFormOn E 3) (_ : wedgeAlt B U = 0),
      U = 0 ∨ U = B) ∧
    -- universal_all_s_k_partRank_koszul_rigidity
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {s k : ℕ} (_ : 2 ≤ k) (τ : Fin s → AltFormOn E k)
    (_ : ∀ c : Fin s → F, c ≠ 0 → (2^k-2)*s*(s+1)+1 ≤ partRank (∑ i, c i • τ i)),
      (∀ u : Fin s → AltFormOn E k, ∑ i, wedgeAlt (τ i) (u i) = 0 →
      ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
        ∀ i, u i = ∑ j, C i j • τ j) ∧
    dim (LinearMap.ker (multiWedgeAlt τ)) = s*(s+1)/2) ∧
    -- naslund_diag_tensor_partRank
    (∀ {X : Type u} {I : Type v} {k : ℕ} (_ : 1 ≤ k) (S : Finset X) (J : Finset I)
    (f : I → (Fin k → X) → F) (_ : ∀ i ∈ J, TensorSplit (f i))
    (_ : ∀ x, ∑ i ∈ J, f i x = diagonalTensor S x),
      S.card ≤ J.card) ∧
    -- diagonal_partRank_bound
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {X : Type v} {k : ℕ} (_ : 2 ≤ k) (w : AltFormOn E k)
    (S : Finset X) (e : Fin k → X → E)
    (_ : ∀ x, w (fun j => e j (x j)) = diagonalTensor S x),
      S.card ≤ partRank w * k.choose (k/2)) ∧
    -- nonvacuity_all_s_k_partRank
    (∀ (s k T : ℕ) (_ : 1 ≤ s) (_ : 2 ≤ k),
      ∃ (N : ℕ) (B : Fin s → AltFormOn (Fin N → F) k),
      ∀ c : Fin s → F, c ≠ 0 → T ≤ partRank (∑ i, c i • B i)) ∧
    -- gammaTwo_partRank_le_half_m
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] (m : ℕ) (a b : Fin m → AltFormOn E 1),
      partRank (gammaTwo (altFormToAlt2 (∑ i, wedgeAlt (a i) (b i)))) ≤ m/2) ∧
    -- pointwise_vanishing_span_counterexample_gr24
    (∃ (B : Fin 3 → AltFormOn V₄ 2) (U : AltFormOn V₄ 2), LinearIndependent F B ∧
      (∀ v, (∀ i, B i v = 0) → U v = 0) ∧ U ∉ span F (Set.range B)) ∧
    -- universal_squarefree_Q_ideal
    (∀ {N r d p : ℕ} (_ : 1 ≤ d)
    (Q : Fin r → Alt2FormOn (Fin N → F)) (_ : RegularQ Q (2*(d+p-1)*r+2))
    (a : QSet r d → ExtAlg N) (_ : ∀ i, ExtAlg.IsHomog p (a i))
    (_ : qfoldWedge (quadSymbol Q) a = 0) (i : QSet r d),
      InQIdeal Q Finset.univ p (a i)) ∧
    -- squarefree_Q_ideal_pullback
    (∀ {N r p : ℕ} (Q : Fin r → Alt2FormOn (Fin N → F))
    (S T : Finset (Fin r)) (_ : Disjoint S T)
    (_ : RegularQ Q (2*(2*S.card+p-2)*r+2))
    (x : ExtAlg N) (_ : ExtAlg.IsHomog p x)
    (_ : InQIdeal Q T (2*S.card+p) (x * ∏ i ∈ S, quadSymbol Q i)),
      InQIdeal Q (S ∪ T) p x) ∧
    -- deg6_triple_quad_4r_cut_bound
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {r n : ℕ} (Q : Fin r → AltFormOn E 2)
    (A B : Fin n → AltFormOn E 3) (_ : ∑ i, wedgeAlt (A i) (B i) ∈ tripleSpace Q)
    (v : Fin 3 → E),
      sliceRank (combine B (fun i => A i v) + combine A (fun i => B i v)) ≤ 6*n + 4*r) ∧
    -- rim_wall_48A_abstract_deg4_non_collapsible
    (∀ (R : ℕ) (_ : 3 ≤ R),
      ∃ q : Fin 3 → (Fin (2*R*3) → F) → F,
      (∀ i, IsDegLe 2 (q i)) ∧
      (∀ i, IsDegLe 4 (wallQuartics q i) ∧ ¬IsDegLe 3 (wallQuartics q i)) ∧
      wallQuartics q 0 * wallQuartics q 0 + wallQuartics q 1 * wallQuartics q 2 = q 0 ∧
      ∀ W : Submodule F (Fin (2*R*3) → F), 2*R*3 - dim W ≤ 3*R-4 →
        ∀ (d : F) (c : Fin 3 → F), ¬∀ x : W, q 0 x.val = d + ∑ i, c i * wallQuartics q i x.val) ∧
    -- deg8_relation4_cascade_step
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {r n : ℕ} (R : Submodule F (E → F)) (_ : ∀ f ∈ R, IsDegLe 3 f)
    (W : Submodule F E) (Q : Fin r → E → F)
    (_ : HighPool W Q (2*(cascadeCost n r + 5*r)+2))
    (A B : Fin n → E → F) (_ : ∀ i, A i ∈ R) (_ : ∀ i, B i ∈ R)
    (f : E → F) (_ : IsDegLe 4 f) (_ : PairRep W Q 4 (f + prodSum A B)),
      ∃ (V : Submodule F E) (u : E → F) (G H : Fin n → E → F),
      V ≤ W ∧ dim W - dim V ≤ cascadeCost n r ∧ u ∈ R ∧
      (∀ i, G i ∈ R) ∧ (∀ i, H i ∈ R) ∧ (∀ i, onSpace V 2 (G i)) ∧
      (∀ i, onSpace V 2 (H i)) ∧ PairRep V Q 0 (f + (u + prodSum G H))) ∧
    -- chronological_quad_pool_peeling
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] (G : ℕ → Submodule F (E → F)) (_ : Monotone G)
    (k a b : ℕ) (S : Finset (E → F)) (W : Submodule F E)
    (_ : ∀ f ∈ S, f ∈ G k) (_ : ∀ f ∈ S, onSpace W 2 f),
      ∃ (V : Submodule F E) (U : Finset (E → F)), V ≤ W ∧ U ⊆ S ∧
      2*(dim W-dim V) + poolPotential a b U.card ≤ poolPotential a b S.card ∧
      HighPool V (pool U) (2*(a*U.card+b)+2) ∧
      ∀ j, PoolRep W (G j) S ≤ PoolRep V (G j) U) ∧
    -- unstructured_deg8_quartic_quartic_collapse_to_deg3
    (∀ {N m t₈ : ℕ}
    (P : MCProgram N m) (_ : IsDeg3OrArbitraryQuarticQuarticProgram t₈ P),
      ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ unstructuredDeg8CutBudget t₈ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1)) ∧
    -- track48_unstructured_deg8_mm
    (∀ {n t₈ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (_ : C.computes (f2MM n))
    (_ : IsDeg3OrArbitraryQuarticQuarticProgram t₈ C.program),
      f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg8CutBudget t₈))) ≤
      3150 * C.mcSize) ∧
    -- track48_unstructured_deg8_matsq_quarter_nsq
    (∀ {n t₈ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (_ : C.computes (f2MatSq n))
    (_ : IsDeg3OrArbitraryQuarticQuarticProgram t₈ C.program),
      f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg8CutBudget t₈))) ≤
      3150 * C.mcSize) ∧
    -- reed_muller_min_weight
    (∀ {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {d : ℕ} {f : E → F}
    (_ : IsDegLe d f) (_ : ∃ x, f x ≠ 0),
      2^(dim E-d) ≤ Nat.card {x // f x ≠ 0}) ∧
    -- warning_f2_variety_card
    (∀ {E : Type u} [AddCommGroup E] [Module F E] {r : ℕ} [FiniteDimensional F E] (q : Fin r → E → F)
    (d : Fin r → ℕ) (_ : ∀ i, IsDegLe (d i) (q i)) (_ : ∃ x, ∀ i, q i x = 0),
      2^(dim E - ∑ i, d i) ≤ Nat.card {x // ∀ i, q i x = 0}) ∧
    -- determinantal_min_deg_sq_floor
    (∀ (m n k : ℕ),
      DegreeFloor (detSet m n k) ((n-k)*(m-k))) ∧
    -- determinantal_upper
    (∀ (m n k : ℕ),
      ∃ g : Mat48 m n → F, IsDegLe (n*(m-k)) g ∧ (∃ A, g A ≠ 0) ∧
      ∀ A, g A ≠ 0 → A ∈ detSet m n k) ∧
    -- determinantal_min_deg_k0
    (∀ (m n : ℕ),
      ExactDegree (detSet m n 0) (n*m)) ∧
    -- determinantal_min_deg_k1
    (∀ (m n : ℕ) (_ : 1 ≤ m) (_ : m ≤ n),
      ExactDegree (detSet m n 1) (n*(m-1))) ∧
    -- determinantal_min_deg_km1
    (∀ (m n : ℕ) (_ : 1 ≤ m) (_ : m ≤ n),
      ExactDegree (detSet m n (m-1)) n) ∧
    -- determinantal_min_deg_rect_lift
    (∀ (m n k : ℕ) (_ : m ≤ n) (_ : 1 ≤ k) (_ : k < m)
    (_ : DegreeFloor (detSet m n k) (n*(m-k)))
    (_ : DegreeFloor (detSet m n (k-1)) (n*(m-(k-1)))),
      ExactDegree (detSet m (n+1) k) ((n+1)*(m-k))) ∧
    -- mm_support_floor
    (∀ {n d : ℕ} {b : ℕ} (cost : ℕ → ℕ)
    (_ : ∀ j, j ≤ n → DegreeFloor (detSet n n j) (cost j))
    (_ : ∀ j, j ≤ n → b ≤ cost j + n*j)
    (V : Set (MMInput n)) (P : MMInput n → F) (_ : IsDegLe d P)
    (_ : ∃ x, P x ≠ 0) (_ : ∀ x, P x ≠ 0 → x ∈ V),
      b ≤ outputDim V + d) ∧
    -- variety_cut_mm_output_non_erasure_unconditional
    (∀ {r n : ℕ} (q : Fin r → MMInput n → F) (d : Fin r → ℕ) (_ : ∀ i, IsDegLe (d i) (q i))
    (V : Set (MMInput n)) (_ : V = {x | ∀ i, q i x = 0}) (_ : V.Nonempty),
      (3*n*n+3)/4 ≤ outputDim V + ∑ i, d i) ∧
    -- variety_cut_mm_output_non_erasure_sharp_le3
    (∀ {r n : ℕ} (_ : n ≤ 3)
    (q : Fin r → MMInput n → F) (d : Fin r → ℕ) (_ : ∀ i, IsDegLe (d i) (q i))
    (V : Set (MMInput n)) (_ : V = {x | ∀ i, q i x = 0}) (_ : V.Nonempty),
      n*n ≤ outputDim V + ∑ i, d i) ∧
    -- rim_wall_48B_or_packing_quadratic_sharpness
    (∀ (n c : ℕ) (_ : c ≤ n),
      ∃ (q : Fin ((c*n+1)/2) → MMInput n → F) (d : Fin ((c*n+1)/2) → ℕ),
      (∀ i, d i ≤ 2 ∧ IsDegLe (d i) (q i)) ∧ ∑ i, d i = c*n ∧
      {x | ∀ i, q i x = 0} = firstZero n c ∧ (firstZero n c).Nonempty ∧
      outputDim (firstZero n c) = n*n-c*n ∧
      ∀ x ∈ firstZero n c, c = n → output48 n x = 0) ∧
    -- mm_zero_min_deg_le3
    (∀ (n : ℕ) (_ : n ≤ 3),
      ExactDegree {x | output48 n x = 0} (n*n)) :=
  ⟨@curryIter_wedge_all_products,
   @leibniz_partRank_lt,
   @leibniz_partRank_eq,
   @universal_mixed_bidegree_partRank_decoupling,
   @all_s_p_k_lower_deg_partRank_rigidity,
   @single_form_all_k_partRank_rigidity,
   @single_form_kernel_dim,
   @single_cubic_sliceRank_rigidity_7,
   @universal_all_s_k_partRank_koszul_rigidity,
   @naslund_diag_tensor_partRank,
   @diagonal_partRank_bound,
   @nonvacuity_all_s_k_partRank,
   @gammaTwo_partRank_le_half_m,
   @pointwise_vanishing_span_counterexample_gr24,
   @universal_squarefree_Q_ideal,
   @squarefree_Q_ideal_pullback,
   @deg6_triple_quad_4r_cut_bound,
   @rim_wall_48A_abstract_deg4_non_collapsible,
   @deg8_relation4_cascade_step,
   @chronological_quad_pool_peeling,
   @unstructured_deg8_quartic_quartic_collapse_to_deg3,
   @track48_unstructured_deg8_mm,
   @track48_unstructured_deg8_matsq_quarter_nsq,
   @reed_muller_min_weight,
   @warning_f2_variety_card,
   @determinantal_min_deg_sq_floor,
   @determinantal_upper,
   @determinantal_min_deg_k0,
   @determinantal_min_deg_k1,
   @determinantal_min_deg_km1,
   @determinantal_min_deg_rect_lift,
   @mm_support_floor,
   @variety_cut_mm_output_non_erasure_unconditional,
   @variety_cut_mm_output_non_erasure_sharp_le3,
   @rim_wall_48B_or_packing_quadratic_sharpness,
   @mm_zero_min_deg_le3⟩

end
end RhoFloor.Frontier.Track48
