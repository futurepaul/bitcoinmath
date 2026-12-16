# Track 99 · Adaptive periods, paired pinning and affine covers

The Lean entry point is `RhoFloor.Track99.track99_master_capstone` in
`RhoFloor.Frontier.Track99`. Import it explicitly. The root library remains unchanged.
The capstone is a conjunction of the 153 component types below. Its proof supplies
the corresponding 153 constants directly, in the same order.

## What the proofs establish

| Part of Seam 19A | Lean result | Inputs that remain explicit |
|---|---|---|
| §1 | The wedge count, growth and selector inequalities, bilinear bias, and a finite simultaneous high-degree circuit theorem | The sampler's two failure sets, a complete low-degree catalogue, point counts and strict union slack |
| §§2–5 | Exact stacked lookup rank, the raw-mask lower bound for actual gate lists, finite moment and collision estimates, and the half-rate infimum given a sampler | Uniform success counts at every sufficiently large width, with a fixed positive fraction for each slack |
| §6 | One common affine test per gate, a joint affine partition with at most 2^min(s,n) nonempty cells, and the exponent squeeze | Free affine wiring preserves the invariant. The asymptotic lower estimate for padded hard inputs is a hypothesis of the squeeze |
| §7 | Hereditary ratio and greedy cover, a deterministic potential bound, polar-square and agreement estimates, block factorization and radius-one decoding | The feasible prediction family, coordinate charts for the updates, character data for the chosen table and a light right inverse for the check matrix |

**Deficient pivots (P3-01).** For a fixed p count the distinct q in Q with
p ∩ q = ∅ and p ∪ q absent from the current pivots. At least 2t such q suffice.
Candidates may overlap one another. `overlapping_candidates` uses {2,3} and
{2,4} against {0,1}.

## Model and limits

All vector-space dimensions are binary. `realizes` describes s binary products of
affine forms in n inputs and earlier gates, followed by an affine output.
`resistant` quantifies over edited words and then over direction spaces W.
It counts anchors with trivial period on their own coset. The common coset size
turns this into a fraction of fibers. `loss` means a fraction of at least 2^(-loss).
`obstructionRates` fixes this loss across widths but allows dependence on the rate.
For the paper's sparse edits use the integer quotient of 2^n by
2^((ceil log₂ n)²). `circuit_infimum` is a conditional greatest-lower-bound
statement for this model. It leaves the cost at exact equality open.

The library proves finite implications and includes concrete instantiations.
In particular, `finite_flat_bank` checks a real two-product circuit against all
three-dimensional affine parametrizations on three bits. The finite witnesses
do not establish the existence of a sequence of samplers with the paper's
asymptotic parameters. The probability estimates concerning simultaneous
sampling, the padding lower bound for worst-case exponents and the construction
of all coordinate charts still require the inputs listed in the proof draft.
No general influence estimator or nearly full hereditary obstruction follows.

## Signature record

Each record is the elaborator's rendering of the component constant and its
complete type at width 120. The last line of each record includes a newline.
The audit additionally pins the hash of the constructor rendering of every
kernel expression, which retains implicit arguments, instances and levels.
The records stop at the closing fence. Each capstone conjunct is compared
separately against its direct proof constant by definitional equality.

### Verbatim stdout

```text
RhoFloor.Track99.wedge_trial : let V := RhoFloor.Track99.Cube 4;
have U := ⊥;
∑ a, Nat.card ↥(Submodule.comap (RhoFloor.Track99.exteriorRow a) U) ≤ 2 * 2 ^ 2 * Fintype.card V
RhoFloor.Track99.kernel_trial : have A := LinearMap.proj 0;
have f := fun x => x 0;
let U := ⊤;
have P := RhoFloor.Track99.periods f;
have best := Module.finrank (ZMod 2) ↥U - Module.finrank (ZMod 2) ↥(Submodule.comap U.subtype (P ⊓ P));
best ≤ Module.finrank (ZMod 2) ↥((A.prod A).domRestrict U).range ∧
  Module.finrank (ZMod 2) ↥((P.mkQ.prod P.mkQ).domRestrict U).range = best
RhoFloor.Track99.tensor_trial : ∃ mask, ∑ y ∈ {(1, 0), (0, 1), (1, 1)}, ∏ i, (mask i) y = 1
RhoFloor.Track99.tensor_bias_trial : |(1 - 15) / (1 + 15)| ≤ 1 - 2 / 2 ^ (2 * 2)
RhoFloor.Track99.history_trial : (1 / 2) ^ 3 ≤ 1 / 2 ^ 3 ∧ ∑ _s ∈ {{0, 1}}, 1 / 16 ≤ 2 ^ 2 * (1 / 4) ^ (2 - 0)
RhoFloor.Track99.adaptive_trial : {x | x ∈ {x}}.card ≤ Finset.univ.card * 1
RhoFloor.Track99.edit_trial : have f := fun x => x;
have g := fun x => 0;
3 * Fintype.card (ZMod 2) ≤ 10 * 2 ^ 1 * {x | f x ≠ g x}.card
RhoFloor.Track99.leaf_trial : 3 ≤ 5 - 2 ∧
  (Finset.univ.biUnion fun i => {(i, false), (i, true)}).card ≤ {(0, false), (1, false)}.card * 2 ^ 1
RhoFloor.Track99.charge_trial : |∑ _i ∈ Finset.range 2, 1 * (1 / 16)| ≤ 1 / 8
RhoFloor.Track99.cover_trial : IsGreatest {q | ∃ S, S.Nonempty ∧ q = ↑S.card / ↑(min 1 S.card)}
    (↑(Fintype.card (ZMod 2)) / ↑{0}.card) ∧
  ∃ D,
    (∀ x ∈ Finset.univ, ∃ d ∈ D, x ∈ RhoFloor.Track99.moved {0} d) ∧
      ↑D.card ≤ 1 + Real.log ↑Finset.univ.card * (↑(Fintype.card (ZMod 2)) / ↑{0}.card)
RhoFloor.Track99.block_trial : 1 ≤ ∏ _i, ∑ _a, (1 / √2) ^ 0
RhoFloor.Track99.circuit_factor : ∀ (n s : ℕ) (f : RhoFloor.Track99.Cube n → ZMod 2),
  RhoFloor.Track99.realizes n s f → ∃ raw readout, f = readout ∘ ⇑raw
RhoFloor.Track99.resistant_full : ∀ (n edits loss : ℕ) (f : RhoFloor.Track99.Cube n → ZMod 2),
  RhoFloor.Track99.resistant n edits loss f → RhoFloor.Track99.periods f = ⊥
RhoFloor.Track99.circuit_threshold : ∀ (n edits loss s : ℕ) (f : RhoFloor.Track99.Cube n → ZMod 2),
  RhoFloor.Track99.realizes n s f → RhoFloor.Track99.resistant n edits loss f → n ≤ 2 * s + 1
RhoFloor.Track99.circuit_infimum : ∀ (edits : ℕ → ℕ),
  (∀ (ε : ℝ),
      0 < ε →
        ∃ loss N,
          ∀ (n : ℕ),
            N ≤ n →
              ∃ s f pool small middle large,
                ↑s ≤ (1 / 2 + ε) * ↑n ∧
                  small.card + middle.card + large.card < pool.card ∧
                    (∀ i ∈ pool, RhoFloor.Track99.realizes n s (f i)) ∧
                      ∀ i ∈ pool,
                        i ∉ small → i ∉ middle → i ∉ large → RhoFloor.Track99.resistant n (edits n) loss (f i)) →
    IsGLB (RhoFloor.Track99.obstructionRates edits) (1 / 2)
RhoFloor.Track99.circuit_witness : have f := fun x => x 0;
RhoFloor.Track99.realizes 1 0 f ∧ RhoFloor.Track99.resistant 1 0 0 f
@RhoFloor.Track99.quadratic_translate : ∀ {V : Type} [inst : AddCommGroup V] {E : Type} [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module (ZMod 2) E] [inst_3 : _root_.Module (ZMod 2) V] (Q : V → E) (A L : V →ₗ[ZMod 2] E) (c b : E)
  (d : V),
  (∀ (x : V), Q x - Q (x + d) = L x + c) → ∀ (x : V), Q (x + d) = A (x + d) + b → Q x = (A + L) x + (A d + b + c)
@RhoFloor.Track99.translation_average : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : DecidableEq V]
  [inst_2 : Fintype V] (S A : Finset V), ∑ d, (S ∩ RhoFloor.Track99.moved A d).card = S.card * A.card
@RhoFloor.Track99.average_hit : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : DecidableEq V] [inst_2 : Fintype V]
  (S A : Finset V), ∃ d, S.card * A.card ≤ Fintype.card V * (S ∩ RhoFloor.Track99.moved A d).card
@RhoFloor.Track99.hereditary_ratio : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : DecidableEq V] [inst_2 : Fintype V]
  (A : Finset V),
  A.Nonempty →
    ∀ (α : Finset V → ℕ),
      α Finset.univ = A.card →
        (∀ (S : Finset V) (d : V), (S ∩ RhoFloor.Track99.moved A d).card ≤ α S) →
          IsGreatest {q | ∃ S, S.Nonempty ∧ q = ↑S.card / ↑(α S)} (↑(Fintype.card V) / ↑A.card)
@RhoFloor.Track99.cover_lower : ∀ {V : Type} [DecidableEq V] [inst : Fintype V] {I : Type} (A : Finset V),
  A.Nonempty →
    ∀ (C : Finset I) (sets : I → Finset V),
      (∀ i ∈ C, (sets i).card ≤ A.card) → (∀ (v : V), ∃ i ∈ C, v ∈ sets i) → ↑(Fintype.card V) / ↑A.card ≤ ↑C.card
@RhoFloor.Track99.greedy_cover : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : DecidableEq V] [inst_2 : Fintype V]
  (A S : Finset V),
  A.Nonempty →
    S.Nonempty →
      ∃ D,
        (∀ x ∈ S, ∃ d ∈ D, x ∈ RhoFloor.Track99.moved A d) ∧
          ↑D.card ≤ 1 + Real.log ↑S.card * (↑(Fintype.card V) / ↑A.card)
RhoFloor.Track99.radius_one : ∀ (h r : ℕ) (H : (Fin h → ZMod 2) →ₗ[ZMod 2] Fin r → ZMod 2)
  (error : (Fin r → ZMod 2) → Fin h → ZMod 2),
  (∀ (z : Fin r → ZMod 2), H (error z) = z) →
    (∀ (z : Fin r → ZMod 2), {i | error z i ≠ 0}.card ≤ 1) →
      Nat.card ↥H.ker = 2 ^ (h - r) ∧
        ∀ (x : Fin h → ZMod 2), x - error (H x) ∈ H.ker ∧ {i | x i ≠ (x - error (H x)) i}.card ≤ 1
RhoFloor.Track99.cover_examples : have A := {0};
have α := fun S => min 1 S.card;
A.Nonempty ∧
  α Finset.univ = A.card ∧
    (∀ (S : Finset (ZMod 2)) (d : ZMod 2), (S ∩ RhoFloor.Track99.moved A d).card ≤ α S) ∧
      ∀ (z : Fin 1 → ZMod 2), {i | z i ≠ 0}.card ≤ 1
RhoFloor.Track99.high_degree_circuit : ∀ (n r J s : ℕ) (ε : ℝ) (pool seed grow : Finset ℕ)
  (F : ℕ → RhoFloor.Track99.Cube n → ZMod 2) (catalogue : Finset (RhoFloor.Track99.Cube r → ZMod 2)) (m : ℕ),
  ↑s ≤ (1 + ε) * ↑n →
    (∀ i ∈ pool, RhoFloor.Track99.realizes n s (F i)) →
      (∀ (g : RhoFloor.Track99.Cube r → ZMod 2), RhoFloor.Track99.lowDegree r (2 * J) g → g ∈ catalogue) →
        (∀ (a : RhoFloor.Track99.flatIndex n r),
            ∀ g ∈ catalogue, {i ∈ pool \ (seed ∪ grow) | (fun x => F i (a.1 + ↑a.2 x)) = g}.card ≤ m) →
          seed.card + grow.card + Nat.card (RhoFloor.Track99.flatIndex n r) * (catalogue.card * m) < pool.card →
            ∃ f,
              RhoFloor.Track99.realizes n s f ∧
                ↑s ≤ (1 + ε) * ↑n ∧
                  ∀ (x : RhoFloor.Track99.Cube n) (A : RhoFloor.Track99.Cube r →ₗ[ZMod 2] RhoFloor.Track99.Cube n),
                    Function.Injective ⇑A → ¬RhoFloor.Track99.lowDegree r (2 * J) fun z => f (x + A z)
RhoFloor.Track99.cubic_bill : RhoFloor.Track99.realizes 3 2 RhoFloor.Track99.cubicWord
RhoFloor.Track99.cubic_all_flats : ∀ (x : RhoFloor.Track99.Cube 3)
  (L : RhoFloor.Track99.Cube 3 →ₗ[ZMod 2] RhoFloor.Track99.Cube 3),
  Function.Injective ⇑L → ¬RhoFloor.Track99.lowDegree 3 2 fun z => RhoFloor.Track99.cubicWord (x + L z)
RhoFloor.Track99.finite_flat_bank : ∃ f,
  RhoFloor.Track99.realizes 3 2 f ∧
    2 ≤ (1 + 1 / 10) * 3 ∧
      ∀ (x : RhoFloor.Track99.Cube 3) (L : RhoFloor.Track99.Cube 3 →ₗ[ZMod 2] RhoFloor.Track99.Cube 3),
        Function.Injective ⇑L → ¬RhoFloor.Track99.lowDegree 3 (2 * 1) fun z => f (x + L z)
RhoFloor.Track99.phase_add : ∀ (x y : ZMod 2),
  RhoFloor.Track99.phase (x + y) = RhoFloor.Track99.phase x * RhoFloor.Track99.phase y
@RhoFloor.Track99.linear_character : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [inst_2 : Fintype V] (L : Module.Dual (ZMod 2) V),
  ∑ v, RhoFloor.Track99.phase (L v) = if L = 0 then ↑(Fintype.card V) else 0
@RhoFloor.Track99.bilinear_bias : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [inst_2 : Fintype V] (B : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V),
  (∑ v, ∑ w, RhoFloor.Track99.phase ((B v) w)) * 2 ^ Module.finrank (ZMod 2) ↥B.range = ↑(Fintype.card V) ^ 2
@RhoFloor.Track99.fourier_indicator : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [Fintype V] [inst_3 : Fintype (Module.Dual (ZMod 2) V)] (x y : V),
  ∑ φ, RhoFloor.Track99.phase (φ x) * RhoFloor.Track99.phase (φ y) =
    if x = y then ↑(Fintype.card (Module.Dual (ZMod 2) V)) else 0
@RhoFloor.Track99.low_rank_count : ∀ {M : Type} [DecidableEq M] (h t : ℕ) (low : Finset M)
  (factor : (Fin h → Fin t → ZMod 2) × (Fin t → Fin h → ZMod 2) → M),
  (∀ m ∈ low, ∃ pair, factor pair = m) → low.card ≤ 2 ^ (2 * h * t)
@RhoFloor.Track99.fourier_split : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (low : Finset I)
  (a : I → ℝ) (p q e : ℝ),
  p ≤ (∑ i, a i) / ↑(Fintype.card I) →
    (∀ (i : I), a i ≤ 1) → (∀ i ∉ low, a i ≤ q) → 0 ≤ q → ↑low.card ≤ e * ↑(Fintype.card I) → p ≤ e + q
@RhoFloor.Track99.product_readout : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (h t s d : ℕ)
  (low : Finset I) (a : I → ℝ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      (∀ i ∉ low, a i ≤ 1 / 2 ^ (t * s)) →
        ↑low.card * 2 ^ d ≤ 2 ^ (2 * h * t) * ↑(Fintype.card I) → p ≤ 2 ^ (2 * h * t) / 2 ^ d + 1 / 2 ^ (t * s)
@RhoFloor.Track99.triple_readout : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (h t s d : ℕ)
  (low : Finset I) (a : I → ℝ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      (∀ i ∉ low, a i ≤ (2 / 2 ^ t) ^ s) →
        ↑low.card * 2 ^ d ≤ 2 ^ (t + 1) * 2 ^ (2 * h * (2 * t)) * ↑(Fintype.card I) →
          p ≤ 2 ^ (t + 1 + 2 * h * (2 * t)) / 2 ^ d + (2 / 2 ^ t) ^ s
RhoFloor.Track99.endpoint_selector : ∀ (x y : ZMod 2), x + y ≠ 0 → x * (1 + y) = 1 ∨ y * (1 + x) = 1
@RhoFloor.Track99.all_flats : ∀ {C A T : Type} [inst : DecidableEq C] [inst_1 : DecidableEq T]
  (pool seed grow : Finset C) (flats : Finset A) (targets : A → Finset T) (cost : C → ℕ) (output : C → A → T)
  (degree : T → ℕ) (n J L m : ℕ) (ε : ℝ),
  (∀ c ∈ pool, ↑(cost c) ≤ (1 + ε) * ↑n) →
    (∀ a ∈ flats, ∀ c ∈ pool, degree (output c a) ≤ 2 * J → output c a ∈ targets a) →
      (∀ a ∈ flats, (targets a).card ≤ L) →
        (∀ a ∈ flats, ∀ y ∈ targets a, {c ∈ pool \ (seed ∪ grow) | output c a = y}.card ≤ m) →
          seed.card + grow.card + flats.card * (L * m) < pool.card →
            ∃ c ∈ pool, ↑(cost c) ≤ (1 + ε) * ↑n ∧ ∀ a ∈ flats, 2 * J < degree (output c a)
RhoFloor.Track99.fourier_example : 1 / 16 ≤ 2 ^ (2 * 2 * 1) / 2 ^ 8 + 1 / 2 ^ (1 * 4) ∧
  1 / 16 ≤ 2 ^ (1 + 1 + 2 * 2 * (2 * 1)) / 2 ^ 16 + (2 / 2 ^ 1) ^ 4 ∧
    ∃ c ∈ {2, 3}, ↑c ≤ (1 + 1 / 3) * 3 ∧ ∀ a ∈ {0, 1}, 2 * 1 < c + a
RhoFloor.Track99.leading_union : ∀ (a b p q : Finset ℕ),
  a = p ∨ RhoFloor.Track99.lowerTerm a p →
    b = q ∨ RhoFloor.Track99.lowerTerm b q → Disjoint p q → (a, b) ≠ (p, q) → RhoFloor.Track99.lowerTerm (a ∪ b) (p ∪ q)
RhoFloor.Track99.leading_coefficient : ∀ (P Q : Finset (Finset ℕ)) (p q : Finset ℕ),
  p ∈ P →
    q ∈ Q →
      Disjoint p q →
        (∀ a ∈ P, a = p ∨ RhoFloor.Track99.lowerTerm a p) →
          (∀ b ∈ Q, b = q ∨ RhoFloor.Track99.lowerTerm b q) → (∑ ab ∈ P ×ˢ Q, if ab.1 ∪ ab.2 = p ∪ q then 1 else 0) = 1
@RhoFloor.Track99.deficiency_mono : ∀ {X : Type} [inst : DecidableEq X] (t : ℕ) (p : Finset X)
  (Q U U' : Finset (Finset X)), U ⊆ U' → RhoFloor.Track99.deficient t p Q U' → RhoFloor.Track99.deficient t p Q U
RhoFloor.Track99.overlapping_candidates : RhoFloor.Track99.deficient 1 {0, 1} {{2, 3}, {2, 4}} ∅ ∧
  ¬Disjoint {2, 3} {2, 4}
@RhoFloor.Track99.distinct_extensions : ∀ {X : Type} [inst : DecidableEq X] (p : Finset X) (Q U : Finset (Finset X)),
  (Finset.image (fun q => p ∪ q) (RhoFloor.Track99.missingPairs p Q U)).card =
    (RhoFloor.Track99.missingPairs p Q U).card
RhoFloor.Track99.deficient_failure : ∀ (t : ℕ) (f : ℕ → ℝ) (bad : Finset ℕ),
  bad.card ≤ 1 →
    (∀ i < 2 ^ (2 * t), f i ≤ 1) →
      (∀ i < 2 ^ (2 * t), i ∉ bad → f i ≤ 1 / 2 ^ t) →
        (∑ i ∈ Finset.range (2 ^ (2 * t)), f i) / 2 ^ (2 * t) ≤ 1 / 2 ^ (2 * t) + 1 / 2 ^ t
@RhoFloor.Track99.union_count : ∀ {X : Type} [inst : DecidableEq X] (P : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (U : Finset (Finset X)) (C : Finset X → Finset (Finset X)) (k m : ℕ),
  (∀ p ∈ P, k ≤ (Q p).card) →
    (∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q ∈ C (p ∪ q)) → (∀ u ∈ U, (C u).card ≤ m) → P.card * k ≤ m * U.card
@RhoFloor.Track99.pivot_growth : ∀ {X : Type} [inst : DecidableEq X] (P good U : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (j budget k : ℕ),
  P.card ≤ 2 * good.card →
    budget ≤ 2 * k →
      (∀ p ∈ good, k ≤ (Q p).card) →
        (∀ p ∈ good, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q.card = 2) →
          (∀ u ∈ U, u.card = 2 * j + 2) → P.card * budget ≤ 4 * (2 * j + 2).choose 2 * U.card
@RhoFloor.Track99.selector_span : ∀ {X : Type} [inst : DecidableEq X] (P U : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (J k dimension : ℕ),
  k ≤ P.card →
    (∀ p ∈ P, k ≤ (Q p).card) →
      (∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U) →
        (∀ u ∈ U, u.card = 4 * J) → U.card ≤ dimension → k ^ 2 ≤ 2 ^ (4 * J) * dimension
RhoFloor.Track99.growth_example : (∀ p ∈ {{0, 1}}, ∀ q ∈ {{2, 3}}, Disjoint p q ∧ p ∪ q ∈ {{0, 1, 2, 3}} ∧ q.card = 2) ∧
  (∀ u ∈ {{0, 1, 2, 3}}, u.card = 4) ∧ 1 ^ 2 ≤ 2 ^ (4 * 1) * 1
RhoFloor.Track99.active_pattern : ∀ (u v q : ZMod 2),
  u ≠ 0 ∨ v ≠ 0 → {p | (p.1 + u) * (p.2 + v) + p.1 * p.2 = q}.card = 2
RhoFloor.Track99.check_bias : ∀ (u v : ZMod 2), |∑ a, ∑ b, if a * b + u * a + v * b = 0 then 1 else -1| = 2
@RhoFloor.Track99.check_product : ∀ {I : Type} (s : Finset I) (b : I → ℝ),
  (∀ i ∈ s, |b i| ≤ 1 / 2) → |∏ i ∈ s, b i| ≤ 1 / 2 ^ s.card
RhoFloor.Track99.prefix_bound : ∀ (p : ℕ → ℝ) (active : ℕ → ℕ) (n : ℕ),
  p 0 ≤ 1 →
    active 0 = 0 →
      (∀ i < n, active (i + 1) = active i ∧ p (i + 1) ≤ p i ∨ active (i + 1) = active i + 1 ∧ 2 * p (i + 1) ≤ p i) →
        p n ≤ 1 / 2 ^ active n
RhoFloor.Track99.late_moment : ∀ (k θn an : ℕ) (mass dependent fresh : ℕ → ℝ),
  mass 0 ≤ 1 →
    (∀ i < k, mass (i + 1) ≤ dependent i + fresh i) →
      (∀ i < k, dependent i ≤ mass i * (2 ^ k / 2 ^ θn)) →
        (∀ i < k, fresh i ≤ mass i * (1 / 2 ^ an)) → mass k ≤ (2 ^ k / 2 ^ θn + 1 / 2 ^ an) ^ k
@RhoFloor.Track99.adaptive_completion : ∀ {X T : Type} [inst : DecidableEq X] [inst_1 : Fintype X] (tails : Finset T)
  (events : T → Finset X) (chooseTail : X → T),
  (∀ (x : X), chooseTail x ∈ tails) →
    ∀ (m : ℕ), (∀ t ∈ tails, (events t).card ≤ m) → {x | x ∈ events (chooseTail x)}.card ≤ tails.card * m
@RhoFloor.Track99.horizontal_stack : ∀ {X Y : Type} [DecidableEq X] [inst : Fintype X] [inst_1 : AddCommMonoid Y]
  [inst_2 : DecidableEq Y] (l r : ℕ) (B : X → Fin l → (Fin r → ZMod 2) → Y) (m : ℕ),
  (∀ (z : Fin l → Fin r → ZMod 2), z ≠ 0 → {x | ∑ i, B x i (z i) = 0}.card ≤ m) →
    ∃ bad, bad.card ≤ 2 ^ (l * r) * m ∧ ∀ x ∉ bad, ∀ (z : Fin l → Fin r → ZMod 2), ∑ i, B x i (z i) = 0 → z = 0
RhoFloor.Track99.exposure_bound : ∀ (budget Tr D₀ r available surviving current : ℕ),
  budget ≤ available + Tr →
    available ≤ surviving + D₀ * r → current ≤ Tr → 2 ^ current / 2 ^ surviving ≤ 2 ^ (2 * Tr + D₀ * r) / 2 ^ budget
RhoFloor.Track99.exposure_subsets : ∀ (n hits rank : ℕ) (bad : Finset (Finset (Fin n))) (p : Finset (Fin n) → ℝ)
  (q : ℝ),
  0 ≤ q →
    q ≤ 1 →
      (∀ s ∈ bad, hits ≤ s.card + rank) → (∀ s ∈ bad, p s ≤ q ^ s.card) → ∑ s ∈ bad, p s ≤ 2 ^ n * q ^ (hits - rank)
RhoFloor.Track99.history_examples : (∀ i < 3, 2 * (1 / 2) ^ (i + 1) ≤ (1 / 2) ^ i) ∧
  (∀ i < 2, (1 / 2) ^ (i + 1) ≤ (1 / 2) ^ i * (2 ^ 2 / 2 ^ 4) + (1 / 2) ^ i * (1 / 2 ^ 2)) ∧
    2 ^ 2 / 2 ^ 12 ≤ 2 ^ (2 * 2 + 1 * 2) / 2 ^ 16 ∧ ∀ (x : Fin 2), (fun y => y) x ∈ Finset.univ
@RhoFloor.Track99.polar_mixture : ∀ {H : Type} [inst : AddCommGroup H] [inst_1 : Fintype H] (a : H) (f : H → ℝ),
  ∑ p, f (a + RhoFloor.Track99.updateRow p) =
    ↑(Fintype.card (Bool × Bool × Bool × H × H × H)) * (5 / 8 * f a + 3 / 8 * ((∑ x, f x) / ↑(Fintype.card H)))
@RhoFloor.Track99.mixture_sum : ∀ {H : Type} [inst : AddCommGroup H] [inst_1 : Fintype H] [inst_2 : DecidableEq H]
  {I A : Type} [inst_3 : Fintype I] [inst_4 : Fintype A] (chart : I → A ≃ Bool × Bool × Bool × H × H × H)
  (state : I → H),
  (∑ a, RhoFloor.Track99.nullPairs fun i => state i + RhoFloor.Track99.updateRow ((chart i) a)) =
    ↑(Fintype.card A) * (5 / 8 * RhoFloor.Track99.nullPairs state + 3 / 8 * (↑(Fintype.card I) / ↑(Fintype.card H)))
@RhoFloor.Track99.deterministic_bank : ∀ {H : Type} [inst : AddCommGroup H] [inst_1 : Fintype H]
  [inst_2 : DecidableEq H] {I A : Type} [inst_3 : Fintype I] [Fintype A] [Nonempty A] (m s : ℕ),
  3 * m ≤ 2 * s →
    ∀ (chart : I → A ≃ Bool × Bool × Bool × H × H × H),
      2 * Fintype.card H = 2 ^ m →
        ↑(Fintype.card I) = (2 ^ m - 1) ^ 2 →
          ∃ moves,
            moves.length = s ∧
              RhoFloor.Track99.nullPairs
                  (List.foldl (fun state a i => state i + RhoFloor.Track99.updateRow ((chart i) a)) (fun x => 0)
                    moves) <
                3 * 2 ^ m
RhoFloor.Track99.bank_example : ∃ moves,
  moves.length = 3 ∧
    RhoFloor.Track99.nullPairs
        (List.foldl (fun state a i => state i + RhoFloor.Track99.updateRow a) (fun x => 0) moves) <
      3 * 2 ^ 2
@RhoFloor.Track99.pairing_cover : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] (k : ℕ),
  ∃ S,
    S.card ≤ (∏ i ∈ Finset.range k, (2 * i + 1)) * Fintype.card X ^ k ∧
      ∀ (l : List X), l.length = 2 * k → (∀ (x : X), List.count x l % 2 = 0) → l ∈ S
@RhoFloor.Track99.even_moment : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] [Nonempty X] (k : ℕ)
  (words : Finset (List X)) (a : List X → ℝ) (ε : ℝ),
  0 ≤ ε →
    words.card = Fintype.card X ^ (2 * k) →
      (∀ l ∈ words, l.length = 2 * k) →
        (∀ l ∈ words, a l ≤ 1) →
          (∀ l ∈ words, (∃ x, List.count x l % 2 ≠ 0) → a l ≤ ε) →
            (∑ l ∈ words, a l) / ↑(Fintype.card X) ^ (2 * k) ≤
              (∏ i ∈ Finset.range k, (2 * ↑i + 1)) / ↑(Fintype.card X) ^ k + ε
RhoFloor.Track99.moment_constants : ∏ i ∈ Finset.range 4, (2 * ↑i + 1) = 105 ∧ ∏ i ∈ Finset.range 2, (2 * ↑i + 1) = 3
RhoFloor.Track99.fourth_union : ∀ (d : ℕ),
  1 ≤ d →
    ∀ (ε : ℝ),
      2 ^ d * (3 / (2 ^ (d - 1)) ^ 2 + ε) = 12 / 2 ^ d + 2 ^ d * ε ∧ (5 ≤ d → 12 / 2 ^ d ≤ 3 / 8) ∧ 12 / 2 ^ 5 = 3 / 8
@RhoFloor.Track99.eighth_resistance : ∀ {X : Type} [DecidableEq X] [inst : Fintype X] (z : X → ℝ) (M ε : ℝ),
  ∑ x, z x ^ 8 ≤ ↑(Fintype.card X) * (105 / M ^ 4 + ε) →
    ↑{x | 3 / 4 ≤ |z x|}.card * (3 / 4) ^ 8 ≤ ↑(Fintype.card X) * (105 / M ^ 4 + ε)
RhoFloor.Track99.fit_correlation : ∀ (M bad : ℝ), 0 < M → bad ≤ M / 8 → 3 / 4 ≤ (M - 2 * bad) / M
RhoFloor.Track99.small_fiber_examples : 12 / 2 ^ 5 + 2 ^ 5 / 1024 < 1 / 2 ∧
  2 ^ (2 * 12) * (105 / (2 ^ 11) ^ 4 + 1 / 2 ^ 48) < (3 / 4) ^ 8 / 10 ∧
    ∀ (l : List Bool), l.length = 2 → List.count true l % 2 = 0 → List.count false l % 2 = 0
@RhoFloor.Track99.full_lookup : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {E : Type}
  [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] (f : V → ZMod 2) (A : V →ₗ[ZMod 2] E),
  (∃ table, ∀ (x : V), table (A x) = f x) ↔ A.ker ≤ RhoFloor.Track99.periods f
@RhoFloor.Track99.stacked_rank : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {E F : Type}
  [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [inst_4 : AddCommGroup F]
  [inst_5 : _root_.Module (ZMod 2) F] [FiniteDimensional (ZMod 2) V] (f g : V → ZMod 2) (U : Submodule (ZMod 2) V)
  (A : V →ₗ[ZMod 2] E) (B : V →ₗ[ZMod 2] F),
  (∃ t, ∀ (x : V), t (A x) = f x) →
    (∃ t, ∀ (x : V), t (B x) = g x) →
      have P := RhoFloor.Track99.periods f;
      have Q := RhoFloor.Track99.periods g;
      have best := Module.finrank (ZMod 2) ↥U - Module.finrank (ZMod 2) ↥(Submodule.comap U.subtype (P ⊓ Q));
      best ≤ Module.finrank (ZMod 2) ↥((A.prod B).domRestrict U).range ∧
        Module.finrank (ZMod 2) ↥((P.mkQ.prod Q.mkQ).domRestrict U).range = best ∧
          (∃ t, ∀ (x : V), t (P.mkQ x) = f x) ∧ ∃ t, ∀ (x : V), t (Q.mkQ x) = g x
@RhoFloor.Track99.common_kernel : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] (s : ℕ) (A : V →ₗ[ZMod 2] Fin (2 * s + 1) → ZMod 2)
  (decode : (Fin (2 * s + 1) → ZMod 2) → ZMod 2),
  Module.finrank (ZMod 2) V - 2 * s - 1 ≤ Module.finrank (ZMod 2) ↥A.ker ∧
    A.ker ≤ RhoFloor.Track99.periods (decode ∘ ⇑A) ∧
      ∀ (d : V), A.ker ≤ RhoFloor.Track99.periods fun x => decode (A (x + d)) + decode (A x)
@RhoFloor.Track99.rank_subadditive : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {E : Type}
  [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) V]
  [FiniteDimensional (ZMod 2) E] (A B : V →ₗ[ZMod 2] E),
  Module.finrank (ZMod 2) ↥(A - B).range ≤ Module.finrank (ZMod 2) ↥A.range + Module.finrank (ZMod 2) ↥B.range
@RhoFloor.Track99.low_rank_coset : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {E F : Type}
  [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [inst_4 : AddCommGroup F]
  [inst_5 : _root_.Module (ZMod 2) F] [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) E] (t : ℕ)
  (L : F →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) F),
  (∀ z ∈ W, z ≠ 0 → 2 * t ≤ Module.finrank (ZMod 2) ↥(L z).range) →
    ∀ (x y : F), x - y ∈ W → Module.finrank (ZMod 2) ↥(L x).range < t → Module.finrank (ZMod 2) ↥(L y).range < t → x = y
@RhoFloor.Track99.triangular_inverse : ∀ {V E : Type} [inst : AddCommGroup E] (prev : V ≃ V) (mix : V → E),
  Function.Bijective fun x => (prev x.1, x.2 + mix (prev x.1))
@RhoFloor.Track99.designated_edge : ∀ {V : Type} (f : V → ZMod 2) (x : V), 1 * f x + 0 * f x = f x
@RhoFloor.Track99.tilted_period : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  (f : V → ZMod 2) (d : V) (b : ZMod 2),
  (∀ (x : V) (t : ZMod 2), (t + b) * f (x + d) = t * f x) →
    b = 0 ∧ d ∈ RhoFloor.Track99.periods f ∨ b = 1 ∧ ∀ (x : V), f x = 0
RhoFloor.Track99.period_examples : (RhoFloor.Track99.periods fun x => x) = ⊥ ∧
  (RhoFloor.Track99.periods fun x => 1) = ⊤ ∧
    (∃ t, ∀ (x : ZMod 2), t (LinearMap.id x) = x) ∧ ∀ (x t : ZMod 2), (t + 0) * (x + 0) = t * x
RhoFloor.Track99.paired_pinning : ∀ (α β c : ZMod 2),
  ∃ u v,
    ∀ (A B : ZMod 2),
      RhoFloor.Track99.query α β A B = c →
        A * B = u * A + v * B ∧
          (A + α) * (B + β) = u * A + v * B + RhoFloor.Track99.deltaBit α β c ∧
            (A + α) * (B + β) + A * B = β * A + α * B + α * β
@RhoFloor.Track99.paired_affine : ∀ {X : Type} (A B : X → ZMod 2) (α β c : ZMod 2),
  ∃ u v d,
    ∀ (x : X),
      RhoFloor.Track99.query α β (A x) (B x) = c →
        A x * B x = u * A x + v * B x ∧
          (A x + α) * (B x + β) = u * A x + v * B x + d ∧ (A x + α) * (B x + β) + A x * B x = d
RhoFloor.Track99.gauss_eliminate : ∀ (U V C : ZMod 2),
  ∑ a, ∑ b, RhoFloor.Track99.signedBit (a * b + a * U + b * V + C) = 2 * RhoFloor.Track99.signedBit (C + U * V)
@RhoFloor.Track99.pin_dimension : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] (A : V →ₗ[ZMod 2] ZMod 2),
  A ≠ 0 → Module.finrank (ZMod 2) ↥A.ker + 1 = Module.finrank (ZMod 2) V
@RhoFloor.Track99.explicit_upper : ∀ {L : Type} [inst : Fintype L] (s n : ℕ) (paths : L → Fin s → Bool)
  (points : L → Fin n → Bool), Function.Injective paths → Function.Injective points → Fintype.card L ≤ 2 ^ min s n
RhoFloor.Track99.residual_codimension : ∀ (width : ℕ → ℕ) (d r : ℕ),
  (∀ i < d, width i ≤ width (i + 1) + 1) → r + d ≤ width 0 → r ≤ width d
@RhoFloor.Track99.edit_tiling : ∀ {X I : Type} [Nonempty X] [inst : DecidableEq X] (errors : Finset X)
  (tiles : Finset I) (T : I → Finset X) (r : ℕ),
  (∀ i ∈ tiles, (T i).card = 2 ^ r) →
    (∀ i ∈ tiles, ∀ j ∈ tiles, ∀ x ∈ T i, x ∈ T j → i = j) →
      (∀ i ∈ tiles, ∃ x ∈ T i, x ∈ errors) → (tiles.biUnion T).card ≤ errors.card * 2 ^ r
@RhoFloor.Track99.leaf_cover : ∀ {X I : Type} [inst : DecidableEq X] (leaves : Finset I) (cells : I → Finset X)
  (width : I → ℕ) (n r d : ℕ),
  (∀ i ∈ leaves, (cells i).card = 2 ^ width i) →
    (∀ i ∈ leaves, width i < r + d) → 2 ^ n ≤ (leaves.biUnion cells).card → 2 ^ n ≤ leaves.card * 2 ^ (r + d - 1)
RhoFloor.Track99.exponent_squeeze : ∀ (c α : ℝ),
  0 ≤ α → α ≤ min c 1 → (∀ (x ε : ℝ), 0 < x → x < 1 → 0 < ε → (1 + ε) * x < c → x - ε ≤ α) → α = min c 1
RhoFloor.Track99.leaf_exponents : ∀ (c single paired : ℝ),
  0 ≤ single ∧ 0 ≤ paired →
    single ≤ min c 1 ∧ paired ≤ min c 1 →
      (∀ (x ε : ℝ), 0 < x → x < 1 → 0 < ε → (1 + ε) * x < c → x - ε ≤ single ∧ x - ε ≤ paired) →
        single = min c 1 ∧ paired = min c 1
@RhoFloor.Track99.asymmetric_charge : ∀ {I : Type} (s : Finset I) (w err : I → ℝ) (B : ℝ),
  0 < B → ∑ i ∈ s, |w i| ≤ B → (∀ i ∈ s, |err i| ≤ 1 / (8 * B)) → |∑ i ∈ s, w i * err i| ≤ 1 / 8
RhoFloor.Track99.rejection_gap : ∀ (trueCost estimate : ℝ),
  |estimate - trueCost| ≤ 1 / 8 → (trueCost < 1 / 8 → estimate < 1 / 4) ∧ (1 / 2 ≤ trueCost → 1 / 4 < estimate)
RhoFloor.Track99.pin_examples : (∀ i < 2, 5 - i ≤ 5 - (i + 1) + 1) ∧
  (∀ (x ε : ℝ), 0 < x → x < 1 → 0 < ε → (1 + ε) * x < 1 / 2 → x - ε ≤ 1 / 2 ∧ x - ε ≤ 1 / 2) ∧ |1 / 16| ≤ 1 / (8 * 2)
RhoFloor.Track99.inactive_weight : {x | ¬x.1 = true ∨ ¬x.2.1 = true ∧ ¬x.2.2 = true}.card = 5 ∧
  5 / ↑(Fintype.card (Bool × Bool × Bool)) = 5 / 8
RhoFloor.Track99.log_margin : 1 < 3 / 2 * (Real.log (8 / 5) / Real.log 2)
RhoFloor.Track99.decay_margin : ∀ (m s : ℕ), 3 * m ≤ 2 * s → 2 ^ m * (5 / 8) ^ s ≤ 1
RhoFloor.Track99.greedy_invariance : ∀ (base D next : ℝ) (u : ℕ),
  next ≤ 5 / 8 * D + 3 / 8 * base → RhoFloor.Track99.forecast base next u ≤ RhoFloor.Track99.forecast base D (u + 1)
@RhoFloor.Track99.greedy_choice : ∀ {I : Type} [inst : Fintype I] [Nonempty I] (next : I → ℝ) (B D : ℝ),
  ∑ a, next a = ↑(Fintype.card I) * (5 / 8 * D + 3 / 8 * B) →
    ∃ a,
      (∀ (b : I), next a ≤ next b) ∧
        ∀ (u : ℕ), RhoFloor.Track99.forecast B (next a) u ≤ RhoFloor.Track99.forecast B D (u + 1)
@RhoFloor.Track99.greedy_trajectory : ∀ {I X : Type} [inst : Fintype I] [Nonempty I] (step : X → I → X) (D : X → ℝ)
  (B : ℝ),
  (∀ (x : X), ∑ a, D (step x a) = ↑(Fintype.card I) * (5 / 8 * D x + 3 / 8 * B)) →
    ∀ (s : ℕ) (x : X), ∃ moves, moves.length = s ∧ D (List.foldl step x moves) ≤ RhoFloor.Track99.forecast B (D x) s
RhoFloor.Track99.small_potential : ∀ (m s : ℕ),
  3 * m ≤ 2 * s →
    have H := 2 ^ m;
    RhoFloor.Track99.forecast ((H - 1) ^ 2 * (2 / H)) ((H - 1) ^ 2) s < 3 * H
@RhoFloor.Track99.character_agreement : ∀ {I : Type} (z : Finset I) (bias null : I → ℝ) (H α : ℝ),
  0 < H →
    ↑z.card = H - 1 →
      α ≤ 1 + ∑ i ∈ z, bias i → (∀ i ∈ z, bias i ^ 2 * H ≤ null i) → ∑ i ∈ z, (null i - 1) < 3 * H → α < 1 + 2 * √H
RhoFloor.Track99.grouping_lower : ∀ (H α g : ℝ), 1 ≤ H → 0 ≤ g → H ≤ g * α → α < 1 + 2 * √H → √H / 3 ≤ g
RhoFloor.Track99.product_bill : ∀ (m s : ℕ),
  0 < m → 2 * s ≤ 3 * m + 1 → 2 * (s + m) ≤ 5 * m + 2 ∧ 5 * m + 2 < 2 * (3 * (2 * m))
@RhoFloor.Track99.cross_block : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {Z : I → Type}
  [inst_2 : (i : I) → Fintype (Z i)] (rank : (i : I) → Z i → ℕ),
  ∀ α ≤ ∑ z, (1 / √2) ^ ∑ i, rank i (z i), α ≤ ∏ i, ∑ a, (1 / √2) ^ rank i a
RhoFloor.Track99.potential_examples : (∑ a, if ↑a < 5 then 4 else 2) =
    ↑(Fintype.card (Fin 8)) * (5 / 8 * 4 + 3 / 8 * 2) ∧
  3 * 4 ≤ 2 * 6 ∧
    2 * 6 ≤ 3 * 4 + 1 ∧
      ∑ _i ∈ Finset.range 3, (2 - 1) < 3 * 4 ∧ (1 / 2) ^ 2 * 4 ≤ 2 ∧ 2 ≤ 1 + ∑ _i ∈ Finset.range 3, 1 / 2
@RhoFloor.Track99.pivot_rank : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {I : Type}
  [inst_2 : Fintype I] [FiniteDimensional (ZMod 2) V] (row : I → V) (coeff : I → Module.Dual (ZMod 2) V)
  (level : I → ℕ),
  (∀ (i : I), (coeff i) (row i) = 1) →
    (∀ (i j : I), i ≠ j → level j ≤ level i → (coeff i) (row j) = 0) → Fintype.card I ≤ Module.finrank (ZMod 2) V
@RhoFloor.Track99.restricted_products : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  {R : Submodule (ZMod 2) V} [FiniteDimensional (ZMod 2) V] (P U : Finset (Finset ℕ)) (Q : Finset ℕ → Finset (Finset ℕ))
  (J k : ℕ),
  k ≤ P.card →
    (∀ p ∈ P, k ≤ (Q p).card) →
      (∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U) →
        (∀ u ∈ U, u.card = 4 * J) →
          ∀ (row : ↥U → ↥R) (coeff : ↥U → Module.Dual (ZMod 2) ↥R) (level : ↥U → ℕ),
            (∀ (i : ↥U), (coeff i) (row i) = 1) →
              (∀ (i j : ↥U), i ≠ j → level j ≤ level i → (coeff i) (row j) = 0) →
                k ^ 2 ≤ 2 ^ (4 * J) * Module.finrank (ZMod 2) ↥R
@RhoFloor.Track99.polar_square : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [inst_2 : Fintype V] (Q c : V → ZMod 2) (B : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V),
  (∀ (d x : V), Q (d + x) + Q x = (B d) x + c d) →
    (∑ x, RhoFloor.Track99.phase (Q x)) ^ 2 ≤ ↑(Fintype.card V) * ↑(Nat.card ↥B.ker)
@RhoFloor.Track99.match_expansion : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] [Fintype V]
  [inst_3 : Fintype (Module.Dual (ZMod 2) V)] [inst_4 : DecidableEq V] {X : Type} [inst_5 : Fintype X]
  (Q predictor : X → V),
  ∑ φ, ∑ x, RhoFloor.Track99.phase (φ (Q x)) * RhoFloor.Track99.phase (φ (predictor x)) =
    ↑{x | Q x = predictor x}.card * ↑(Fintype.card (Module.Dual (ZMod 2) V))
@RhoFloor.Track99.block_rank : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {E : Type}
  [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) V]
  [FiniteDimensional (ZMod 2) E] (A : V →ₗ[ZMod 2] V) (B : E →ₗ[ZMod 2] E),
  Module.finrank (ZMod 2) ↥(A.prodMap B).range = Module.finrank (ZMod 2) ↥A.range + Module.finrank (ZMod 2) ↥B.range
RhoFloor.Track99.rank_examples : (∀ (x d : ZMod 2), (d + x) * (d + x) + x * x = 0 + d) ∧
  ∀ (i : Fin 1), LinearMap.id 1 = 1 ∧ ∀ (j : Fin 1), i ≠ j → 0 = 0
@RhoFloor.Track99.light_masks : ∀ {M V E : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module (ZMod 2) M]
  [inst_2 : Fintype M] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [inst_6 : AddCommGroup E] [inst_7 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  (B : M →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) M) (t : ℕ),
  (∀ d ∈ W, d ≠ 0 → 2 * t ≤ Module.finrank (ZMod 2) ↥(B d).range) →
    {x | Module.finrank (ZMod 2) ↥(B x).range < t}.card * 2 ^ Module.finrank (ZMod 2) ↥W ≤ Fintype.card M
@RhoFloor.Track99.triple_collision : ∀ {M V E : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module (ZMod 2) M]
  [inst_2 : Fintype M] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [inst_6 : AddCommGroup E] [inst_7 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  (B : M →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) M) (t : ℕ),
  t + 1 ≤ Module.finrank (ZMod 2) ↥W →
    2 / 2 ^ t < (∑ x, 1 / 2 ^ Module.finrank (ZMod 2) ↥(B x).range) / ↑(Fintype.card M) →
      ∃ d ∈ W, d ≠ 0 ∧ Module.finrank (ZMod 2) ↥(B d).range < 2 * t
@RhoFloor.Track99.triple_union : ∀ {M I : Type} [DecidableEq I] [inst : Fintype I] [Nonempty I] [DecidableEq M]
  (low : M → Finset I) (W : Finset M) (a : I → ℝ) (h t s d : ℕ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      W.card ≤ 2 ^ (t + 1) →
        (∀ (i : I), (2 / 2 ^ t) ^ s < a i → ∃ L ∈ W, i ∈ low L) →
          (∀ L ∈ W, ↑(low L).card * 2 ^ d ≤ 2 ^ (2 * h * (2 * t)) * ↑(Fintype.card I)) →
            p ≤ 2 ^ (t + 1 + 2 * h * (2 * t)) / 2 ^ d + (2 / 2 ^ t) ^ s
RhoFloor.Track99.rank_collision_example : have B := 0;
∃ d ∈ ⊤, d ≠ 0 ∧ Module.finrank (ZMod 2) ↥(B d).range < 2 * 2
RhoFloor.Track99.chain_decay : ∀ (mass : ℕ → ℝ) (q : ℝ) (steps : ℕ),
  q ≤ 1 → mass 0 ≤ 1 → (∀ i < steps, mass (i + 1) ≤ (1 - q) * mass i) → mass steps ≤ (1 - q) ^ steps
@RhoFloor.Track99.discarded_mass : ∀ {I : Type} (tiny : Finset I) (mass : I → ℝ) (K b : ℕ) (overhead : ℝ),
  ↑tiny.card ≤ overhead * 2 ^ (K * b) →
    (∀ i ∈ tiny, mass i ≤ 1 / 2 ^ ((K + 2) * b)) → ∑ i ∈ tiny, mass i ≤ overhead / 2 ^ (2 * b)
@RhoFloor.Track99.separate_column : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] (x y : V),
  x ≠ 0 → x ≠ y → ∃ φ, φ x = 1 ∧ φ y = 0
@RhoFloor.Track99.tensor_contraction : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [DecidableEq V] (cols : Finset V),
  ∀ x ∈ cols,
    x ≠ 0 → ∀ (K : ℕ) (slot : Fin K → V), (∀ y ∈ cols, ∃ i, slot i = y) → ∃ mask, ∑ y ∈ cols, ∏ i, (mask i) y = 1
RhoFloor.Track99.tensor_bias : ∀ (K positive negative : ℕ),
  0 < positive →
    0 < negative →
      positive + negative ≤ 2 ^ (K * K) → |(↑positive - ↑negative) / (↑positive + ↑negative)| ≤ 1 - 2 / 2 ^ (K * K)
RhoFloor.Track99.twisted_blocks : ∀ (K p d : ℕ) (coeff bias : ℝ),
  |coeff| ≤ 2 ^ (K * K * d) →
    |bias| ≤ (1 - 2 / 2 ^ (K * K)) ^ (p - d) →
      |coeff * bias| ≤ 1 → |coeff * bias| ≤ min 1 (2 ^ (K * K * d) * (1 - 2 / 2 ^ (K * K)) ^ (p - d))
RhoFloor.Track99.tensor_examples : (∀ y ∈ {1}, ∃ i, (fun x => 1) i = y) ∧
  1 + 15 ≤ 2 ^ (2 * 2) ∧ 2 ≤ 1 * 2 ^ (2 * 1) ∧ 1 / 32 ≤ 1 / 2 ^ ((2 + 2) * 1)
@RhoFloor.Track99.derivative_edits : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] [DecidableEq V]
  (f g : V → ZMod 2) (d : V), {x | f (x + d) + f x ≠ g (x + d) + g x}.card ≤ 2 * {x | f x ≠ g x}.card
@RhoFloor.Track99.paired_anchors : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] [inst_2 : DecidableEq V]
  (good : Finset V) (d : V),
  4 * Fintype.card V < 5 * good.card → 3 * Fintype.card V < 5 * {x ∈ good | x + d ∈ good}.card
RhoFloor.Track99.anchor_average : ∀ (total weak good : ℕ),
  98 * total ≤ 100 * good → 5 * good + weak ≤ 5 * total → 5 * weak ≤ total
@RhoFloor.Track99.edit_transfer : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] [DecidableEq V] (r : ℕ)
  (f g : V → ZMod 2) (d : V),
  3 * Fintype.card V ≤ 5 * 2 ^ r * {x | f (x + d) + f x ≠ g (x + d) + g x}.card →
    3 * Fintype.card V ≤ 10 * 2 ^ r * {x | f x ≠ g x}.card
@RhoFloor.Track99.tilt_dimension : ∀ {V : Type} [inst : AddCommGroup V] [Fintype V] [inst_2 : _root_.Module (ZMod 2) V]
  (last : V →ₗ[ZMod 2] ZMod 2), (∃ v, last v = 1) → Module.finrank (ZMod 2) ↥last.ker + 1 = Module.finrank (ZMod 2) V
RhoFloor.Track99.half_lower : ∀ (passes : ℕ → ℕ → Prop),
  (∀ (n s : ℕ), passes n s → n ≤ 2 * s + 1) → ∀ c ∈ RhoFloor.Track99.rates passes, 1 / 2 ≤ c
RhoFloor.Track99.period_necessity : ∀ (n s : ℕ) (A : (Fin n → ZMod 2) →ₗ[ZMod 2] Fin (2 * s + 1) → ZMod 2)
  (decode : (Fin (2 * s + 1) → ZMod 2) → ZMod 2), RhoFloor.Track99.periods (decode ∘ ⇑A) = ⊥ → n ≤ 2 * s + 1
RhoFloor.Track99.period_infimum : ∀ (passes : ℕ → ℕ → Prop),
  (∀ (n s : ℕ), passes n s → n ≤ 2 * s + 1) →
    (∀ (ε : ℝ),
        0 < ε →
          ∃ N,
            ∀ (n : ℕ),
              N ≤ n →
                ∃ s pool small middle large,
                  ↑s ≤ (1 / 2 + ε) * ↑n ∧
                    small.card + middle.card + large.card < pool.card ∧
                      ∀ i ∈ pool, i ∉ small → i ∉ middle → i ∉ large → passes n s) →
      IsGLB (RhoFloor.Track99.rates passes) (1 / 2)
RhoFloor.Track99.half_example : IsGLB (RhoFloor.Track99.rates fun n s => n ≤ 2 * s + 1) (1 / 2)
RhoFloor.Track99.edit_example : have f := fun x => x;
have g := fun x => 0;
3 * Fintype.card (ZMod 2) ≤ 5 * 2 ^ 1 * {x | f (x + 1) + f x ≠ g (x + 1) + g x}.card ∧
  4 * Fintype.card (ZMod 2) < 5 * Finset.univ.card
@RhoFloor.Track99.wire_add : ∀ {V : Type} [inst : AddCommGroup V] (S : Set V) (A B C D : V → ZMod 2),
  RhoFloor.Track99.wirePair S A C →
    RhoFloor.Track99.wirePair S B D → RhoFloor.Track99.wirePair S (fun x => A x + B x) fun x => C x + D x
@RhoFloor.Track99.wire_input : ∀ {V : Type} [inst : AddCommGroup V] (S : Set V) [inst_1 : _root_.Module (ZMod 2) V]
  (L : Module.Dual (ZMod 2) V) (b c : ZMod 2), RhoFloor.Track99.wirePair S (fun x => L x + b) fun x => L x + c
@RhoFloor.Track99.gate_split : ∀ {V : Type} [inst : AddCommGroup V] (S : Set V) (A B C D : V → ZMod 2),
  RhoFloor.Track99.flatCell S →
    RhoFloor.Track99.wirePair S A C →
      RhoFloor.Track99.wirePair S B D →
        ∃ q,
          RhoFloor.Track99.affineCell S q ∧
            ∀ (c : ZMod 2),
              have T := {x | x ∈ S ∧ q x = c};
              RhoFloor.Track99.flatCell T ∧ RhoFloor.Track99.wirePair T (fun x => A x * B x) fun x => C x * D x
@RhoFloor.Track99.common_tree : ∀ {V : Type} [inst : AddCommGroup V] (s : ℕ) (A B C D : ℕ → V → ZMod 2),
  (∀ i < s,
      ∀ (S : Set V),
        RhoFloor.Track99.flatCell S →
          RhoFloor.Track99.ready A B C D i S →
            RhoFloor.Track99.wirePair S (A i) (C i) ∧ RhoFloor.Track99.wirePair S (B i) (D i)) →
    ∃ code,
      (∀ (x : V), code x < 2 ^ s) ∧
        ∀ (j : ℕ), RhoFloor.Track99.flatCell {x | code x = j} ∧ RhoFloor.Track99.ready A B C D s {x | code x = j}
RhoFloor.Track99.joint_leaf_bound : ∀ (n s : ℕ) (A B C D : ℕ → (Fin n → ZMod 2) → ZMod 2),
  (∀ i < s,
      ∀ (S : Set (Fin n → ZMod 2)),
        RhoFloor.Track99.flatCell S →
          RhoFloor.Track99.ready A B C D i S →
            RhoFloor.Track99.wirePair S (A i) (C i) ∧ RhoFloor.Track99.wirePair S (B i) (D i)) →
    ∃ code,
      (Finset.image code Finset.univ).card ≤ 2 ^ min s n ∧
        ∀ (j : ℕ), RhoFloor.Track99.flatCell {x | code x = j} ∧ RhoFloor.Track99.ready A B C D s {x | code x = j}
RhoFloor.Track99.tree_example : ∀ (S : Set (ZMod 2)),
  (RhoFloor.Track99.wirePair S (fun x => x) fun x => x + 1) ∧ RhoFloor.Track99.wirePair S (fun x => x + 1) fun x => x
@RhoFloor.Track99.pair_entry : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] (a b : V)
  (i j : Module.Dual (ZMod 2) V), j (((RhoFloor.Track99.exteriorRow a) b) i) = i a * j b - i b * j a
@RhoFloor.Track99.exceptional_cap : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) V →ₗ[ZMod 2] V)) (t : ℕ),
  Module.finrank (ZMod 2) ↥U + t.choose 2 < t * t →
    ∃ S,
      Module.finrank (ZMod 2) ↥S < t ∧
        ∀ a ∉ S, Module.finrank (ZMod 2) ↥(Submodule.comap (RhoFloor.Track99.exteriorRow a) U) ≤ t
@RhoFloor.Track99.wedge_seeding : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [inst_3 : Fintype V] (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) V →ₗ[ZMod 2] V))
  (t : ℕ),
  Module.finrank (ZMod 2) ↥U + t.choose 2 < t * t →
    ∑ a, Nat.card ↥(Submodule.comap (RhoFloor.Track99.exteriorRow a) U) ≤ 2 * 2 ^ t * Fintype.card V
RhoFloor.Track99.wedge_example : Module.finrank (ZMod 2) ↥⊥ + Nat.choose 2 2 < 2 * 2
RhoFloor.Track99.cubic_flat_witness : let V := Fin 3 → ZMod 2;
have f := fun x => x 0 * x 1 * x 2;
∀ (a : Equiv.Perm V), ∑ x, f (a x) = 1
RhoFloor.Track99.all_flats_witness : ∀ (flats : Finset (Equiv.Perm (Fin 3 → ZMod 2))),
  let V := Fin 3 → ZMod 2;
  have f := fun x => x 0 * x 1 * x 2;
  have degree := fun g => if ∑ x, g x = 0 then 2 else 3;
  ∃ c ∈ {2}, ↑c ≤ (1 + 1 / 10) * 3 ∧ ∀ a ∈ flats, 2 * 1 < degree fun x => f (a x)
RhoFloor.Track99.seeding_growth_witness : have P := {{0, 1}};
have U := {{0, 1, 2, 3}};
P.card * 2 ≤ 4 * (2 * 1 + 2).choose 2 * U.card ∧ 1 ^ 2 ≤ 2 ^ (4 * 1) * Module.finrank (ZMod 2) ↥⊤
RhoFloor.Track99.coset_witness : let V := Fin 2 → ZMod 2;
have L := LinearMap.lsmul (ZMod 2) V;
{x | Module.finrank (ZMod 2) ↥(L x).range < 1}.card * 2 ^ Module.finrank (ZMod 2) ↥⊤ ≤ Fintype.card (ZMod 2)
RhoFloor.Track99.readout_witness : 1 / 16 ≤ 2 ^ (2 * 1 * 1) / 2 ^ 6 + 1 / 2 ^ (1 * 4) ∧
  1 / 16 ≤ 2 ^ (2 + 1 + 2 * 1 * (2 * 2)) / 2 ^ 16 + (2 / 2 ^ 2) ^ 4
RhoFloor.Track99.stack_witness : ∃ bad,
  bad.card ≤ 2 ^ (1 * 1) * 0 ∧ ∀ x ∉ bad, ∀ (z : Fin 1 → Fin 1 → ZMod 2), ∑ i, (z i 0 + ↑↑x * 0) = 0 → z = 0
RhoFloor.Track99.late_witness : (1 / 2) ^ 2 ≤ (2 ^ 2 / 2 ^ 4 + 1 / 2 ^ 2) ^ 2 ∧
  ∑ _i ∈ Finset.range 2, 1 / 32 ≤ 1 / 2 ^ (2 * 1)
RhoFloor.Track99.moment_witness : (∑ _l ∈ {List.replicate 8 ()}, 1) / 1 ^ (2 * 4) ≤
  (∏ i ∈ Finset.range 4, (2 * ↑i + 1)) / 1 ^ 4 + 0
RhoFloor.Track99.moment_resistance_witness : ↑{x | 3 / 4 ≤ |if ↑x = 0 then 1 else 0|}.card * (3 / 4) ^ 8 ≤
  ↑(Fintype.card (Fin 16)) * (105 / 4 ^ 4 + 0)
RhoFloor.Track99.tree_witness : ∃ code,
  (Finset.image code Finset.univ).card ≤ 2 ^ min 1 2 ∧
    ∀ (j : ℕ),
      RhoFloor.Track99.flatCell {x | code x = j} ∧
        RhoFloor.Track99.ready (fun x x_1 => x_1 0) (fun x x_1 => x_1 1) (fun x x_1 => x_1 0 + 1)
          (fun x x_1 => x_1 1 + 1) 1 {x | code x = j}
RhoFloor.Track99.exponent_witness : 1 / 2 = min (1 / 2) 1 ∧ 1 / 2 = min (1 / 2) 1
RhoFloor.Track99.covering_witness : Nat.card ↥LinearMap.id.ker = 2 ^ (1 - 1) ∧ 2 < 1 + 2 * √4
```
