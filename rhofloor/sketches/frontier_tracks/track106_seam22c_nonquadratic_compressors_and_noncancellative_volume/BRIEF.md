# Track 106 · Splitting positions, exact positive sums and fixed maps

The entry point is [Track106.lean](../../../RhoFloor/Frontier/Track106.lean).
Its conjunction names each of the 162 public component theorems exactly once.
The terms, their hypotheses and the selected finite models are the scope of the formal result.
See [PROOF_DRAFT.md](PROOF_DRAFT.md) for the argument crossing those interfaces and
[TRACK106_LEAN_STATUS.md](TRACK106_LEAN_STATUS.md) for the reproducible checks.
The [Stage 1 report](../../blueprints/seam_22c_nonquadratic_compressors_and_noncancellative_volume/SEAM_REPORT.md)
and its probe remain frozen.

## Results and boundaries

| Attack | Lean modules after the Track106 prefix | What the application still needs |
|---|---|---|
| 1a | Split, Fractional | The stochastic interpretation and averaging of normalized column tests over histories. The 52-position witness uses the uniform-subset pair marginals and the variance comparison. |
| 1b | Dual, Projection | Full-ball shares, supply comparison and repeatability on high-girth inputs. Scalar estimates must hold for all child assignments. The edge and endpoint test hypotheses are explicit. |
| 1c | Cuts, Orientation | A normalized layer recurrence for the sufficient bound. The independent rank argument needs the symbolic equality identity, locality at each position, rank bounds after conditioning and the forest cutting estimates. |
| 2a | Gram, Range, Tickets, Advice | Machine and table encodings, the passage to grid rows, binary-field hash generation and its independence law, compiler resources, transcript estimates and finite prefix extension for enumerated oracle requirements. |
| 2b | Uniform | Logspace or polynomial-time generators, tableau and path encodings, target computation, choice of basis and a valid matrix or scalar specialization. |
| 2c | Isolation | The sparse ensemble and its distance estimate, character bias, maps to unique traces, circuit and wire costs. Boolean witnesses must yield distinct exponent vectors of degree at most the witness length. |
| 3a | Matrix | Supplied complete decompositions, the rank-sum and information-factorization hypotheses, and full occurrence billing. The floor concerns this bill only. |
| 3b | Degree, Embedding, Stream | Circuit size counts binary products with affine work free. Volume recovery, admissible window maxima and cut bases with their local work estimates are hypotheses. |

Two qualifications affect the statements themselves.

* The width exponent is p and the dual exponent is r = p/(p−1). The minimum of
  max(2,r) is 2 on the entire interval p ≥ 2. Only p = 2 is self-dual and the
  least minimizer. The theorem `minimizing_p` includes the counterexample p = 3.
* **Designated advice** means one string chosen for each length. The UP or FewP
  bound and the exact nonnegative total must hold on every ordinary input at that
  length with this string. There is no bound on malformed or unchosen advice.
  `wrong_advice` and `exponential_survivors` disprove an all-advice guarantee
  for this verifier. They do not distinguish two language classes.

The oracle conclusions are implications from stated model and extension conditions.
The argument does not decide SAT membership in positive volume, an ordinary class
separation, an unrestricted lower bound for H, ports, or a runtime lower bound for
a closed scalar. The sharpness example concerns the backward comparison alone.
The sparse and streaming constructions account separately for equality copies and uses.

## Audit and scanner contract

[Audit.lean](Audit.lean) checks the following 120-column signatures against the kernel.
For each leaf it checks the ordered name, slice length, ordinary signature hash,
fully explicit printer hash and hash of the constructor representation of the kernel
type. The elaborator reproduces both printed forms. The runtime rechecks the text
and kernel pins without relying on imported printer extensions. Both paths check
direct constants, exact types and definitional equality, public and private inventory,
definition reachability and the transitive foundation. Re-parsing the end of main and
the final command enforces adjacency and EOF. Comments and whitespace are trivia.
The closure includes declarations from these modules and their dependencies.

[verify_track106.py](verify_track106.py) seals the library, this directory and the two
frozen inputs. Its own SHA-256 uses 64 zeroes in place of its single self-hash value.
All other file hashes cover every byte. The scanner runs on both Python sources as one
program with the local import expanded. [scan_track106.py](scan_track106.py) adapts
the Track 105 lexical and AST checks. Its contract is deliberately bounded.

* Lean scope analysis recognizes the named declarations, namespaces and imports used
  here. It masks nested comments and literals, tracks attributes, declaration binders,
  quantifiers, lambda arrows, match arms, local let and have blocks, shadowing and
  typed receivers. The roots are theorem and type declarations in the library and
  main in the audit. The kernel traversal independently follows actual elaborated
  values and types, including private helpers. Macro expansion and arbitrary syntax
  extensions are outside the lexical analysis.
* The Python analysis follows possible reaching definitions in source evaluation
  order. It models lexical scopes, defaults, decorators, class resolution, returns,
  loop control, short-circuit conditions and comprehensions. Decorators apply from
  the inside out, retaining known replacements and wrapper captures. Chained
  comparisons evaluate shared operands once and stop at a false link. Literal arithmetic is
  bounded. Known finite sequences and built-in ranges through 256 elements can be
  expanded, including named ranges and simple integer endpoints. Unknown values
  conservatively join possible paths. Dynamic imports, reflection, arbitrary
  exceptions and effects of library code are outside this model. A reachable
  reference is a static use and need not execute on every run.
* Negative fixtures check shadowing, control flow and structural mutations alongside
  live cases. Separate kernel tests compile the altered cubic witness and umbrella in
  a temporary tree. Opaque, interposed and trailing commands are tested in both modes.
  SHA pins catch unrelated changes even outside the source scanners' grammar.

## Ordered component signatures

Each signature below is the ordinary Lean rendering with the current notation.
The explicit forms and raw type hashes are pinned in the audit.

### Verbatim stdout

```text
@RhoFloor.Track106.unambiguous_positive : ∀ {M : Set (RhoFloor.Track106.Evaluation ℕ)}
  {N : Set (RhoFloor.Track106.Evaluation ℝ)} (codes : ℕ → Set ℕ),
  (∀ V ∈ M, (fun n a x => ↑(V n a x)) ∈ N) → RhoFloor.Track106.UPpoly M codes ⊆ RhoFloor.Track106.PositiveVolume N codes
@RhoFloor.Track106.positive_few : ∀ {M : Set (RhoFloor.Track106.Evaluation ℕ)}
  {N : Set (RhoFloor.Track106.Evaluation ℝ)} (codes : ℕ → Set ℕ),
  (∀ W ∈ N,
      ∃ V ∈ M,
        ∃ c,
          ∀ (n a : ℕ),
            a ∈ codes n →
              ∀ (L : Fin (2 ^ n) → Prop),
                (∀ (x : Fin (2 ^ n)), W n a x = if L x then 1 else 0) →
                  ∃ s enc w μ,
                    (∀ (i : Fin s), enc i ∈ codes n) ∧
                      (∀ (i : Fin s), 0 ≤ w i) ∧
                        ∑ i, w i = 1 ∧
                          100 * (↑n + 1) ≤ μ ∧
                            ∀ (x : Fin (2 ^ n)),
                              (∑ i, if ¬((0 < V n (enc i) x ↔ L x) ∧ V n (enc i) x ≤ (n + 2) ^ c) then w i else 0) ≤
                                (1 / (0.98 * μ)) ^ (n + 1) + (↑n + 1) * (1 / 10) ^ (2 * (n + 1))) →
    RhoFloor.Track106.PositiveVolume N codes ⊆ RhoFloor.Track106.FewPoly M codes
@RhoFloor.Track106.sat_transfer : ∀ {NP N Few : Set RhoFloor.Track106.Language} {sat : RhoFloor.Track106.Language},
  sat ∈ N →
    N ⊆ Few →
      ∀ (reduce : RhoFloor.Track106.Language → RhoFloor.Track106.Language → Prop),
        (∀ L ∈ NP, reduce L sat) → (∀ (L K : RhoFloor.Track106.Language), reduce L K → K ∈ Few → L ∈ Few) → NP ⊆ Few
RhoFloor.Track106.surviving_pair : ∀ (a b x y : ℝ), 0.8 ≤ a → 0.8 ≤ b → x ≤ 0.1 → y ≤ 0.1 → 1.1 < a - x + (b - y)
@RhoFloor.Track106.small_row : ∀ {empty single pair lost : ℝ},
  0 ≤ empty →
    0 ≤ single →
      0 ≤ pair →
        empty = 0 ∨ empty = 1 →
          lost ≤ 1 / 10 → (empty = 0 → 1 - 2 * single - lost ≤ pair) → 1 / 20 ≤ (empty + single + pair) / 3
@RhoFloor.Track106.petal_hit : ∀ {D t s : ℝ},
  1 ≤ s →
    1 < D →
      D ≤ 8 * s * t →
        4 * s * t ≤ D →
          2 ≤ t → 1 / (16 * s) ≤ t / D * (1 - (s - 1) * (t - 1) / (D - 1)) ∧ 1 / 6 ≤ t * (t - 1) / (2 * t * (2 * t - 1))
@RhoFloor.Track106.conditional_petals : ∀ {I : Type} [inst : Fintype I] (w p : I → ℝ),
  (∀ (i : I), 0 ≤ w i) → ∑ i, w i = 1 → (∑ i, w i * p i) ^ 2 ≤ ∑ i, w i * p i ^ 2
@RhoFloor.Track106.large_row : ∀ {s good collision cross fail : ℝ},
  0 < s →
    1 / (32 * s) ≤ good →
      collision + cross ≤ 1 / (2048 * s ^ 2) → (good ^ 2 - collision - cross) / 12 ≤ fail → 1 / (32768 * s ^ 2) ≤ fail
@RhoFloor.Track106.restricted_rows : ∀ {ε l p : ℝ},
  0 ≤ ε * l → p * Real.exp (-Real.log 2 * (ε * l / 2)) ≤ Real.exp (-ε * l / 2) → p ≤ Real.exp (-ε * l / 8)
@RhoFloor.Track106.advice_elimination : ∀ {ε l success restricted loss rejected : ℝ},
  0 < ε * l →
    loss ≤ 45e-3 * (ε * l) * success →
      rejected * (0.18 * (ε * l / 2)) ≤ loss →
        success ≤ restricted + rejected → restricted ≤ Real.exp (-ε * l / 8) → success ≤ 2 * Real.exp (-ε * l / 8)
RhoFloor.Track106.diagonal : ∀ (bad : ℕ → (ℕ → Bool) → Prop),
  (∀ (n m : ℕ) (x : ℕ → Bool),
      ∃ k ≥ m + 1, ∃ y, RhoFloor.Track106.Agrees m x y ∧ ∀ (z : ℕ → Bool), RhoFloor.Track106.Agrees k y z → ¬bad n z) →
    ∃ oracle, ∀ (n : ℕ), ¬bad n oracle
@RhoFloor.Track106.strict_sandwich : ∀ {UP N Few : Set RhoFloor.Track106.Language},
  UP ⊆ N →
    N ⊆ Few →
      ∀ (large small : RhoFloor.Track106.Language), large ∈ N → small ∈ Few → large ∉ UP → small ∉ N → UP ⊂ N ∧ N ⊂ Few
RhoFloor.Track106.finite_models : ((fun x x_1 => True) ∈ RhoFloor.Track106.UPpoly {fun x x_1 x_2 => 1} fun x => {0}) ∧
  ((fun x x_1 => True) ∈ RhoFloor.Track106.PositiveVolume {fun x x_1 x_2 => 1} fun x => {0}) ∧
    (fun x x_1 => True) ∈ RhoFloor.Track106.FewPoly {fun x x_1 x_2 => 2} fun x => {0}
@RhoFloor.Track106.transcript_loss : ∀ {P J : Type} [inst : Fintype P] [inst_1 : Fintype J] (w : P → ℝ)
  (queries : P → Finset J) (s : ℕ),
  (∀ (p : P), 0 ≤ w p) →
    (∀ (p : P), (queries p).card ≤ s) → ∑ p, w p ≤ 1.1 → (∑ j, ∑ p, if j ∈ queries p then w p else 0) ≤ 1.1 * ↑s
@RhoFloor.Track106.cross_row_loss : ∀ {s l N ε : ℝ},
  0 < s → 1 ≤ l → 2 ≤ N → 0 ≤ ε → 1000 * s * l ≤ N * ε → 1.02 * l * s * (l - 1) / (N - 1) ≤ 45e-3 * (ε * l)
@RhoFloor.Track106.block_defeat : ∀ {Ω D : Type} [inst : Fintype Ω] [inst_1 : Fintype D] (w : Ω → ℝ),
  (∀ (o : Ω), 0 ≤ w o) →
    ∑ o, w o = 1 →
      ∀ (wins : D → Ω → Prop) (ε l : ℝ),
        (∀ (d : D), (∑ o, if wins d o then w o else 0) ≤ 2 * Real.exp (-ε * l / 8)) →
          ↑(Fintype.card D) * (2 * Real.exp (-ε * l / 8)) < 1 → ∃ o, ∀ (d : D), ¬wins d o
RhoFloor.Track106.single_oracle : ∀ (U N F : (ℕ → Bool) → Set RhoFloor.Track106.Language)
  (large small : (ℕ → Bool) → RhoFloor.Track106.Language),
  (∀ (o : ℕ → Bool), U o ⊆ N o) →
    (∀ (o : ℕ → Bool), N o ⊆ F o) →
      (∀ (o : ℕ → Bool), large o ∈ N o ∧ small o ∈ F o) →
        ∀ (wins : ℕ → (ℕ → Bool) → Prop),
          (∀ (o : ℕ → Bool), large o ∈ U o ∨ small o ∈ N o → ∃ n, wins n o) →
            (∀ (n m : ℕ) (x : ℕ → Bool),
                ∃ k ≥ m + 1,
                  ∃ y, RhoFloor.Track106.Agrees m x y ∧ ∀ (z : ℕ → Bool), RhoFloor.Track106.Agrees k y z → ¬wins n z) →
              ∃ o, U o ⊂ N o ∧ N o ⊂ F o
@RhoFloor.Track106.independent_rows : ∀ {Ω I : Type} [inst : Fintype Ω] [inst_1 : Fintype I] (w : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ (bad : I → Ω → Prop) {ε : ℝ},
        0 ≤ ε →
          (∀ (i : I), ε ≤ ∑ o, if bad i o then w o else 0) →
            ((∑ o, w o * ∏ i, if bad i o then 1 / 2 else 1) = ∏ i, ∑ o, w o * if bad i o then 1 / 2 else 1) →
              have l := ↑(Fintype.card I);
              (∑ o, if ↑{i | bad i o}.card ≤ ε * l / 2 then w o else 0) ≤ Real.exp (-ε * l / 8)
@RhoFloor.Track106.expose_power : ∀ {I : Type} [inst : Fintype I] (x : I → ℝ),
  (∀ (i : I), 0 ≤ x i) → ∀ {G p : ℝ}, 0 ≤ G → 1 < p → G ^ (p - 1) * ∑ i with G < x i, x i ≤ ∑ i, x i ^ p
RhoFloor.Track106.moment_iteration : ∀ (L : ℕ → ℝ) {R C : ℝ},
  (∀ (i : ℕ), L (i + 1) ≤ L i + C * R ^ i) → ∀ (n : ℕ), L n ≤ L 0 + C * ∑ i ∈ Finset.range n, R ^ i
RhoFloor.Track106.moment_regimes : ∀ (R : ℝ),
  0 ≤ R →
    ∀ (n : ℕ),
      have S := ∑ i ∈ Finset.range (n + 1), R ^ i;
      (R < 1 → 1 ≤ S ∧ S ≤ 1 / (1 - R)) ∧ (R = 1 → S = ↑n + 1) ∧ (1 < R → R ^ n ≤ S ∧ S ≤ R ^ n * (R / (R - 1)))
@RhoFloor.Track106.fourth_moment : ∀ {h a b d : ℝ},
  0 < h → 0 ≤ a → 0 ≤ b → h ^ 2 ≤ a * b → b ^ 2 ≤ h * d → d ≤ 3 * h ^ 2 → √(h / 3) ≤ a
RhoFloor.Track106.sign_step : ∀ (x h : ℝ),
  ((x + h) ^ 2 + (x - h) ^ 2) / 2 = x ^ 2 + h ^ 2 ∧ ((x + h) ^ 4 + (x - h) ^ 4) / 2 = x ^ 4 + 6 * x ^ 2 * h ^ 2 + h ^ 4
RhoFloor.Track106.four_lipschitz : ∀ (x y : ℝ), ||x + 2| + |y - 2| - (|x| + |y|)| ≤ 4
RhoFloor.Track106.fair_increment : ∀ (x y t : ℝ),
  |x - y| ≤ 4 → (Real.exp (t * (x - (x + y) / 2)) + Real.exp (t * (y - (x + y) / 2))) / 2 ≤ Real.exp (2 * t ^ 2)
RhoFloor.Track106.martingale_product : ∀ (M : ℕ → ℝ) (t : ℝ),
  M 0 = 1 → (∀ (i : ℕ), M (i + 1) ≤ Real.exp (2 * t ^ 2) * M i) → ∀ (n : ℕ), M n ≤ Real.exp (2 * ↑n * t ^ 2)
@RhoFloor.Track106.optimized_tail : ∀ {E u P : ℝ},
  0 < E → (∀ (t : ℝ), P ≤ Real.exp (2 * E * t ^ 2 - t * u)) → P ≤ Real.exp (-u ^ 2 / (8 * E))
@RhoFloor.Track106.simultaneous_choice : ∀ {I Ω : Type} [inst : Fintype I] [inst_1 : Fintype Ω] (w : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ (bad : I → Ω → Prop) [inst_2 : (i : I) → DecidablePred (bad i)] (b : I → ℝ),
        (∀ (i : I), (∑ x, if bad i x then w x else 0) ≤ b i) → ∑ i, b i < 1 → ∃ x, ∀ (i : I), ¬bad i x
@RhoFloor.Track106.partition_budget : ∀ {I : Type} [inst : Fintype I] {N M : ℝ},
  0 < N → 0 < M → ↑(Fintype.card I) ≤ Real.exp (N / (600 * M)) → ∑ x, Real.exp (-N / (288 * M)) < 1
@RhoFloor.Track106.add_rank : ∀ {K A : Type} [inst : Field K] [inst_1 : Fintype A] (X Y : Matrix A A K),
  (X + Y).rank ≤ X.rank + Y.rank
@RhoFloor.Track106.rank_union : ∀ {I : Type} [inst : Fintype I] {K A : Type} [inst_1 : Field K] [inst_2 : Fintype A]
  [inst_3 : DecidableEq A] (terms : I → Matrix A A K),
  ∑ i, terms i = 1 → ∀ (cost : ℕ), (∀ (i : I), (terms i).rank ≤ cost) → Fintype.card A ≤ Fintype.card I * cost
@RhoFloor.Track106.symbolic_cut : ∀ {E U Z loss : ℕ}, loss ≤ E → 2 ^ E ≤ 2 ^ (U + Z) * 2 ^ (E - loss) → loss ≤ U + Z
@RhoFloor.Track106.forest_quadratic : ∀ {N G B M U Z C d b c q δ : ℝ},
  0 < N →
    0 < M →
      0 < d →
        0 ≤ B →
          δ * q ^ 2 ≤ M →
            U ≤ C * N →
              Z ≤ d * G * N / M →
                3 * B * b ≤ N → C + 2 ≤ c * B / √M → B * (c * N / √M - 3 * b) ≤ U + Z → δ * q ^ 2 / d ≤ G
RhoFloor.Track106.cubic_witness : (∀ (i : Fin 3), ∑ j, RhoFloor.Track106.leftEnd i j = 1) ∧
  (∀ (j : Fin 3), ∑ i, -RhoFloor.Track106.leftEnd i j = -1) ∧ 2 ^ 9 = 8 * 2 ^ (9 - 3)
@RhoFloor.Track106.product_cut : ∀ {I : Type} [inst : Fintype I] (L R : I → ℕ) (E : ℕ),
  ∑ i, (L i + R i) = 2 * E → 2 * ∑ i, min (L i) (R i) + ∑ i, (L i - R i + (R i - L i)) = 2 * E
@RhoFloor.Track106.detached_charge : ∀ {N M C cuts G b U Z B : ℕ},
  0 < M →
    cuts * M ≤ C * N → Z ≤ G * cuts → b ≤ cuts → B * N ≤ U + Z + 3 * B * b → B * N * M ≤ U * M + (G + 3 * B) * (C * N)
@RhoFloor.Track106.restrict_degree : ∀ {V W : Type} [inst : AddCommGroup V] [inst_1 : AddCommGroup W] (A : V → W),
  (∀ (x y : V), A (x + y) = A x + A y) →
    ∀ (n : ℕ) (f : W → RhoFloor.Track105.Bit),
      RhoFloor.Track105.Degree n f → RhoFloor.Track105.Degree n fun x => f (A x)
@RhoFloor.Track106.raise_bit : ∀ {V : Type} [inst : AddCommGroup V] {f : V → RhoFloor.Track105.Bit} (n : ℕ),
  RhoFloor.Track105.Degree n f → RhoFloor.Track105.Degree (n + 1) f
@RhoFloor.Track106.substitute_gate : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ)
  (g : V × RhoFloor.Track105.Bit → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree (d + 1) g →
    ∀ (a b : V → RhoFloor.Track105.Bit),
      RhoFloor.Track105.Degree 1 a →
        RhoFloor.Track105.Degree 1 b → RhoFloor.Track105.Degree (d + 2) fun x => g (x, a x * b x)
@RhoFloor.Track106.circuit_degree : ∀ {V : Type} [inst : AddCommGroup V] (s : ℕ) (f : V → RhoFloor.Track105.Bit),
  RhoFloor.Track106.Circuit s V f → RhoFloor.Track105.Degree (s + 1) f
@RhoFloor.Track106.coordinate_gate : ∀ {V : Type} [inst : AddCommGroup V], RhoFloor.Track105.Degree 1 fun x => x.2
@RhoFloor.Track106.fold_gates : ∀ {V : Type} [inst : AddCommGroup V] {I : Type} (s : Finset I)
  (a : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree 1 a →
    ∀ (f : I → V → RhoFloor.Track105.Bit),
      (∀ i ∈ s, RhoFloor.Track105.Degree 1 (f i)) → RhoFloor.Track106.Circuit s.card V fun x => a x * ∏ i ∈ s, f i x
@RhoFloor.Track106.conjunction_gates : ∀ {V : Type} [inst : AddCommGroup V] {I : Type} (s : Finset I),
  s.Nonempty →
    ∀ (f : I → V → RhoFloor.Track105.Bit),
      (∀ i ∈ s, RhoFloor.Track105.Degree 1 (f i)) → RhoFloor.Track106.Circuit (s.card - 1) V fun x => ∏ i ∈ s, f i x
@RhoFloor.Track106.product_bank : ∀ {V : Type} [inst : AddCommGroup V] {I : Type} [inst_1 : Fintype I] [Nonempty I]
  (s : Finset I) (f a b : I → V → RhoFloor.Track105.Bit),
  (∀ (i : I), RhoFloor.Track105.Degree 1 (f i)) →
    (∀ (i : I), RhoFloor.Track105.Degree 1 (a i)) →
      (∀ (i : I), RhoFloor.Track105.Degree 1 (b i)) →
        RhoFloor.Track106.Circuit (s.card + (Fintype.card I - 1)) V fun x =>
          ∏ i, (f i x + if i ∈ s then a i x * b i x else 0)
@RhoFloor.Track106.xor_affine : ∀ {V : Type} [inst : AddCommGroup V] (s : ℕ) (f a : V → RhoFloor.Track105.Bit),
  RhoFloor.Track106.Circuit s V f → RhoFloor.Track105.Degree 1 a → RhoFloor.Track106.Circuit s V fun x => a x + f x
@RhoFloor.Track106.signed_dual : ∀ {I : Type} [inst : Fintype I] {p r : ℝ},
  p.HolderConjugate r →
    ∀ (u m d : I → ℝ),
      (∀ (i : I), 0 ≤ m i) → ∑ i, |u i| ^ p ≤ 1 → ∑ i, u i * (m i ^ r⁻¹ * d i) ≤ (∑ i, m i * |d i| ^ r) ^ (1 / r)
@RhoFloor.Track106.dual_attained : ∀ {I : Type} [inst : Fintype I] {p r : ℝ},
  p.HolderConjugate r → ∀ (d : I → ℝ), ∃ u, ∑ i, |u i| ^ p = ∑ i, |d i| ^ r ∧ ∑ i, u i * d i = ∑ i, |d i| ^ r
@RhoFloor.Track106.full_ball : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] {p : ℝ} [Nonempty I] [Nonempty J]
  (m : I → ℝ) (s : J → I → ℝ) (b : ℝ),
  (∀ (i : I), 0 ≤ m i) →
    (∀ (j : J) (i : I), 0 ≤ s j i) →
      ((∀ u ∈ RhoFloor.Track103.laws I, ∃ j, ∑ i, u i * (m i / s j i) ^ (p - 1) ≤ b) ↔
        ∃ μ ∈ RhoFloor.Track103.laws J, ∀ (i : I), ∑ j, μ j * (m i / s j i) ^ (p - 1) ≤ b)
@RhoFloor.Track106.pull_power : ∀ {I : Type} [inst : Fintype I] {p r : ℝ},
  p.HolderConjugate r →
    ∀ (u v : I → ℝ) {H b a : ℝ},
      0 ≤ H → 0 ≤ a → ∑ i, |u i| ^ p ≤ b → a ≤ H * |∑ i, u i * v i| ^ r → a ≤ H * b ^ (1 / (p - 1)) * ∑ i, |v i| ^ r
@RhoFloor.Track106.coordinate_lift : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] {r : ℝ} (A B : I → J → ℝ)
  (θ : ℝ), (∀ (j : J), ∑ i, |A i j| ^ r ≤ θ * ∑ i, |B i j| ^ r) → ∑ i, ∑ j, |A i j| ^ r ≤ θ * ∑ i, ∑ j, |B i j| ^ r
@RhoFloor.Track106.gaussian_projection : ∀ {r : ℝ} {E : Type} [inst : NormedAddCommGroup E]
  [inst_1 : InnerProductSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : MeasurableSpace E] [BorelSpace E]
  (L : StrongDual ℝ E),
  0 < r →
    ∫ (x : E), |L x| ^ r ∂ProbabilityTheory.stdGaussian E =
      (‖L‖ ^ 2) ^ (r / 2) * ∫ (t : ℝ), |t| ^ r ∂ProbabilityTheory.gaussianReal 0 1
@RhoFloor.Track106.power_obstruction : ∀ {I : Type} [inst : Fintype I] {r : ℝ} (s : I → ℝ),
  1 ≤ r →
    (∀ (i : I), 0 ≤ s i) →
      ∀ {c θ M α : ℝ},
        0 ≤ c →
          ∀ [Nonempty I],
            ↑(Fintype.card I) * c ≤ ∑ i, s i → ∑ i, s i ^ r ≤ ↑(Fintype.card I) * θ * M ^ α → c ^ r ≤ θ * M ^ α
@RhoFloor.Track106.whole_girth : ∀ {r : ℝ} {D V H Z : Type} [inst : Fintype D] [Nonempty D] [inst_2 : Fintype V]
  [Nonempty V] [DecidableEq V] [inst_5 : Fintype H] [Fintype Z] [inst_7 : DecidableEq Z] {σ : D → Equiv.Perm V} {M : ℕ},
  RhoFloor.Track103.Thin σ M →
    ∀ {μ : H → ℝ},
      μ ∈ RhoFloor.Track103.laws H →
        ∀ (layout : H → V → Z),
          (∀ (h : H) (z : Z), {x | layout h x = z}.card ≤ M) →
            1 ≤ r →
              ∀ (θ : ℝ),
                ∑ a, RhoFloor.Track103.separation μ layout ((σ a.1) a.2) a.2 ^ r ≤
                    ↑(Fintype.card (D × V)) * θ * ↑M ^ (r / max 2 r) →
                  (1 - 1 / ↑(Fintype.card D)) ^ r ≤ θ * ↑M ^ (r / max 2 r)
@RhoFloor.Track106.repeated_floor : ∀ {r : ℝ},
  0 < r →
    ∀ {c k ν : ℝ}, 0 < c → 0 < ν → (∀ (l : ℕ), c ≤ (2 ^ (-r * ν)) ^ l * (2 ^ (k * (r / max 2 r))) ^ l) → max 2 r ≤ k / ν
@RhoFloor.Track106.minimizing_p : ∀ {p : ℝ},
  1 < p → (max 2 (p / (p - 1)) = 2 ↔ 2 ≤ p) ∧ (p / (p - 1) = 2 ↔ p = 2) ∧ max 2 (3 / (3 - 1)) = 2
@RhoFloor.Track106.graph_value : ∀ {q : ℕ}
  (B : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q) (x y : RhoFloor.Track105.Cube q),
  RhoFloor.Track106.graphBit B (x, y) = if y = B x then 1 else 0
@RhoFloor.Track106.balance_pin : ∀ {q : ℕ}
  (B : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q) (x z y : RhoFloor.Track105.Cube q),
  RhoFloor.Track106.balanced B (0, x, 0, y) = RhoFloor.Track106.graphBit B (x, y) ∧
    RhoFloor.Track106.balanced B (0, x, z, y) + RhoFloor.Track106.balanced B (1, x, z, y) = 1
@RhoFloor.Track106.graph_gates : ∀ {q : ℕ}
  (B : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q),
  0 < q →
    RhoFloor.Track106.Circuit (q - 1) (RhoFloor.Track105.Cube q × RhoFloor.Track105.Cube q)
      (RhoFloor.Track106.graphBit B)
@RhoFloor.Track106.balanced_gates : ∀ {q : ℕ}
  (B : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q),
  0 < q → RhoFloor.Track106.Circuit (2 * q - 1) (RhoFloor.Track106.Input q) (RhoFloor.Track106.balanced B)
@RhoFloor.Track106.exact_graph : ∀ {q : ℕ}
  (B : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q),
  0 < q →
    RhoFloor.Track105.Degree q (RhoFloor.Track106.graphBit B) ∧
      (∀ (d : ℕ), RhoFloor.Track105.Degree d (RhoFloor.Track106.graphBit B) → q ≤ d) ∧
        ∀ (s : ℕ),
          RhoFloor.Track106.Circuit s (RhoFloor.Track105.Cube q × RhoFloor.Track105.Cube q)
              (RhoFloor.Track106.graphBit B) →
            q - 1 ≤ s
@RhoFloor.Track106.quadratic_parity : ∀ {q : ℕ}
  (B : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q),
  ∑ x, ∑ z, RhoFloor.Track106.balanced B (0, x, z, 0) = 1
@RhoFloor.Track106.exact_balanced : ∀ {q : ℕ}
  (B : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q),
  0 < q →
    RhoFloor.Track105.Degree (2 * q) (RhoFloor.Track106.balanced B) ∧
      (∀ (d : ℕ), RhoFloor.Track105.Degree d (RhoFloor.Track106.balanced B) → 2 * q ≤ d) ∧
        ∀ (s : ℕ),
          RhoFloor.Track106.Circuit s (RhoFloor.Track106.Input q) (RhoFloor.Track106.balanced B) → 2 * q - 1 ≤ s
@RhoFloor.Track106.weighted_forest : ∀ {D V : Type} [inst : Fintype D] [inst_1 : Fintype V] [DecidableEq V]
  {σ : D → Equiv.Perm V} {M : ℕ},
  RhoFloor.Track103.Thin σ M →
    ∀ (s : Finset V),
      s.card ≤ M →
        ∀ (g : V → ℝ), (∀ (v : V), 0 ≤ g v) → (∀ v ∉ s, g v = 0) → ∑ i, ∑ v, min (g v) (g ((σ i) v)) ≤ ∑ v, g v
@RhoFloor.Track106.gap_positive : ∀ {b : ℝ}, 1 < b → 0 < RhoFloor.Track106.gapPrice b
@RhoFloor.Track106.gap_charge : ∀ {b : ℝ},
  1 < b →
    ∀ {x y : ℝ},
      0 ≤ y → y ≤ x → RhoFloor.Track106.gapPrice b * (x ^ b - 2 * y ^ b) ≤ (x - y) * (x ^ (b - 1) - y ^ (b - 1))
@RhoFloor.Track106.clipped_edge : ∀ {b : ℝ},
  1 < b →
    ∀ (x y t : ℝ),
      have u := max (x - t) 0;
      have v := max (y - t) 0;
      RhoFloor.Track106.gapPrice b * (u ^ b + v ^ b - 3 * min (u ^ b) (v ^ b)) ≤ (x - y) * (u ^ (b - 1) - v ^ (b - 1))
@RhoFloor.Track106.fractional_column : ∀ {D V : Type} [inst : Fintype D] [inst_1 : Fintype V] [DecidableEq V]
  {σ : D → Equiv.Perm V} {M : ℕ} {b : ℝ},
  RhoFloor.Track103.Thin σ M →
    1 < b →
      ∀ (A : V → ℝ) (t : ℝ),
        {v | t < A v}.card ≤ M →
          have u := fun v => max (A v - t) 0;
          RhoFloor.Track106.gapPrice b * ((2 * ↑(Fintype.card D) - 3) * ∑ v, u v ^ b) ≤
            ∑ i, ∑ v, (A v - A ((σ i) v)) * (u v ^ (b - 1) - u ((σ i) v) ^ (b - 1))
@RhoFloor.Track106.column_norm : ∀ {V : Type} [inst : Fintype V] {M : ℕ} {b : ℝ} (u : V → ℝ),
  (∀ (v : V), 0 ≤ u v) →
    ∀ {a : ℝ}, b.HolderConjugate a → {v | u v ≠ 0}.card ≤ M → ∑ v, u v ≤ (∑ v, u v ^ b) ^ b⁻¹ * ↑M ^ a⁻¹
@RhoFloor.Track106.fractional_power : ∀ {M : ℕ} {E : Type} [inst : Fintype E] [Nonempty E] (s : E → ℝ) {a r θ c η : ℝ},
  1 ≤ r →
    0 < a →
      0 ≤ c * η →
        (∀ (i : E), 0 ≤ s i) →
          ↑(Fintype.card E) * (c * η) ≤ ↑M ^ a⁻¹ * ∑ i, s i →
            ∑ i, s i ^ r ≤ ↑(Fintype.card E) * θ → (c * η) ^ r ≤ θ * ↑M ^ (r / a)
@RhoFloor.Track106.disable_zeros : ∀ {I : Type} (s : Finset I) (a : I → ℝ),
  ∏ i ∈ s, a i = if ∃ i ∈ s, a i = 0 then 0 else ∏ i ∈ s, a i
@RhoFloor.Track106.minimum_point : ∀ {I : Type} [inst : Fintype I] (S : Set (I → ℝ)),
  IsClosed S → S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, x ⬝ᵥ x ≤ y ⬝ᵥ y
@RhoFloor.Track106.active_step : ∀ {I K : Type} [inst : Fintype I] [Fintype K] (B : K → I → ℝ) (d : K → ℝ)
  (x v : I → ℝ),
  (∀ (i : K), B i ⬝ᵥ x ≤ d i) →
    (∀ (i : K), B i ⬝ᵥ x = d i → B i ⬝ᵥ v = 0) → ∃ t, 0 < t ∧ t < 1 ∧ ∀ (i : K), B i ⬝ᵥ (x - t • v) ≤ d i
@RhoFloor.Track106.gram_projection : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (A : Matrix J I ℝ)
  (x : I → ℝ) (y : J → ℝ),
  (A * A.transpose).mulVec y = A.mulVec x →
    (∀ (v : I → ℝ), A.mulVec v = 0 → ∃ t, 0 < t ∧ t < 1 ∧ x ⬝ᵥ x ≤ (x - t • v) ⬝ᵥ (x - t • v)) →
      x = A.transpose.mulVec y
@RhoFloor.Track106.gram_numerators : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq J]
  (A : Matrix J I ℤ) (d : J → ℤ) (H : ℤ),
  (∀ (i j : J), |(A * A.transpose) i j| ≤ H) →
    (∀ (i : J), |d i| ≤ H) →
      have G := A * A.transpose;
      have n := Fintype.card J;
      have bound := ↑n.factorial * H ^ n;
      G.mulVec (G.cramer d) = G.det • d ∧ |G.det| ≤ bound ∧ ∀ (i : J), |G.cramer d i| ≤ bound
RhoFloor.Track106.polynomial_bits : ∀ (n H bits : ℕ), H ≤ 2 ^ bits → n.factorial * H ^ n ≤ 2 ^ (n * n + bits * n)
@RhoFloor.Track106.log_grid : ∀ {l y z : ℝ},
  |y - l| ≤ 1 / 256 → |z - y| ≤ 1 / 256 → 0.99 * 2 ^ l ≤ 2 ^ z ∧ 2 ^ z ≤ 1.01 * 2 ^ l
@RhoFloor.Track106.rounded_total : ∀ {I : Type} [inst : Fintype I] (w q : I → ℝ),
  ∑ i, w i = 0 ∨ ∑ i, w i = 1 →
    (∀ (i : I), 0 ≤ q i) →
      (∀ (i : I), q i ≤ 1.01 * w i) →
        ∀ (err : I → ℝ),
          (∀ (i : I), 0.99 * w i - err i ≤ q i) →
            ∑ i, err i ≤ 1 / 256 → ∑ i, w i = 0 ∧ ∑ i, q i = 0 ∨ ∑ i, w i = 1 ∧ 0.98 ≤ ∑ i, q i ∧ ∑ i, q i ≤ 1.02
RhoFloor.Track106.rounding_witness : ∀ (T : ℤ),
  have x := -255 / 2;
  have tickets := ⌊2 ^ ((x + x) / 256) * 2 ^ 25⌋₊;
  have total := 2 * ↑tickets / 2 ^ 25;
  T + (-256 - T) = -256 ∧
    -256 ≤ x + x ∧
      x + x = -255 ∧
        x ^ 2 + x ^ 2 = 65025 / 2 ∧
          (∀ (a b : ℝ), -256 ≤ a + b → a + b ≤ -255 → 65025 / 2 ≤ a ^ 2 + b ^ 2) ∧
            65025 / 2 < 32768 ∧
              (-128) ^ 2 + (-128) ^ 2 = 32768 ∧
                tickets = 16822703 ∧ total = 16822703 / 16777216 ∧ 0.98 ≤ total ∧ total ≤ 1.02
RhoFloor.Track106.dyadic_round : ∀ (w D : ℝ),
  0 ≤ w →
    0 < D →
      have q := ↑⌊w * D⌋₊ / D;
      0 ≤ q ∧ q ≤ w ∧ w - 1 / D ≤ q
@RhoFloor.Track106.path_rounding : ∀ {I : Type} [inst : Fintype I] {h : ℕ} (w z : I → ℝ),
  Fintype.card I = 2 ^ h →
    ∑ i, w i = 0 ∨ ∑ i, w i = 1 →
      (∀ (i : I), 0 ≤ z i) →
        (∀ (i : I), 0.99 * w i - 1 / 2 ^ (h + 12) ≤ z i) →
          (∀ (i : I), z i ≤ 1.01 * w i) →
            have q := fun i => ↑⌊z i * 2 ^ (h + 24)⌋₊ / 2 ^ (h + 24);
            ∑ i, w i = 0 ∧ ∑ i, q i = 0 ∨ ∑ i, w i = 1 ∧ 0.98 ≤ ∑ i, q i ∧ ∑ i, q i ≤ 1.02
@RhoFloor.Track106.six_sockets : ∀ {u j : ℕ} (socket : Fin u × Fin 6 → Fin j),
  (∀ (i : Fin j), Even {a | socket a = i}.card) → (Finset.image socket Finset.univ).card ≤ 3 * u
RhoFloor.Track106.socket_count : ∀ (u j : ℕ),
  Fintype.card (Fin u × Fin 6 → Fin (3 * u)) * j ^ (6 * u) = (3 * u) ^ (6 * u) * Fintype.card (Fin u × Fin 6 → Fin j)
RhoFloor.Track106.socket_union : ∀ (x C : ℝ) (u : ℕ),
  (2 * C) ^ u * (C / 3) ^ (3 * u) * (3 * x) ^ (6 * u) = (54 * C ^ 4 * x ^ 6) ^ u
@RhoFloor.Track106.transpose_unique : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  (A : Matrix I I (ZMod 2)), IsUnit A → ∀ (x : I → ZMod 2), (∃! y, A.mulVec y = x) ∧ ∃! y, A.transpose.mulVec y = x
@RhoFloor.Track106.character_collision : ∀ {I : Type} [inst : Fintype I] (bias : I → ℝ) {p : ℝ},
  p * (↑(Fintype.card I) + 1) = 1 + ∑ i, bias i →
    (∀ (i : I), bias i ≤ 1 / (↑(Fintype.card I) + 1)) → p ≤ 2 / (↑(Fintype.card I) + 1)
@RhoFloor.Track106.isolate_rate : ∀ {s D : ℝ}, 1 ≤ s → 4 * s ≤ D → D ≤ 8 * s → 1 / 16 ≤ s / D * (1 - (s - 1) * 2 / D)
RhoFloor.Track106.list_exponents : ∀ (n : ℕ),
  2 ^ n * 15 ^ (16 * (n + 1)) < 16 ^ (16 * (n + 1)) ∧ 2 ^ n * 3 ^ (4 * (n + 1)) < 4 ^ (4 * (n + 1))
@RhoFloor.Track106.trial_list : ∀ {X H : Type} [inst : Fintype X] [inst_1 : Fintype H] [Nonempty H] (n d b : ℕ),
  0 < d →
    d = b + 1 →
      2 ^ n * b ^ (d * (n + 1)) < d ^ (d * (n + 1)) →
        Fintype.card X ≤ 2 ^ n →
          ∀ (good : X → H → Prop),
            (∀ (x : X), Fintype.card H ≤ d * {h | good x h}.card) → ∃ L, ∀ (x : X), ∃ i, good x (L i)
@RhoFloor.Track106.no_cancellation : ∀ {K I : Type} [inst : Field K] {m : ℕ} (S : Finset I) (e : I → Fin m →₀ ℕ),
  Function.Injective e →
    S.Nonempty →
      (∀ (i : I), ((e i).sum fun x => id) ≤ m) →
        have P := ∑ i ∈ S, (MvPolynomial.monomial (e i)) 1;
        P ≠ 0 ∧ P.totalDegree ≤ m
@RhoFloor.Track106.fingerprint : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] {m : ℕ}
  (P : MvPolynomial (Fin m) K),
  P ≠ 0 →
    P.totalDegree ≤ m →
      2 * m + 2 ≤ Fintype.card K →
        ↑{f ∈ Fintype.piFinset fun x => Finset.univ | (MvPolynomial.eval f) P = 0}.card / ↑(Fintype.card K) ^ m ≤ 1 / 2
@RhoFloor.Track106.functional_parity : ∀ {K I : Type} [inst : AddCommGroup K] (φ : K →+ ZMod 2) (S : Finset I)
  (f : I → K), ∑ i ∈ S, φ (f i) = φ (∑ i ∈ S, f i)
@RhoFloor.Track106.discrete_product : ∀ {K I : Type} [inst : Field K] (S : Finset I) (g : K) (e : I → ℕ),
  ∏ i ∈ S, g ^ e i = g ^ ∑ i ∈ S, e i
@RhoFloor.Track106.signed_or : ∀ {I R : Type} [inst : Fintype I] [inst_1 : CommRing R] (c : I → R) (yes : Prop),
  (yes → ∃ i, c i = 1) → (¬yes → ∀ (i : I), c i = 0) → 1 - ∏ i, (1 - c i) = if yes then 1 else 0
RhoFloor.Track106.pinned_witness : ∑ w, RhoFloor.Track106.branch false w = 1 ∧
  ∑ w, RhoFloor.Track106.branch true w = -2 ∧ 1 - (1 - 2) * (1 - 1) = 1 ∧ 1 - (1 - 0) * (1 - 0) = 0
RhoFloor.Track106.short_volumes : ∀ (m n S h C : ℕ),
  m + 1 ≤ C * (n + 1) →
    S + n ≤ C * (n + 1) →
      1 ≤ h →
        16 * (n + 1) * (m + 1) * (S + n + m + 1) ≤ 32 * C ^ 2 * (n + 1) ^ 3 ∧
          4 * (n + 1) * (S + n + (m + 1) * h) ≤ 8 * C * (n + 1) ^ 2 * h
RhoFloor.Track106.mixed_fiber : ∀ (R D E : ℕ → ℝ) (i j : ℕ),
  i < j →
    (∀ (k : ℕ), 0 < D k) →
      ((∏ h ∈ Finset.range i, R h) * E i * ∏ h ∈ Finset.Ico (i + 1) j, D h) / ∏ h ∈ Finset.range j, D h =
        (∏ h ∈ Finset.range i, R h / D h) * (E i / D i)
RhoFloor.Track106.geometric_bill : ∀ (ρ e : ℝ) (n : ℕ),
  (ρ ^ n + ∑ i ∈ Finset.range n, e * ρ ^ i) * (ρ - 1) = ρ ^ n * (ρ - 1) + e * (ρ ^ n - 1)
@RhoFloor.Track106.swap_cost : ∀ {ρ σ e f : ℝ}, 1 < ρ → 1 < σ → (e + ρ * f ≤ f + σ * e ↔ f / (σ - 1) ≤ e / (ρ - 1))
@RhoFloor.Track106.rank_premium : ∀ {R D b : ℕ}, 2 ≤ b → (2 ^ b - 1) * D ≤ R * 2 ^ (b - 1) → 3 * D ≤ 2 * R
@RhoFloor.Track106.occurrence : ∀ {b : ℕ} {I : Type} [inst : Fintype I] (encode : (Fin b → Bool) → I → Bool)
  (decode : (I → Bool) → Fin b → Bool), Function.LeftInverse decode encode → b ≤ Fintype.card I
@RhoFloor.Track106.list_charge : ∀ {I : Type} [inst : Fintype I] (deg : I → ℕ) (b : ℕ),
  (∀ (i : I), b ≤ deg i) → b * Fintype.card I ≤ ∑ i, deg i
@RhoFloor.Track106.sparse_layer : ∀ {i : ℕ} {b F : ℝ},
  0 < b → b * (3 / 2) ^ i ≤ F → Real.logb 2 b + ↑i * Real.logb 2 (3 / 2) ≤ Real.logb 2 F
RhoFloor.Track106.staircase : ∀ (b : ℕ → ℝ) (L c : ℝ) (j : ℕ),
  (∀ i < j, b i + ↑i * c ≤ L) → ∑ i ∈ Finset.range j, b i ≤ ↑j * L - c * ↑j * (↑j - 1) / 2
RhoFloor.Track106.sparse_floor : ∀ (b : ℕ → ℝ) (j : ℕ) {L W c : ℝ},
  0 < c → 0 ≤ L → W ≤ ∑ i ∈ Finset.range j, b i → (∀ i < j, b i + ↑i * c ≤ L) → √(2 * c * W) - c / 2 ≤ L
RhoFloor.Track106.occurrence_floor : ∀ (b : ℕ → ℝ) (j : ℕ) {F q : ℝ},
  1 ≤ F →
    Real.logb 2 q ≤ ∑ i ∈ Finset.range j, Real.logb 2 (b i) →
      (∀ i < j, 0 < b i) →
        (∀ i < j, b i * (3 / 2) ^ i ≤ F) →
          2 ^ (√(2 * Real.logb 2 (3 / 2) * Real.logb 2 q) - Real.logb 2 (3 / 2) / 2) ≤ F
@RhoFloor.Track106.shared_frontier : ∀ {P ρ e : ℝ},
  0 < P →
    0 < ρ →
      0 ≤ e → ∀ (j : ℕ), Real.logb 2 (P * ρ ^ j * (1 + e)) = Real.logb 2 P + ↑j * Real.logb 2 ρ + Real.logb 2 (1 + e)
@RhoFloor.Track106.mixed_aspects : ∀ {I : Type} [inst : Fintype I] (b k : I → ℝ),
  (∀ (i : I), 0 < k i) → (∀ (i : I), 0 ≤ b i) → (∑ i, b i) ^ 2 ≤ (∑ i, b i / k i) * ∑ i, b i * k i
RhoFloor.Track106.window_transfer : ∀ (v : RhoFloor.Track103.MatrixCost) (q T : ℕ),
  1 ≤ T →
    0 < q →
      ∀ (cost : (Fin q → Fin q → Bool) → ℕ → ℝ) (C : ℝ),
        (∀ (B : Fin q → Fin q → Bool), ∀ t ∈ Finset.Icc 1 T, v q B t ≤ C * cost B t) →
          ∃ B, ∀ t ∈ Finset.Icc 1 T, RhoFloor.Track103.worst v q T * (↑t * ↑q) ≤ C * cost B t
@RhoFloor.Track106.avg_split : ∀ {n : ℕ} (f : RhoFloor.Track106.Signs (n + 1) → ℝ),
  RhoFloor.Track106.avg f =
    (RhoFloor.Track106.avg (RhoFloor.Track106.fixSign f true) +
        RhoFloor.Track106.avg (RhoFloor.Track106.fixSign f false)) /
      2
@RhoFloor.Track106.sign_gap : ∀ {n : ℕ} (f : RhoFloor.Track106.Signs (n + 1) → ℝ),
  RhoFloor.Track106.ChangesFour f →
    |RhoFloor.Track106.avg (RhoFloor.Track106.fixSign f true) -
          RhoFloor.Track106.avg (RhoFloor.Track106.fixSign f false)| ≤
      4
@RhoFloor.Track106.sign_mgf : ∀ {n : ℕ} (f : RhoFloor.Track106.Signs n → ℝ),
  RhoFloor.Track106.ChangesFour f →
    ∀ (t : ℝ),
      (RhoFloor.Track106.avg fun x => Real.exp (t * (RhoFloor.Track106.avg f - f x))) ≤ Real.exp (2 * ↑n * t ^ 2)
@RhoFloor.Track106.orientation_tail : ∀ {n : ℕ} (f : RhoFloor.Track106.Signs n → ℝ),
  RhoFloor.Track106.ChangesFour f →
    0 < n →
      ∀ (u : ℝ),
        0 ≤ u →
          (RhoFloor.Track106.avg fun x => if f x < RhoFloor.Track106.avg f - u then 1 else 0) ≤
            Real.exp (-u ^ 2 / (8 * ↑n))
@RhoFloor.Track106.simultaneous_flattening : ∀ {n : ℕ} {I : Type} [inst : Fintype I]
  (f : I → RhoFloor.Track106.Signs n → ℝ),
  (∀ (i : I), RhoFloor.Track106.ChangesFour (f i)) →
    0 < n →
      ∀ {u : ℝ},
        0 ≤ u →
          (∀ (i : I), 2 * u ≤ RhoFloor.Track106.avg (f i)) →
            ↑(Fintype.card I) * Real.exp (-u ^ 2 / (8 * ↑n)) < 1 → ∃ x, ∀ (i : I), u ≤ f i x
RhoFloor.Track106.sign_moments : ∀ (n : ℕ),
  (RhoFloor.Track106.avg fun x => RhoFloor.Track106.imbalance x ^ 2) = ↑n ∧
    (RhoFloor.Track106.avg fun x => RhoFloor.Track106.imbalance x ^ 4) = 3 * ↑n ^ 2 - 2 * ↑n
@RhoFloor.Track106.sign_absolute : ∀ {n : ℕ},
  0 < n → √(↑n / 3) ≤ RhoFloor.Track106.avg fun x => |RhoFloor.Track106.imbalance x|
@RhoFloor.Track106.cubic_tail : ∀ {n : ℕ} {N M u : ℝ},
  0 < N → 0 < M → 2 * ↑n = 3 * N → u = N / (2 * √(6 * M)) → Real.exp (-u ^ 2 / (8 * ↑n)) = Real.exp (-N / (288 * M))
@RhoFloor.Track106.gaussian_positive : ∀ {r : ℝ}, 0 < r → 0 < ∫ (t : ℝ), |t| ^ r ∂ProbabilityTheory.gaussianReal 0 1
@RhoFloor.Track106.gaussian_lift : ∀ {r : ℝ} {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] {E : Type}
  [inst_2 : NormedAddCommGroup E] [inst_3 : InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [inst_5 : MeasurableSpace E]
  [BorelSpace E],
  0 < r →
    ∀ (L : I → StrongDual ℝ E) (R : J → StrongDual ℝ E) (u : I → ℝ) (v : J → ℝ),
      (∀ (x : E), ∑ i, u i * |(L i) x| ^ r ≤ ∑ j, v j * |(R j) x| ^ r) →
        ∑ i, u i * (‖L i‖ ^ 2) ^ (r / 2) ≤ ∑ j, v j * (‖R j‖ ^ 2) ^ (r / 2)
@RhoFloor.Track106.slot_identity : ∀ {p r : ℝ},
  p.HolderConjugate r →
    ∀ (w a s x : ℝ),
      0 ≤ w → 0 ≤ a → 0 ≤ s → (s = 0 → x = 0) → (w * (a / s) ^ (p - 1)) ^ p⁻¹ * ((w * s) ^ r⁻¹ * x) = a ^ r⁻¹ * (w * x)
@RhoFloor.Track106.weighted_slots : ∀ {p r : ℝ} {I : Type} [inst : Fintype I],
  p.HolderConjugate r →
    ∀ (w s x : I → ℝ),
      (∀ (i : I), 0 ≤ w i) →
        (∀ (i : I), 0 ≤ s i) →
          (∀ (i : I), s i = 0 → x i = 0) →
            ∀ {a b H : ℝ},
              0 ≤ a →
                0 ≤ H →
                  ∑ i, w i * (a / s i) ^ (p - 1) ≤ b →
                    H * (a * |∑ i, w i * x i| ^ r) ≤ H * b ^ (1 / (p - 1)) * ∑ i, w i * s i * |x i| ^ r
@RhoFloor.Track106.regimes : ∀ {r : ℝ}, 1 < r → (2 ≤ r → r / max 2 r = 1) ∧ (r < 2 → r / max 2 r = r / 2)
@RhoFloor.Track106.gram_denominator : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq J]
  (A : Matrix J I ℤ), LinearIndependent ℝ (RhoFloor.Track106.realRows A).row → 0 < (A * A.transpose).det
@RhoFloor.Track106.rational_projection : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq J]
  (A : Matrix J I ℤ) (d : J → ℤ),
  LinearIndependent ℝ (RhoFloor.Track106.realRows A).row →
    ∀ (x : I → ℝ),
      ((RhoFloor.Track106.realRows A).mulVec x = fun j => ↑(d j)) →
        (∀ (v : I → ℝ),
            (RhoFloor.Track106.realRows A).mulVec v = 0 → ∃ t, 0 < t ∧ t < 1 ∧ x ⬝ᵥ x ≤ (x - t • v) ⬝ᵥ (x - t • v)) →
          have G := A * A.transpose;
          ∀ (i : I), x i = ↑(A.transpose.mulVec (G.cramer d) i) / ↑G.det
@RhoFloor.Track106.gram_entries : ∀ {I J : Type} [inst : Fintype I] (A : Matrix J I ℤ),
  (∀ (j : J) (i : I), |A j i| ≤ 1) → ∀ (j k : J), |(A * A.transpose) j k| ≤ ↑(Fintype.card I)
@RhoFloor.Track106.grid_compression : ∀ {I K : Type} [inst : Fintype I] [Fintype K] (B : Matrix K I ℤ) (d : K → ℤ)
  (H : ℤ),
  (∀ (j : K) (i : I), |B j i| ≤ 1) →
    ↑(Fintype.card I) ≤ H →
      (∀ (j : K), |d j| ≤ H) →
        (∃ x, ∀ (j : K), RhoFloor.Track106.realRows B j ⬝ᵥ x ≤ ↑(d j)) →
          ∃ n ≤ Fintype.card I,
            ∃ D P,
              0 < D ∧
                D ≤ ↑n.factorial * H ^ n ∧
                  (∀ (i : I), |P i| ≤ ↑n * (↑n.factorial * H ^ n)) ∧
                    ∀ (j : K), (RhoFloor.Track106.realRows B j ⬝ᵥ fun i => ↑(P i) / ↑D) ≤ ↑(d j)
@RhoFloor.Track106.constant_pullback : ∀ {V Z : Type} [inst : Fintype V] [inst_1 : Fintype Z] (row f : Z → ℝ)
  (e : V → V) (r : ℝ),
  0 < r →
    have A := fun x z => row z;
    have F := fun v => ∑ z, A v z * f z;
    ∑ v, |F v - F (e v)| ^ r = 0
RhoFloor.Track106.split_equality : ¬∃ f g, ∀ (x y : Bool), f x * g y = if x = y then 1 else 0
@RhoFloor.Track106.column_product : ∀ {V Z W : Type} [inst : Fintype V] [inst_1 : Fintype Z] (A : V → Z → ℝ)
  (B : Z → W → ℝ) (w : W),
  (∀ (z : Z), 0 ≤ B z w) →
    ∀ {k s : ℝ}, (∀ (z : Z), ∑ v, A v z ≤ k) → 0 ≤ k → ∑ z, B z w ≤ s → ∑ v, ∑ z, A v z * B z w ≤ k * s
@RhoFloor.Track106.support_product : ∀ {V Z : Type} [inst : Fintype V] [inst_1 : Fintype Z] [DecidableEq V]
  (A : V → Z → ℝ) (b : Z → ℝ) {k s : ℕ},
  (∀ (z : Z), {v | A v z ≠ 0}.card ≤ k) → {z | b z ≠ 0}.card ≤ s → {v | ∑ z, A v z * b z ≠ 0}.card ≤ s * k
@RhoFloor.Track106.threshold_cap : ∀ {V : Type} [inst : Fintype V] (a : V → ℝ),
  (∀ (v : V), 0 ≤ a v) → ∀ {k t : ℝ}, ∑ v, a v ≤ k → ↑{v | t < a v}.card * t ≤ k
@RhoFloor.Track106.threshold_retains : ∀ {Z : Type} [inst : Fintype Z] (a : Z → ℝ),
  ∑ z, a z = 1 → ∀ {t : ℝ}, 0 ≤ t → ↑{z | a z ≠ 0}.card * t ≤ 1 / 2 → 1 / 2 ≤ ∑ z, max (a z - t) 0
@RhoFloor.Track106.entropy_tail : ∀ {Z : Type} [inst : Fintype Z] (a : Z → ℝ),
  (∀ (i : Z), 0 ≤ a i) →
    (∀ (i : Z), a i ≤ 1) → ∀ {t : ℝ}, 0 < t → (∑ i with a i < t, a i) * -Real.log t ≤ ∑ i, a i * -Real.log (a i)
@RhoFloor.Track106.half_threshold : ∀ {Z : Type} [inst : Fintype Z] (a : Z → ℝ),
  ∑ z, a z = 1 → ∀ (t : ℝ), 1 - ∑ i with a i < t, a i ≤ 2 * ∑ i, max (a i - t / 2) 0
RhoFloor.Track106.split_witness : (∀ (v : Bool × Fin 26), ∑ z, RhoFloor.Track106.twoGroups v z = 1) ∧
  (∀ (z : Bool × Fin 13), ∑ v, RhoFloor.Track106.twoGroups v z = 2) ∧
    (∀ (z : Bool × Fin 13), {v | RhoFloor.Track106.twoGroups v z ≠ 0}.card = 26) ∧
      RhoFloor.Track106.twoGroups (true, 0) (true, 0) ≠ RhoFloor.Track106.twoGroups (false, 0) (true, 0)
@RhoFloor.Track106.group_variance : ∀ {V : Type} [inst : Fintype V] (y : V → ℝ),
  ∑ i, y i = 0 → (∑ i, ∑ j, (if i = j then 1 / 2 else 25 / 102) * y i * y j) / 26 ^ 2 = (∑ i, y i ^ 2) / 52 / 51
RhoFloor.Track106.sharp_factor : ∀ (input child variance : ℝ),
  input ≤ 4 * variance / 51 → child = 2 * variance → input ≤ 2 / 51 * child ∧ 2 * (2 / 51) < (1 - 1 / 2) ^ 2
@RhoFloor.Track106.independent_input : ∀ {I J : Type} [inst : Fintype I] (v : I → J → RhoFloor.Track105.Bit)
  (x : I → RhoFloor.Track105.Bit) (a : J → RhoFloor.Track105.Bit) (b : RhoFloor.Track105.Bit),
  ∑ i, i.elim b x • i.elim a v = b • a + ∑ i, x i • v i
@RhoFloor.Track106.dependent_update : ∀ {I J : Type} [inst : Fintype I] (v : I → J → RhoFloor.Track105.Bit)
  (x c : I → RhoFloor.Track105.Bit) (b : RhoFloor.Track105.Bit),
  ∑ i, x i • v i + b • ∑ i, c i • v i = ∑ i, (x i + b * c i) • v i
@RhoFloor.Track106.emit_row : ∀ {I J : Type} [inst : Fintype I] (v : I → Option J → RhoFloor.Track105.Bit)
  (x : I → RhoFloor.Track105.Bit),
  have y := ∑ i, x i • v i;
  y none = ∑ i, x i * v i none ∧ (fun j => y (some j)) = ∑ i, x i • fun j => v i (some j)
@RhoFloor.Track106.delete_row : ∀ {I J : Type}
  (A : (I → RhoFloor.Track105.Bit) →ₗ[RhoFloor.Track105.Bit] Option J → RhoFloor.Track105.Bit),
  Function.Injective ⇑A →
    ∀ (B : (I → RhoFloor.Track105.Bit) →ₗ[RhoFloor.Track105.Bit] J → RhoFloor.Track105.Bit),
      (∀ (x : I → RhoFloor.Track105.Bit) (j : J), B x j = A x (some j)) →
        Module.finrank RhoFloor.Track105.Bit ↥B.ker ≤ 1
RhoFloor.Track106.stream_cost : ∀ (events d : ℕ) (rank work : ℕ → ℕ),
  (∀ i < events, rank i ≤ d) →
    (∀ i < events, work i ≤ 3 * rank i + 3) → ∑ i ∈ Finset.range events, work i ≤ 3 * events * (d + 1)
@RhoFloor.Track106.common_window : ∀ {A : ℕ → Type} (window : ℕ → ℕ) (score : (n : ℕ) → A n → ℕ → ℝ) (J f : ℕ → ℝ),
  (∀ (n : ℕ) (a : A n), ∃ t ∈ Finset.Icc 1 (window n), score n a t ≤ J n) →
    (∀ (n : ℕ), ∃ a, ∀ t ∈ Finset.Icc 1 (window n), J n ≤ score n a t) →
      ((∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, J n < ε * f n) ↔
        ¬∃ ε, 0 < ε ∧ ∃ᶠ (n : ℕ) in Filter.atTop, ∃ a, ∀ t ∈ Finset.Icc 1 (window n), ε * f n ≤ score n a t)
@RhoFloor.Track106.tuple_count : ∀ {T : Type} [inst : Fintype T] (k : ℕ) (keep : T → Prop),
  ↑({t | keep t}.card.descFactorial k) ≤ ∑ e, if ∀ (i : Fin k), keep (e i) then 1 else 0
@RhoFloor.Track106.factorial_moment : ∀ {T Ω : Type} [inst : Fintype T] [inst_1 : Fintype Ω] (k : ℕ)
  (keep : Ω → T → Prop) (w : Ω → ℝ),
  (∀ (o : Ω), 0 ≤ w o) →
    ∀ {ρ μ : ℝ},
      0 ≤ ρ →
        ↑(Fintype.card T) * ρ ≤ 1.02 * μ →
          (∀ (e : Fin k ↪ T), (∑ o, w o * if ∀ (i : Fin k), keep o (e i) then 1 else 0) ≤ ρ ^ k) →
            ∑ o, w o * ↑({t | keep o t}.card.descFactorial k) ≤ (1.02 * μ) ^ k
@RhoFloor.Track106.markov : ∀ {Ω : Type} [inst : Fintype Ω] (w X : Ω → ℝ),
  (∀ (o : Ω), 0 ≤ w o) →
    (∀ (o : Ω), 0 ≤ X o) →
      ∀ (bad : Ω → Prop) [inst_1 : DecidablePred bad] (a : ℝ),
        (∀ (o : Ω), bad o → a ≤ X o) → (∑ o, if bad o then w o else 0) * a ≤ ∑ o, w o * X o
@RhoFloor.Track106.upper_tail : ∀ {Ω : Type} [inst : Fintype Ω] (w : Ω → ℝ) (X : Ω → ℕ),
  (∀ (o : Ω), 0 ≤ w o) →
    ∀ (k : ℕ) {μ : ℝ},
      0 < μ →
        ↑k ≤ μ / 50 →
          ∑ o, w o * ↑((X o).descFactorial k) ≤ (1.02 * μ) ^ k →
            (∑ o, if 16 * μ < ↑(X o) then w o else 0) ≤ (1.02 * μ / (16 * μ - ↑k)) ^ k ∧
              (1.02 * μ / (16 * μ - ↑k)) ^ k ≤ (1 / 10) ^ k
@RhoFloor.Track106.missing_tail : ∀ {Ω : Type} [inst : Fintype Ω] (w X : Ω → ℝ),
  (∀ (o : Ω), 0 ≤ w o) →
    ∀ {m μ : ℝ},
      0 < μ → 0.98 * μ ≤ m → ∑ o, w o * (X o - m) ^ 2 ≤ m → (∑ o, if X o = 0 then w o else 0) ≤ 1 / (0.98 * μ)
RhoFloor.Track106.repetition_budget : ∀ (n : ℕ) {μ : ℝ},
  100 * (↑n + 1) ≤ μ → 2 ^ n * ((1 / (0.98 * μ)) ^ (n + 1) + (↑n + 1) * (1 / 10) ^ (2 * (n + 1))) < 1
@RhoFloor.Track106.choose_advice : ∀ {Ω : Type} [inst : Fintype Ω] (n : ℕ) (w : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ (L : Fin (2 ^ n) → Prop) (count : Fin (2 ^ n) → Ω → ℕ) (cap : ℕ) {μ : ℝ},
        100 * (↑n + 1) ≤ μ →
          (∀ (x : Fin (2 ^ n)),
              (∑ a, if ¬((0 < count x a ↔ L x) ∧ count x a ≤ cap) then w a else 0) ≤
                (1 / (0.98 * μ)) ^ (n + 1) + (↑n + 1) * (1 / 10) ^ (2 * (n + 1))) →
            ∃ a, ∀ (x : Fin (2 ^ n)), (0 < count x a ↔ L x) ∧ count x a ≤ cap
RhoFloor.Track106.wrong_advice : ∀ (n : ℕ), ∑ x, 1 / 2 ^ n = 1 ∧ {i | Polynomial.eval (↑↑i) 0 = 0}.card = 2 ^ n
RhoFloor.Track106.exponential_survivors : ∀ (c : ℕ),
  ∀ᶠ (n : ℕ) in Filter.atTop, (n + 2) ^ c < {i | Polynomial.eval (↑↑i) 0 = 0}.card
@RhoFloor.Track106.repeated_trials : ∀ {Ω : Type} [inst : Fintype Ω] (n : ℕ) (w : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ w i) →
    ∀ (X : Ω → Fin (n + 1) → ℕ) (cap : ℕ) (a b : ℝ),
      (∑ i, if ∀ (j : Fin (n + 1)), X i j = 0 then w i else 0) ≤ a ^ (n + 1) →
        (∀ (j : Fin (n + 1)), (∑ i, if cap < X i j then w i else 0) ≤ b) →
          (∑ i, if ¬(0 < ∑ j, X i j ∧ ∑ j, X i j ≤ (n + 1) * cap) then w i else 0) ≤ a ^ (n + 1) + (↑n + 1) * b
@RhoFloor.Track106.zero_hash_field : ∀ {K : Type} [inst : Field K] (n : ℕ) (code : Fin (2 ^ n) → K)
  (passTest : K → Prop), passTest 0 → {i | passTest (Polynomial.eval (code i) 0)}.card = 2 ^ n
@RhoFloor.Track106.pair_variance : ∀ {T Ω : Type} [inst : Fintype T] [inst_1 : Fintype Ω] (keep : Ω → T → Prop)
  (w : Ω → ℝ),
  (∀ (i : Ω), 0 ≤ w i) →
    ∑ i, w i = 1 →
      ∀ {ρ : ℝ},
        0 ≤ ρ →
          (∀ (t : T), (∑ i, w i * if keep i t then 1 else 0) = ρ) →
            (∀ (e : Fin 2 ↪ T), (∑ o, w o * if ∀ (j : Fin 2), keep o (e j) then 1 else 0) ≤ ρ ^ 2) →
              have m := ↑(Fintype.card T) * ρ;
              have X := fun i => {t | keep i t}.card;
              ∑ i, w i * (↑(X i) - m) ^ 2 ≤ m
RhoFloor.Track106.parity_uniform : ∀ (N : Set (RhoFloor.Track106.Values (ZMod 2)))
  (counts : Set (RhoFloor.Track106.Values ℕ)),
  (∀ f ∈ N, ∃ g ∈ counts, ∀ (n : ℕ) (x : Fin (2 ^ n)), f n x = ↑(g n x)) →
    (∀ g ∈ counts, (fun n x => ↑(g n x)) ∈ N) →
      RhoFloor.Track106.BitsOf N = {L | ∃ g ∈ counts, ∀ (n : ℕ) (x : Fin (2 ^ n)), ↑(g n x) = if L n x then 1 else 0}
@RhoFloor.Track106.signed_uniform : ∀ {R : Type} [inst : Ring R] (N : Set (RhoFloor.Track106.Values R))
  (Gap : Set (RhoFloor.Track106.Values ℤ)) (proj : R → ℤ),
  proj 0 = 0 →
    proj 1 = 1 →
      (∀ f ∈ N, (fun n x => proj (f n x)) ∈ Gap) →
        (∀ g ∈ Gap, (fun n x => ↑(g n x)) ∈ N) → RhoFloor.Track106.BitsOf N = RhoFloor.Track106.BitsOf Gap
RhoFloor.Track106.rational_uniform : ∀ (N : Set (RhoFloor.Track106.Values ℚ)) (Gap : Set (RhoFloor.Track106.Values ℤ))
  (targets : Set (ℕ → ℤ)),
  (∀ f ∈ N, ∃ D ∈ targets, (∀ (n : ℕ), D n ≠ 0) ∧ ∃ g ∈ Gap, ∀ (n : ℕ) (x : Fin (2 ^ n)), ↑(g n x) = ↑(D n) * f n x) →
    (∀ g ∈ Gap, ∀ D ∈ targets, (∀ (n : ℕ), D n ≠ 0) → (fun n x => ↑(g n x) / ↑(D n)) ∈ N) →
      RhoFloor.Track106.BitsOf N = RhoFloor.Track106.LengthGaps Gap targets
@RhoFloor.Track106.denominator_product : ∀ {I : Type} [inst : Fintype I] (a : I → ℚ) (d b : I → ℤ),
  (∀ (i : I), ↑(d i) * a i = ↑(b i)) → ↑(∏ i, d i) * ∏ i, a i = ↑(∏ i, b i)
@RhoFloor.Track106.alphabet_specialization : ∀ {I J R : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : CommRing R] (σ : R →+* ℚ) (w : I → J → R) (z : I → J → ℤ) (d : ℤ) (yes : Prop),
  (∀ (i : I) (j : J), ↑(z i j) = ↑d * σ (w i j)) →
    (∑ i, ∏ j, w i j = if yes then 1 else 0) → ∑ i, ∏ j, z i j = if yes then d ^ Fintype.card J else 0
RhoFloor.Track106.reciprocal_obstruction : ∀ (k : ℕ), 1 < k → ¬IsIntegral ℤ (1 / ↑k)
@RhoFloor.Track106.primitive_one : ∀ {R : Type} [inst : Field R] [CharZero R] (r : R),
  IsIntegral ℤ r → ∀ (k : ℕ), 1 < k → ↑k * r ≠ 1
@RhoFloor.Track106.matrix_specialization : ∀ {I J R : Type} [inst : Fintype I] [inst_1 : Fintype J]
  [inst_2 : DecidableEq J] [inst_3 : CommRing R] (σ : R →+* Matrix J J ℚ) (f : I → List R) (d : ℚ) (v : ℕ),
  (∀ (i : I), (f i).length = v) →
    ∀ (yes : Prop),
      (∑ i, (f i).prod = if yes then 1 else 0) →
        ∀ (j : J), (∑ i, (List.map (fun x => d • σ x) (f i)).prod) j j = if yes then d ^ v else 0
```
