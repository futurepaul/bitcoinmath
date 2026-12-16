# Track 101 · Tree parity descent and a deterministic endpoint

The entry point is `RhoFloor.Track101.track101_master_capstone` in
[Track101.lean](../../../RhoFloor/Frontier/Track101.lean). Its 120 direct components
are listed below in proof order. Each is a theorem in its own right.

## Reading the result

The [proof draft](PROOF_DRAFT.md) gives the mathematical argument, encoding choices
and interfaces to the November results. The [run record](TRACK101_LEAN_STATUS.md)
contains the commands and stdout. The [paper](../../blueprints/seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md)
and its [finite probe](../../blueprints/seam_20b_compressor_wall_and_qp_clock/probe_seam20b.py)
are frozen at Stage 1 commit `705ead488b819fb33e956d17f77c2ce1ad897d08`.

* The job-list argument is exact counting. A single ordered tape has one success
  per tuple of successful paths. Enumeration pays the exponential per job.
  The cap is **min(n, floor(sqrt(w^K))) at every length**, including zero.
* The optional tests leave **H = max(1, pW, pE + 1/2)** unchanged.
  The old optional threshold excludes an actual strict witness at K = 160.
  Single-copy hardness at a polynomial clock fails in this sufficient system.
* The squared metric constant is sharp at **1 + sqrt(13)/4**. Marking needs
  only the indicated seed and slot coordinates to achieve **4d²** for dyadic
  d ≥ 4. The local exponent calculation relaxes the degree history.
* The rational retuning forces more than **97.47% for equal wires** (x:y = 1:3,
  slack 10⁻¹⁴) and **97.2% uniformly** (slack 10⁻⁸), once the residual loss
  satisfies the stated bounds. The ratio at 2:5 is below 0.973915.
* The deterministic language `joined` has a constant-one mode, a bounded
  machine and a finite Fourier graph. It has no parity mode. For k > 2ν > 0
  the conditional charged conclusion has exponent ν/k. The quantifiers are
  one fixed language, then every fixed real A ≥ 0, a positive constant and
  all sufficiently large n, simultaneously for every integer 1 ≤ t ≤ n^A.

## Verification boundary

Lean proves the polynomial resource counts and the conditional implications.
`explicit_lower_bound` takes a cost functional evaluated on `joined`. Its input
is the disjunction of `ExactInputs` for each A and `Uniform`. The former includes
the unpadded implementation bill `Raw`, an old-batch size window and the
original hardness inequalities. The latter is the paid uniform-destination
inequality on a board of comparable size. Both have Lean models.
The operator that measures charged Boolean gates, the November network
constructions and their implementation of those inequalities are mathematical
inputs. The formalization does not construct a library of trivalent networks
or a compiler from Boolean circuits. The single-predicate claims in the paper
use these interfaces. In particular, checking the kernel foundations alone
cannot establish the unconditional complexity lower bound.

| Files under RhoFloor/Frontier | Main checks |
|---|---|
| Track101Forest, Track101Schedule | Path bijection, budgets, modes, strict elimination and both infima |
| Track101Metric, Track101Packing, Track101Retention | Scalar CAT(0) inequalities, sharpness, linear marking, rank and price estimates |
| Track101Energy, Track101Transport, Track101Certificate | Layer and root bounds, heavy exposure, unique fixed-pool witnesses, sorting, clocks |
| Track101Fourier, Track101Endpoint | Order-three character over four symbols, inversion, translation, tape and bit-level modes |
| Track101Descent, Track101Transfer | Padding, recurrence, original batches, gain, charged dichotomy, entropy and Fourier ceilings |
| Track101Examples | Finite applications of the conditional inequalities and checked contraction |

## Signature protocol

[Audit.lean](Audit.lean) visits the actual proof constants. The elaborator
renders each source type at width 120 twice, with implicit arguments hidden
and fully printed. It compares the first form byte for byte with the next
slice of this transcript. The ordered pins also include the second hash and
a hash of the kernel expression's constructor representation. The independent
private import checks the stored text and constructor hashes again. Every
invocation runs the elaborator checks, including the end-of-file guard.
The [Python verifier](verify_track101.py) independently seals both inputs,
all source modules, this file, the proof draft, audit and status record with
SHA-256. The transcript contains ordinary printer output only.

### Verbatim stdout

```text
RhoFloor.Track101.unique_certificate : ∀ (cap : ℕ) (charges : List ℕ) (stream : List (List Bool)) (rows : List ℕ),
  ∃! c, RhoFloor.Track101.Valid cap charges stream rows c
@RhoFloor.Track101.checked_contraction : ∀ {I H X Code : Type} [inst : Fintype I] [DecidableEq I] [inst_2 : Fintype H]
  [inst_3 : Fintype X] [inst_4 : Fintype Code] {P : I → Type} [inst_5 : (i : I) → Fintype (P i)]
  (split : X ≃ H × ((i : I) → P i)) (heavy : H → ZMod 2) (light : (i : I) → H → P i → ZMod 2) (limit : ℕ)
  (charges rows : H → List ℕ) (stream : H → List (List Bool)) (decode : Code → RhoFloor.Track101.Record),
  Function.Injective decode →
    (∀ (h : H) (c : RhoFloor.Track101.Record),
        RhoFloor.Track101.Valid limit (charges h) (stream h) (rows h) c → c ∈ Set.range decode) →
      ∀
        [inst_6 :
          (h : H) → DecidablePred fun a => RhoFloor.Track101.Valid limit (charges h) (stream h) (rows h) (decode a)],
        (∑ h,
            ∑ a,
              if RhoFloor.Track101.Valid limit (charges h) (stream h) (rows h) (decode a) then
                heavy h * ∏ i, ∑ p, light i h p
              else 0) =
          ∑ x, heavy (split x).1 * ∏ i, light i (split x).1 ((split x).2 i)
RhoFloor.Track101.certificate_model : ∃ decode,
  Function.Injective decode ∧
    ∀ (c : RhoFloor.Track101.Record),
      RhoFloor.Track101.Valid 8 [4, 4, 1, 3] [[true], [], [false]] [2, 1, 1] c → c ∈ Set.range decode
RhoFloor.Track101.exponent : ∀ (k ν ε : ℝ),
  0 < ν →
    2 * ν < k →
      0 < ε →
        ∀ᶠ (w : ℝ) in Filter.atTop,
          (w ^ (1 / 2)) ^ (k / ν) * Real.log (2 * w) ≤ w ^ (k / (2 * ν) + ε) ∧
            (w ^ (1 / 2)) ^ (k / ν + 2) * Real.log (2 * w) ≤ w ^ (1 + k / (2 * ν) + ε)
RhoFloor.Track101.rank_model : ∃ U V, ∑ j, U j * V j = 1 ∧ ∀ (i : Fin 1), (U i).rank ≤ 2 ^ 2
RhoFloor.Track101.decay_model : ∃ L,
  L 0 ≤ 1 * 8 ^ 2 * 2 ^ 2 ∧ (∀ (i : ℕ), L (i + 1) ≤ 1 / 4 * L i + 1 * (8 / 8 ^ i) ^ 2) ∧ 1 < 1 / 4 * 8 ∧ 0 < L 2
RhoFloor.Track101.price_model : ∃ v q d,
  (∀ (i : Fin 1), 0 < q i) ∧
    ∑ i, q i = 4 / 3 ∧ 2 * ∑ i, q i * d i ^ 2 = 8 / 3 ∧ ∑ i, v i ^ 2 / q i ≤ 2 * (8 / 3) ∧ 8 / 3 ≤ ∑ i, v i * d i
RhoFloor.Track101.metric_model : ∃ u x y,
  0 < u ∧
    u < 1 ∧
      0 < x ∧
        0 < y ∧
          x ^ 2 + u * (1 - u) * y ^ 2 ≤ (1 - u) * (x + u * y) ^ 2 + u * (x - (1 - u) * y) ^ 2 ∧
            (2 * y) ^ 2 + 0 ^ 2 ≤ y ^ 2 + y ^ 2 + y ^ 2 + y ^ 2 ∧ 2 * x ≤ x + x + u * 0
RhoFloor.Track101.single_choice_model : 1 ≤ 1 ∧
  1 / 2 < 0.6 ∧ 0.6 < 1 ∧ 2 * 1 < 3 ∧ 2 * 1 + 1 * 3 < 6 ∧ 6 + 2 * 1 * 3 < 13 ∧ 2 * 13 ≤ 26
@RhoFloor.Track101.batch_substitution : ∀ {C q V N E x y ε : ℝ},
  0 < E →
    1 ≤ C →
      0 ≤ ε →
        0 < q →
          0 ≤ N →
            V ≤ (1 + ε * q) * N →
              RhoFloor.Track101.Stack C q V N E x y → y ≤ C * ((q⁻¹ + ε) * x + 1 + ε * q + (1 + ε * q) * N / E)
@RhoFloor.Track101.half_step : ∀ {C q V N E x y : ℝ},
  0 < E →
    1 ≤ C →
      8 * C ≤ q →
        0 ≤ N → N ≤ E → 0 ≤ x → V ≤ (1 + q / (8 * C)) * N → RhoFloor.Track101.Stack C q V N E x y → y ≤ x / 2 + q
@RhoFloor.Track101.exact_descent : ∀ {C q N V : ℝ} {L : ℕ} {x E : ℕ → ℝ},
  RhoFloor.Track101.DescentData C q N V L x E → 3 * q < x L → (1 + q / (8 * C)) * N < V
RhoFloor.Track101.descent_instance : (RhoFloor.Track101.DescentData 1 8 1 100 2 (fun i => if i = 0 then 32 else 30)
    fun x => 4) ∧
  3 * 8 < 30
@RhoFloor.Track101.polynomial_padding : ∀ {A n t : ℝ}, 1 ≤ n → t ≤ n ^ A → t * n ≤ n ^ (⌈A⌉₊ + 2)
@RhoFloor.Track101.gain_top : ∀ {e : ℝ}, 0 < e → Filter.Tendsto (RhoFloor.Track101.gain e) Filter.atTop Filter.atTop
@RhoFloor.Track101.gain_ceiling : ∀ {e : ℝ},
  0 < e → e ≤ 1 / 2 → ∀ᶠ (n : ℕ) in Filter.atTop, RhoFloor.Track101.gain e n ≤ √(Real.logb 2 ↑n)
@RhoFloor.Track101.descent_batches : ∀ {S : ℕ → ℕ → ℝ} {e A C B : ℝ} {L : ℕ → ℕ} {X E : ℕ → ℕ → ℝ},
  0 < e →
    0 < B →
      RhoFloor.Track101.Batches S e A C B L X E →
        ∃ c,
          0 < c ∧
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀ (t : ℕ), 1 ≤ t → ↑t ≤ ↑n ^ A → c * (↑t * ↑n) * RhoFloor.Track101.gain e n ≤ S n t
@RhoFloor.Track101.pad_fourier : ∀ {n M : ℝ}, 1296 ≤ n → n ≤ 36 * M → n * √(Real.logb 2 n) ≤ 72 * (M * √(Real.logb 2 M))
@RhoFloor.Track101.charged_dichotomy : ∀ {S : ℕ → ℕ → ℝ} {B k ν : ℝ},
  0 < B →
    0 < ν →
      2 * ν < k →
        (∀ (A : ℝ), 0 ≤ A → ∃ C L X E, RhoFloor.Track101.Batches S (ν / k) A C B L X E) ∨
            RhoFloor.Track101.Uniform S B →
          RhoFloor.Track101.Charged S (ν / k)
@RhoFloor.Track101.entropy_ceiling : ∀ {D r q t n A C : ℝ},
  0 < D →
    0 < q →
      0 ≤ t →
        1 ≤ n →
          0 ≤ C → q ≤ r → r ≤ n ^ A → r ≤ C * D * t * n → r * √(Real.logb 2 q) / D ≤ C * t * n * √(A * Real.logb 2 n)
@RhoFloor.Track101.fourier_upper : ∀ {L M n C τ : ℝ},
  0 ≤ C →
    0 < τ →
      2 ≤ n →
        1 ≤ M →
          4 * M ≤ n →
            L ≤ C * M * Real.logb 2 M ^ (1 / 2 + τ) →
              ∀ (t : ℕ), ↑t * (16 * L + 16 * M) ≤ 16 * (C + 1) * ↑t * n * Real.logb 2 n ^ (1 / 2 + τ)
RhoFloor.Track101.batch_model : ∀ (A : ℝ),
  RhoFloor.Track101.Batches (fun n t => 4 * RhoFloor.Track101.gain (1 / 3) n * (↑t * ↑n)) (1 / 3) A 1 1 (fun x => 2)
    (fun n x => 4 * RhoFloor.Track101.gain (1 / 3) n) fun n x => ↑n ^ (⌈A⌉₊ + 2)
@RhoFloor.Track101.maximal_board : ∀ {n : ℕ},
  4 ≤ n →
    have M := 9 ^ Nat.log 9 (n / 4);
    4 * M ≤ n ∧ n < 36 * M
RhoFloor.Track101.uniform_model : RhoFloor.Track101.Uniform (fun n t => ↑t * (↑n * √(Real.logb 2 ↑n))) 1
RhoFloor.Track101.tape_bound : ∀ (w : ℕ) (p x : List Bool) (i : ℕ),
  RhoFloor.Track101.tapeSize (RhoFloor.Track101.execute w p x i) ≤ x.length + 2 * i ∧
    (RhoFloor.Track101.execute w p x i).1 ≤ w + 2
RhoFloor.Track101.checker_bound : ∀ (n : ℕ) (p x : List Bool),
  p.length + x.length ≤ n → RhoFloor.Track101.work n p x ≤ n ^ 100 * (2 * n + 2 * n ^ 100 + 2)
RhoFloor.Track101.interpreter_example : (RhoFloor.Track101.execute 3 [true, true, false, true, false] [false] 1).1 = 1 ∧
  (RhoFloor.Track101.execute 3 [] [true] 1).1 = 0 ∧ (RhoFloor.Track101.execute 3 [] [] 0).1 ≠ 1
@RhoFloor.Track101.address : ∀ {h : ℕ},
  Function.Injective RhoFloor.Track101.site ∧ ∀ (u : RhoFloor.Track101.Board h), RhoFloor.Track101.site u < 9 ^ h
RhoFloor.Track101.joined_budget : ∀ (n : ℕ) (x : Fin n → Bool),
  have data := List.drop 2 (List.ofFn x);
  have m := data.length;
  have M := 9 ^ Nat.log 9 (m / 4);
  (RhoFloor.Track101.work n (List.take (m / 2) data) (List.drop (m / 2) data) + if m < 4 then 0 else M * M + M) ≤
    RhoFloor.Track101.polyBudget n
RhoFloor.Track101.joined_modes : ∀ (n : ℕ) (x : Fin n → Bool),
  6 ≤ n →
    have b := List.ofFn x;
    have data := List.drop 2 b;
    (b.headD false = true → RhoFloor.Track101.joined n x = true) ∧
      (b.headD false = false →
          b.tail.headD false = true →
            RhoFloor.Track101.joined n x = RhoFloor.Track101.graph (Nat.log 9 (data.length / 4)) data) ∧
        (b.headD false = false →
          b.tail.headD false = false →
            RhoFloor.Track101.joined n x =
              decide
                ((RhoFloor.Track101.execute (Nat.clog 2 n) (List.take (data.length / 2) data)
                      (List.drop (data.length / 2) data) (n ^ 100)).1 =
                  1))
RhoFloor.Track101.polynomial_endpoint : ∀ (cost : ((n : ℕ) → (Fin n → Bool) → Bool) → ℕ → ℕ → ℝ) {B k ν : ℝ},
  0 < B →
    0 < ν →
      2 * ν < k →
        (∀ (A : ℝ), 0 ≤ A → ∃ C L X E, RhoFloor.Track101.Batches (cost RhoFloor.Track101.joined) (ν / k) A C B L X E) ∨
            RhoFloor.Track101.Uniform (cost RhoFloor.Track101.joined) B →
          (∀ (n : ℕ) (x : Fin n → Bool),
              have data := List.drop 2 (List.ofFn x);
              have m := data.length;
              have M := 9 ^ Nat.log 9 (m / 4);
              (RhoFloor.Track101.work n (List.take (m / 2) data) (List.drop (m / 2) data) +
                  if m < 4 then 0 else M * M + M) ≤
                RhoFloor.Track101.polyBudget n) ∧
            RhoFloor.Track101.Charged (cost RhoFloor.Track101.joined) (ν / k)
@RhoFloor.Track101.decay : ∀ {r κ C P B : ℝ},
  0 < r →
    1 < r * κ ^ 2 →
      0 ≤ C →
        1 ≤ B →
          ∀ (L : ℕ → ℝ),
            L 0 ≤ C * P ^ 2 * B ^ 2 →
              (∀ (i : ℕ), L (i + 1) ≤ r * L i + C * (P / κ ^ i) ^ 2) →
                ∀ (l : ℕ), L l ≤ (C + C * κ ^ 2 / (r * κ ^ 2 - 1)) * P ^ 2 * B ^ 2 * r ^ l
@RhoFloor.Track101.node_load : ∀ {r κ C P B L : ℝ},
  1 ≤ κ * r →
    1 ≤ κ →
      0 < P →
        0 ≤ C →
          1 ≤ B →
            ∀ (i : ℕ),
              L ≤ C * P ^ 2 * B ^ 2 * r ^ i →
                ∀ {I : Type} [inst : Fintype I] (f : I → ℝ),
                  ∑ v, f v ^ 2 ≤ C * (P / κ ^ i + L / (P / κ ^ i)) →
                    ∑ v, f v ^ 2 ≤ C * (1 + C) * P * B ^ 2 * (κ * r) ^ i
@RhoFloor.Track101.heavy_tail : ∀ {I : Type} [inst : Fintype I] (f : I → ℝ) (G : ℝ),
  0 ≤ G → (∑ v with G < f v, f v) * G ≤ ∑ v, f v ^ 2
@RhoFloor.Track101.layers : ∀ {M R : ℝ},
  0 ≤ M →
    1 < R →
      ∀ (l : ℕ) (S : ℕ → ℝ), (∀ i ≤ l, S i ≤ M * R ^ i) → ∑ i ∈ Finset.range (l + 1), S i ≤ M * R ^ l * (R / (R - 1))
@RhoFloor.Track101.exposure_cost : ∀ {P B q G K C X : ℝ},
  0 ≤ P → 0 ≤ B → 0 ≤ C → 0 < q → 0 < G → B * K ≤ G * q → X * G ≤ C * P * B ^ 2 * K / q ^ 2 → X ≤ C * P * B / q
@RhoFloor.Track101.root_cauchy : ∀ {I : Type} [inst : Fintype I] (d : ℕ) (f : I → Fin d → ℝ),
  ∑ h, (∑ v, f h v) ^ 2 ≤ ↑d * ∑ h, ∑ v, f h v ^ 2
@RhoFloor.Track101.root_triangle : ∀ {I : Type} [inst : Fintype I] (f : ℕ → I → ℝ) (l : ℕ),
  √(∑ h, (∑ i ∈ Finset.range l, f i h) ^ 2) ≤ ∑ i ∈ Finset.range l, √(∑ h, f i h ^ 2)
@RhoFloor.Track101.ordinary_root : ∀ {I : Type} [inst : Fintype I] (f : ℕ → I → ℝ) {M r : ℝ},
  0 ≤ M →
    0 < r →
      r < 1 →
        ∀ (l : ℕ),
          (∀ i < l, ∑ x, f i x ^ 2 ≤ M * r ^ (2 * i)) → √(∑ x, (∑ i ∈ Finset.range l, f i x) ^ 2) ≤ √M / (1 - r)
@RhoFloor.Track101.clock_powers : ∀ {k ν : ℝ},
  0 < ν →
    2 * ν < k →
      ∀ (ε : ℝ), 1 / 2 * (k / ν) + ε = k / (2 * ν) + ε ∧ 1 / 2 * (k / ν + 2) + ε = 1 + k / (2 * ν) + ε ∧ ν / k < 1 / 2
@RhoFloor.Track101.tree_exposure : ∀ {I : Type} [inst : Fintype I] (f : ℕ → I → ℝ) {P B q G κ r C : ℝ} (l : ℕ),
  0 ≤ P →
    0 ≤ B →
      0 < q →
        0 < G →
          0 < κ →
            0 ≤ C →
              1 < κ * r →
                r ^ l ≤ 1 / q ^ 2 →
                  B * κ ^ l ≤ G * q →
                    (∀ i ≤ l, ∑ v, f i v ^ 2 ≤ C * P * B ^ 2 * (κ * r) ^ i) →
                      have D := C * (κ * r / (κ * r - 1));
                      have X := ∑ i ∈ Finset.range (l + 1), ∑ v with G < f i v, f i v;
                      X * G ≤ D * P * B ^ 2 * κ ^ l / q ^ 2 ∧ X ≤ D * P * B / q
@RhoFloor.Track101.ordinary_exposure : ∀ {I : Type} [inst : Fintype I] (f : I → ℝ) {P B K q G C : ℝ},
  0 ≤ P →
    0 ≤ B →
      0 < q → 0 < G → 0 ≤ C → B * K * q ≤ G → ∑ v, f v ^ 2 ≤ C * P * K * B ^ 2 → ∑ v with G < f v, f v ≤ C * P * B / q
@RhoFloor.Track101.boundary_budget : ∀ {w q p B K u : ℝ},
  0 < q → 0 < u → q ^ p ≤ w / u → K ≤ q ^ p → 0 ≤ K → B ≤ q * u → B * K ≤ w * q
RhoFloor.Track101.load_model : (∀ i ≤ 1, ∑ _v, 3 ^ 2 ≤ 1 * 8 * 2 ^ 2 * (8 * (1 / 4)) ^ i) ∧
  (1 / 4) ^ 1 ≤ 1 / 2 ^ 2 ∧ 2 * 8 ^ 1 ≤ 8 * 2 ∧ 2 * 8 ^ 1 * 2 ≤ 32
RhoFloor.Track101.irregular_tail : have f := fun i v =>
  if i = 0 then if v.2 = 0 then 8 else 2 else if v.2 = 0 then 9 else 0;
have X := ∑ i ∈ Finset.range 2, ∑ v with 8 < f i v, f i v;
X = 18 ∧ X * 8 ≤ 8 * 16 * 2 ^ 2 * 8 ^ 1 / 2 ^ 2 ∧ X ≤ 8 * 16 * 2 / 2
RhoFloor.Track101.root_example : have f := fun i x => (1 / 2) ^ i;
√(∑ x, (∑ i ∈ Finset.range 4, f i x) ^ 2) ≤ √2 / (1 - 1 / 2) ∧ ∑ _x with 8 < 9, 9 ≤ 4 * 8 * 2 / 2
RhoFloor.Track101.endpoint_budget_example : 4 * 8 ≤ 16 * 2 ∧
  ∑ i, 2 ^ ((if i = 0 then 1 else 0) + 1 + 2) ≤ 2 * 16 ^ 2 ∧ 240 ≤ (2 ^ 2 + 2) * 160 ∧ (2 + 1) * 8 ≤ 8 + 2 * 15
RhoFloor.Track101.protected_example : 2 ^ 2 ≤ 1 * 2 ^ 2 ∧ 2 ≤ Nat.log 2 1 + 2
RhoFloor.Track101.actual_geometry : have C := 0;
have D := 3;
have M := 1;
have N := -1;
have A := 2;
have B := -2;
have u := 2 / 5;
|A - B| ^ 2 / 3 + |C - D| ^ 2 ≤
  RhoFloor.Track101.ell u * (1 - u) * (|A - C| ^ 2 + |B - C| ^ 2) +
          RhoFloor.Track101.ell u * u * (|A - M| ^ 2 + |B - N| ^ 2) +
        (1 - RhoFloor.Track101.ell u * u * (1 - u)) * (|C - M| ^ 2 + |C - N| ^ 2) +
      |D - N| ^ 2 +
    |D - M| ^ 2
RhoFloor.Track101.layer_example : ∑ _i, 3 ^ 2 ≤ 1 * (1 + 1) * 8 * 2 ^ 2 * (8 * (1 / 4)) ^ 1 ∧
  ∑ i ∈ Finset.range 4, 8 * (1 / 2) ^ i ≤ 2 * (8 * (1 / 2) ^ 0)
RhoFloor.Track101.ceiling_example : 18 * √(Real.logb 2 9) / 2 ≤ 1 * 1 * 36 * √(1 * Real.logb 2 36) ∧
  2 * (16 * 9 + 16 * 9) ≤ 16 * (1 + 1) * 2 * 36 * Real.logb 2 36 ^ (1 / 2 + 1 / 4)
RhoFloor.Track101.checked_example : ∃ decode,
  Function.Injective decode ∧
    (∀ (c : RhoFloor.Track101.Record),
        RhoFloor.Track101.Valid 8 [4, 4, 1, 3] [[true], [], [false]] [2, 1, 1] c → c ∈ Set.range decode) ∧
      (∑ x, (if x.1 = true then 1 else 0) * ∏ i, if x.1 = x.2 i then 1 else 0) = 1
@RhoFloor.Track101.job_clock : ∀ {n w K r : ℕ},
  r ≤ n →
    r * RhoFloor.Track101.cap n w K ≤ n ^ 2 ∧
      n * RhoFloor.Track101.cap n w K ≤ n ^ 2 ∧
        r * n ^ 20 ≤ n ^ 21 ∧ r * 2 ^ RhoFloor.Track101.cap n w K * n ^ 20 ≤ n ^ 21 * 2 ^ w ^ K
@RhoFloor.Track101.sequential : ∀ {r : ℕ} (P : Fin r → Type) [inst : (i : Fin r) → Fintype (P i)]
  (ok : (i : Fin r) → P i → Bool),
  (∃ e, ∀ (p : { p // ∀ (i : Fin r), ok i (p i) = true }) (i : Fin r), ↑(e p i) = ↑p i) ∧
    Fintype.card { p // ∀ (i : Fin r), ok i (p i) = true } = ∏ i, Fintype.card { x // ok i x = true }
RhoFloor.Track101.modes : ∀ (m : Option Bool) (a : List ℕ) (b : Bool),
  RhoFloor.Track101.joinedPaths false m a = 0 ∧
    RhoFloor.Track101.joinedPaths true (some b) a = b.toNat ∧
      RhoFloor.Track101.joinedPaths true none [] = 1 ∧
        ↑(RhoFloor.Track101.joinedPaths true none a) =
            (List.map (fun n => n) do
                let a ← a
                pure ↑a).prod ∧
          RhoFloor.Track101.joinedPaths true none [2] % 2 = 0
@RhoFloor.Track101.postorder : ∀ {I X B : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype X]
  {P : I → Type} [inst_3 : (i : I) → Fintype (P i)] (node : B → X → ZMod 2) (child : (i : I) → X → P i → ZMod 2)
  (b : B), ∑ x, ∑ p, node b x * ∏ i, child i x (p i) = ∑ x, node b x * ∏ i, ∑ p, child i x p
@RhoFloor.Track101.heavy_exposure : ∀ {I H X : Type} [inst : Fintype I] [DecidableEq I] [inst_2 : Fintype H]
  [inst_3 : Fintype X] {P : I → Type} [inst_4 : (i : I) → Fintype (P i)] (split : X ≃ H × ((i : I) → P i))
  (heavy : H → ZMod 2) (light : (i : I) → H → P i → ZMod 2),
  ∑ x, heavy (split x).1 * ∏ i, light i (split x).1 ((split x).2 i) = ∑ h, heavy h * ∏ i, ∑ p, light i h p
@RhoFloor.Track101.matched_copy : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] (a : X) (f : X → ZMod 2),
  (∑ b, if a = b then f b else 0) = f a
RhoFloor.Track101.endpoint_pins : ∀ (p : ℕ → Option Bool) (n : ℕ) (v : Bool),
  RhoFloor.Track101.endpoint false p n v = (p (n ^ 100)).getD false ∧
    RhoFloor.Track101.endpoint true p n v = v ∧
      RhoFloor.Track101.endpoint false (fun x => some true) n v = true ∧
        RhoFloor.Track101.endpoint false (fun x => none) n v = false
@RhoFloor.Track101.word_cap : ∀ {n : ℕ}, 1 < n → 2 ^ Nat.clog 2 n ≤ 2 * n
@RhoFloor.Track101.table_budget : ∀ {n w r : ℕ},
  r ≤ n →
    2 ^ w ≤ 2 * n →
      ∀ (b c h : Fin r → ℕ),
        (∀ (i : Fin r), b i + c i + h i ≤ w) →
          (∀ (i : Fin r), 2 ^ b i ≤ 2 ^ (b i + c i + h i) ∧ 2 ^ (b i + c i + h i) ≤ 2 * n) ∧
            ∑ i, 2 ^ b i ≤ 2 * n ^ 2 ∧
              ∑ i, 2 ^ (b i + c i + h i) ≤ 2 * n ^ 2 ∧
                (∑ i, 2 ^ (b i + c i + h i)) * (∑ i, 2 ^ b i + n ^ 20) ≤ 2 * n ^ 2 * (2 * n ^ 2 + n ^ 20)
RhoFloor.Track101.irregular_instance : (∑ x, if x.2 0 = x.1 ∧ x.2 1 = x.1 ∧ x.1 = true then 1 else 0) = 1 ∧
  (∀ (i : Fin 2), (if i = 0 then 1 else 0) + 1 + 1 ≤ Nat.clog 2 8) ∧ RhoFloor.Track101.cap 3 2 20 = 3
@RhoFloor.Track101.parity_qp : ∀ {n r K : ℕ},
  r ≤ n →
    ∀ (test : Fin r → (Fin (RhoFloor.Track101.cap n (Nat.clog 2 n) K) → Bool) → Bool),
      let G := RhoFloor.Track101.cap n (Nat.clog 2 n) K;
      have accept := fun i p => if test i p = true then 1 else 0;
      r * G ≤ n ^ 2 ∧
        r * n ^ 20 ≤ n ^ 21 ∧
          r * 2 ^ G * n ^ 20 ≤ n ^ 21 * 2 ^ Nat.clog 2 n ^ K ∧
            Fintype.card (Fin G → Bool) = 2 ^ G ∧ ∑ p, ∏ i, accept i (p i) = ∏ i, ∑ p, accept i p
@RhoFloor.Track101.polynomial_two : ∀ {n : ℕ}, 1 < n → 2 ^ RhoFloor.Track101.cap n (Nat.clog 2 n) 2 ≤ 2 * n
RhoFloor.Track101.jobs_model : RhoFloor.Track101.joinedPaths true none [2, 3, 5] = 30 ∧
  Fintype.card (Fin (RhoFloor.Track101.cap 8 3 2) → Bool) = 8 ∧ 0 * RhoFloor.Track101.cap 0 0 1 ≤ 0 ^ 2
RhoFloor.Track101.field_character : Nat.card RhoFloor.Track101.Sym = 4 ∧
  ∃ χ, χ 0 = 1 ∧ χ 1 ≠ 1 ∧ ∀ (x y : ZMod 3), χ (x + y) = χ x * χ y
RhoFloor.Track101.board_size : ∀ (h : ℕ), Fintype.card (RhoFloor.Track101.Board h) = 9 ^ h
@RhoFloor.Track101.translation : ∀ {h : ℕ} (χ : ZMod 3 → RhoFloor.Track101.Sym),
  (∀ (x y : ZMod 3), χ (x + y) = χ x * χ y) →
    ∀ (x : RhoFloor.Track101.Board h → RhoFloor.Track101.Sym) (a f : RhoFloor.Track101.Board h),
      RhoFloor.Track101.transform χ (fun u => x (u - a)) f =
        χ (RhoFloor.Track101.pairing f a) * RhoFloor.Track101.transform χ x f
@RhoFloor.Track101.orthogonal : ∀ {h : ℕ} (χ : ZMod 3 → RhoFloor.Track101.Sym),
  χ 0 = 1 →
    χ 1 ≠ 1 →
      (∀ (x y : ZMod 3), χ (x + y) = χ x * χ y) →
        ∀ (a : RhoFloor.Track101.Board h), ∑ f, χ (RhoFloor.Track101.pairing f a) = if a = 0 then 1 else 0
@RhoFloor.Track101.fourier_injective : ∀ {h : ℕ} (χ : ZMod 3 → RhoFloor.Track101.Sym),
  χ 0 = 1 → χ 1 ≠ 1 → (∀ (x y : ZMod 3), χ (x + y) = χ x * χ y) → Function.Injective (RhoFloor.Track101.transform χ)
@RhoFloor.Track101.phase_graph : ∀ {h : ℕ} (χ : ZMod 3 → RhoFloor.Track101.Sym),
  χ 0 = 1 →
    χ 1 ≠ 1 →
      (∀ (x y : ZMod 3), χ (x + y) = χ x * χ y) →
        ∀ (a : RhoFloor.Track101.Board h) (x y : RhoFloor.Track101.Board h → RhoFloor.Track101.Sym),
          (∃! b,
              b = RhoFloor.Track101.transform χ x ∧
                RhoFloor.Track101.transform χ y = fun f => χ (RhoFloor.Track101.pairing f a) * b f) ↔
            y = fun u => x (u - a)
@RhoFloor.Track101.uniform_sites : ∀ {h : ℕ} (u v : RhoFloor.Track101.Board h), ∃! a, u - a = v
@RhoFloor.Track101.direct_cost : ∀ {M n : ℕ}, 4 * M ≤ n → M * M + M ≤ n ^ 2 + n
@RhoFloor.Track101.tuning : ∀ {u : ℝ},
  0 < u →
    u < 1 →
      2 / RhoFloor.Track101.ell u + u ^ 2 = 3 ∧
        RhoFloor.Track101.ell u * (1 - u) + RhoFloor.Track101.ell u * u + (1 - RhoFloor.Track101.ell u * u * (1 - u)) +
            1 =
          RhoFloor.Track101.price u * (4 / 3)
@RhoFloor.Track101.six_party : ∀ {u AB CD AC AM CM DN BC BN CN DM AU BV MN : ℝ},
  0 < u →
    u < 1 →
      0 ≤ AB →
        AU ^ 2 + u * (1 - u) * CM ^ 2 ≤ (1 - u) * AC ^ 2 + u * AM ^ 2 →
          BV ^ 2 + u * (1 - u) * CN ^ 2 ≤ (1 - u) * BC ^ 2 + u * BN ^ 2 →
            CD ^ 2 + MN ^ 2 ≤ CM ^ 2 + CN ^ 2 + DM ^ 2 + DN ^ 2 →
              AB ≤ AU + BV + u * MN →
                AB ^ 2 / 3 + CD ^ 2 ≤
                  RhoFloor.Track101.ell u * (1 - u) * (AC ^ 2 + BC ^ 2) +
                          RhoFloor.Track101.ell u * u * (AM ^ 2 + BN ^ 2) +
                        (1 - RhoFloor.Track101.ell u * u * (1 - u)) * (CM ^ 2 + CN ^ 2) +
                      DN ^ 2 +
                    DM ^ 2
@RhoFloor.Track101.minimum : ∀ {u : ℝ},
  0 < u →
    u < 1 →
      RhoFloor.Track101.optimum ≤ RhoFloor.Track101.price u ∧
        (RhoFloor.Track101.price u = RhoFloor.Track101.optimum ↔ u = 4 - √13)
RhoFloor.Track101.optimal_value : 0 < 4 - √13 ∧
  4 - √13 < 1 ∧
    RhoFloor.Track101.price (4 - √13) = RhoFloor.Track101.optimum ∧
      RhoFloor.Track101.optimum < 135 / 71 ∧ 135 / 71 < 31 / 16
RhoFloor.Track101.retune : have u := 2 / 5;
RhoFloor.Track101.price u = 135 / 71 ∧
  RhoFloor.Track101.ell u * (1 - u) / RhoFloor.Track101.price u = 30 / 135 ∧
    RhoFloor.Track101.ell u * u / RhoFloor.Track101.price u = 20 / 135 ∧
      (1 - RhoFloor.Track101.ell u * u * (1 - u)) / RhoFloor.Track101.price u = 59 / 135 ∧
        1 / RhoFloor.Track101.price u = 71 / 135
RhoFloor.Track101.plane_edges : ∀ (s h : ℝ),
  ((s + √3 * h) / 2) ^ 2 + ((h + √3 * s) / 2 - h) ^ 2 = s ^ 2 + h ^ 2 ∧
    ((s + √3 * h) / 2 - s) ^ 2 + ((h + √3 * s) / 2) ^ 2 = s ^ 2 + h ^ 2 ∧
      (0 - s) ^ 2 + (h - 0) ^ 2 = s ^ 2 + h ^ 2 ∧ (0 + s) ^ 2 + (-h - 0) ^ 2 = s ^ 2 + h ^ 2
RhoFloor.Track101.plane_tight : ∃ s h,
  0 < s ∧
    0 < h ∧
      (s + √3 * h) ^ 2 / 3 + 4 * h ^ 2 = (8 + 2 * √13) / 3 * (s ^ 2 + h ^ 2) ∧
        ∀ (C : ℝ), (s + √3 * h) ^ 2 / 3 + 4 * h ^ 2 ≤ C * (8 / 3) * (s ^ 2 + h ^ 2) → RhoFloor.Track101.optimum ≤ C
RhoFloor.Track101.relaxed_improvement : have old := Real.logb 2 (32 / 31) / 2;
have new := Real.logb 2 (2 / RhoFloor.Track101.optimum) / 2;
old / (11 + old) < new / (6 + new)
@RhoFloor.Track101.linear_marks : ∀ {f : ℕ} (a b : (Fin f → ZMod 2) →ₗ[ZMod 2] ZMod 2),
  a ≠ 0 →
    b ≠ 0 → a ≠ b → ∀ (τ : Fin f → ZMod 2) (t : ZMod 2 × ZMod 2), 4 * Fintype.card { x // (a x, b (x + τ)) = t } = 2 ^ f
RhoFloor.Track101.seed_family : ∀ (d : ℕ),
  have f := Nat.clog 2 (2 * d + 2);
  ∃ v,
    Function.Injective v ∧
      (∀ (i : Fin (2 * d + 1)), v i ≠ 0) ∧
        ∀ (i j : Fin (2 * d + 1)),
          i ≠ j →
            ∀ (τ : Fin f → ZMod 2) (t : ZMod 2 × ZMod 2),
              4 *
                  Fintype.card
                    { x // ((RhoFloor.Track101.colorForm (v i)) x, (RhoFloor.Track101.colorForm (v j)) (x + τ)) = t } =
                2 ^ f
@RhoFloor.Track101.dyadic_pack : ∀ {d m : ℕ},
  d = 2 ^ m →
    4 ≤ d →
      have f := Nat.clog 2 (2 * d + 2);
      have K := d * 2 ^ f;
      f = m + 2 ∧ 2 ^ f = 4 * d ∧ K = 4 * d ^ 2 ∧ K / 2 + K / 4 = 3 * K / 4 ∧ 2 * d + 1 < 2 ^ f
RhoFloor.Track101.mark_instance : ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b
@RhoFloor.Track101.balanced_term : ∀ {y J : ℕ} (M : Fin J → Matrix (Fin (2 ^ y)) (Fin (2 ^ y)) (ZMod 2)),
  ∑ i, M i = 1 →
    ∀ (width : Fin J → Bool → ℕ),
      (∀ (i : Fin J) (b : Bool), (M i).rank ≤ 2 ^ width i b) →
        ∃ i, M i ≠ 0 ∧ 2 ^ y ≤ J * (M i).rank ∧ ∀ (b : Bool), 2 ^ y ≤ J * 2 ^ width i b
@RhoFloor.Track101.protected_cut : ∀ {w Z J : ℕ} (U : Fin J → Matrix (Fin (2 ^ w)) (Fin (2 ^ Z)) (ZMod 2))
  (V : Fin J → Matrix (Fin (2 ^ Z)) (Fin (2 ^ w)) (ZMod 2)),
  ∑ j, U j * V j = 1 → 2 ^ w ≤ J * 2 ^ Z ∧ w ≤ Nat.log 2 J + Z
@RhoFloor.Track101.square_identity : ∀ {I : Type} [inst : Fintype I] (v q d : I → ℝ),
  (∀ (i : I), 0 < q i) →
    ∀ (H : ℝ),
      ∑ i, (v i - H * q i * d i) ^ 2 / q i = ∑ i, v i ^ 2 / q i - 2 * H * ∑ i, v i * d i + H ^ 2 * ∑ i, q i * d i ^ 2
@RhoFloor.Track101.saturation : ∀ {I : Type} [inst : Fintype I] (v q d : I → ℝ),
  (∀ (i : I), 0 < q i) →
    ∀ {H S ε E D : ℝ},
      0 ≤ H →
        H * ∑ i, q i * d i ^ 2 = S →
          ∑ i, v i ^ 2 / q i ≤ (H + ε) * S + E →
            S - D ≤ ∑ i, v i * d i → ∑ i, (v i - H * q i * d i) ^ 2 / q i ≤ ε * S + E + 2 * H * D
@RhoFloor.Track101.group_width : ∀ {I : Type} [inst : Fintype I] (group : Finset I) (v w q : I → ℝ),
  (∀ (i : I), 0 < q i) →
    ∑ i ∈ group, q i = 4 / 3 →
      ∀ {E : ℝ}, ∑ i, (v i - w i) ^ 2 / q i ≤ E → ∑ i ∈ group, w i - √(4 / 3 * E) ≤ ∑ i ∈ group, v i
RhoFloor.Track101.tight_distances : ∀ (x y : ℝ),
  2 * (30 * (225 * x ^ 2 + 4 * y ^ 2) + 20 * (169 * x ^ 2 + 9 * y ^ 2) + 130 * (4 * x ^ 2 + 25 * y ^ 2)) / 7100 =
    3 * x ^ 2 + y ^ 2
@RhoFloor.Track101.uniform_tangent : ∀ {x y : ℝ},
  0 ≤ x →
    0 ≤ y →
      0 < x + y →
        0.972947 * (x + y) < RhoFloor.Track101.retention x y ∧
          0.972 * (x + y) < RhoFloor.Track101.retention x y - 2 * √1e-8 * (x + y)
RhoFloor.Track101.equal_wires : 0.97470055 < RhoFloor.Track101.retention 1 3 / 4 ∧
  RhoFloor.Track101.retention 1 3 / 4 < 0.97470056 ∧ 0.9747 < RhoFloor.Track101.retention 1 3 / 4 - 2 * √1e-14
RhoFloor.Track101.unequal_wires : 0.973914 < RhoFloor.Track101.retention 2 5 / 7 ∧
  RhoFloor.Track101.retention 2 5 / 7 < 0.973915 ∧ RhoFloor.Track101.retention 2 5 / 7 < 0.9747
@RhoFloor.Track101.realized_groups : ∀ {J I : Type} [inst : Fintype J] [inst_1 : Nonempty J] [inst_2 : Fintype I]
  (v : J → I → ℝ) (q d : I → ℝ) (group : Bool → Finset I) {x y ε E D : ℝ},
  (∀ (i : I), 0 < q i) →
    (∀ (b : Bool), ∑ i ∈ group b, q i = 4 / 3) →
      135 / 71 * ∑ i, q i * d i ^ 2 = 3 * x ^ 2 + y ^ 2 →
        (∀ (b : Bool), RhoFloor.Track101.retention x y ≤ ∑ i ∈ group b, 135 / 71 * q i * d i) →
          (∀ (j : J), ∑ i, v j i ^ 2 / q i ≤ (135 / 71 + ε) * (3 * x ^ 2 + y ^ 2) + E) →
            (3 * x ^ 2 + y ^ 2 - D ≤ Finset.univ.sup' ⋯ fun j => ∑ i, v j i * d i) →
              ∃ j,
                ∀ (b : Bool),
                  RhoFloor.Track101.retention x y - √(4 / 3 * (ε * (3 * x ^ 2 + y ^ 2) + E + 2 * (135 / 71) * D)) ≤
                    ∑ i ∈ group b, v j i
@RhoFloor.Track101.retention_slack : ∀ {x y R : ℝ},
  0 ≤ x →
    0 ≤ y →
      0 < x + y →
        R ≤ 1e-4 ^ 2 * (x + y) ^ 2 →
          0.972 * (x + y) < RhoFloor.Track101.retention x y - √(4 / 3 * (1e-8 * (3 * x ^ 2 + y ^ 2) + R))
@RhoFloor.Track101.equal_slack : ∀ {R : ℝ},
  R ≤ 1e-13 → 0.9747 * 4 < RhoFloor.Track101.retention 1 3 - √(4 / 3 * (1e-14 * (3 * 1 ^ 2 + 3 ^ 2) + R))
RhoFloor.Track101.realized_model : ∃ _j,
  ∀ (b : Bool),
    RhoFloor.Track101.retention 1 3 - √(4 / 3 * (0 * (3 * 1 ^ 2 + 3 ^ 2) + 0 + 2 * (135 / 71) * 0)) ≤
      ∑ _i ∈ {b}, 135 / 71 * (4 / 3) * √(71 / 30)
@RhoFloor.Track101.elimination : ∀ {s c W E D G T K g : ℝ},
  0 ≤ s →
    s ≤ 1 →
      1 ≤ c →
        0 ≤ W →
          0 ≤ E →
            0 ≤ D →
              0 ≤ G →
                0 ≤ T →
                  ((∃ σ ρ δ b z a, RhoFloor.Track101.Ledger s c W E D G T K g σ ρ δ b z a) ↔
                    have h := RhoFloor.Track101.H W E;
                    have d := 2 * h + D;
                    have z := RhoFloor.Track101.Z s d h;
                    RhoFloor.Track101.Limits c D G T K g h z (RhoFloor.Track101.A s c d z h))
@RhoFloor.Track101.symmetric : ∀ {c W E D G T K g : ℝ},
  1 ≤ c →
    0 ≤ W →
      0 ≤ E →
        0 ≤ D →
          0 ≤ G →
            0 ≤ T →
              ((∃ σ ρ δ b z a, RhoFloor.Track101.Ledger 0 c W E D G T K g σ ρ δ b z a) ↔
                have h := RhoFloor.Track101.H W E;
                have d := 2 * h + D;
                have J := (1 + 3 * c) * d + G;
                have I := (2 + 7 * c) * d + T;
                max (20 * h) (max (h + D) (max (4 * J) (I / 2))) < K ∧ J < g ∧ 0 < g ∧ 2 * g ≤ K)
@RhoFloor.Track101.normalized_lower : ∀ {c W E D G T K g σ ρ δ b z a : ℝ},
  1 ≤ c →
    0 ≤ W →
      0 ≤ E →
        0 ≤ D →
          0 ≤ G →
            RhoFloor.Track101.Ledger 0 c W E D G T K g σ ρ δ b z a →
              (1 + 3 * c) * (2 * RhoFloor.Track101.H W E + D) + G < g / min σ (min ρ (2 * δ))
@RhoFloor.Track101.open_infimum : ∀ {c W E D G T ε : ℝ},
  1 ≤ c →
    0 ≤ W →
      0 ≤ E →
        0 ≤ D →
          0 ≤ G →
            0 ≤ T →
              0 < ε →
                have J := (1 + 3 * c) * (2 * RhoFloor.Track101.H W E + D) + G;
                ∃ K g σ ρ δ b z a,
                  RhoFloor.Track101.Ledger 0 c W E D G T (↑K) g σ ρ δ b z a ∧
                    J < g / min σ (min ρ (2 * δ)) ∧ g / min σ (min ρ (2 * δ)) ≤ g ∧ J < g ∧ g < J + ε
RhoFloor.Track101.sample_160 : RhoFloor.Track101.H 0 1 = 3 / 2 ∧
  RhoFloor.Track101.Ledger 1 1 0 1 0 0 0 160 80 (101 / 100) (102 / 100) (51 / 100) (8 / 5) (13 / 2) (53 / 2) ∧
    ¬4 * (4 * 8 + 2 * 8) < 160
@RhoFloor.Track101.single_copy_barrier : ∀ {b δ z a c g K : ℝ},
  1 ≤ c → 1 / 2 < δ → δ < b → 2 * b < z → 2 * b + c * z < a → a + 2 * c * z < g → 2 * g ≤ K → 1 + 3 * c < g ∧ 2 < K
RhoFloor.Track101.descriptor_count : ∀ (P : ℕ → ℝ),
  (∀ (i : ℕ), 2 * P (i + 1) ≤ P i) →
    (∀ (i : ℕ), 0 ≤ P i) →
      ∀ (l : ℕ) (c D : ℝ),
        0 < c → 0 < D → ∑ i ∈ Finset.range l, P i ≤ 2 * P 0 ∧ D + c * D = (1 + c) * D ∧ (1 + c) * D < (1 + 3 * c) * D
@RhoFloor.Track101.last_batch : ∀ {C q V N E x y : ℝ},
  0 < N → RhoFloor.Track101.Raw C q V N E x y → RhoFloor.Track101.Stack C q V N E x y
@RhoFloor.Track101.seed_cost : ∀ {n : ℕ} {U : ℝ}, 1 < n → Real.logb 2 ↑n ^ U ≤ 2 ^ RhoFloor.Track101.rounds U n
@RhoFloor.Track101.source_window : ∀ {b ξ : ℝ},
  0 < ξ → 1 < b * ξ → ∀ (A : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (a : ℝ), Real.logb 2 ↑n ^ b ≤ a → ↑n ^ A ≤ 2 ^ a ^ ξ
@RhoFloor.Track101.hard_gap : ∀ {e b δ : ℝ},
  0 < e →
    0 < δ →
      e < b * δ → ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (a : ℝ), Real.logb 2 ↑n ^ b ≤ a → 3 * RhoFloor.Track101.gain e n < a ^ δ
@RhoFloor.Track101.from_original : ∀ {S : ℕ → ℕ → ℝ} {e A B : ℝ},
  0 < e → RhoFloor.Track101.ExactInputs S e A B → ∃ C L X E, RhoFloor.Track101.Batches S e A C B L X E
RhoFloor.Track101.explicit_lower_bound : ∀ (cost : ((n : ℕ) → (Fin n → Bool) → Bool) → ℕ → ℕ → ℝ) {B k ν : ℝ},
  0 < B →
    0 < ν →
      2 * ν < k →
        (∀ (A : ℝ), 0 ≤ A → RhoFloor.Track101.ExactInputs (cost RhoFloor.Track101.joined) (ν / k) A B) ∨
            RhoFloor.Track101.Uniform (cost RhoFloor.Track101.joined) B →
          RhoFloor.Track101.Charged (cost RhoFloor.Track101.joined) (ν / k)
RhoFloor.Track101.original_model : ∀ (A : ℝ),
  RhoFloor.Track101.ExactInputs (fun n t => 2 * Real.logb 2 ↑n ^ 2 * (↑t * ↑n)) (1 / 3) A 1
RhoFloor.Track101.endpoint_models : RhoFloor.Track101.Charged (fun n t => 2 * Real.logb 2 ↑n ^ 2 * (↑t * ↑n)) (1 / 3) ∧
  RhoFloor.Track101.Charged (fun n t => ↑t * (↑n * √(Real.logb 2 ↑n))) (1 / 3)
RhoFloor.Track101.next_fit : ∀ (cap : ℕ) (xs : List ℕ) (h b used : ℕ),
  ∃! rows, RhoFloor.Track101.NextFit cap h b used xs rows
@RhoFloor.Track101.bins_paid : ∀ {cap c S : ℕ} (used next : Fin c → ℕ),
  (∀ (i : Fin c), 2 * next i ≤ cap) →
    (∀ (i : Fin c), cap < used i + next i) → ∑ i, used i ≤ S → (c + 1) * cap ≤ cap + 2 * S
@RhoFloor.Track101.replica_stream : ∀ {xs ys : List (List Bool)},
  List.map List.length xs = List.map List.length ys → xs.flatten = ys.flatten → xs = ys
@RhoFloor.Track101.stable_sort : ∀ {R : Type} [inst : LinearOrder R] (input : List R),
  ∃! output, output.Perm input ∧ List.Pairwise (fun x1 x2 => x1 ≤ x2) output
@RhoFloor.Track101.lifted_sort : ∀ {base w n l calls cost C S : ℝ},
  0 ≤ C →
    0 ≤ n →
      n ≤ C * base * w →
        calls * base ≤ C * (base + l) →
          0 ≤ w → cost ≤ calls * n + C * l * w → 0 ≤ calls → base * w ≤ n → n + l * w ≤ S → cost ≤ (C ^ 2 + C) * S
@RhoFloor.Track101.exact_extension : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] (check : X → Y → Prop)
  [inst_2 : (x : X) → DecidablePred (check x)],
  (∀ (x : X), ∃! y, check x y) → ∀ (w : X → ZMod 2), (∑ x, ∑ y, if check x y then w x else 0) = ∑ x, w x
RhoFloor.Track101.packing_instance : RhoFloor.Track101.NextFit 8 0 0 0 [4, 4, 1, 3]
    [(0, 0, 4), (1, 0, 8), (2, 1, 1), (3, 1, 4)] ∧
  ¬RhoFloor.Track101.NextFit 8 0 0 0 [4, 4] [(0, 0, 4), (1, 1, 4)] ∧
    [[true], [], [false]].flatten = [[true, false], [], []].flatten
```
