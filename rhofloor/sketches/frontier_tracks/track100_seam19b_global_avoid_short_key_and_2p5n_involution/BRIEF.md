# Track 100 · Global avoidance, shorter keys and an even involution

The public entry point is `RhoFloor.Track100.track100_master_capstone` in
`rhofloor/RhoFloor/Frontier/Track100.lean`. Each leaf has the type of one public
source theorem and the proof supplies that theorem directly. The ordered type
record below covers each leaf once. The library uses Lean 4.36.0 and Mathlib
4.36.0. The clean circuit, multiplicative complexity and word-space definitions
come from Track 67. The proof and the independent finite computations are
described in [PROOF_DRAFT.md](PROOF_DRAFT.md). See
[TRACK100_LEAN_STATUS.md](TRACK100_LEAN_STATUS.md) for commands and stdout.

## Results and scope

1. **Global tables and frontier cuts.** `dag_trace` and `pin_output` give the
   unique accepting assignment semantics of ternary gate tables. `trivalent_bill`
   counts port uses and copy trees. `global_avoid` assumes a compiled-volume
   upper bound and the November 2026 list-distinctness lower bound for an entire
   specialized table. For logarithmic power z at least 8C, size below ℓz/(8C)
   suffices. `mux_budget` counts the full-basis construction. `caro_wei`,
   `adaptive_slack` and `projection_full` separate pinning, affine measurements
   and row projection. No polynomial-time algorithm for arbitrary ordinary
   stretch-one generators is claimed.
2. **Matching keys.** `half_condition`, `conditional_union` and `path_mass`
   isolate conditioning and uniformity on eligible transcripts. `original_keys`
   gives (1−3δ)2^(L−T). For distinct-left probability at least a constant c > 0,
   `subfamily_ceiling` gives **(c−3δ)2^(L−T)** and stretch at most T+t for
   2 ≤ c·2^t and δ ≤ c/6. In particular the two limits use 1−o(1) and c−o(1)
   respectively. `list_optimum` takes the attained lower saving as a premise.
   With H = 64(d+1), `schedule_embedding` uses H+1 preliminary shears of degree
   below 2H. The free length is Q(2ℓ+2H(H+1)). In the middle branch send only
   the first **H₀ = ⌈16A/N⌉ additional records**, truncating even within a layer.
   `middle_cut` uses a flattened chronological prefix. The branch bills,
   coverage of failing keys, path hardness and algorithm-class closure under the
   displayed transformations are explicit inputs. The class interpretation is
   FP with an NP oracle. `clean_transfer` uses the two actual endpoint programs.
3. **Joint charts.** `joint_syndrome` uses a single label for the graph equation
   and inverse basis. The finite results include a second-moment atom bound,
   irreducibility of the binary cyclotomics, plane and syndrome algebra,
   disjoint checks, Hoeffding tails, symmetric tensor features and their Gram
   bound, one-hot 3-CNF counting, Sauer–Shelah control, interpolation and
   degree-12 cancellation. The probability law, random chart selection,
   asymptotic estimates and the reduction's machine costs are explained in the
   proof notes. No deterministic construction of joint charts follows.
4. **Directional polynomial.** `uniform_polynomial` proves directional hardness
   and an even involution from the displayed numerical conditions. It includes
   restricted sums, prime-degree product span, mixed-difference isolation,
   the two-point argument and elimination of N−1 output directions.
   `finite_polynomial` has **no premises** and gives 78,366,947 ≤ MC(P) ≤
   Tclean(P) at N = 33,358,410 with margin 3T−7N ≥ 1,591,971.
   `finite_clean` also obtains an involution by an independent counting proof.
   The polynomial argument works with arbitrary injective binary block packing.
   The uniform evaluation algorithm and prime-growth estimates are paper
   arguments. The Lean result is an existence theorem with finite size bounds.

## Provenance and review notes

The immutable inputs are [Seam 19B](../../blueprints/seam_19b_global_dag_avoid_and_joint_charts/SEAM_REPORT.md)
and its [probe](../../blueprints/seam_19b_global_dag_avoid_and_joint_charts/probe_seam19b.py).
For the two interface conventions see [Range Avoidance and Remote Point, ITCS 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2026.79).
The matching convention is in the repository at
`rhofloor/sketches/blueprints/seam_17a_blind_perm_3n/SEAM_REPORT.md` on main,
with the list contract in `rhofloor/sketches/blueprints/seam_18d_polykey_derandomization/SEAM_REPORT.md`.
Neither reference is an import of a later worktree. All four referee corrections
are local to this track.

The audit checks direct proof constants, types of conjunction leaves, exact
signature text, independent hashes of full kernel expressions and the complete
module inventory. It checks reachability of definitions and opaque constants
from the capstone and from the standalone audit entry point, and enforces the
last-command boundary. The Python verifier pins complete file bytes, checks
the source inventory, runs positive and negative scope controls and independently
replays the arithmetic and ten-bit chart tests. It never executes the probe.

### Verbatim stdout

```text
@RhoFloor.Track100.dag_trace : ∀ {n s : ℕ} (op : Fin s → Bool → Bool → Bool) (src : Fin s → Bool → Fin n ⊕ Fin s),
  (∀ (i : Fin s) (a : Bool) (j : Fin s), src i a = Sum.inr j → j < i) →
    ∀ (x : Fin n → Bool), ∃! t, ∀ (i : Fin s), RhoFloor.Track100.gateOK op src x t i
@RhoFloor.Track100.pin_output : ∀ {n s : ℕ} (op : Fin s → Bool → Bool → Bool) (src : Fin s → Bool → Fin n ⊕ Fin s),
  (∀ (i : Fin s) (a : Bool) (j : Fin s), src i a = Sum.inr j → j < i) →
    ∀ (x : Fin n → Bool) (out : Fin n ⊕ Fin s) (t : Fin s → Bool),
      (∀ (i : Fin s), RhoFloor.Track100.gateOK op src x t i) →
        ((∃! u, (∀ (i : Fin s), RhoFloor.Track100.gateOK op src x u i) ∧ Sum.elim x u out = true) ↔
          Sum.elim x t out = true)
@RhoFloor.Track100.trivalent_bill : ∀ {n s : ℕ} (uses : Fin (n + s) → ℕ) (unused : ℕ),
  ∑ i, uses i = 2 * s + 1 →
    unused ≤ n →
      have tables := s + 1 + unused + ∑ i, (uses i - 1);
      tables ≤ 3 * s + n + 2 ∧ 3 * tables ≤ 9 * s + 3 * n + 6
RhoFloor.Track100.maximal_width : ∀ (w L : ℕ),
  0 < w →
    RhoFloor.Track100.width w ≤ L →
      L < RhoFloor.Track100.width (w + 1) →
        RhoFloor.Track100.width w ≤ L ∧
          w * L < 2 * (w + 1) * RhoFloor.Track100.width w ∧ L < 4 * RhoFloor.Track100.width w
@RhoFloor.Track100.global_avoid : ∀ {Key : Type} (w L : ℕ) (E : Key → (Fin (2 ^ w) → Fin (2 ^ (2 * w))) → Bool)
  (S V : Key → ℝ) (C z : ℝ),
  0 < w →
    RhoFloor.Track100.width w ≤ L →
      L < RhoFloor.Track100.width (w + 1) →
        0 < C →
          8 * C ≤ z →
            (∀ (a : Key), V a ≤ C * (S a + ↑L)) →
              (∀ (a : Key), E a = RhoFloor.Track100.distinctTable w → ↑(RhoFloor.Track100.width w) * z ≤ V a) →
                (∀ (a : Key), S a < ↑L * z / (8 * C)) →
                  ∀ (a : Key), ∃ row, E a row ≠ RhoFloor.Track100.distinctTable w row
RhoFloor.Track100.mux_budget : ∀ (a b L : ℕ),
  2 ^ a ≤ L →
    a * b ≤ L →
      a ≤ L →
        RhoFloor.Track100.muxLeaves b (a + 1) = 2 * RhoFloor.Track100.muxLeaves b a + 2 * b ∧
          a * RhoFloor.Track100.muxLeaves b a ≤ 3 * L ^ 2
RhoFloor.Track100.avoid_witness : have E := fun x x_1 => true;
(∀ (a : Unit), E a = RhoFloor.Track100.distinctTable 1 → ↑(RhoFloor.Track100.width 1) * 8 ≤ 4) ∧
  4 ≤ 1 * (0 + 4) ∧
    0 < 4 * 8 / (8 * 1) ∧
      RhoFloor.Track100.width 1 ≤ 4 ∧ 4 < RhoFloor.Track100.width 2 ∧ RhoFloor.Track100.muxLeaves 4 2 = 28
@RhoFloor.Track100.joint_syndrome : ∀ {M b p : ℕ} (G : Set (RhoFloor.Track67.Cube b))
  (A : RhoFloor.Track67.Cube b → RhoFloor.Track67.Cube M ≃ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube M)
  (f : RhoFloor.Track67.Cube M → RhoFloor.Track67.Cube b)
  (C : RhoFloor.Track67.Cube M →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube p)
  (D : RhoFloor.Track67.Cube b →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube p) (weight : RhoFloor.Track67.Cube M → ℕ)
  (w : ℕ),
  (∀ (s : RhoFloor.Track67.Cube p), ∃ x y, C x + D y = s ∧ y + f x ∈ G ∧ weight ((A (y + f x)) x) ≤ w) ↔
    ∀ (s : RhoFloor.Track67.Cube p), ∃ l ∈ G, ∃ z, weight z ≤ w ∧ C ((A l).symm z) + D (l + f ((A l).symm z)) = s
@RhoFloor.Track100.spike_atom : ∀ {I : Type} [inst : Fintype I] (mass X : I → ℝ) (a : I) (q d : ℕ) (budget : ℝ),
  0 < q →
    (∀ (i : I), 0 ≤ mass i) →
      2 ^ d ≤ 2 * ↑q * X a → ∑ i, mass i * X i ^ 2 ≤ budget → mass a ≤ (2 * ↑q) ^ 2 * budget / 2 ^ (2 * d)
RhoFloor.Track100.chart_exponents : 1 + 5 / 4 * Real.log (46 / 100) / Real.log 2 < -(40 / 100) ∧
  35 / 100 < 1 + 5 / 4 * Real.log (70 / 100) / Real.log 2
@RhoFloor.Track100.shattered_rank : ∀ {M : ℕ} (S : Finset (Finset (Fin M))) (t : Finset (Fin M)),
  (RhoFloor.Track100.closureEight S).Shatters t → t.card.choose 8 ≤ S.card
@RhoFloor.Track100.sauer_closure : ∀ {M : ℕ} (S : Finset (Finset (Fin M))) (a : ℕ),
  S.card < (a + 1).choose 8 → (RhoFloor.Track100.closureEight S).card ≤ ∑ j ∈ Finset.range (a + 1), M.choose j
RhoFloor.Track100.degree_twelve : ∀ (g h : RhoFloor.Track67.Word (RhoFloor.Track67.Cube 64)),
  g ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ 8 →
    h ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ 4 →
      g * h ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ 12 ∧ ∑ x, (g * h) x = 0
@RhoFloor.Track100.corrected_miss : ∀ {X L : Type} (f : X → L) (T : Set X) (G : Set L) (star : L)
  (light : L → X → Prop),
  star ∉ G → (∀ x ∈ T, f x = star) → (∀ (x : X), ∀ l ∈ G, light l x → x ∈ T) → ¬∃ x, f x ∈ G ∧ light (f x) x
RhoFloor.Track100.chart_examples : (∃ mass X,
    (∀ (i : Unit), 0 ≤ mass i) ∧ 2 ^ 3 ≤ 2 * 2 * X () ∧ ∑ i, mass i * X i ^ 2 ≤ 4) ∧
  (∃ T G, true ∉ G ∧ (∀ x ∈ T, x = true) ∧ (∀ (x _l : Bool), _l ∈ G → x = true → x ∈ T) ∧ ∀ l ∈ G, ∃ x ∈ T, x ≠ l) ∧
    1 ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ 8 ∧
      1 ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ 4
@RhoFloor.Track100.interpolate_union : ∀ {V X G : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track67.B V] (T : Finset X) (group : X → G) (A : RhoFloor.Track67.Space X)
  (φ : X → V),
  (∀ (L : V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B), ⇑L ∘ φ ∈ A ^ 8) →
    (∀ x ∈ T, φ x ∉ Submodule.span RhoFloor.Track67.B (φ '' {y | y ∈ T ∧ group y ≠ group x})) →
      (∀ x ∈ T, ∃ h ∈ A ^ 4, h x = 1 ∧ ∀ y ∈ T, group y = group x → y ≠ x → h y = 0) →
        ∀ (target : X → RhoFloor.Track67.B), ∃ g ∈ A ^ 12, ∀ x ∈ T, g x = target x
RhoFloor.Track100.interpolate_example : have A := RhoFloor.Track67.aff (RhoFloor.Track67.coords id);
have T := {0};
(∀ (L : RhoFloor.Track67.B →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B), (⇑L ∘ fun x => 1) ∈ A ^ 8) ∧
  (∀ x ∈ T, 1 ∉ Submodule.span RhoFloor.Track67.B ((fun x => 1) '' {y | y ∈ T ∧ y 0 ≠ x 0})) ∧
    ∀ x ∈ T, ∃ h ∈ A ^ 4, h x = 1 ∧ ∀ y ∈ T, y 0 = x 0 → y ≠ x → h y = 0
RhoFloor.Track100.binary_order : ∀ (j : ℕ), orderOf 2 = 2 * 3 ^ j
RhoFloor.Track100.tower_irreducible : ∀ (j : ℕ),
  Irreducible (Polynomial.cyclotomic (3 ^ (j + 1)) (ZMod 2)) ∧
    (Polynomial.cyclotomic (3 ^ (j + 1)) (ZMod 2)).natDegree = 2 * 3 ^ j
@RhoFloor.Track100.half_condition : ∀ {n r : ℕ} (S : Finset (RhoFloor.Track67.Cube n × RhoFloor.Track67.Cube r)),
  2 * S.card = 2 ^ n * 2 ^ r → ∀ (u : RhoFloor.Track67.Cube n), ↑{z ∈ S | z.1 = u}.card / ↑S.card ≤ 2 / 2 ^ n
@RhoFloor.Track100.conditional_union : ∀ {X : Type} [inst : Fintype X] [inst_1 : DecidableEq X] (T n : ℕ)
  (bad : Fin (2 * T * T) → Finset X),
  (∀ (i : Fin (2 * T * T)), (bad i).card * 2 ^ n ≤ 2 * Fintype.card X) →
    have good := (Finset.univ.biUnion bad)ᶜ;
    Fintype.card X * 2 ^ n ≤ good.card * 2 ^ n + 4 * T * T * Fintype.card X
RhoFloor.Track100.rare_keys : ∀ (L T : ℕ) (c δ W G E keys : ℝ),
  0 < c →
    c ≤ 1 →
      0 ≤ δ →
        δ ≤ c / 3 →
          c - δ ≤ W → 1 - δ ≤ G → 1 - δ ≤ E → W * G * E * 2 ^ L ≤ keys * 2 ^ T → (c - 3 * δ) * 2 ^ L / 2 ^ T ≤ keys
RhoFloor.Track100.original_keys : ∀ (L T : ℕ) (δ W G E keys : ℝ),
  0 ≤ δ →
    δ ≤ 1 / 3 →
      1 - δ ≤ W → 1 - δ ≤ G → 1 - δ ≤ E → W * G * E * 2 ^ L ≤ keys * 2 ^ T → (1 - 3 * δ) * 2 ^ L / 2 ^ T ≤ keys
RhoFloor.Track100.stretch_ceiling : ∀ (L T r t : ℕ) (factor keys : ℝ),
  r ≤ L → 1 ≤ factor * 2 ^ t → factor * 2 ^ L / 2 ^ T ≤ keys → keys ≤ 2 ^ (L - r) → r ≤ T + t
RhoFloor.Track100.list_optimum : ∀ (A L r : ℕ) (δ W G E keys : ℝ),
  r ≤ L →
    0 ≤ δ →
      δ ≤ 1 / 6 →
        1 - δ ≤ W →
          1 - δ ≤ G →
            1 - δ ≤ E → W * G * E * 2 ^ L ≤ keys * 2 ^ (16 * A) → keys ≤ 2 ^ (L - r) → A ≤ r → A ≤ r ∧ r ≤ 16 * A + 1
RhoFloor.Track100.subfamily_ceiling : ∀ (L T r t : ℕ) (c δ W G E keys : ℝ),
  r ≤ L →
    0 < c →
      c ≤ 1 →
        0 ≤ δ →
          δ ≤ c / 6 →
            c ≤ W →
              1 - δ ≤ G →
                1 - δ ≤ E →
                  W * G * E * 2 ^ L ≤ keys * 2 ^ T →
                    keys ≤ 2 ^ (L - r) → 2 ≤ c * 2 ^ t → (c - 3 * δ) * 2 ^ L / 2 ^ T ≤ keys ∧ r ≤ T + t
RhoFloor.Track100.decoder_witness : (∃ S, 2 * S.card = 2 ^ 2 * 2 ^ 1) ∧
  1 * 1 * 1 * 2 ^ 20 ≤ 16 * 2 ^ (16 * 1) ∧
    16 ≤ 2 ^ (20 - 16) ∧ 1 / 2 * 1 * 1 * 2 ^ 20 ≤ 8 * 2 ^ 16 ∧ 8 ≤ 2 ^ (20 - 17) ∧ 2 ≤ 1 / 2 * 2 ^ 2
@RhoFloor.Track100.path_mass : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : DecidableEq Y] (observe : X → Y)
  (eligible : Finset Y) (failure : Finset X) (mark : Y → Bool),
  (∀ y ∈ eligible, mark y = false) →
    (∀ (x : X), mark (observe x) = false → x ∈ failure) →
      ∀ (T N : ℕ),
        (∀ y ∈ eligible, Fintype.card X = {x | observe x = y}.card * 2 ^ (N * T)) →
          eligible.card * Fintype.card X ≤ failure.card * 2 ^ (N * T)
RhoFloor.Track100.path_example : have S := {false};
(∀ y ∈ S, y = false) ∧ (∀ (x : Bool), x = false → x ∈ S) ∧ ∀ y ∈ S, Fintype.card Bool = {x | x = y}.card * 2 ^ (1 * 1)
RhoFloor.Track100.rich_threshold : ∀ (p H B₀ R k sum : ℕ),
  k = H * p + (R - H) * B₀ + 1 → 1 ≤ H → k - p ≤ sum → (H - 1) * p + (R - H) * B₀ < sum
@RhoFloor.Track100.many_products : ∀ {R : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [FiniteDimensional RhoFloor.Track67.B K],
  Nat.Prime (Module.finrank RhoFloor.Track67.B K) →
    ∀ (V : Fin R → Submodule RhoFloor.Track67.B K) (I : Finset (Fin R)) (q : ℕ),
      (∀ i ∈ I, q + 1 ≤ Module.finrank RhoFloor.Track67.B ↥(V i)) →
        min (Module.finrank RhoFloor.Track67.B K) (I.card * q + 1) ≤ Module.finrank RhoFloor.Track67.B ↥(∏ i ∈ I, V i)
@RhoFloor.Track100.trace_product : ∀ {R : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [FiniteDimensional RhoFloor.Track67.B K],
  Nat.Prime (Module.finrank RhoFloor.Track67.B K) →
    ∀ (V : Fin R → Submodule RhoFloor.Track67.B K) (I : Finset (Fin R)) (q : ℕ),
      (∀ i ∈ I, q + 1 ≤ Module.finrank RhoFloor.Track67.B ↥(V i)) →
        Module.finrank RhoFloor.Track67.B K ≤ I.card * q + 1 →
          ∀ (L : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B), L ≠ 0 → ∃ z ∈ ∏ i ∈ I, ↑(V i), L z ≠ 0
RhoFloor.Track100.polynomial_example : let L := GaloisField 2 3;
have blocks := fun x i => (algebraMap RhoFloor.Track67.B L) (x i);
have f := fun x => (Algebra.trace RhoFloor.Track67.B L) (RhoFloor.Track100.directionalPolynomial 2 (blocks x));
Nat.Prime (Module.finrank RhoFloor.Track67.B L) ∧ RhoFloor.Track100.directional 2 f
@RhoFloor.Track100.flat_code : ∀ {m : ℕ} (F : Finset (RhoFloor.Track67.Cube m)),
  RhoFloor.Track100.closedFlat F → ∀ x ∈ F, ∃ v, ∀ (z : RhoFloor.Track67.Cube m), z ∈ F ↔ z + x ∈ RhoFloor.Track67.lin v
RhoFloor.Track100.directional_exists : ∀ (m k : ℕ),
  k ≤ m → m * m + m + m + 1 < 2 ^ (k - 1) → ∃ f, RhoFloor.Track100.directional k f
@RhoFloor.Track100.prime_stabilizer : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra (ZMod 2) K],
  Nat.Prime (Module.finrank (ZMod 2) K) →
    ∀ (A : Submodule (ZMod 2) K), A ≠ ⊥ → A ≠ ⊤ → RhoFloor.Track100.stabilizer A = ⊥
@RhoFloor.Track100.prime_product_span : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K],
  Nat.Prime (Module.finrank (ZMod 2) K) →
    ∀ (A B : Submodule (ZMod 2) K),
      A ≠ ⊥ →
        B ≠ ⊥ →
          min (Module.finrank (ZMod 2) K) (Module.finrank (ZMod 2) ↥A + Module.finrank (ZMod 2) ↥B - 1) ≤
            Module.finrank (ZMod 2) ↥(A * B)
RhoFloor.Track100.product_example : let L := GaloisField 2 3;
have A := ⊤;
Nat.Prime (Module.finrank (ZMod 2) L) ∧ A ≠ ⊥ ∧ Module.finrank (ZMod 2) ↥(A * A) = 3
RhoFloor.Track100.finite_parameters : 2 ^ 24 < 33358410 ∧
  33358410 ≤ 2 ^ 25 ∧
    3 * 25 = 75 ∧
      33358410 - 75 - 2 = 33358333 ∧
        Nat.Prime 509 ∧
          Nat.Prime 65537 ∧
            (2 * 509) ^ 5 ≤ 33358333 ^ 2 ∧
              (∀ (R : ℕ), Nat.Prime R → (2 * R) ^ 5 ≤ 33358333 ^ 2 → R ≤ 509) ∧
                509 * 65537 = 33358333 ∧
                  (33358333 + 509 - 1) / 509 = 65537 ∧
                    Odd 65537 ∧
                      31 ^ 2 < 2 * 509 ∧
                        2 * 509 ≤ 32 ^ 2 ∧
                          2 ≤ 32 ∧
                            32 + (509 - 1 + 32 - 1) / 32 = 48 ∧
                              48 < 509 ∧
                                509 - 1 ≤ 32 * (48 - 32) ∧
                                  (65537 + 32 - 1) / 32 + 4 * 509 = 4085 ∧
                                    4085 < 65537 ∧
                                      48 * 65537 + (509 - 48) * 4085 + 1 = 5028962 ∧
                                        5028962 < 33358333 ∧
                                          (48 - 1) * 65537 + (509 - 48) * 4085 < 5028962 - 65537 ∧
                                            (65537 + 32 - 1) / 32 + 1 ≤ 4085 - (4 * 509 - 2) + 1 ∧
                                              65537 ≤ 32 * ((65537 + 32 - 1) / 32 + 1) - (32 - 1)
RhoFloor.Track100.finite_arithmetic : 33358333 - 5028962 + (33358333 + 1) / 2 = 45008538 ∧
  33358410 - 1 + 45008538 = 78366947 ∧ 3 * 78366947 - 7 * 33358410 = 1591971 ∧ 78366947 - 7 * 33358410 / 3 = 530657
RhoFloor.Track100.finite_coefficient : have e := RhoFloor.Track100.exponent 509 32;
Nat.factorial 508 % 509 = 508 ∧
  (∏ j ∈ Finset.range 32, ∏ i ∈ Finset.range j, (e j - e i)) % 509 = 50 ∧
    (∏ i ∈ Finset.range 32, (e i).factorial) % 509 = 440 ∧ 508 * 50 % 509 = 104 * 440 % 509 ∧ Nat.Coprime 440 509
RhoFloor.Track100.finite_directional : ∃ f, RhoFloor.Track100.directional 5028962 f
RhoFloor.Track100.finite_clean : ∃ P,
  Function.Involutive ⇑P ∧
    Equiv.Perm.sign P = 1 ∧
      78366947 ≤ RhoFloor.Track67.MC ⇑P ∧
        RhoFloor.Track67.MC ⇑P ≤ RhoFloor.Track67.Tclean P ∧
          1591971 ≤ 3 * RhoFloor.Track67.Tclean P - 7 * 33358410 ∧
            530657 ≤ RhoFloor.Track67.Tclean P - 7 * 33358410 / 3 ∧
              ∃ C, C.computes ⇑P ∧ C.toffolis = RhoFloor.Track67.Tclean P
RhoFloor.Track100.loss_bound : ∀ (N r m k T : ℕ),
  N = r + m + 2 → N - 1 + (m - k + (m + 1) / 2) ≤ T → 5 * N ≤ 2 * T + 2 * k + 3 * r + 8
RhoFloor.Track100.fifths : ∀ (x R H p B₀ k : ℕ),
  1 ≤ x → R ≤ x ^ 2 → H ≤ 4 * x → p ≤ 8 * x ^ 3 → B₀ ≤ 12 * x ^ 2 → k = H * p + (R - H) * B₀ + 1 → k ≤ 45 * x ^ 4
@RhoFloor.Track100.flag_decomposition : ∀ {m R : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  (E : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] Fin R → K),
  Function.Injective ⇑E →
    ∀ (V : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube m)),
      ∃ Y,
        ∑ i, Module.finrank RhoFloor.Track67.B ↥(Y i) = Module.finrank RhoFloor.Track67.B ↥V ∧
          ∀ (i : Fin R), ∀ z ∈ Y i, ∃ v ∈ V, E v i = z ∧ ∀ j < i, E v j = 0
@RhoFloor.Track100.rich_count : ∀ {R H p b : ℕ} (w : Fin R → ℕ) (a : Fin R),
  w a = 0 → (∀ (i : Fin R), w i ≤ p) → b ≤ p → 1 ≤ H → (H - 1) * p + (R - H) * b < ∑ i, w i → H ≤ {i | b ≤ w i}.card
@RhoFloor.Track100.residue_blocks : ∀ {R H t : ℕ} [inst : Fact (Nat.Prime R)],
  0 < t →
    t ≤ H →
      H < R →
        R - 1 ≤ t * (H - t) → ∀ (S : Finset (Fin R)), H ≤ S.card → ∀ (a : Fin R), ∃ I ⊆ S, I.card = t ∧ ∑ i ∈ I, i = a
@RhoFloor.Track100.dense_blocks : ∀ {m k R H t : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [inst_2 : Fact (Nat.Prime R)] [FiniteDimensional RhoFloor.Track67.B K] {p b : ℕ}
  (E : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] Fin R → K),
  Function.Injective ⇑E →
    Module.finrank RhoFloor.Track67.B K = p →
      b ≤ p →
        0 < t →
          t ≤ H →
            H < R →
              R - 1 ≤ t * (H - t) →
                k = H * p + (R - H) * b + 1 →
                  ∀ (F : Finset (RhoFloor.Track67.Cube m)),
                    RhoFloor.Track100.closedFlat F →
                      2 ^ k ≤ F.card →
                        ∀ (a : Fin R),
                          ∃ x V I Y,
                            (∀ v ∈ V, x + v ∈ F ∧ E v a = 0) ∧
                              I.card = t ∧
                                ∑ i ∈ I, i = a ∧
                                  ∀ i ∈ I,
                                    b ≤ Module.finrank RhoFloor.Track67.B ↥(Y i) ∧
                                      ∀ z ∈ Y i, ∃ v ∈ V, E v i = z ∧ ∀ j < i, E v j = 0
RhoFloor.Track100.pinning_counts : ∀ (a k b : ℕ),
  Fintype.card (RhoFloor.Track67.Cube a × RhoFloor.Track67.Cube k) = 2 ^ (a + k) ∧
    Fintype.card (RhoFloor.Track67.Cube k × RhoFloor.Track67.Cube b) = 2 ^ (k + b)
@RhoFloor.Track100.free_hole : ∀ {a k m : ℕ}
  (F : RhoFloor.Track67.Cube a × RhoFloor.Track67.Cube k → RhoFloor.Track67.Cube m),
  a + k < m → ∃ y, ∀ (x : RhoFloor.Track67.Cube a × RhoFloor.Track67.Cube k), F x ≠ y
@RhoFloor.Track100.exact_pins : ∀ {n k m : ℕ}
  (F : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube k → RhoFloor.Track67.Cube m)
  (trace : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube k),
  n < m → ∃ y, ∀ (x : RhoFloor.Track67.Cube n) (z : RhoFloor.Track67.Cube k), z = trace x → F x z ≠ y
RhoFloor.Track100.one_pin_onto : ∀ (n : ℕ), Function.Surjective fun x => Fin.cons x.2 x.1
RhoFloor.Track100.caro_wei : ∀ (n m k q : ℕ),
  0 < n →
    ∀ (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj],
      2 * G.edgeFinset.card ≤ (m + k) * q * (q - 1) →
        ∃ S,
          G.IsIndepSet ↑S ∧
            have den := n + (m + k) * q * (q - 1);
            (n ^ 2 + den - 1) / den ≤ S.card
RhoFloor.Track100.adaptive_slack : ∀ (a k m : ℕ) (steps : List Bool),
  steps.length + List.count true steps ≤ a + k →
    steps.length ≤ m →
      have j := steps.length;
      have e := List.count true steps;
      have d := a + k - j - e;
      have p := m - j;
      d + j + e = a + k ∧ ↑p - ↑d = ↑m - ↑a - ↑k + ↑e ∧ (m = a + 1 → k ≤ e → d < p)
RhoFloor.Track100.exceptional_pair : ∀ (a b c : RhoFloor.Track67.B),
  ∃! pair, pair.1 * pair.2 + a * pair.1 + b * pair.2 + c = 1 + a * b + c
@RhoFloor.Track100.projection_full : ∀ {r d : ℕ}
  (rows : RhoFloor.Track67.Cube r →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube d),
  (∀ (t : RhoFloor.Track67.Cube d →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B), t ≠ 0 → ∃ x, t (rows x) ≠ 0) →
    Function.Surjective ⇑rows
RhoFloor.Track100.frontier_examples : (∀ (t : RhoFloor.Track67.Cube 3 →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
    t ≠ 0 → ∃ x, t (LinearMap.id x) ≠ 0) ∧
  have steps := [true, true, false];
  steps.length + List.count true steps ≤ 3 + 2 ∧ steps.length ≤ 4 ∧ 2 ≤ List.count true steps ∧ 2 + 1 < 4
@RhoFloor.Track100.symmetric_features : ∀ {X : Type} (Q j : ℕ) (v : X → Fin Q → ℝ),
  ∃ u, ∀ (x y : X), ∑ a, u x a * u y a = (∑ i, v x i * v y i) ^ j
@RhoFloor.Track100.gram_trace : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] (u : X → I → ℝ),
  (∀ (x : X), ∑ i, u x i * u x i = 1) → ↑(Fintype.card X) ^ 2 ≤ ↑(Fintype.card I) * ∑ x, ∑ y, (∑ i, u x i * u y i) ^ 2
@RhoFloor.Track100.tensor_bias : ∀ {X : Type} [inst : Fintype X] (Q j : ℕ) (v : X → Fin Q → ℝ) (ε : ℝ),
  (∀ (x : X), ∑ i, v x i * v x i = 1) →
    (∀ (x y : X), x ≠ y → |∑ i, v x i * v y i| ≤ ε) →
      0 < j →
        0 < Q →
          2 * (Q + j - 1).choose j ≤ Fintype.card X →
            2 * ↑((Q + j - 1).choose j) ≤ (8 * ↑Q / ↑j) ^ j → √(↑j / (8 * ↑Q)) ≤ |ε|
RhoFloor.Track100.tensor_example : have v := fun x x_1 => 1 / √2;
(∀ (i : Fin 8), ∑ j, v i j * v i j = 1) ∧
  (∀ (x y : Fin 8), x ≠ y → |∑ i, v x i * v y i| ≤ 1) ∧
    2 * (2 + 1 - 1).choose 1 ≤ Fintype.card (Fin 8) ∧ 2 * ↑((2 + 1 - 1).choose 1) ≤ (8 * 2 / 1) ^ 1
RhoFloor.Track100.empirical_rate : ∀ (k M Q j ε : ℝ),
  1 < M → 0 < Q → k * M ≤ j * Real.log M → √(j / (8 * Q)) ≤ |ε| → √(k * M / (8 * Q * Real.log M)) ≤ |ε|
@RhoFloor.Track100.grid_coefficient : ∀ {t R : ℕ} [inst : Fact (Nat.Prime R)] (d : Fin t →₀ ℕ) (n : ℕ),
  Finsupp.degree d = t * (t - 1) / 2 + n →
    have A := Matrix.vandermonde MvPolynomial.X;
    (∏ i, ↑(d i).factorial) * ((∑ i, MvPolynomial.X i) ^ n * A.det).coeff d =
      ↑n.factorial * (Matrix.vandermonde fun i => ↑(d i)).det
@RhoFloor.Track100.zero_sum_grid : ∀ {t R : ℕ} [inst : Fact (Nat.Prime R)] {H : ℕ},
  0 < t →
    t ≤ H →
      H < R →
        R - 1 ≤ t * (H - t) →
          ∀ (S : Finset (ZMod R)), H ≤ S.card → ∃ x, Function.Injective x ∧ (∀ (i : Fin t), x i ∈ S) ∧ ∑ i, x i = 0
@RhoFloor.Track100.restricted_sums : ∀ {t R : ℕ} [inst : Fact (Nat.Prime R)] {H : ℕ},
  0 < t →
    t ≤ H →
      H < R →
        R - 1 ≤ t * (H - t) →
          ∀ (S : Finset (ZMod R)), H ≤ S.card → ∀ (a : ZMod R), ∃ I ∈ Finset.powersetCard t S, ∑ i ∈ I, i = a
@RhoFloor.Track100.guards_disjoint : ∀ {n l : ℕ} (code : Fin n ↪ RhoFloor.Track67.Cube l) (pos : Fin l × Fin 3 ↪ Fin n)
  (x : RhoFloor.Track67.Cube n) {i j : Fin n},
  RhoFloor.Track100.tripledGuard code pos x i → RhoFloor.Track100.tripledGuard code pos x j → i = j
@RhoFloor.Track100.guard_data : ∀ {n m l : ℕ} (pos : Fin l × Fin 3 ↪ Fin n),
  3 * l + m + 2 ≤ n →
    ∀ (i : Fin n),
      ∃ d u,
        u ≠ i ∧
          (∀ (j : Fin m), d j ≠ i) ∧
            (∀ (j : Fin m), d j ≠ u) ∧
              (∀ (b : Fin l × Fin 3), pos b ≠ u) ∧ ∀ (j : Fin m) (b : Fin l × Fin 3), d j ≠ pos b
@RhoFloor.Track100.even_toggle : ∀ {n : ℕ} (A : RhoFloor.Track67.Cube n → Fin n → Prop) (u : Fin n → Fin n),
  (∀ (x : RhoFloor.Track67.Cube n) (i j : Fin n), A x i → A x j → i = j) →
    (∀ (i : Fin n), u i ≠ i) →
      (∀ (x : RhoFloor.Track67.Cube n) (i : Fin n),
          A x i → ∀ (b : RhoFloor.Track67.B), A (x + Pi.single (u i) 1 + Pi.single i b) i) →
        ∃ P,
          Function.Involutive ⇑P ∧
            Equiv.Perm.sign P = 1 ∧
              (∀ (x : RhoFloor.Track67.Cube n) (i : Fin n), A x i → P x = x + Pi.single i 1) ∧
                ∀ (x : RhoFloor.Track67.Cube n), (∀ (i : Fin n), ¬A x i) → P x = x
@RhoFloor.Track100.guarded_involution : ∀ {n m l : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)),
  n ≤ 2 ^ l →
    3 * l + m + 2 ≤ n → ∃ P, Function.Involutive ⇑P ∧ Equiv.Perm.sign P = 1 ∧ RhoFloor.Track100.sections (⇑P) f
@RhoFloor.Track100.uniform_bound : ∀ {n m l : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)) {k : ℕ},
  n ≤ 2 ^ l →
    3 * l + m + 2 ≤ n →
      0 < m →
        k ≤ m →
          RhoFloor.Track100.directional k f →
            ∃ P,
              Function.Involutive ⇑P ∧
                Equiv.Perm.sign P = 1 ∧
                  RhoFloor.Track100.sections (⇑P) f ∧
                    n - 1 + (m - k + (m + 1) / 2) ≤ RhoFloor.Track67.MC ⇑P ∧
                      RhoFloor.Track67.MC ⇑P ≤ RhoFloor.Track67.Tclean P
RhoFloor.Track100.clean_witness : ∃ P,
  Function.Involutive ⇑P ∧
    Equiv.Perm.sign P = 1 ∧
      (RhoFloor.Track100.sections ⇑P fun x => x 0 * x 1) ∧
        16 ≤ RhoFloor.Track67.MC ⇑P ∧ RhoFloor.Track67.MC ⇑P ≤ RhoFloor.Track67.Tclean P ∧ ∃ C, C.computes ⇑P
@RhoFloor.Track100.powered : ∀ {R : ℕ} {K : Type} [inst : Field K] (J : Finset (Fin R)) (x : Fin R → K),
  ∏ j, RhoFloor.Track100.baseFactors J x j = ∏ i ∈ J, x i ^ (2 ^ RhoFloor.Track100.orderAt i - 1)
@RhoFloor.Track100.diagonal_sum : ∀ {R : ℕ} {K : Type} [inst : Field K] [CharP K 2] {I : Finset (Fin R)} (x : Fin R → K)
  (v : RhoFloor.Track100.Slots I → Fin R → K),
  (∀ (i : RhoFloor.Track100.Slots I), ∀ j < ↑i.fst, v i j = 0) →
    ∑ a, ∏ j, RhoFloor.Track100.baseFactors I (RhoFloor.Track100.switched x v a) j =
      ∏ i, (Matrix.of fun j k => v ⟨i, j⟩ ↑i ^ 2 ^ ↑k).det
@RhoFloor.Track100.off_diagonal : ∀ {R : ℕ} {K : Type} [inst : Field K] [CharP K 2] {I J : Finset (Fin R)}
  [inst_2 : NeZero R],
  2 ≤ R →
    I.card = J.card →
      I ≠ J →
        ∀ (x : Fin R → K) (v : RhoFloor.Track100.Slots I → Fin R → K),
          (∀ (i : RhoFloor.Track100.Slots I), ∀ j < ↑i.fst, v i j = 0) →
            ∑ b,
                RhoFloor.Track100.switched x v b (∑ i ∈ J, i) *
                  ∏ j, RhoFloor.Track100.baseFactors J (RhoFloor.Track100.switched x v b) j =
              0
@RhoFloor.Track100.full_mixed : ∀ {R : ℕ} {K : Type} [inst : Field K] [CharP K 2] {I : Finset (Fin R)}
  [inst_2 : NeZero R],
  2 ≤ R →
    ∀ (x : Fin R → K) (v : RhoFloor.Track100.Slots I → Fin R → K),
      (∀ (i : RhoFloor.Track100.Slots I), ∀ j < ↑i.fst, v i j = 0) →
        (∀ (i : RhoFloor.Track100.Slots I), v i (∑ j ∈ I, j) = 0) →
          ∑ b, RhoFloor.Track100.directionalPolynomial I.card (RhoFloor.Track100.switched x v b) =
            x (∑ j ∈ I, j) * ∏ i, (Matrix.of fun j k => v ⟨i, j⟩ ↑i ^ 2 ^ ↑k).det
@RhoFloor.Track100.scalar_from_mask : ∀ {m n j : ℕ} {P : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube n}
  {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)},
  RhoFloor.Track100.sections P f →
    ∀ {g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
      g ∈ RhoFloor.Track67.lin (RhoFloor.Track67.coords P) →
        g ≠ 0 →
          RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords id)) j g →
            RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords id)) j f
@RhoFloor.Track100.kill_last : ∀ {n j : ℕ} {P : Equiv.Perm (RhoFloor.Track67.Cube n)}
  {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
  0 < n →
    RhoFloor.Track67.Program (RhoFloor.Track67.aff (RhoFloor.Track67.coords id)) j W →
      RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑P) ≤ W →
        ∃ g ∈ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑P),
          g ≠ 0 ∧ RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords id)) (j - (n - 1)) g
@RhoFloor.Track100.clean_to_vector : ∀ {n : ℕ} (C : RhoFloor.Track67.CleanToffoliCircuit n)
  (P : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube n),
  C.computes P → ∃ j ≤ C.toffolis, RhoFloor.Track100.vectorCost P j
@RhoFloor.Track100.vector_bound : ∀ {m n j k : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n))
  (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)),
  0 < n →
    0 < m →
      k ≤ m →
        RhoFloor.Track100.directional k f →
          RhoFloor.Track100.sections (⇑P) f → RhoFloor.Track100.vectorCost (⇑P) j → n - 1 + (m - k + (m + 1) / 2) ≤ j
@RhoFloor.Track100.clean_bound : ∀ {m n k : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n))
  (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)),
  0 < n →
    0 < m →
      k ≤ m →
        RhoFloor.Track100.directional k f →
          RhoFloor.Track100.sections (⇑P) f →
            ∀ (C : RhoFloor.Track67.CleanToffoliCircuit n), C.computes ⇑P → n - 1 + (m - k + (m + 1) / 2) ≤ C.toffolis
@RhoFloor.Track100.moore_nonsingular : ∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Algebra (ZMod 2) K] {d : ℕ}
  (v : Fin d → K), LinearIndependent (ZMod 2) v → (Matrix.of fun i j => v i ^ 2 ^ ↑j).det ≠ 0
@RhoFloor.Track100.moore_image : ∀ {K : Type} [inst : Field K] [inst_1 : CharP K 2] [inst_2 : Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K] {d : ℕ} (Y : Submodule (ZMod 2) K) (v : Fin d → ↥Y),
  LinearIndependent (ZMod 2) v →
    Module.finrank (ZMod 2) ↥Y ≤ Module.finrank (ZMod 2) ↥(RhoFloor.Track100.mooreMap Y v).range + d
@RhoFloor.Track100.rich_image : ∀ {K : Type} [inst : Field K] [inst_1 : CharP K 2] [inst_2 : Algebra (ZMod 2) K]
  [FiniteDimensional (ZMod 2) K] {d R p t : ℕ} (Y : Submodule (ZMod 2) K) (v : Fin d → ↥Y),
  LinearIndependent (ZMod 2) v →
    (p + t - 1) / t + 4 * R ≤ Module.finrank (ZMod 2) ↥Y →
      d + 1 ≤ 4 * R - 2 → (p + t - 1) / t + 1 ≤ Module.finrank (ZMod 2) ↥(RhoFloor.Track100.mooreMap Y v).range
RhoFloor.Track100.moore_example : let L := GaloisField 2 3;
have Y := ⊤;
∃ v, LinearIndependent (ZMod 2) v ∧ 2 ≤ Module.finrank (ZMod 2) ↥(RhoFloor.Track100.mooreMap Y v).range
@RhoFloor.Track100.one_hot : ∀ {I X : Type} [inst : Fintype I] (s : I → Finset X),
  (∀ (i : I), Odd (s i).card) → ∑ i, (s i).card ≤ Fintype.card I → ∀ (i : I), ∃ x, s i = {x}
@RhoFloor.Track100.parsimonious : ∀ {n c : ℕ} (idx : Fin c → Fin 3 → Fin n) (sign : Fin c → RhoFloor.Track67.Cube 3)
  (x : RhoFloor.Track67.Cube n), RhoFloor.Track100.satisfies idx sign x ↔ ∃! S, RhoFloor.Track100.coded idx sign x S
RhoFloor.Track100.padding_fit : ∀ (M a c w d b e : ℕ),
  c ≤ w →
    b + e ≤ d →
      a + w + d ≤ M →
        a + (w - c) + (d - b - e) ≤ M ∧
          e + (d - b - e) + b = d ∧ ∀ (lo free : ℕ), c ≤ lo → (lo + (w - c) + free ≤ w ↔ lo = c ∧ free = 0)
RhoFloor.Track100.padding_slope : ∀ (ρ overhead : ℝ), 2 * ρ < 1 → overhead ≤ (1 - 2 * ρ) / 2 → ρ + ρ + overhead < 1
@RhoFloor.Track100.label_unique : ∀ {b : ℕ} (l f : RhoFloor.Track67.Cube b), ∃! y, y + f = l
RhoFloor.Track100.padding_examples : (∃ x,
    RhoFloor.Track100.satisfies (fun x => Fin.castLE RhoFloor.Track100.padding_examples._proof_1) (fun x => 0) x) ∧
  3 ≤ 10 ∧ 2 + 1 ≤ 12 ∧ 6 + 10 + 12 ≤ 40 ∧ 2 * (228 / 1000) < 1 ∧ 1 / 10 ≤ (1 - 2 * (228 / 1000)) / 2
@RhoFloor.Track100.determinant_space : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [FiniteDimensional RhoFloor.Track67.B K] [CharP K 2] (q d : ℕ) (Y : Submodule RhoFloor.Track67.B K),
  0 < d →
    q + d ≤ Module.finrank RhoFloor.Track67.B ↥Y →
      ∃ V, q + 1 ≤ Module.finrank RhoFloor.Track67.B ↥V ∧ ∀ z ∈ V, ∃ w, (Matrix.of fun j k => ↑(w j) ^ 2 ^ ↑k).det = z
@RhoFloor.Track100.select_rows : ∀ {m R : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [FiniteDimensional RhoFloor.Track67.B K] [CharP K 2] (E : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] Fin R → K)
  (U : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube m)) (I : Finset (Fin R))
  (Y : Fin R → Submodule RhoFloor.Track67.B K) (q : ℕ),
  2 ≤ R →
    (∀ i ∈ I,
        q + 4 * R ≤ Module.finrank RhoFloor.Track67.B ↥(Y i) ∧ ∀ z ∈ Y i, ∃ v ∈ U, E v i = z ∧ ∀ j < i, E v j = 0) →
      Nat.Prime (Module.finrank RhoFloor.Track67.B K) →
        Module.finrank RhoFloor.Track67.B K ≤ I.card * q + 1 →
          ∀ (L : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
            L ≠ 0 →
              ∃ v,
                (∀ (i : RhoFloor.Track100.Slots I), v i ∈ U) ∧
                  (∀ (i : RhoFloor.Track100.Slots I), ∀ j < ↑i.fst, E (v i) j = 0) ∧
                    L (∏ i, (Matrix.of fun j k => E (v ⟨i, j⟩) ↑i ^ 2 ^ ↑k).det) ≠ 0
@RhoFloor.Track100.derivative_sum : ∀ {m R : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [CharP K 2] [inst_3 : NeZero R] (E : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] Fin R → K)
  (tr : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (x h : RhoFloor.Track67.Cube m) (I : Finset (Fin R)),
  2 ≤ R →
    ∀ (v : RhoFloor.Track100.Slots I → RhoFloor.Track67.Cube m),
      (∀ (i : RhoFloor.Track100.Slots I), ∀ j < ↑i.fst, E (v i) j = 0) →
        (∀ (i : RhoFloor.Track100.Slots I), E (v i) (∑ j ∈ I, j) = 0) →
          have f := fun z => tr (RhoFloor.Track100.directionalPolynomial I.card (E z));
          have y := fun a => x + ∑ i, if a i = true then v i else 0;
          ∑ a, (f (y a + h) + f (y a)) =
            tr (E h (∑ j ∈ I, j) * ∏ i, (Matrix.of fun j k => E (v ⟨i, j⟩) ↑i ^ 2 ^ ↑k).det)
@RhoFloor.Track100.explicit_directional : ∀ {m k R H t : ℕ} {K : Type} [inst : Field K]
  [inst_1 : Algebra RhoFloor.Track67.B K] [FiniteDimensional RhoFloor.Track67.B K] [CharP K 2]
  [inst_4 : Fact (Nat.Prime R)] {p : ℕ} (E : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] Fin R → K),
  Function.Injective ⇑E →
    Module.finrank RhoFloor.Track67.B K = p →
      Nat.Prime p →
        (p + t - 1) / t + 4 * R ≤ p →
          0 < t →
            t ≤ H →
              H < R →
                R - 1 ≤ t * (H - t) →
                  k = H * p + (R - H) * ((p + t - 1) / t + 4 * R) + 1 →
                    ∀ (tr : K →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
                      tr 1 = 1 →
                        RhoFloor.Track100.directional k fun x => tr (RhoFloor.Track100.directionalPolynomial t (E x))
RhoFloor.Track100.exponent_choice : ∀ (R t H : ℕ),
  0 < t →
    t ≤ H →
      R - 1 ≤ t * (H - t) →
        StrictMono (RhoFloor.Track100.exponent R t) ∧
          (∀ i < t, RhoFloor.Track100.exponent R t i < H) ∧
            ∑ i ∈ Finset.range t, RhoFloor.Track100.exponent R t i = t * (t - 1) / 2 + (R - 1)
RhoFloor.Track100.vandermonde_nonzero : ∀ (R t H : ℕ) [inst : Fact (Nat.Prime R)],
  0 < t →
    t ≤ H →
      H < R →
        R - 1 ≤ t * (H - t) →
          have e := RhoFloor.Track100.exponent R t;
          (↑(R - 1).factorial * ∏ j ∈ Finset.range t, ∏ i ∈ Finset.range j, (↑(e j) - ↑(e i))) /
              ∏ i ∈ Finset.range t, ↑(e i).factorial ≠
            0
RhoFloor.Track100.spare_waste : ∀ (D R : ℝ),
  2 < D → D < 4 * R → 1 / (2 * R) < 2 / D ∧ 2 / D < (D - 1) * (1 / (D - 2) - 1 / D)
RhoFloor.Track100.isolation : ∀ (D R demand used : ℝ),
  2 < D →
    D < 4 * R →
      used ≤ demand + 1 / (2 * R) → demand ≤ used → used - demand < (D - 1) * (1 / (D - 2) - 1 / D) ∧ 0 ≤ used - demand
RhoFloor.Track100.restricted_example : 2 ≤ 4 ∧
  4 < 5 ∧
    5 - 1 ≤ 2 * (4 - 2) ∧
      (∀ (a : ZMod 5), ∃ I ∈ Finset.powersetCard 2 {0, 1, 2, 3}, ∑ i ∈ I, i = a) ∧
        2 < 18 ∧ 18 < 4 * 5 ∧ 2 ≤ 2 + 1 / (2 * 5)
@RhoFloor.Track100.backSearch_correct : ∀ {A B : Type} (C : A → B) (X : ℕ → Type)
  (search : (j : ℕ) → X (j + 1) → Option (X j)) (project : (j : ℕ) → X (j + 1) → B) (expand : (j : ℕ) → X 0 → X j),
  (∀ (x : X 0), expand 0 x = x) →
    (∀ (j : ℕ) (y : X (j + 1)) (x : X j), search j y = some x → ∀ (z : X 0), expand j z = x → expand (j + 1) z = y) →
      (∀ (j : ℕ) (y : X (j + 1)), search j y = none → ∀ (x : A), C x ≠ project j y) →
        ∀ (n : ℕ) (y : X n),
          Sum.elim (fun z => expand n z = y) (fun w => ∀ (x : A), C x ≠ w)
            (RhoFloor.Track100.backSearch X search project n y)
@RhoFloor.Track100.selector_equivalence : ∀ {I A B K D : Type} (C : I → A → B) (decoder : I → D → K)
  (good : I → K → Prop) (idx : I → I) (pack : I → B → K),
  (∀ (i : I) (y : B), pack i y ∈ Set.range (decoder i) → y ∈ Set.range (C (idx i))) →
    (∀ (i : I) (k : K), ¬good i k → k ∈ Set.range (decoder i)) →
      ∀ (X : I → ℕ → Type) (depth : I → ℕ) (expand : (i : I) → (j : ℕ) → X i 0 → X i j)
        (target : (i : I) → K → X i (depth i)),
        (∀ (i : I) (k : K), good i k → ∀ (x : X i 0), expand i (depth i) x ≠ target i k) →
          ∀ (search : (i : I) → (j : ℕ) → X i (j + 1) → Option (X i j)) (project : (i : I) → (j : ℕ) → X i (j + 1) → B),
            (∀ (i : I) (x : X i 0), expand i 0 x = x) →
              (∀ (i : I) (j : ℕ) (y : X i (j + 1)) (x : X i j),
                  search i j y = some x → ∀ (z : X i 0), expand i j z = x → expand i (j + 1) z = y) →
                (∀ (i : I) (j : ℕ) (y : X i (j + 1)), search i j y = none → ∀ (x : A), C i x ≠ project i j y) →
                  ∀ (fallback : B) (holes : (I → B) → Prop) (keys : (I → K) → Prop),
                    (∀ (f : I → B), holes f → keys fun i => pack i (f (idx i))) →
                      (∀ (g : I → K),
                          keys g →
                            holes fun i =>
                              Sum.elim (fun x => fallback) id
                                (RhoFloor.Track100.backSearch (X i) (search i) (project i) (depth i)
                                  (target i (g i)))) →
                        ((∃ f, holes f ∧ ∀ (i : I), f i ∉ Set.range (C i)) ↔ ∃ g, keys g ∧ ∀ (i : I), good i (g i))
RhoFloor.Track100.selector_instance : have C := fun x x_1 => false;
have good := fun x y => y = true;
(∃ f, True ∧ ∀ (i : Unit), f i ∉ Set.range (C i)) ↔ ∃ g, True ∧ ∀ (i : Unit), good i (g i)
@RhoFloor.Track100.middle_cut : ∀ {X : Type} (A N : ℕ) (layers : List (List X)),
  0 < N →
    RhoFloor.Track100.cutoff A N ≤ layers.flatten.length →
      (RhoFloor.Track100.recordPrefix A N layers).length = RhoFloor.Track100.cutoff A N ∧
        16 * A ≤ RhoFloor.Track100.cutoff A N * N ∧
          RhoFloor.Track100.cutoff A N * N < 16 * A + N ∧
            ∀ j < RhoFloor.Track100.cutoff A N, (RhoFloor.Track100.recordPrefix A N layers)[j]? = layers.flatten[j]?
RhoFloor.Track100.legal_preliminary : ∀ (A d l : ℕ),
  RhoFloor.Track100.preliminary d + 1 ≤ A →
    128 * A ≤ l →
      Odd (RhoFloor.Track100.preliminary d + 1) ∧
        2 * RhoFloor.Track100.preliminary d ≤ l ∧ ∃ f, ∀ (i : Fin (RhoFloor.Track100.preliminary d + 1)), ↑(f i) = ↑i
RhoFloor.Track100.short_scale : ∀ (A N d Q : ℕ),
  N ^ 2 ≤ A →
    RhoFloor.Track100.preliminary d * (RhoFloor.Track100.preliminary d + 1) ≤ A →
      N ≤ 2 * Q →
        Q ≤ 4 * N →
          128 * A * N ≤ RhoFloor.Track100.shortLength N A d Q ∧ RhoFloor.Track100.shortLength N A d Q ≤ 32776 * A * N
RhoFloor.Track100.branch_savings : ∀ (N A d early middle tail pairs : ℕ),
  4 ≤ N →
    early ≤ 4 * N * (d + 1) →
      tail ≤ 5 * A →
        7 * A ≤ pairs →
          N * (d + 1) + early ≤ RhoFloor.Track100.preliminary d * (N / 2) ∧
            8 * A ≤ RhoFloor.Track100.cutoff A N * (N / 2) + RhoFloor.Track100.cutoff A N ∧
              8 * A ≤ RhoFloor.Track100.cutoff A N * (N / 2) - middle + middle + RhoFloor.Track100.cutoff A N ∧
                2 * A + tail ≤ pairs
RhoFloor.Track100.net_minimum : ∀ (N A d early middle tail pairs : ℕ),
  4 ≤ N →
    early ≤ 4 * N * (d + 1) →
      middle + RhoFloor.Track100.cutoff A N ≤ A →
        tail ≤ 5 * A →
          7 * A ≤ pairs →
            N * (d + 1) ≤ A →
              N * (d + 1) ≤
                min (RhoFloor.Track100.preliminary d * (N / 2) - early)
                  (min (RhoFloor.Track100.cutoff A N * (N / 2) - middle) (pairs - tail))
@RhoFloor.Track100.pad_decoder : ∀ {X Y Z : Type} (decode : X → Y) (drop : Z → X),
  Function.Surjective drop →
    ∀ (mask pair : Y → Prop),
      (∀ (y : Y), ¬(mask y ∧ pair y) → ∃ x, decode x = y) →
        ∀ (y : Y), (∀ (z : Z), decode (drop z) ≠ y) → mask y ∧ pair y
RhoFloor.Track100.reverse_layers : ∀ (X : ℕ → Type) (step : (i : ℕ) → X i → X (i + 1)) (source : (i : ℕ) → X 0 → X i),
  (∀ (x : X 0), source 0 x = x) →
    (∀ (i : ℕ) (x : X 0), source (i + 1) x = step i (source i x)) →
      ∀ (search : (i : ℕ) → X (i + 1) → Option (X i)),
        (∀ (i : ℕ) (y : X (i + 1)) (x : X i), search i y = some x → step i x = y) →
          (∀ (i : ℕ) (y : X (i + 1)), search i y = none → ∀ (x : X i), step i x ≠ y) →
            ∀ (d : ℕ) (y : X d),
              (∀ (x : X 0), source d x ≠ y) → ∃ i < d, ∃ z, search i z = none ∧ ∀ (x : X i), step i x ≠ z
RhoFloor.Track100.short_witness : have N := 1048576;
have A := 6597076058115;
have Q := 524288;
have H := RhoFloor.Track100.preliminary 48;
H = 3136 ∧
  H * (H + 1) ≤ A ∧
    N ^ 2 ≤ A ∧
      RhoFloor.Track100.cutoff A N = 100663393 ∧
        2 * Q = N ∧
          Q ≤ 4 * N ∧
            RhoFloor.Track100.shortLength N A 48 Q = 4722366493185150025728 ∧
              (128 * A * N ≤ RhoFloor.Track100.shortLength N A 48 Q ∧
                  RhoFloor.Track100.shortLength N A 48 Q ≤ 32776 * A * N) ∧
                3 * N * 49 ≤ 4 * N * 49 ∧
                  200 * RhoFloor.Track100.cutoff A N + RhoFloor.Track100.cutoff A N ≤ A ∧
                    N * 49 ≤ A ∧ RhoFloor.Track100.recordPrefix 1 8 [[1], [2, 3]] = [1, 2]
RhoFloor.Track100.inversion_witness : have step := fun x x_1 => false;
have oracle := fun x y => if y = true then none else some false;
(∀ (i : ℕ) (y x : Bool), oracle i y = some x → step i x = y) ∧
  (∀ (i : ℕ) (y : Bool), oracle i y = none → ∀ (x : Bool), step i x ≠ y) ∧ ∀ (x : Bool), step 0 x ≠ true
RhoFloor.Track100.schedule_embedding : ∀ (A d l : ℕ),
  RhoFloor.Track100.preliminary d + 1 ≤ A →
    128 * A ≤ l →
      have H := RhoFloor.Track100.preliminary d;
      let S := Fin (H + 1) × Fin (2 * H) ⊕ Fin 2 × Fin l;
      ∃ e,
        (∀ (i : Fin (H + 1)) (j : Fin (2 * H)),
            ↑(e (Sum.inl (i, j))).1 = ↑i ∧ ↑(e (Sum.inl (i, j))).2.1 = ↑i % 2 ∧ ↑(e (Sum.inl (i, j))).2.2 = ↑j) ∧
          (∀ (i : Fin 2) (j : Fin l),
              ↑(e (Sum.inr (i, j))).1 = H + 1 + ↑i ∧
                ↑(e (Sum.inr (i, j))).2.1 = 1 - ↑i ∧ (e (Sum.inr (i, j))).2.2 = j) ∧
            Fintype.card S = 2 * l + 2 * H * (H + 1)
@RhoFloor.Track100.zero_fill : ∀ {S X : Type} (e : S ↪ X) {K : Type} [inst : Zero K],
  ∃ pad, (∀ (f : S → K) (i : S), pad f (e i) = f i) ∧ ∀ (f : S → K), ∀ j ∉ Set.range ⇑e, pad f j = 0
@RhoFloor.Track100.switch_cancel : ∀ {K I : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype I]
  [inst_3 : DecidableEq I] (f : (I → Bool) → K) (i : I),
  (∀ (x y : I → Bool), (∀ (j : I), j ≠ i → x j = y j) → f x = f y) → ∑ x, f x = 0
@RhoFloor.Track100.switch_expand : ∀ {K I J : Type} [inst : Field K] [inst_1 : Fintype I] [inst_2 : Fintype J]
  [inst_3 : DecidableEq I] [inst_4 : DecidableEq J] (c : J → K) (A : Matrix I J K),
  ∑ x, ∏ j, (c j + ∑ i, if x i = true then A i j else 0) = ∑ f, ∑ x, ∏ j, RhoFloor.Track100.switchValue c A x j (f j)
@RhoFloor.Track100.switch_capacity : ∀ {K I J : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype I]
  [inst_3 : Fintype J] [inst_4 : DecidableEq I] [DecidableEq J] (c : J → K) (A : Matrix I J K) (w : I → ℝ) (v : J → ℝ),
  (∀ (j : J), 0 ≤ v j) →
    (∀ (i : I) (j : J), A i j ≠ 0 → w i ≤ v j) →
      ∑ j, v j < ∑ i, w i → ∑ x, ∏ j, (c j + ∑ i, if x i = true then A i j else 0) = 0
@RhoFloor.Track100.switch_det : ∀ {K I : Type} [inst : Field K] [CharP K 2] [inst_2 : Fintype I]
  [inst_3 : DecidableEq I] (c : I → K) (A : Matrix I I K),
  ∑ x, ∏ j, (c j + ∑ i, if x i = true then A i j else 0) = A.det
@RhoFloor.Track100.check_tail : ∀ {Ω : Type} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ] (J : ℕ) (τ : ℝ),
  0 < J →
    0 ≤ τ →
      ∀ (X : Fin J → Ω → ℝ),
        ProbabilityTheory.iIndepFun X μ →
          (∀ (i : Fin J), AEMeasurable (X i) μ) →
            (∀ (i : Fin J), ∫ (ω : Ω), X i ω ∂μ = 0) →
              ∀ (a : ℝ),
                (∀ (i : Fin J) (ω : Ω), X i ω ∈ Set.Icc a (a + 1)) →
                  μ.real {ω | ↑J * τ / 4 ≤ ∑ i, X i ω} ≤ Real.exp (-(↑J * τ ^ 2) / 8)
@RhoFloor.Track100.light_count : ∀ {Ω : Type} (S : Finset Ω) (mass : Ω → ℝ) (entropy tail : ℝ),
  0 < entropy → (∀ x ∈ S, 1 / entropy ≤ mass x) → ∑ x ∈ S, mass x ≤ tail → ↑S.card / entropy ≤ tail
RhoFloor.Track100.check_examples : (∀ (_ω : Unit), 0 ∈ Set.Icc 0 (0 + 1)) ∧
  (∃ S, S.Nonempty ∧ (∀ _x ∈ S, 1 / 2 ≤ 1 / 2) ∧ ∑ _x ∈ S, 1 / 2 ≤ 1 / 2) ∧ 1 ≤ Real.exp 1 ∧ 16 * 1 ≤ 16 * 1 ^ 2
RhoFloor.Track100.tail_instance : have μ := MeasureTheory.Measure.dirac ();
have X := fun x x_1 => 0;
ProbabilityTheory.iIndepFun X μ ∧
  (∀ (i : Fin 1), AEMeasurable (X i) μ) ∧
    (∀ (i : Fin 1), ∫ (ω : Unit), X i ω ∂μ = 0) ∧ μ.real {ω | 1 / 4 ≤ ∑ i, X i ω} ≤ Real.exp (-1 / 8)
RhoFloor.Track100.cubic_lift : ∀ (j : ℕ), ∃ a, 4 ^ 3 ^ j = 1 + 3 ^ (j + 1) * a ∧ a % 3 = 1
@RhoFloor.Track100.cyclotomic_identity : ∀ {K : Type} [inst : Field K] (x : K) (a : ℕ),
  (x ^ a - 1) * (x ^ (2 * a) + x ^ a + 1) = x ^ (3 * a) - 1
@RhoFloor.Track100.planes_sum : ∀ {K : Type} [inst : Field K] (z w : K),
  z ≠ w → ∀ (y : K × K × K), ∃ a b, RhoFloor.Track100.plane z a ∧ RhoFloor.Track100.plane w b ∧ a + b = y
@RhoFloor.Track100.character_exception : ∀ {K : Type} [inst : Field K] (χ : K × K × K →+ ZMod 2),
  χ ≠ 0 →
    ∀ (z w : K),
      (∀ (x : K × K × K), RhoFloor.Track100.plane z x → χ x = 0) →
        (∀ (x : K × K × K), RhoFloor.Track100.plane w x → χ x = 0) → z = w
@RhoFloor.Track100.plane_translate : ∀ {K : Type} [inst : Field K] (X u z : K),
  X ≠ 0 →
    ∀ (y : K × K × K),
      ∃ a b, RhoFloor.Track100.plane z a ∧ RhoFloor.Track100.plane z b ∧ a + RhoFloor.Track100.thetaMul X u b = y
@RhoFloor.Track100.point_onto : ∀ {K : Type} [inst : Field K] (X u z : K),
  X ≠ 0 →
    Function.Surjective (RhoFloor.Track100.thetaMul X u) →
      ∀ (y : K × K × K),
        ∃ a b,
          RhoFloor.Track100.plane z a ∧
            RhoFloor.Track100.plane z b ∧ RhoFloor.Track100.thetaMul X u (a + RhoFloor.Track100.thetaMul X u b) = y
@RhoFloor.Track100.common_syndrome : ∀ {K : Type} [inst : Field K] (z u : K) (a b y : K × K × K),
  RhoFloor.Track100.plane z a →
    RhoFloor.Track100.plane z b →
      have t := y + u • a + u ^ 2 • b;
      t.2.1 - z * t.1 = y.2.1 - z * y.1
RhoFloor.Track100.nonoverflow : ∀ (h s i j : ℕ),
  h ≤ 4 * s → 2 * s < h → h % 2 = 0 → 8 * i < h → j < h → h ≤ i + j → i + j - h < s ∧ s < h / 2 + (i + j - h) ∧ i < s
@RhoFloor.Track100.greedy_checks : ∀ {rows picks : Type} [inst : Fintype rows] [inst_1 : Fintype picks] (k M : ℕ),
  M ≤ 12 * Fintype.card rows + 6 →
    ∀ (charge : rows ↪ picks × Option (Fin k × Fin k)), M ≤ 12 * Fintype.card picks * (1 + k * k) + 6
RhoFloor.Track100.light_union : ∀ (J τ entropy points total bad light hit : ℝ),
  0 ≤ J →
    0 < entropy →
      0 ≤ points →
        0 < total →
          bad ≤ Real.exp (-(J * τ ^ 2) / 8) →
            light / entropy ≤ Real.exp (-(J * τ ^ 2) / 8) →
              hit ≤ bad + points * (light / total) →
                hit ≤ (1 + points * entropy / total) * Real.exp (-(J * τ ^ 2) / 8) ∧ Real.exp (-(J * τ ^ 2) / 8) ≤ 1
RhoFloor.Track100.stretched_tail : ∀ (growth J τ overhead : ℝ),
  16 * growth ≤ J * τ ^ 2 → overhead ≤ Real.exp growth → overhead * Real.exp (-(J * τ ^ 2) / 8) ≤ Real.exp (-growth)
RhoFloor.Track100.empirical_bias : ∀ (Q ε D R : ℝ) (j : ℕ),
  0 < j → 0 < Q → 0 < D → D ≤ R * (1 + D * (ε ^ 2) ^ j) → 2 * R ≤ D → 2 * R ≤ (8 * Q / ↑j) ^ j → ↑j / (8 * Q) ≤ ε ^ 2
RhoFloor.Track100.tower_witness : (∀ (z : ZMod 2),
    Function.Surjective (RhoFloor.Track100.thetaMul 1 0) ∧
      ∃ a b,
        RhoFloor.Track100.plane z a ∧ RhoFloor.Track100.plane z b ∧ a + RhoFloor.Track100.thetaMul 1 0 b = (1, 1, 1)) ∧
  (18 ≤ 4 * 5 ∧ 2 * 5 < 18 ∧ 8 * 2 < 18 ∧ 16 < 18 ∧ 18 ≤ 2 + 16) ∧
    (∀ (h : ℕ), h % 4 = 2 → 3 * h = 12 * (h / 4) + 6) ∧
      (54 ≤ 12 * Fintype.card (Fin 4) + 6 ∧ 54 ≤ 12 * Fintype.card (Fin 4) * (1 + 1 * 1) + 6) ∧
        16 ≤ 4 * (1 + 16 * (1 ^ 2) ^ 1) ∧ 2 * 4 ≤ (8 * 1 / 1) ^ 1
@RhoFloor.Track100.cubic_onto : ∀ {K : Type} [inst : Field K] (X u z : K),
  (∀ (x : K), x ^ 3 ≠ X) →
    ∀ (y : K × K × K),
      ∃ a b,
        RhoFloor.Track100.plane z a ∧
          RhoFloor.Track100.plane z b ∧ RhoFloor.Track100.thetaMul X u (a + RhoFloor.Track100.thetaMul X u b) = y
RhoFloor.Track100.disjoint_rows : ∀ (S I : Finset ℤ),
  ∃ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ∀ i ∈ I, ∀ j ∈ I, a - i = b - j → a = b) ∧ S.card ≤ J.card * (1 + I.card * I.card)
@RhoFloor.Track100.clean_transfer : ∀ {n s d : ℕ} (P : Equiv.Perm (RhoFloor.Track67.Cube n)),
  0 < n → RhoFloor.Track100.detectsPair P s d → s + 2 * n - 1 - d ≤ RhoFloor.Track67.Tclean P
@RhoFloor.Track100.decoder_consequence : ∀ {n : ℕ} {X Y : Type} (decode : X → Y)
  (family : Y → Equiv.Perm (RhoFloor.Track67.Cube n)) (mask : Y → Prop),
  0 < n →
    ∀ (s d : ℕ),
      (∀ (y : Y), ¬(mask y ∧ RhoFloor.Track100.detectsPair (family y) s d) → ∃ x, decode x = y) →
        ∀ (y : Y), (∀ (x : X), decode x ≠ y) → mask y ∧ s + 2 * n - 1 - d ≤ RhoFloor.Track67.Tclean (family y)
RhoFloor.Track100.transfer_example : ∃ P, RhoFloor.Track100.detectsPair P 1 3 ∧ 5 ≤ RhoFloor.Track67.Tclean P
@RhoFloor.Track100.through_points : ∀ {m j : ℕ} {P : RhoFloor.Track67.Space (RhoFloor.Track67.Cube m)},
  RhoFloor.Track67.Program (RhoFloor.Track67.aff (RhoFloor.Track67.coords id)) j P →
    ∀ (x y : RhoFloor.Track67.Cube m),
      ∃ F,
        RhoFloor.Track100.closedFlat F ∧
          x ∈ F ∧ y ∈ F ∧ 2 ^ m ≤ 2 ^ j * F.card ∧ ∀ f ∈ P, RhoFloor.Track100.affineOn F f
@RhoFloor.Track100.split_history : ∀ {j : ℕ} {X : Type} {S W : RhoFloor.Track67.Space X},
  RhoFloor.Track67.Program S j W →
    ∀ (cut : ℕ), ∃ P, RhoFloor.Track67.Program S (min j cut) P ∧ RhoFloor.Track67.Program P (j - cut) W
@RhoFloor.Track100.strip_suffix : ∀ {u : ℕ} {X : Type} {P W : RhoFloor.Track67.Space X},
  RhoFloor.Track67.Program P u W →
    ∃ U, U.card ≤ 2 * u ∧ (∀ f ∈ U, f ∈ P) ∧ ∀ f ∈ W, ∃ g ∈ P, ∀ (x y : X), (∀ a ∈ U, a x = a y) → f x + f y = g x + g y
@RhoFloor.Track100.two_point_bound : ∀ {m j k : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube m)),
  RhoFloor.Track100.directional k f →
    k ≤ m → RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords id)) j f → m - k + (m + 1) / 2 ≤ j
RhoFloor.Track100.two_point_example : have f := fun x => x 0 * x 1;
RhoFloor.Track100.directional 2 f ∧ RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords id)) 1 f
@RhoFloor.Track100.pack_blocks : ∀ {m R : ℕ} {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track67.B K]
  [FiniteDimensional RhoFloor.Track67.B K], m ≤ R * Module.finrank RhoFloor.Track67.B K → ∃ E, Function.Injective ⇑E
@RhoFloor.Track100.uniform_polynomial : ∀ {m k R H t : ℕ} [inst : Fact (Nat.Prime R)] {p n l : ℕ},
  Nat.Prime p →
    Odd p →
      m ≤ R * p →
        (p + t - 1) / t + 4 * R ≤ p →
          0 < t →
            t ≤ H →
              H < R →
                R - 1 ≤ t * (H - t) →
                  k = H * p + (R - H) * ((p + t - 1) / t + 4 * R) + 1 →
                    n ≤ 2 ^ l →
                      3 * l + m + 2 ≤ n →
                        0 < m →
                          k ≤ m →
                            let L := GaloisField 2 p;
                            ∃ E,
                              Function.Injective ⇑E ∧
                                have f := fun x =>
                                  (Algebra.trace RhoFloor.Track67.B L)
                                    (RhoFloor.Track100.directionalPolynomial t (E x));
                                RhoFloor.Track100.directional k f ∧
                                  ∃ P,
                                    Function.Involutive ⇑P ∧
                                      Equiv.Perm.sign P = 1 ∧
                                        RhoFloor.Track100.sections (⇑P) f ∧
                                          n - 1 + (m - k + (m + 1) / 2) ≤ RhoFloor.Track67.MC ⇑P ∧
                                            RhoFloor.Track67.MC ⇑P ≤ RhoFloor.Track67.Tclean P
RhoFloor.Track100.finite_polynomial : let L := GaloisField 2 65537;
∃ E,
  Function.Injective ⇑E ∧
    have f := fun x => (Algebra.trace RhoFloor.Track67.B L) (RhoFloor.Track100.directionalPolynomial 32 (E x));
    RhoFloor.Track100.directional 5028962 f ∧
      ∃ P,
        Function.Involutive ⇑P ∧
          Equiv.Perm.sign P = 1 ∧
            RhoFloor.Track100.sections (⇑P) f ∧
              78366947 ≤ RhoFloor.Track67.MC ⇑P ∧
                RhoFloor.Track67.MC ⇑P ≤ RhoFloor.Track67.Tclean P ∧
                  1591971 ≤ 3 * RhoFloor.Track67.Tclean P - 7 * 33358410 ∧
                    530657 ≤ RhoFloor.Track67.Tclean P - 7 * 33358410 / 3
RhoFloor.Track100.avoid_example : have E := fun key row =>
  if key = true then RhoFloor.Track100.distinctTable 1 row else false;
have V := fun key => if key = true then 32 else 4;
have S := fun key => if key = true then 28 else 0;
(∀ (key : Bool), E key = RhoFloor.Track100.distinctTable 1 → ↑(RhoFloor.Track100.width 1) * 8 ≤ V key) ∧
  (∀ (key : Bool), V key ≤ 1 * (S key + 4)) ∧
    E true = RhoFloor.Track100.distinctTable 1 ∧
      S false < 4 * 8 / (8 * 1) ∧ ∃ row, E false row ≠ RhoFloor.Track100.distinctTable 1 row
RhoFloor.Track100.cut_instance : have src := fun x b => Sum.inl (if b = true then 1 else 0);
(∀ (i : Fin 1) (a : Bool) (j : Fin 1), src i a = Sum.inr j → j < i) ∧
  ∑ _i, 1 = 2 * 1 + 1 ∧ ∃ G x, 2 * G.edgeFinset.card ≤ (3 + 1) * 2 * (2 - 1)
RhoFloor.Track100.decoder_instance : ∃ family,
  (∀ (y : Bool), ¬(y = true ∧ RhoFloor.Track100.detectsPair (family y) 1 3) → ∃ _x, false = y) ∧
    (∀ (_x : Unit), false ≠ true) ∧ 1 + 2 * 4 - 1 - 3 ≤ RhoFloor.Track67.Tclean (family true)
RhoFloor.Track100.short_cost_instance : have A := 6597076058115;
have N := 1048576;
have fee := 200 * RhoFloor.Track100.cutoff A N;
RhoFloor.Track100.preliminary 48 + 1 ≤ A ∧
  4 ≤ N ∧
    N ^ 2 ≤ A ∧
      RhoFloor.Track100.preliminary 48 * (RhoFloor.Track100.preliminary 48 + 1) ≤ A ∧
        3 * N * 49 ≤ 4 * N * 49 ∧
          fee + RhoFloor.Track100.cutoff A N ≤ A ∧
            4 * A ≤ 5 * A ∧
              7 * A ≤ 8 * A ∧
                N * 49 ≤ A ∧
                  N * 49 ≤
                    min (RhoFloor.Track100.preliminary 48 * (N / 2) - 3 * N * 49)
                      (min (RhoFloor.Track100.cutoff A N * (N / 2) - fee) (8 * A - 4 * A))
RhoFloor.Track100.light_instance : have checks := fun i => {Fin.castLE ⋯ i};
have light := (Finset.powersetCard 6 Finset.univ).card;
have total := Fintype.card (Fin 24 → Bool);
have tail := Real.exp (-(16 * (1 / 2) ^ 2) / 8);
(∀ (i : Fin 16), (checks i).Nonempty) ∧
  (Pairwise fun i j => Disjoint (checks i) (checks j)) ∧
    light = 8008 ∧
      1 ≤ light ∧
        total = 16777216 ∧
          ↑light / 2 ^ 20 ≤ tail ∧
            tail + 2 * (↑light / ↑total) ≤ (1 + 2 * 2 ^ 20 / ↑total) * tail ∧
              (1 + 2 * 2 ^ 20 / ↑total) * tail ≤ Real.exp (-(1 / 4))
RhoFloor.Track100.noncube_example : ∃ X, ∀ (x : GaloisField 2 2), x ^ 3 ≠ X
```
