# Track 109 · Exact positive sums and trivalent cuts

The capstone is `RhoFloor.Track109.track109_master_capstone`. Its 185 direct
components appear in module order, then declaration order. Each displayed
type below is paired with a hash of the fully explicit rendering and a
hash of the kernel expression in [Audit.lean](Audit.lean). The conjunction
uses the actual proof constants with their implicit parameters exposed.
See [PROOF_DRAFT.md](PROOF_DRAFT.md) for the cut, advice and probability
interfaces and [TRACK109_LEAN_STATUS.md](TRACK109_LEAN_STATUS.md) for replay.

### Verbatim stdout

```text
RhoFloor.Track109.choose_gap : ∀ (g : ℕ → ℤ) (b c : ℕ),
  c ≤ b →
    g c = ∑ j ∈ Finset.range (b + 1), ↑(c.choose j) * ∑ i ∈ Finset.range (j + 1), (-1) ^ (j - i) * ↑(j.choose i) * g i
RhoFloor.Track109.gap_bits : ∀ (g : ℕ → ℤ),
  (∀ (i : ℕ), |g i| ≤ 1) → ∀ (j : ℕ), |∑ i ∈ Finset.range (j + 1), (-1) ^ (j - i) * ↑(j.choose i) * g i| ≤ 2 ^ j
RhoFloor.Track109.smart_promise : ∀ (query : ℕ → Bool) (c b : ℕ),
  c ≤ b → (∀ (j : ℕ), c.choose j ≤ 1 → (query j = true ↔ c.choose j = 1)) → RhoFloor.Track109.census query b = c
RhoFloor.Track109.few_to_gap : ∀ (c b : ℕ),
  c ≤ b →
    ∀ (g : ℕ → Bool), ∃ a, (∀ (j : ℕ), |a j| ≤ 2 ^ j) ∧ ↑(g c).toNat = ∑ j ∈ Finset.range (b + 1), ↑(c.choose j) * a j
RhoFloor.Track109.rational_row : ∀ (D c : ℕ), 0 < D → c = 0 ∨ c = D → ↑c / ↑D = if c = 0 then 0 else 1
@RhoFloor.Track109.high_bits : ∀ {I : Type} (s : Finset I) (c : I → ℕ) {m D : ℕ},
  0 < D →
    s.card ≤ 2 ^ m →
      (∀ i ∈ s, D ≤ c i ∧ 2 ^ (m + 1) * (c i - D) ≤ D) → (∑ i ∈ s, c i) / D = s.card ∧ (∑ i ∈ s, c i = 0 ↔ s = ∅)
@RhoFloor.Track109.lift_accuracy : ∀ {η y : ℝ},
  0 ≤ η → η ≤ 1 / 4 → |y - 1| ≤ η → 1 ≤ (1 + 2 * η) * y ∧ (1 + 2 * η) * y ≤ 1 + 8 * η
@RhoFloor.Track109.hashing_window : ∀ {ξ a p u est prev : ℝ},
  0 < ξ →
    ξ ≤ 1 / 4 →
      a = ξ / 16 →
        0 ≤ u →
          u - u ^ 2 / 2 ≤ p ∧ p ≤ u ∧ u ≤ p * (1 + u) →
            |est - p| ≤ a * ξ / 16 →
              est ≤ a → a < prev → prev ≤ 2 * u + a * ξ / 16 → a / 4 ≤ u ∧ u ≤ 2 * a ∧ |est - u| ≤ ξ * u
@RhoFloor.Track109.isolation_sampler : ∀ {a p ξ : ℝ},
  0 < ξ → ξ ≤ 1 / 4 → a = ξ / 16 → a / 4 * (1 - 2 * a) ≤ p → 0 < p ∧ 2 * a / (1 - 2 * a) + ξ / 2 < ξ
RhoFloor.Track109.cycle_check : ∀ (f : RhoFloor.Track109.Four),
  RhoFloor.Track109.candidates f = 0 → ¬RhoFloor.Track109.HasCycle f
RhoFloor.Track109.forbidden_cycle : ¬RhoFloor.Track109.HasCycle RhoFloor.Track109.target ∧
  (¬RhoFloor.Track109.HasCycle fun a b d c => RhoFloor.Track109.target a b c d) ∧
    ¬RhoFloor.Track109.HasCycle fun a c b d => RhoFloor.Track109.target a b c d
@RhoFloor.Track109.cluster_payment : ∀ {I : Type} [inst : Fintype I] (cross minority : I → ℕ) (old rounded : ℕ),
  (∀ (i : I), minority i ≤ cross i) → rounded ≤ old + ∑ i, minority i → rounded ≤ old + ∑ i, cross i
@RhoFloor.Track109.every_cut : ∀ {a s n old inside : ℕ},
  a ≤ n → s ≤ n → min s (n - s) + (s - a) + (a - s) ≤ old + inside → min a (n - a) ≤ old + inside
@RhoFloor.Track109.separate_tests : ∀ {I : Type} [inst : Fintype I] (cross minority : I → ℕ)
  (old rounded a s n test : ℕ),
  a ≤ n →
    s ≤ n →
      (∀ (i : I), minority i ≤ cross i) →
        rounded ≤ old + ∑ i, minority i →
          min s (n - s) + (s - a) + (a - s) ≤ rounded → test ≤ min a (n - a) → test ≤ old + ∑ i, cross i
@RhoFloor.Track109.trace_realization : ∀ {X Y T : Type} [inst : Fintype T] [inst_1 : DecidableEq Y]
  (valid : X → T → Prop) (decode : X → T → Y) (run : X → T),
  (∀ (x : X) (t : T), valid x t ↔ t = run x) →
    ∀ (x : X) (y : Y),
      (∀ (t : T), 0 ≤ RhoFloor.Track109.consistency valid x t) ∧
        ∑ t, RhoFloor.Track109.consistency valid x t * RhoFloor.Track109.consistency (fun z r => decode z r = y) x t =
          if decode x (run x) = y then 1 else 0
@RhoFloor.Track109.fourier_price : ∀ {I Z T A : Type} [inst : Fintype I] [Nonempty I] [inst_2 : DecidableEq I]
  [inst_3 : Fintype A] (σ : I → Equiv.Perm I) (valid : I → (I → Bool) → A → Prop) (out : I → (I → Bool) → A → I → Bool)
  (run : I → (I → Bool) → A),
  (∀ (a : I) (x : I → Bool) (b : A), valid a x b ↔ b = run a x) →
    (∀ (a : I) (x : I → Bool), out a x (run a x) = fun i => x ((σ i) a)) →
      ∀ (x y : I → Z) (d : Z → Z → ℝ),
        (∀ (a b : Z), 0 ≤ d a b) →
          ∀ (length : ℝ),
            (∀ (a : I),
                (∀ (u v : I → Bool),
                    ∑ t,
                        RhoFloor.Track109.consistency (valid a) u t *
                          RhoFloor.Track109.consistency (fun z r => out a z r = v) u t =
                      if (fun i => u ((σ i) a)) = v then 1 else 0) →
                  ∑ i, d (x i) (y ((σ i) a)) ≤ length) →
              ∃ j,
                ∀ (s : Finset I) (cost : T → (I → Z) → ℝ) (t : T),
                  (cost t fun x => y j) ≤ 0 →
                    (∀ (f : I → Z) (i : I), cost t (Function.update f i (x i)) ≤ cost t f + d (x i) (f i)) →
                      (cost t fun i => if i ∈ s then x i else y j) ≤ length
RhoFloor.Track109.translation_example : ∀ (a x y : Bool),
  ∑ i,
      RhoFloor.Track109.consistency (fun u r => r = (u ^^ a)) x i *
        RhoFloor.Track109.consistency (fun x r => r = y) x i =
    if (x ^^ a) = y then 1 else 0
RhoFloor.Track109.mean_add : ∀ (n : ℕ) (f g : List Bool → ℝ),
  (RhoFloor.Track109.cubeMean n fun x => f x + g x) = RhoFloor.Track109.cubeMean n f + RhoFloor.Track109.cubeMean n g
RhoFloor.Track109.mean_scale : ∀ (n : ℕ) (c : ℝ) (f : List Bool → ℝ),
  (RhoFloor.Track109.cubeMean n fun x => c * f x) = c * RhoFloor.Track109.cubeMean n f
RhoFloor.Track109.mean_step : ∀ (n : ℕ) (f : List Bool → ℝ),
  RhoFloor.Track109.cubeMean (n + 1) f = RhoFloor.Track109.cubeMean n fun x => 1 / 2 * (f (false :: x) + f (true :: x))
RhoFloor.Track109.mean_le : ∀ (n : ℕ) (f g : List Bool → ℝ),
  (∀ (x : List Bool), f x ≤ g x) → RhoFloor.Track109.cubeMean n f ≤ RhoFloor.Track109.cubeMean n g
@RhoFloor.Track109.two_readers : ∀ {I : Type} [inst : Fintype I] (a b : I → ℝ),
  (∀ (i : I), 0 ≤ a i) →
    ∀ (i j : I),
      i ≠ j →
        (∀ (k : I), k ≠ i → k ≠ j → a k = b k) → 1 / 2 * (∏ k, a k + ∏ k, b k) ≤ ∏ k, RhoFloor.Track109.rms (a k) (b k)
@RhoFloor.Track109.read_twice : ∀ {I : Type} [inst : Fintype I] (n : ℕ) (f : I → List Bool → ℝ),
  (∀ (i : I) (x : List Bool), 0 ≤ f i x) →
    RhoFloor.Track109.ReadsTwice n f →
      (RhoFloor.Track109.cubeMean n fun x => ∏ i, f i x) ≤ ∏ i, √(RhoFloor.Track109.cubeMean n fun x => f i x ^ 2)
@RhoFloor.Track109.split_fidelity : ∀ {I : Type} [inst : Fintype I] (m h : ℕ) (f : I → List Bool → ℝ),
  (∀ (i : I) (x : List Bool), 0 ≤ f i x) →
    RhoFloor.Track109.ReadsTwice m f →
      ∀ (d : I → ℕ),
        ∑ i, d i = m + h →
          (∀ (i : I), (RhoFloor.Track109.cubeMean m fun x => f i x ^ 2) ≤ 1 / 2 ^ d i) →
            (√(2 ^ m) * RhoFloor.Track109.cubeMean m fun x => ∏ i, f i x) ≤ √(1 / 2 ^ h)
@RhoFloor.Track109.advice_diagonal : ∀ {Ω : ℕ → Type} [inst : (n : ℕ) → Fintype (Ω n)] (bits cut rows : ℕ → ℕ)
  (ε : ℕ → ℝ),
  (∀ (n : ℕ), 8 * (↑(bits n) + 1) < ε n * ↑(rows n)) →
    Monotone cut →
      (∀ (n : ℕ), n < cut n) →
        ∀ (works : (n : ℕ) → Fin (2 ^ bits n) → (ℕ → Bool) → Prop),
          (∀ (n : ℕ) (a : Fin (2 ^ bits n)) (x y : ℕ → Bool), (∀ i < cut n, x i = y i) → works n a x → works n a y) →
            ∀ (q : (n : ℕ) → (ℕ → Bool) → Ω n → ℝ),
              (∀ (n : ℕ) (x : ℕ → Bool) (o : Ω n), 0 ≤ q n x o) →
                (∀ (n : ℕ) (x : ℕ → Bool), ∑ o, q n x o = 1) →
                  ∀ (update : (n : ℕ) → (ℕ → Bool) → Ω n → ℕ → Bool),
                    (∀ (n : ℕ) (x : ℕ → Bool) (o : Ω (n + 1)), ∀ i < cut n, update (n + 1) x o i = x i) →
                      (∀ (n : ℕ) (x : ℕ → Bool) (a : Fin (2 ^ bits n)),
                          (∑ o, if works n a (update n x o) then q n x o else 0) ≤
                            2 * Real.exp (-(ε n * ↑(rows n)) / 8)) →
                        ∃ A, ∀ (n : ℕ) (a : Fin (2 ^ bits n)), ¬works n a A
@RhoFloor.Track109.uniform_hiding : ∀ {I : Type} [inst : Fintype I] (seen : Finset I) (M D s : ℕ),
  Fintype.card I = M →
    seen.card ≤ s → 0 < M → ∀ (r : I → ℝ), ∑ x, r x = ↑D → (∀ (x y : I), r x = r y) → ∑ x ∈ seen, r x ≤ ↑s * ↑D / ↑M
RhoFloor.Track109.bucket_bounds : ∀ (K T l : ℕ),
  0 < K →
    ∀ (v δ : ℝ),
      (100 / 101) ^ l ≤ v ∧ v ≤ 1.01 ^ 2 * (100 / 101) ^ l →
        (100 / 101) ^ T ≤ δ →
          v / 1.01 ^ 2 - δ ≤ RhoFloor.Track109.payment K T l ∧ RhoFloor.Track109.payment K T l ≤ v + 101 / ↑K
@RhoFloor.Track109.rectangle_sum : ∀ {J : Type} [inst : Fintype J] (w A B : J → ℝ),
  (∀ (j : J), 0 ≤ w j) →
    ∀ {r L d : ℕ},
      ∑ j, w j ≤ 10100000 * ↑r ^ 2 →
        (∀ (j : J), 0.999 * B j ≤ A j ∧ A j ≤ 1.001 * B j + 2 ^ (d + 1) / 2 ^ L) →
          r ^ 4 ≤ 2 ^ L →
            (10100000 * (2 ^ (d + 1) / 2 ^ L)) ^ 2 * 2 ^ L ≤ 1e-3 ^ 2 →
              0.999 * ∑ j, w j * B j ≤ ∑ j, w j * A j ∧ ∑ j, w j * A j ≤ 1.001 * ∑ j, w j * B j + 1e-3
@RhoFloor.Track109.two_witness_bound : ∀ {J : Type} [inst : Fintype J] (w A B C D : J → ℝ),
  (∀ (j : J), 0 ≤ w j) →
    ∀ {r L d : ℕ},
      ∑ j, w j ≤ 10100000 * ↑r ^ 2 →
        (∀ (j : J), 0.999 * B j ≤ A j ∧ A j ≤ 1.001 * B j + 2 ^ (d + 1) / 2 ^ L) →
          (∀ (j : J), 0.999 * D j ≤ C j ∧ C j ≤ 1.001 * D j + 2 ^ (d + 1) / 2 ^ L) →
            (10100000 * (2 ^ (d + 1) / 2 ^ L)) ^ 2 * 2 ^ L ≤ 1e-3 ^ 2 →
              1 / 1.01 ^ 2 - 1e-3 ≤ ∑ j, w j * A j →
                ∑ j, w j * C j ≤ 1.00101 → (∀ (j : J), 1.8 * B j ≤ D j) → 2 ^ L < r ^ 4
@RhoFloor.Track109.normalized_boundary : ∀ {J : Type} [inst : Fintype J] {p : J → ℝ},
  RhoFloor.Track109.Law p →
    ∀ (L : ℕ),
      (∀ (S : Finset J),
          S.card ≤ 2 ^ (L / 4) →
            ∃ a b, (∑ i ∈ S, p i) / 1.01 ^ 2 - 1e-3 - 1e-3 ≤ 1.001 * a ∧ 0.999 * b ≤ 1.00101 ∧ 1.8 * a ≤ b) →
        0.4 * ↑(L / 4) * Real.log 2 ≤ RhoFloor.Track109.entropy p
RhoFloor.Track109.gadget_scale : ∀ (h m L w r : ℕ),
  2 ≤ h →
    m < 2 * (h + 1) ^ 13 →
      h * Nat.log 2 h ≤ 4 * (L + 1) →
        2 ^ L < r ^ 4 → r ≤ 2 ^ (3 * (w + 1)) → m < 2 * (48 * (w + 1) + 1) ^ 13 ∧ h * Nat.log 2 h ≤ 48 * (w + 1)
@RhoFloor.Track109.competing_provers : ∀ {U V W Z D : Type} (R : U → V → W → Prop) (A : D → U → V → Z → Prop),
  (∃ d, RhoFloor.Track109.designated R A d) →
    RhoFloor.Track109.Game (RhoFloor.Track109.sigmaThree R) (RhoFloor.Track109.winner R A)
@RhoFloor.Track109.game_flip : ∀ {U D : Type} {p : Prop} {test : U → D → Prop},
  RhoFloor.Track109.Game p test → RhoFloor.Track109.Game (¬p) fun d u => ¬test u d
@RhoFloor.Track109.game_quantifiers : ∀ {U D : Type} {p : Prop} {test : U → D → Prop},
  RhoFloor.Track109.Game p test → (p ↔ ∃ u, ∀ (d : D), test u d) ∧ (¬p ↔ ∃ d, ∀ (u : U), ¬test u d)
RhoFloor.Track109.finite_competition : (∀ (x : Bool),
    RhoFloor.Track109.designated (RhoFloor.Track109.finiteR x) (RhoFloor.Track109.finiteA x) false ∧
      RhoFloor.Track109.Game (x = true)
        (RhoFloor.Track109.winner (RhoFloor.Track109.finiteR x) (RhoFloor.Track109.finiteA x))) ∧
  RhoFloor.Track109.firstQuery (RhoFloor.Track109.finiteR true) (RhoFloor.Track109.finiteA true) true ∧
    RhoFloor.Track109.secondQuery (RhoFloor.Track109.finiteA true) false true ∧
      ¬RhoFloor.Track109.firstQuery (RhoFloor.Track109.finiteR false) (RhoFloor.Track109.finiteA false) false ∧
        ∀ (u : Bool), RhoFloor.Track109.secondQuery (RhoFloor.Track109.finiteA false) u false
@RhoFloor.Track109.oracle_classes : ∀ {X : Type} (N NP P : RhoFloor.Track109.ClassOf X)
  (mark left right label : X → Prop),
  (∀ (L : X → Prop), N L → NP L) →
    (∀ (L : X → Prop), P L → RhoFloor.Track109.bothSides N L) →
      (N fun x => True) →
        N mark →
          ¬NP (RhoFloor.Track109.complement mark) →
            N left →
              N right →
                (¬N fun x => left x ∨ right x) →
                  RhoFloor.Track109.bothSides N label →
                    ¬P label →
                      (N ≠ fun L => N (RhoFloor.Track109.complement L)) ∧
                        (¬∀ (A B : X → Prop), N A → N B → N fun x => A x ∨ B x) ∧
                          (¬∀ (A B : X → Prop), N A → N B → N fun x => A x ∧ ¬B x ∨ ¬A x ∧ B x) ∧
                            (∀ (L : X → Prop), P L → RhoFloor.Track109.bothSides N L) ∧
                              ∃ L, RhoFloor.Track109.bothSides N L ∧ ¬P L
@RhoFloor.Track109.one_sided_sat : ∀ {X : Type} (N FewP NP : RhoFloor.Track109.ClassOf X) (SAT : X → Prop),
  N SAT →
    (∀ (L : X → Prop), N L → FewP L) →
      (∀ (L : X → Prop), FewP L → NP L) →
        (∀ (L : X → Prop), NP L → ∃ f, L = SAT ∘ f ∧ (N SAT → N (SAT ∘ f))) → N = NP ∧ N = FewP
@RhoFloor.Track109.uniform_hierarchy : ∀ {X : Type} (sigma game : RhoFloor.Track109.ClassOf X)
  (merge : RhoFloor.Track109.ClassOf X → RhoFloor.Track109.ClassOf X),
  (∀ (L : X → Prop), sigma L → game L) →
    (∀ (L : X → Prop), game L → sigma L) →
      (∀ (L : X → Prop), game (RhoFloor.Track109.complement L) → game L) →
        (∀ (A B : RhoFloor.Track109.ClassOf X),
            (∀ (L : X → Prop), A L → B L) → ∀ (L : X → Prop), merge A L → merge B L) →
          (∀ (L : X → Prop), merge sigma L → sigma L) →
            ∀ (n : ℕ) (L : X → Prop), RhoFloor.Track109.alternates sigma merge n L → game L
@RhoFloor.Track109.transcript_product : ∀ {I : Type} [inst : Fintype I] (a : I → Bool) (q : I → Bool → ℝ),
  (∀ (i : I), q i (a i) = 1) → (∀ (i : I) (b : Bool), b ≠ a i → q i b = 0) → ∑ g, ∏ i, q i (g i) = 1
@RhoFloor.Track109.trigger_partition : ∀ {I : Type} (miss : Finset I → ℝ),
  miss ∅ = 1 →
    (∀ (s : Finset I), 0 ≤ miss s) →
      (∀ (s : Finset I), ∀ i ∈ s, miss (s.erase i) ≤ miss s + 1 / 4) →
        (∀ (s t : Finset I), miss s * miss t ≤ miss (s ∪ t)) →
          ∀ (b : ℕ) (pool : Finset I),
            miss pool * 4 ^ b < 1 / 2 →
              ∃ groups,
                groups.length = b + 1 ∧
                  List.Pairwise Disjoint groups ∧ ∀ s ∈ groups, s ⊆ pool ∧ 1 / 4 ≤ miss s ∧ miss s ≤ 1 / 2
@RhoFloor.Track109.simultaneous_triggers : ∀ {I : Type} {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (n : ℕ) (f : I → List Bool → ℝ),
        (∀ (i : I) (x : List Bool), 0 ≤ f i x) →
          (∀ (i : I), RhoFloor.Track109.increasing (f i)) →
            ∀ (g : List I),
              (∀ i ∈ g, 1 / 2 ≤ RhoFloor.Track109.average p (f i) n) →
                have allHit := fun x => (List.map (fun i => f i x) g).prod;
                (1 / 2) ^ g.length ≤ RhoFloor.Track109.average p allHit n
@RhoFloor.Track109.grouped_product : ∀ {I : Type} {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (n b : ℕ) (T : I → List Bool → Prop),
        (∀ (i : I) (x y : List Bool), List.Forall₂ (fun x1 x2 => x1 ≤ x2) x y → T i x → T i y) →
          (∀ (i : I), RhoFloor.Track109.average p (RhoFloor.Track109.trigger T {i}) n ≤ 1 / 4) →
            ∀ (pool : Finset I),
              (1 - RhoFloor.Track109.average p (RhoFloor.Track109.trigger T pool) n) * 4 ^ b < 1 / 2 →
                ∃ g,
                  g.length = b + 1 ∧
                    List.Pairwise Disjoint g ∧
                      (∀ s ∈ g, s ⊆ pool) ∧
                        (1 / 2) ^ (b + 1) ≤
                          RhoFloor.Track109.average p
                            (fun x => (List.map (fun i => RhoFloor.Track109.trigger T i x) g).prod) n
@RhoFloor.Track109.atom_bill : ∀ {X : Type} [inst : Fintype X] {p : X → ℝ}, RhoFloor.Track109.Law p → ∀ (x : X), p x ≤ 1
@RhoFloor.Track109.entropy_nonneg : ∀ {X : Type} [inst : Fintype X] {p : X → ℝ},
  RhoFloor.Track109.Law p → 0 ≤ RhoFloor.Track109.entropy p
@RhoFloor.Track109.entropy_max : ∀ {X : Type} [inst : Fintype X] [Nonempty X] {p : X → ℝ},
  RhoFloor.Track109.Law p → RhoFloor.Track109.entropy p ≤ Real.log ↑(Fintype.card X)
@RhoFloor.Track109.info_bound : ∀ {X Z : Type} [inst : Fintype X] [inst_1 : Fintype Z] (w : X → ℝ) (p : X → Z → ℝ)
  (q : Z → ℝ),
  RhoFloor.Track109.Law w →
    (∀ (x : X), RhoFloor.Track109.Law (p x)) →
      (∀ (z : Z), ∑ x, w x * p x z = q z) → RhoFloor.Track109.info w p q ≤ RhoFloor.Track109.entropy q
@RhoFloor.Track109.info_processing : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] [inst_2 : Fintype Z]
  (w : X → ℝ) (p : X → Z → ℝ) (q : Z → ℝ) (K : Z → Y → ℝ),
  RhoFloor.Track109.Law w →
    (∀ (x : X), RhoFloor.Track109.Law (p x)) →
      RhoFloor.Track109.Law q →
        (∀ (x : X), RhoFloor.Track109.covered (p x) q) →
          (∀ (z : Z), RhoFloor.Track109.Law (K z)) →
            RhoFloor.Track109.info w (fun x => RhoFloor.Track109.channel (p x) K) (RhoFloor.Track109.channel q K) ≤
              RhoFloor.Track109.info w p q
@RhoFloor.Track109.cut_information : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] {k : ℕ} (w : X → ℝ)
  (p : X → (Fin k → Bool) → ℝ) (q : (Fin k → Bool) → ℝ) (K : (Fin k → Bool) → Y → ℝ),
  RhoFloor.Track109.Law w →
    (∀ (x : X), RhoFloor.Track109.Law (p x)) →
      RhoFloor.Track109.Law q →
        (∀ (z : Fin k → Bool), ∑ x, w x * p x z = q z) →
          (∀ (x : X), RhoFloor.Track109.covered (p x) q) →
            (∀ (z : Fin k → Bool), RhoFloor.Track109.Law (K z)) →
              RhoFloor.Track109.info w (fun x => RhoFloor.Track109.channel (p x) K) (RhoFloor.Track109.channel q K) ≤
                  RhoFloor.Track109.info w p q ∧
                RhoFloor.Track109.info w p q ≤ RhoFloor.Track109.entropy q ∧
                  RhoFloor.Track109.entropy q ≤ ↑k * Real.log 2
@RhoFloor.Track109.wire_entropy : ∀ {I : Type} [inst : Fintype I] (p : (I → Bool) → ℝ) (m : I → Bool → ℝ),
  RhoFloor.Track109.Law p →
    (∀ (i : I), RhoFloor.Track109.Law (m i)) →
      (∀ (i : I) (b : Bool), (∑ z, if z i = b then p z else 0) = m i b) →
        RhoFloor.Track109.entropy p ≤ ∑ i, RhoFloor.Track109.entropy (m i)
@RhoFloor.Track109.small_sets_entropy : ∀ {X : Type} [inst : Fintype X] {p : X → ℝ},
  RhoFloor.Track109.Law p →
    ∀ (k : ℕ),
      (∀ (s : Finset X), s.card ≤ 2 ^ k → ∑ i ∈ s, p i ≤ 0.6) → 0.4 * ↑k * Real.log 2 ≤ RhoFloor.Track109.entropy p
@RhoFloor.Track109.cut_independence : ∀ {X Y Z : Type} [inst : Fintype X] [inst_1 : Fintype Y] (left : Z → X → ℝ)
  (right : Z → Y → ℝ) (prior : X → Y → ℝ),
  (∃ a b, ∀ (x : X) (y : Y), prior x y = a x * b y) →
    ∀ (z : Z),
      have w := fun x y => prior x y * (left z x * right z y);
      ∀ (x : X) (y : Y), w x y * ∑ i, ∑ j, w i j = (∑ j, w x j) * ∑ i, w i y
@RhoFloor.Track109.joint_components : ∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] (prior : (I → X) → ℝ)
  (part : I → X → ℝ),
  (∃ a, (∀ (i : I) (x : X), 0 ≤ a i x) ∧ ∀ (x : I → X), prior x = ∏ i, a i (x i)) →
    (∀ (i : I) (x : X), 0 ≤ part i x) →
      0 < ∑ x, prior x * ∏ i, part i (x i) →
        ∃ p,
          (∀ (i : I), RhoFloor.Track109.Law (p i)) ∧
            ∀ (x : I → X), (prior x * ∏ i, part i (x i)) / ∑ y, prior y * ∏ i, part i (y i) = ∏ i, p i (x i)
RhoFloor.Track109.three_bit_counterexample : have P := fun a b c => RhoFloor.Track109.wirePath a b c false false;
(∀ (a b c i j : Bool), RhoFloor.Track109.wirePath a b c i j ≠ 0 → i = false ∧ j = false) ∧
  (∀ (a b c : Bool), P a b c = (if a = c then 1 / 2 else 0) * (1 / 2)) ∧
    ∑ a, ∑ b, ∑ c, P a b c = 1 ∧
      (∀ (x : Bool), ∑ b, ∑ c, P x b c = 1 / 2 ∧ ∑ a, ∑ c, P a x c = 1 / 2 ∧ ∑ a, ∑ b, P a b x = 1 / 2) ∧
        P false false false = 1 / 4 ∧
          P false false false ≠ 1 / 2 * (1 / 2) * (1 / 2) ∧ 1 / 2 * (1 / 2) * (1 / 2) = 1 / 8
@RhoFloor.Track109.relative_entropy : ∀ {X : Type} [inst : Fintype X] {p q : X → ℝ},
  RhoFloor.Track109.Law p → RhoFloor.Track109.Law q → RhoFloor.Track109.covered p q → 0 ≤ RhoFloor.Track109.kl p q
@RhoFloor.Track109.log_sum : ∀ {X : Type} [inst : Fintype X] (p q : X → ℝ),
  (∀ (x : X), 0 ≤ p x) →
    (∀ (x : X), 0 ≤ q x) →
      RhoFloor.Track109.covered p q →
        (∑ x, p x) * (Real.log (∑ x, p x) - Real.log (∑ x, q x)) ≤ RhoFloor.Track109.kl p q
@RhoFloor.Track109.kl_processing : ∀ {X Y : Type} [inst : Fintype X] [inst_1 : Fintype Y] {p q : X → ℝ},
  RhoFloor.Track109.Law p →
    RhoFloor.Track109.Law q →
      RhoFloor.Track109.covered p q →
        ∀ (K : X → Y → ℝ),
          (∀ (x : X), RhoFloor.Track109.Law (K x)) →
            RhoFloor.Track109.kl (RhoFloor.Track109.channel p K) (RhoFloor.Track109.channel q K) ≤
              RhoFloor.Track109.kl p q
RhoFloor.Track109.infinite_wire : ¬RhoFloor.Track109.covered (fun x => if x = true then 1 else 0) fun x =>
    if x = true then 0 else 1
@RhoFloor.Track109.enough_rows : ∀ {K I J : Type} [inst : Field K] [inst_1 : Fintype I] (M : Matrix I J K) (k : ℕ),
  Fintype.card I ≤ 2 ^ k → RhoFloor.Track109.Factors K k M
@RhoFloor.Track109.layout_model : ∀ {K : Type} [inst : Field K] {t n m : ℕ} [NeZero n] (P : Prop) (x : Fin n → ℕ)
  (W : Fin n → Fin n → ℕ),
  ∑ i, x i = 4 * t →
    (∀ (i : Fin n), x i ≤ 1) →
      (∀ (i : Fin n), x i + ∑ j, W i j = 3) →
        3 * n = 4 * t + 2 * m →
          (∀ (i j : Fin n), W i j = W j i) →
            (∀ (i : Fin n), W i i = 0) →
              (∀ (i j : Fin n), W i j ≤ 1) →
                (P → ∀ (i j k : Fin n), j ≠ k → x i = 1 → x j = 1 → x k = 1 → 0 < W i j → 0 < W i k → False) →
                  RhoFloor.Track109.Diagrams K t n m P
@RhoFloor.Track109.batch_layout : ∀ {K : Type} [inst : Field K] {n m t : ℕ},
  0 < n →
    0 < t →
      ∀ (P : Prop) (x : Fin n → ℕ) (W : Fin n → Fin n → ℕ),
        ∑ i, x i = 4 →
          (∀ (i : Fin n), x i ≤ 1) →
            (∀ (i : Fin n), x i + ∑ j, W i j = 3) →
              3 * n = 4 + 2 * m →
                (∀ (i j : Fin n), W i j = W j i) →
                  (∀ (i : Fin n), W i i = 0) →
                    (∀ (i j : Fin n), W i j ≤ 1) →
                      (P → ∀ (i j k : Fin n), j ≠ k → x i = 1 → x j = 1 → x k = 1 → 0 < W i j → 0 < W i k → False) →
                        RhoFloor.Track109.Diagrams K t (n * t) (m * t) P
@RhoFloor.Track109.signed_layout : ∀ {t : ℕ}, 0 < t → RhoFloor.Track109.Diagrams ℂ t (4 * t) (4 * t) False
@RhoFloor.Track109.positive_layout : ∀ {t : ℕ}, 0 < t → RhoFloor.Track109.Diagrams ℝ t (6 * t) (7 * t) True
@RhoFloor.Track109.attained : ∀ {t : ℕ},
  0 < t →
    IsLeast (RhoFloor.Track109.costs ℂ t False) (12 * t) ∧
      ∃ v,
        IsLeast (RhoFloor.Track109.costs ℝ t True) v ∧
          RhoFloor.Track109.lower t ≤ v ∧ v ≤ 17 * t ∧ 23 / 18 ≤ ↑v / (12 * ↑t)
RhoFloor.Track109.exact_minima : IsLeast (RhoFloor.Track109.costs ℂ 1 False) 12 ∧
  IsLeast (RhoFloor.Track109.costs ℝ 1 True) 17 ∧ IsLeast (RhoFloor.Track109.costs ℝ 2 True) 34
@RhoFloor.Track109.tilted_coin : ∀ {p u : ℝ},
  0 ≤ p → |u| ≤ 1 → ∑ b, RhoFloor.Track109.coin p b * Real.exp (u * (↑b.toNat - p)) ≤ Real.exp (p * u ^ 2)
@RhoFloor.Track109.product_mgf : ∀ {T : Type} [inst : Fintype T] (p : T → ℝ),
  (∀ (i : T), 0 ≤ p i ∧ p i ≤ 1) →
    ∀ (u : ℝ),
      |u| ≤ 1 →
        ∑ x, RhoFloor.Track109.mass p x * Real.exp (u * RhoFloor.Track109.dev p x) ≤ Real.exp ((∑ i, p i) * u ^ 2)
@RhoFloor.Track109.moment_match : ∀ {T S : Type} [inst : Fintype T] [inst_1 : Fintype S] (k : ℕ) {p : T → ℝ} {q : S → ℝ}
  {pick : S → T → Bool},
  RhoFloor.Track109.Matches k p q pick →
    ∑ s, q s * RhoFloor.Track109.dev p (pick s) ^ k = ∑ x, RhoFloor.Track109.mass p x * RhoFloor.Track109.dev p x ^ k
@RhoFloor.Track109.even_moment : ∀ {T S : Type} [inst : Fintype T] [inst_1 : Fintype S] {p : T → ℝ} {q : S → ℝ}
  {pick : S → T → Bool},
  (∀ (i : T), 0 ≤ p i ∧ p i ≤ 1) →
    ∀ {m : ℕ},
      0 < m →
        ↑m ≤ ∑ i, p i →
          RhoFloor.Track109.Matches (2 * m) p q pick →
            ∑ s, q s * RhoFloor.Track109.dev p (pick s) ^ (2 * m) ≤ ((2 * Real.exp 1 * ∑ i, p i) * (2 * ↑m)) ^ m
@RhoFloor.Track109.thinning_tail : ∀ {T S : Type} [inst : Fintype T] [inst_1 : Fintype S] {p : T → ℝ} {q : S → ℝ}
  {pick : S → T → Bool},
  (∀ (i : T), 0 ≤ p i ∧ p i ≤ 1) →
    (∀ (i : S), 0 ≤ q i) →
      ∀ {m : ℕ},
        0 < m →
          ↑m ≤ ∑ i, p i →
            RhoFloor.Track109.Matches (2 * m) p q pick →
              ∀ {η D : ℝ},
                0 < η →
                  0 < D →
                    ∑ i, p i ≤ 2 * D →
                      1024 * (2 * ↑m) ≤ η ^ 2 * D →
                        RhoFloor.Track109.tail q (fun s => RhoFloor.Track109.dev p (pick s)) (η * D / 2) ≤
                            ((8 * Real.exp 1 * ∑ i, p i) * (2 * ↑m) / (η ^ 2 * D ^ 2)) ^ m ∧
                          ((8 * Real.exp 1 * ∑ i, p i) * (2 * ↑m) / (η ^ 2 * D ^ 2)) ^ m < (1 / 2) ^ (2 * m)
@RhoFloor.Track109.empty_failure : ∀ {p s D M : ℝ}, 0 < M → 4 * s * D ≤ M → (1 - s * D / M) / 2 ≤ p → 3 / 8 ≤ p
@RhoFloor.Track109.bank_failure : ∀ {p s M : ℝ}, 0 < M → 4 * s ≤ M → 1 / 2 - s / M ≤ p → 1 / 4 ≤ p
@RhoFloor.Track109.or_failure : ∀ {p s M good : ℝ},
  0 < M → 100 * s ≤ M → (p < 1 / 40 → 0.8 - 22 * s / M ≤ good) → good ≤ 4 * p → 1 / 40 ≤ p
@RhoFloor.Track109.disjoint_retention : ∀ {a b total : ℝ}, 0.7 ≤ a → 0.7 ≤ b → a + b ≤ total → 1.1 < total
@RhoFloor.Track109.abort_weight : ∀ {ε s n l loss fail : ℝ},
  1 < n →
    0 ≤ s →
      1000 * s * l ≤ n * ε → 2 ≤ n → 0 ≤ ε → loss ≤ 1.02 * s * (l - 1) / (n - 1) → 0.18 * fail ≤ loss → fail ≤ ε / 4
@RhoFloor.Track109.product_tail : ∀ {I : Type} [inst : Fintype I] (p : I → ℝ) {ε : ℝ},
  0 ≤ ε →
    (∀ (i : I), ε ≤ p i ∧ p i ≤ 1) →
      ∑ x, RhoFloor.Track109.mass p x * Real.exp (-↑(RhoFloor.Track109.tickets x)) ≤
        Real.exp (-(5 / 8) * ε * ↑(Fintype.card I))
@RhoFloor.Track109.restricted_rows : ∀ {I : Type} [inst : Fintype I] (p : I → ℝ) {ε : ℝ},
  0 ≤ ε →
    (∀ (i : I), ε ≤ p i ∧ p i ≤ 1) →
      (∑ x, if ↑(RhoFloor.Track109.tickets x) ≤ ε * ↑(Fintype.card I) / 2 then RhoFloor.Track109.mass p x else 0) ≤
        Real.exp (-(ε * ↑(Fintype.card I)) / 8)
@RhoFloor.Track109.global_success : ∀ {prob kept ε : ℝ} {l : ℕ},
  prob / 2 ≤ kept → kept ≤ Real.exp (-(ε * ↑l) / 8) → prob ≤ 2 * Real.exp (-(ε * ↑l) / 8)
@RhoFloor.Track109.eliminate_advice : ∀ {A Ω : Type} [inst : Fintype A] [inst_1 : Fintype Ω] (q : Ω → ℝ),
  (∀ (o : Ω), 0 ≤ q o) →
    ∑ o, q o = 1 →
      ∀ (works : A → Ω → Prop) {δ : ℝ},
        (∀ (a : A), (∑ o, if works a o then q o else 0) ≤ δ) → ↑(Fintype.card A) * δ < 1 → ∃ o, ∀ (a : A), ¬works a o
RhoFloor.Track109.advice_exponent : ∀ (ε : ℝ) {l bits : ℕ},
  8 * (↑bits + 1) < ε * ↑l → 2 ^ bits * (2 * Real.exp (-(ε * ↑l) / 8)) < 1
RhoFloor.Track109.single_oracle : ∀ (O : ℕ → ℕ → Bool) (cut : ℕ → ℕ),
  Monotone cut →
    (∀ (n : ℕ), n < cut n) →
      (∀ (n i : ℕ), i < cut n → O (n + 1) i = O n i) →
        ∀ (loss : ℕ → (ℕ → Bool) → Prop),
          (∀ (n : ℕ) (x : ℕ → Bool), (∀ i < cut n, x i = O n i) → loss n x) → ∃ A, ∀ (n : ℕ), loss n A
@RhoFloor.Track109.sampler_barrier : ∀ {T M n k : ℕ} (circuit listProb many : ℝ),
  circuit ≤ listProb + many →
    listProb ≤ (∑ i ∈ Finset.range (k + 1), ↑(RhoFloor.Track109.records T i)) / 2 ^ M →
      many ≤ ↑(RhoFloor.Track109.records T k) / 2 ^ (n * k) →
        circuit ≤
          (∑ i ∈ Finset.range (k + 1), ↑(RhoFloor.Track109.records T i)) / 2 ^ M +
            ↑(RhoFloor.Track109.records T k) / 2 ^ (n * k)
@RhoFloor.Track109.two_sided_row : ∀ {I : Type} (address : I) (label y : Bool),
  (∃! i, i = address ∧ label = y) ↔ label = y
RhoFloor.Track109.sampler_example : (∑ i ∈ Finset.range 5, ↑(RhoFloor.Track109.records 64 i)) / 2 ^ 64 +
    ↑(RhoFloor.Track109.records 64 4) / 2 ^ (6 * 4) <
  2 / 3
@RhoFloor.Track109.exponential_precision : ∀ {I : Type} [inst : Fintype I] (h p : ℕ),
  Fintype.card I ≤ 2 ^ h →
    ∀ (w : I → ℝ),
      (∀ (i : I), 0 ≤ w i) →
        have D := 2 ^ (h + p);
        0 ≤ ∑ i, w i - ↑(RhoFloor.Track109.dyadic (h + p) w) / D ∧
          ∑ i, w i - ↑(RhoFloor.Track109.dyadic (h + p) w) / D ≤ 1 / 2 ^ p ∧
            (∑ i, w i = 0 → RhoFloor.Track109.dyadic (h + p) w = 0)
@RhoFloor.Track109.product_loss : ∀ {I : Type} [inst : Fintype I] (w : I → ℝ) {δ : ℝ},
  (∀ (i : I), 0 ≤ w i ∧ w i ≤ 1 ∧ 1 - w i ≤ δ) → 1 - ∏ i, w i ≤ ↑(Fintype.card I) * δ
@RhoFloor.Track109.log_cell : ∀ {x y γ : ℝ},
  |x - y| ≤ 2 * γ → γ ≤ 1 / 8 → |Real.exp x - Real.exp y| ≤ 4 * γ * Real.exp y
@RhoFloor.Track109.precision_budget : ∀ {I : Type} [inst : Fintype I] (w approx : I → ℝ) {η γ δ : ℝ},
  ∑ i, w i = 1 →
    16 * γ ≤ η →
      ↑(Fintype.card I) * δ ≤ η / 2 → (∀ (i : I), |approx i - w i| ≤ 8 * γ * w i + δ) → |∑ i, approx i - 1| ≤ η
@RhoFloor.Track109.tight_rows : ∀ {I : Type} [inst : Fintype I] {J : Type} [inst_1 : Fintype J] [inst_2 : DecidableEq J]
  (A : Matrix J I ℝ) (d : J → ℝ),
  IsUnit (A * A.transpose).det → A.mulVec (A.transpose.mulVec ((A * A.transpose)⁻¹.mulVec d)) = d
RhoFloor.Track109.bit_schedule : ∀ (h p : ℕ),
  (p + 8) * (p + 8 + Nat.log 2 (p + 8) + 1) + h + p + 8 ≤ (h + 2 * p + 20) ^ 2
RhoFloor.Track109.single_entries : ∀ (K : Type) [inst : Field K] (p : Fin 4) (i j : Fin 2),
  RhoFloor.Track109.singleMinor K p i j = ↑(RhoFloor.Track109.singleView p (i == 1) (j == 1)).toNat
RhoFloor.Track109.pair_entries : ∀ (K : Type) [inst : Field K] (p : Fin 3) (i j : Fin 4),
  RhoFloor.Track109.pairMatrix K p i j =
    ↑(RhoFloor.Track109.pairView p ((↑i).testBit 1) ((↑i).testBit 0) ((↑j).testBit 1) ((↑j).testBit 0)).toNat
RhoFloor.Track109.single_det : ∀ (K : Type) [inst : Field K] (p : Fin 4), (RhoFloor.Track109.singleMinor K p).det ≠ 0
RhoFloor.Track109.first_det : ∀ (K : Type) [inst : Field K], (RhoFloor.Track109.firstPair K).det ≠ 0
RhoFloor.Track109.small_det : ∀ (K : Type) [inst : Field K] [CharZero K] (p : Fin 3),
  (RhoFloor.Track109.smallPair K p).det ≠ 0
RhoFloor.Track109.pair_ranks : ∀ (K : Type) [inst : Field K] [CharZero K],
  (RhoFloor.Track109.pairMatrix K 0).rank = 4 ∧
    (RhoFloor.Track109.pairMatrix K 1).rank = 4 ∧ (RhoFloor.Track109.pairMatrix K 2).rank = 3
RhoFloor.Track109.mixed_ranks : ∀ (K : Type) [inst : Field K] [CharZero K] (p : Fin 3) (i j k : Fin 4),
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (RhoFloor.Track109.singleMinor K i)
          (RhoFloor.Track109.singleMinor K j)).rank =
      4 ∧
    (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (RhoFloor.Track109.smallPair K p)
            (RhoFloor.Track109.singleMinor K i)).rank =
        6 ∧
      (Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
            (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (RhoFloor.Track109.singleMinor K i)
              (RhoFloor.Track109.singleMinor K j))
            (RhoFloor.Track109.singleMinor K k)).rank =
        8
RhoFloor.Track109.cut_rank : ∀ (K : Type) [inst : Field K] {I J : Type} [inst_1 : Fintype J] {k : ℕ} {M : Matrix I J K},
  RhoFloor.Track109.Factors K k M → M.rank ≤ 2 ^ k
RhoFloor.Track109.bridge_exclusion : ∀ (K : Type) [inst : Field K] [CharZero K] (k : ℕ),
  RhoFloor.Track109.PairCut K k → 2 ≤ k
RhoFloor.Track109.mixed_exclusion : ∀ (K : Type) [inst : Field K] [CharZero K] (k : ℕ),
  RhoFloor.Track109.MixedCut K k → 3 ≤ k
RhoFloor.Track109.disjoint_mono : ∀ (n : ℕ) (f g : RhoFloor.Track109.Strings → RhoFloor.Track109.Strings → ℕ),
  (∀ (x y : RhoFloor.Track109.Strings),
      List.length x = n → List.length y = n → RhoFloor.Track109.hits x y = 0 → f x y ≤ g x y) →
    RhoFloor.Track109.disjointSum n f ≤ RhoFloor.Track109.disjointSum n g
RhoFloor.Track109.disjoint_add : ∀ (n : ℕ) (f g : RhoFloor.Track109.Strings → RhoFloor.Track109.Strings → ℕ),
  (RhoFloor.Track109.disjointSum n fun x y => f x y + g x y) =
    RhoFloor.Track109.disjointSum n f + RhoFloor.Track109.disjointSum n g
RhoFloor.Track109.unique_rectangle : ∀ (n : ℕ) (A B : RhoFloor.Track109.Strings → Bool),
  (∀ (x y : RhoFloor.Track109.Strings),
      List.length x = n → List.length y = n → RhoFloor.Track109.hits x y = 1 → (A x && B y) = false) →
    RhoFloor.Track109.disjointSum n (RhoFloor.Track109.area A B) ≤ 2 ^ n
RhoFloor.Track109.disjoint_total : ∀ (n k : ℕ), (RhoFloor.Track109.disjointSum n fun x x_1 => k) = 3 ^ n * k
@RhoFloor.Track109.unique_completion : ∀ {I : Type} (s : Finset I) (n : ℕ) (A B : I → RhoFloor.Track109.Strings → Bool),
  (∀ i ∈ s,
      ∀ (x y : RhoFloor.Track109.Strings),
        List.length x = n → List.length y = n → RhoFloor.Track109.hits x y = 1 → (A i x && B i y) = false) →
    (∀ (x y : RhoFloor.Track109.Strings),
        List.length x = n →
          List.length y = n → RhoFloor.Track109.hits x y = 0 → 1 ≤ ∑ i ∈ s, RhoFloor.Track109.area (A i) (B i) x y) →
      3 ^ n ≤ s.card * 2 ^ n
@RhoFloor.Track109.query_depth : ∀ {m q : ℕ}, 2 ≤ m → m * (m - q) ≤ m.choose 2 → (m + 2) / 2 ≤ q
@RhoFloor.Track109.two_banks_depth : ∀ {m q : ℕ}, 0 < m → 2 * m * (m + 1 - q) ≤ m * m → 1 + (m + 1) / 2 ≤ q
RhoFloor.Track109.pair_filler : ∀ (m : ℕ),
  2 ≤ m →
    have q := (m + 2) / 2;
    have old := 2 * (↑m - ↑q) / (↑m - 1);
    0 ≤ 1 - old ∧ old + (1 - old) = 1
RhoFloor.Track109.polynomial_window : ∀ (C : ℝ) (k : ℕ), ∀ᶠ (j : ℕ) in Filter.atTop, C * (300 * ↑j) ^ k ≤ 2 ^ j
@RhoFloor.Track109.deletion_ratio : ∀ {Q s : ℝ},
  2 ≤ Q → s ≤ Q → (1 / ((1 / Q ^ 25) ^ 2 * Q ^ 100) + 2 * s * (1 / Q ^ 25)) / (1 / Q ^ 12) ≤ 3 / Q ^ 12
RhoFloor.Track109.deletion_vanishes : ∀ (s : ℕ → ℝ),
  (∀ (j : ℕ), 0 ≤ s j) →
    (∀ᶠ (j : ℕ) in Filter.atTop, s j ≤ 2 ^ j) →
      Filter.Tendsto
        (fun j =>
          have Q := 2 ^ j;
          (1 / ((1 / Q ^ 25) ^ 2 * Q ^ 100) + 2 * s j * (1 / Q ^ 25)) / (1 / Q ^ 12))
        Filter.atTop (nhds 0)
@RhoFloor.Track109.poison_bill : ∀ {Q s groups p : ℝ},
  2 ≤ Q →
    s ≤ Q →
      0 ≤ s →
        groups ≤ Q →
          0 ≤ groups →
            p ≤ Q ^ 100 / Q ^ 300 →
              1 / ((1 / Q ^ 25) ^ 2 * Q ^ 100) + groups * (s * p + s * Q ^ 100 / (Q ^ 300 - Q ^ 100)) ≤ 2 * (1 / Q ^ 12)
@RhoFloor.Track109.multirow_scale : ∀ {Q s l : ℝ},
  2 ≤ Q → s ≤ Q → 0 ≤ l → Q ^ 300 * (1 / Q ^ 12) ≤ 1000 * s * (l + 1) → Q ^ 275 / 1000 - 1 ≤ 1 / Q ^ 12 * l
@RhoFloor.Track109.interpolate_tickets : ∀ {K T : Type} [inst : Field K] {k : ℕ} (name : T ↪ K) (idx : Fin k → T)
  (y : T → K), ∃ s, ∀ (i : Fin k), RhoFloor.Track109.samplePoly name s (idx i) = y (idx i)
@RhoFloor.Track109.uniform_translate : ∀ {K T : Type} [inst : Field K] {k : ℕ} [inst_1 : Fintype K] [inst_2 : Fintype T]
  (name : T ↪ K) (idx : Fin k → T) (g : (Fin k → K) → ℝ),
  (RhoFloor.Track109.uniformMean fun s => g (RhoFloor.Track109.samplePoly name s ∘ idx)) =
    RhoFloor.Track109.uniformMean fun y => g (y ∘ idx)
@RhoFloor.Track109.uniform_coins : ∀ {K T : Type} [inst : Fintype K] [inst_1 : Fintype T] (accept : T → K → Bool)
  (p : T → ℝ),
  (∀ (i : T) (b : Bool),
      RhoFloor.Track109.coin (p i) b = RhoFloor.Track109.uniformMean fun z => if accept i z = b then 1 else 0) →
    ∀ (g : (T → Bool) → ℝ),
      (RhoFloor.Track109.uniformMean fun y => g fun i => accept i (y i)) = ∑ x, RhoFloor.Track109.mass p x * g x
@RhoFloor.Track109.polynomial_selection : ∀ {K T : Type} [inst : Field K] {k : ℕ} [inst_1 : Fintype K]
  [inst_2 : Fintype T] (name : T ↪ K) (accept : T → K → Bool) (p : T → ℝ),
  (∀ (i : T) (b : Bool),
      RhoFloor.Track109.coin (p i) b = RhoFloor.Track109.uniformMean fun z => if accept i z = b then 1 else 0) →
    RhoFloor.Track109.Matches k p (fun x => (↑(Fintype.card (Fin k → K)))⁻¹) fun s i =>
      accept i (RhoFloor.Track109.samplePoly name s i)
RhoFloor.Track109.binary_coefficients : ∀ (w k : ℕ), 0 < w → Nonempty ((Fin (k * w) → Bool) ≃ (Fin k → GaloisField 2 w))
@RhoFloor.Track109.designated_polynomial : ∀ {K T : Type} [inst : Field K] [inst_1 : Fintype K] [inst_2 : Fintype T]
  {X : Type} [inst_3 : Fintype X] {n w : ℕ},
  Fintype.card X ≤ 2 ^ n →
    Fintype.card K = 2 ^ w →
      ∀ (name : T ↪ K) (yes : X → Prop) (p : X → T → ℝ) (accept : X → T → K → Bool),
        (∀ (x : X) (i : T) (b : Bool),
            RhoFloor.Track109.coin (p x i) b =
              RhoFloor.Track109.uniformMean fun z => if accept x i z = b then 1 else 0) →
          (∀ (x : X) (i : T), 0 ≤ p x i ∧ p x i ≤ 1) →
            (∀ (x : X), ¬yes x → ∀ (i : T) (z : K), accept x i z = false) →
              ∀ {η D : ℝ},
                0 < η →
                  η ≤ 1 / 10 →
                    0 < D →
                      1024 * (2 * (↑n + 1)) ≤ η ^ 2 * D →
                        η ^ 2 * D ≤ 2048 * (2 * (↑n + 1)) →
                          (∀ (x : X), yes x → |∑ i, p x i - D| ≤ η * D / 4) →
                            ∃ s,
                              ∀ (x : X),
                                have count :=
                                  RhoFloor.Track109.tickets fun i => accept x i (RhoFloor.Track109.samplePoly name s i);
                                (¬yes x → count = 0) ∧
                                  (yes x → 0 < count ∧ |↑count - D| ≤ η * D ∧ η ^ 2 * ↑count ≤ 8192 * (↑n + 1))
@RhoFloor.Track109.overlap : ∀ {X : Type} [inst : Fintype X] {p q : X → ℝ},
  RhoFloor.Track109.Law p → RhoFloor.Track109.Law q → 1 - RhoFloor.Track109.tv p q ≤ RhoFloor.Track109.fidelity p q
@RhoFloor.Track109.robust_separator : ∀ {I X : Type} [inst : Fintype I] [inst_1 : Fintype X] {p q : X → ℝ},
  RhoFloor.Track109.Law p →
    RhoFloor.Track109.Law q →
      ∀ (w : I → ℝ),
        RhoFloor.Track109.Law w →
          ∀ (u : I → X → ℝ),
            (∀ (i : I), RhoFloor.Track109.Law (u i)) →
              (∀ (x : X), q x = ∑ i, w i * u i x) →
                ∀ (h : I → ℕ),
                  (∀ (i : I), RhoFloor.Track109.fidelity p (u i) ≤ √(1 / 2 ^ h i)) →
                    1 - RhoFloor.Track109.tv p q ≤ RhoFloor.Track109.fidelity p q ∧
                      RhoFloor.Track109.fidelity p q ≤ ∑ i, √(w i) * √(1 / 2 ^ h i) ∧
                        ∑ i, √(w i) * √(1 / 2 ^ h i) ≤ √(∑ i, 1 / 2 ^ h i)
RhoFloor.Track109.split_constant : ∀ (A B : Bool → ℝ),
  (∀ (a b : Bool), 0 < A a * B b → a = b) →
    ∀ {a b c d : Bool}, 0 < A a * B b → 0 < A c * B d → (∀ (i : Bool), 0 ≤ A i) → (∀ (i : Bool), 0 ≤ B i) → a = c
@RhoFloor.Track109.mass_cap : ∀ {X : Type} {m h : ℕ},
  h ≤ m →
    ∀ (s : Finset X) (f : X → Fin (m - h) → Bool),
      Set.InjOn f ↑s → ∀ (w : X → ℝ), (∀ x ∈ s, w x ≤ 1 / 2 ^ m) → ∑ x ∈ s, w x ≤ 1 / 2 ^ h
@RhoFloor.Track109.exact_separator : ∀ {I : Type} [inst : Fintype I] {w : I → ℝ},
  RhoFloor.Track109.Law w →
    ∀ (h : I → ℕ),
      (∀ (i : I), w i ≤ 1 / 2 ^ h i) →
        (∑ i, w i * ↑(h i)) * Real.log 2 ≤ RhoFloor.Track109.entropy w ∧ 1 ≤ ∑ i, 1 / 2 ^ h i
RhoFloor.Track109.signed_cancellation : (∀ (a b c d : Bool),
    RhoFloor.Track109.delta a c * RhoFloor.Track109.delta b d =
      RhoFloor.Track109.delta a d * RhoFloor.Track109.delta b c + (↑b.toNat - ↑a.toNat) * (↑d.toNat - ↑c.toNat)) ∧
  1 / 2 ^ 2 + 1 / 2 ^ 2 = 1 / 2 ∧ 1 / 2 < 1
RhoFloor.Track109.sparse_boundary : ∀ (v inside edges : ℕ),
  3 * v = 2 * inside + edges → 4 * inside ≤ 5 * v → v ≤ 2 * edges
@RhoFloor.Track109.forest_charge : ∀ {N B moved splits bad : ℕ},
  N ≤ 4 * splits → moved ≤ 3 * bad → B * (N - 12 * bad) ≤ 4 * (B * (splits - moved))
@RhoFloor.Track109.forest_robust : ∀ {I : Type} [inst : Fintype I] {h : I → ℕ} (H U Z : ℕ),
  Fintype.card I ≤ 2 ^ (U + Z) →
    (∀ (i : I), H ≤ h i) → ∀ {ε : ℝ}, ε < 1 → 1 - ε ≤ √(∑ i, 1 / 2 ^ h i) → (1 - ε) ^ 2 * 2 ^ H ≤ 2 ^ (U + Z)
@RhoFloor.Track109.forest_floor : ∀ {N B U Z G c : ℝ},
  16 * U ≤ B * N → 16 * c ≤ N → B * (N / 4 - c) ≤ U + Z → 0 ≤ B → Z ≤ 8 * G → B * N ≤ 64 * G
RhoFloor.Track109.signed_witness : RhoFloor.Track109.volume 4 4 4 = 12 ∧
  ∀ (a b c d : Bool),
    RhoFloor.Track109.square RhoFloor.Track109.signedA RhoFloor.Track109.signedB RhoFloor.Track109.signedC
        RhoFloor.Track109.signedD a b c d =
      ↑(RhoFloor.Track109.target a b c d).toNat
RhoFloor.Track109.positive_witness : RhoFloor.Track109.volume 6 7 4 = 17 ∧
  (∀ (a b c d : Bool), RhoFloor.Track109.six a b c d = (RhoFloor.Track109.target a b c d).toNat) ∧
    ∀ (lo hi : ℕ) (x i j : Bool), RhoFloor.Track109.switch lo hi x i j = 0 ∨ RhoFloor.Track109.switch lo hi x i j = 1
RhoFloor.Track109.tensor_witness : ∀ (t : ℕ) (x : Fin t → Bool × Bool × Bool × Bool),
  RhoFloor.Track109.volume (4 * t) (4 * t) (4 * t) = 12 * t ∧
    RhoFloor.Track109.volume (6 * t) (7 * t) (4 * t) = 17 * t ∧
      ∏ i,
            RhoFloor.Track109.square RhoFloor.Track109.signedA RhoFloor.Track109.signedB RhoFloor.Track109.signedC
              RhoFloor.Track109.signedD (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2 =
          ∏ i, ↑(RhoFloor.Track109.target (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2).toNat ∧
        ∏ i, RhoFloor.Track109.six (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2 =
          ∏ i, (RhoFloor.Track109.target (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2).toNat
RhoFloor.Track109.support_of_cycle : ∀ (f : RhoFloor.Track109.Four),
  RhoFloor.Track109.PositiveCycle f → RhoFloor.Track109.HasCycle f
RhoFloor.Track109.cycle_rotation : ∀ (f : RhoFloor.Track109.Four),
  RhoFloor.Track109.HasCycle f → RhoFloor.Track109.HasCycle fun b c d a => f a b c d
RhoFloor.Track109.cycle_reversal : ∀ (f : RhoFloor.Track109.Four),
  RhoFloor.Track109.HasCycle f → RhoFloor.Track109.HasCycle fun d c b a => f a b c d
RhoFloor.Track109.all_orders : ∀ f ∈ RhoFloor.Track109.orders, ¬RhoFloor.Track109.PositiveCycle f
@RhoFloor.Track109.one_seed : ∀ {S X : Type} [inst : Fintype S] [inst_1 : Fintype X] {n : ℕ},
  Fintype.card X ≤ 2 ^ n →
    ∀ (q : S → ℝ),
      (∀ (s : S), 0 ≤ q s) →
        ∑ s, q s = 1 →
          ∀ (bad : X → S → Prop) [inst_2 : (x : X) → (s : S) → Decidable (bad x s)],
            (∀ (x : X), (∑ s, if bad x s then q s else 0) ≤ (1 / 2) ^ (2 * (n + 1))) → ∃ s, ∀ (x : X), ¬bad x s
@RhoFloor.Track109.linear_ambiguity : ∀ {X T : Type} [inst : Fintype X] [inst_1 : Fintype T] {n width : ℕ},
  Fintype.card X ≤ 2 ^ n →
    ∀ (yes : X → Prop) (p : X → T → ℝ) (q : (Fin width → Bool) → ℝ) (pick : X → (Fin width → Bool) → T → Bool),
      (∀ (s : Fin width → Bool), 0 ≤ q s) →
        ∑ s, q s = 1 →
          (∀ (x : X) (i : T), 0 ≤ p x i ∧ p x i ≤ 1) →
            (∀ (x : X), RhoFloor.Track109.Matches (2 * (n + 1)) (p x) q (pick x)) →
              (∀ (x : X), ¬yes x → ∀ (s : Fin width → Bool), RhoFloor.Track109.tickets (pick x s) = 0) →
                ∀ {η D : ℝ},
                  0 < η →
                    η ≤ 1 / 10 →
                      0 < D →
                        1024 * (2 * (↑n + 1)) ≤ η ^ 2 * D →
                          η ^ 2 * D ≤ 2048 * (2 * (↑n + 1)) →
                            (∀ (x : X), yes x → |∑ i, p x i - D| ≤ η * D / 4) →
                              ∃ s,
                                ∀ (x : X),
                                  (¬yes x → RhoFloor.Track109.tickets (pick x s) = 0) ∧
                                    (yes x →
                                      0 < RhoFloor.Track109.tickets (pick x s) ∧
                                        |↑(RhoFloor.Track109.tickets (pick x s)) - D| ≤ η * D ∧
                                          η ^ 2 * ↑(RhoFloor.Track109.tickets (pick x s)) ≤ 8192 * (↑n + 1))
RhoFloor.Track109.polynomial_seed : ∀ (n names denom : ℕ),
  2 * (n + 1) * max names denom + max names denom ^ 3 ≤ 3 * (n + names + denom + 1) ^ 3
RhoFloor.Track109.single_selection_example : ∀ (m : ℕ),
  have p := fun x => 1;
  have q := RhoFloor.Track109.mass p;
  RhoFloor.Track109.Matches (2 * m) p q id ∧ (RhoFloor.Track109.tickets fun x => true) = m
@RhoFloor.Track109.cut_product : ∀ {A B I J Ω K : Type} [Fintype A] [Fintype B] [inst : Fintype Ω] [inst_1 : Field K]
  (k : ℕ) (split : Ω ≃ (Fin k → Bool) × A × B) (M : Matrix I J K) (L : I → (Fin k → Bool) → A → K)
  (R : J → (Fin k → Bool) → B → K),
  (∀ (i : I) (j : J), M i j = ∑ x, L i (split x).1 (split x).2.1 * R j (split x).1 (split x).2.2) →
    RhoFloor.Track109.Factors K k M
RhoFloor.Track109.positive_completion : ∀ (n k : ℕ) (L R : (Fin k → Bool) → RhoFloor.Track109.Strings → ℝ),
  (∀ (z : Fin k → Bool) (x : RhoFloor.Track109.Strings), 0 ≤ L z x ∧ 0 ≤ R z x) →
    (∀ (x y : RhoFloor.Track109.Strings),
        List.length x = n → List.length y = n → RhoFloor.Track109.hits x y = 1 → ∑ z, L z x * R z y = 0) →
      (∀ (x y : RhoFloor.Track109.Strings),
          List.length x = n → List.length y = n → RhoFloor.Track109.hits x y = 0 → ∑ z, L z x * R z y = 1) →
        3 ^ n ≤ 2 ^ k * 2 ^ n
@RhoFloor.Track109.query_payment : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (weight : I → J → ℝ)
  (live : I → J → Finset I) (D : ℕ),
  (∀ (i : I) (j : J), 0 ≤ weight i j) →
    (∀ (i : I), ∑ j, weight i j = 1) →
      (∀ (i : I) (j : J), D ≤ (live i j).card) →
        ↑(Fintype.card I) * ↑D ≤ ∑ i, ∑ z, ∑ j, if z ∈ live i j then weight i j else 0
@RhoFloor.Track109.singleton_depth : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (weight : I → J → ℝ)
  (live : I → J → Finset I) {m q : ℕ},
  Fintype.card I = m →
    2 ≤ m →
      (∀ (i : I) (j : J), 0 ≤ weight i j) →
        (∀ (i : I), ∑ j, weight i j = 1) →
          (∀ (i : I) (j : J), m - q ≤ (live i j).card) →
            (∀ (i : I) (j : J), i ∉ live i j) →
              (∀ (i z : I),
                  i ≠ z →
                    ((∑ j, if z ∈ live i j then weight i j else 0) + ∑ j, if i ∈ live z j then weight z j else 0) ≤ 1) →
                (m + 2) / 2 ≤ q
@RhoFloor.Track109.positive_edge : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] (M : I → J → ℝ),
  RhoFloor.Track109.ComplexEdge M →
    (∀ (i : I) (j : J), 0 ≤ M i j) →
      ∃ u v a b, (∀ (i : I), 0 ≤ a i ∧ 0 ≤ b i) ∧ ∀ (i : I) (j : J), M i j = a i * M u j + b i * M v j
RhoFloor.Track109.tree_conversion : ∀ (n : ℕ) (X : Type) (T : X → ℝ),
  (∀ (x : X), 0 ≤ T x) → RhoFloor.Track109.Peel false n X T → RhoFloor.Track109.Peel true n X T
RhoFloor.Track109.average_step : ∀ (p : ℝ) (f : List Bool → ℝ) (n : ℕ),
  RhoFloor.Track109.average p f (n + 1) =
    (1 - p) * RhoFloor.Track109.average p (fun xs => f (false :: xs)) n +
      p * RhoFloor.Track109.average p (fun xs => f (true :: xs)) n
@RhoFloor.Track109.harris : ∀ {p : ℝ},
  0 ≤ p →
    p ≤ 1 →
      ∀ (n : ℕ) (f g : List Bool → ℝ),
        RhoFloor.Track109.increasing f →
          RhoFloor.Track109.increasing g →
            RhoFloor.Track109.average p f n * RhoFloor.Track109.average p g n ≤
              RhoFloor.Track109.average p (fun x => f x * g x) n
@RhoFloor.Track109.first_trigger_cell : ∀ {I : Type} [inst : Fintype I] (q : I → ℝ),
  (∀ (x : I), 0 ≤ q x) →
    ∀ (prior : I → Bool → Prop),
      (∀ (x : I), prior x false → prior x true) →
        ∀ {p : ℝ},
          0 ≤ p →
            p ≤ 1 →
              have s := fun x i => if prior x i then 0 else 1;
              ∑ x, q x * (p * s x true) ≤ p * ∑ x, q x * ((1 - p) * s x false + p * s x true)
@RhoFloor.Track109.negative_union : ∀ {I : Type} (Q : Finset I) {p sel : ℝ} (loss : I → ℝ),
  (∀ i ∈ Q, loss i ≤ p * sel) → 0 ≤ sel → 0 ≤ p → ∀ (s : ℕ), Q.card ≤ s → ∑ i ∈ Q, loss i ≤ ↑s * p * sel
@RhoFloor.Track109.deletion_coupling : ∀ {miss ε δ D s : ℝ},
  miss ≤ 2 * ε + 1 / (δ ^ 2 * D) + 2 * s * δ → 1 / (δ ^ 2 * D) + 2 * s * δ ≤ ε → miss ≤ 3 * ε
RhoFloor.Track109.coupling_little_o : ∀ (s d c ε : ℕ → ℝ),
  Filter.Tendsto (fun n => s n * d n / ε n) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n => c n / ε n) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => (c n + 2 * s n * d n) / ε n) Filter.atTop (nhds 0)
RhoFloor.Track109.group_removal : ∀ (miss : ℕ → ℝ) {ε : ℝ},
  miss 0 ≤ 3 * ε → (∀ (j : ℕ), miss (j + 1) / 4 ≤ miss j) → ∀ (b : ℕ), miss b ≤ 3 * ε * 4 ^ b
RhoFloor.Track109.group_survival : ∀ (hit : ℕ → ℝ),
  hit 0 = 1 → (∀ (j : ℕ), hit j / 2 ≤ hit (j + 1)) → ∀ (b : ℕ), (1 / 2) ^ (b + 1) ≤ hit (b + 1)
RhoFloor.Track109.vanishing_groups : Filter.Tendsto (fun j => 3 * (1 / 2) ^ (12 * j) * 4 ^ (3 * j)) Filter.atTop
  (nhds 0)
RhoFloor.Track109.matching_order : ∀ (n b : ℕ),
  b = n / 100 →
    200 ≤ n →
      ∀ (ε p D M s δ failure : ℝ) (hit : ℕ → ℝ),
        hit 0 = 1 →
          (∀ (j : ℕ), hit j / 2 ≤ hit (j + 1)) →
            hit (b + 1) - 1 / (δ ^ 2 * D) - (↑b + 1) * (s * p + s * D / (M - D)) ≤ 2 * failure →
              1 / (δ ^ 2 * D) + (↑b + 1) * (s * p + s * D / (M - D)) + 2 * ε < (1 / 2) ^ (b + 1) →
                ε < failure ∧ n ≤ 200 * b
RhoFloor.Track109.scaled_witness : ∀ (j : ℕ),
  0 < j →
    have ε := (1 / 2) ^ (12 * j);
    have b := 3 * j;
    b = 300 * j / 100 ∧ 3 * ε * 4 ^ b < 1 / 2 ∧ 4 * ε < (1 / 2) ^ (b + 1)
@RhoFloor.Track109.coarsen : ∀ {V : Type} [inst : DecidableEq V] {d : Finset V → ℕ} {s : Finset (Finset V)},
  RhoFloor.Track109.Fits d s →
    ∀ {p q : Finset V}, p ∈ s → q ∈ s → p ≠ q → d (p ∪ q) ≤ 3 → ∃ r, RhoFloor.Track109.Fits d r ∧ r.card < s.card
RhoFloor.Track109.pin_fourth : ∀ (t : ℕ), ¬RhoFloor.Track109.Pin t
@RhoFloor.Track109.leg_limit : ∀ {K : Type} [inst : Field K] [CharZero K] {U : Type} {s : Finset U} {d e : U → ℕ}
  {w : U → U → ℕ} {t : ℕ} {P : Prop},
  RhoFloor.Track109.LocalCuts K t P s d e w → ∀ {p : U}, p ∈ s → d p ≤ 3 → e p ≤ d p → e p ≤ 1 ∧ (e p ≠ 0 → e p < d p)
@RhoFloor.Track109.chain_count : ∀ {K : Type} [inst : Field K] [CharZero K] {U : Type} {s : Finset U} {d e : U → ℕ}
  {w : U → U → ℕ} {t : ℕ},
  RhoFloor.Track109.LocalCuts K t True s d e w →
    (∀ (p q : U), w p q = w q p) →
      (∀ (p : U), w p p = 0) →
        (∀ p ∈ s, e p + ∑ q ∈ s, w p q = 3) → (∀ p ∈ s, e p ≤ 1) → ∑ p ∈ s, e p = 4 * t → 4 * t ≤ 3 * (s.card - 4 * t)
@RhoFloor.Track109.reduce_diagram : ∀ {K : Type} [inst : Field K] [CharZero K] {t n m : ℕ} {P : Prop},
  0 < t →
    RhoFloor.Track109.Diagrams K t n m P →
      ∃ b, 12 * t + 5 * b ≤ RhoFloor.Track109.volume n m (4 * t) ∧ (P → 4 * t ≤ 6 * b)
@RhoFloor.Track109.volume_bounds : ∀ {K : Type} [inst : Field K] [CharZero K] {t n m : ℕ},
  0 < t → RhoFloor.Track109.Diagrams K t n m False → 12 * t ≤ RhoFloor.Track109.volume n m (4 * t)
@RhoFloor.Track109.positive_volume : ∀ {t n m : ℕ},
  0 < t →
    RhoFloor.Track109.Diagrams ℝ t n m True →
      RhoFloor.Track109.lower t ≤ RhoFloor.Track109.volume n m (4 * t) ∧
        23 * (12 * t) ≤ 18 * RhoFloor.Track109.volume n m (4 * t)
RhoFloor.Track109.residue_cases : ∀ (k : ℕ),
  RhoFloor.Track109.lower (3 * k) = 46 * k ∧
    RhoFloor.Track109.lower (3 * k + 1) = 46 * k + 17 ∧ RhoFloor.Track109.lower (3 * k + 2) = 46 * k + 34
RhoFloor.Track109.exact_gap : (∀ (n m : ℕ),
    RhoFloor.Track109.Diagrams ℂ 1 n m False → 12 ≤ RhoFloor.Track109.volume n m 4) ∧
  (∀ (n m : ℕ), RhoFloor.Track109.Diagrams ℝ 1 n m True → 17 ≤ RhoFloor.Track109.volume n m 4) ∧
    (∀ (n m : ℕ), RhoFloor.Track109.Diagrams ℝ 2 n m True → 34 ≤ RhoFloor.Track109.volume n m 8) ∧
      (RhoFloor.Track109.volume 4 4 4 = 12 ∧
          ∀ (a b c d : Bool),
            RhoFloor.Track109.square RhoFloor.Track109.signedA RhoFloor.Track109.signedB RhoFloor.Track109.signedC
                RhoFloor.Track109.signedD a b c d =
              ↑(RhoFloor.Track109.target a b c d).toNat) ∧
        RhoFloor.Track109.volume 6 7 4 = 17 ∧
          (∀ (a b c d : Bool), RhoFloor.Track109.six a b c d = (RhoFloor.Track109.target a b c d).toNat) ∧
            ∀ (lo hi : ℕ) (x i j : Bool),
              RhoFloor.Track109.switch lo hi x i j = 0 ∨ RhoFloor.Track109.switch lo hi x i j = 1
@RhoFloor.Track109.centroid : ∀ {B X : Type} [Fintype B] [Nonempty B] [inst : Fintype X] (dist : B → X → ℕ)
  (branch : B → B → Finset X) (adj : B → B → Prop),
  (∀ (a b : B), adj a b → ∀ x ∈ branch a b, dist b x + 1 = dist a x) →
    (∀ (a b : B), adj a b → ∀ x ∉ branch a b, dist b x ≤ dist a x + 1) →
      ∃ a, ∀ (b : B), adj a b → 2 * (branch a b).card ≤ Fintype.card X
@RhoFloor.Track109.balance : ∀ {B : Type} (s : Finset B) (w : B → ℕ) {N : ℕ},
  (∀ i ∈ s, 2 * w i ≤ N) → N ≤ 4 * ∑ i ∈ s, w i → ∃ t ⊆ s, N ≤ 4 * ∑ i ∈ t, w i ∧ 2 * ∑ i ∈ t, w i ≤ N
@RhoFloor.Track109.separator_wires : ∀ {B : Type} (bag : Finset B) (ports : B → ℕ) (w : ℕ),
  bag.card ≤ w + 1 → (∀ i ∈ bag, ports i ≤ 3) → ∑ i ∈ bag, ports i ≤ 3 * (w + 1)
RhoFloor.Track109.greedy_matching : ∀ (N edges picked : ℕ),
  N ≤ 64 * edges → edges ≤ 2 * 65 * 64 * picked → N ≤ 532480 * picked
RhoFloor.Track109.exponential_transfer : ∀ (w m r : ℕ), 3 ^ m ≤ r * 2 ^ m → r ≤ 2 ^ (3 * (w + 1)) → m ≤ 6 * (w + 1)
RhoFloor.Track109.two_witness_transfer : ∀ (w L r : ℕ), 2 ^ L < r ^ 4 → r ≤ 2 ^ (3 * (w + 1)) → L < 12 * (w + 1)
RhoFloor.Track109.log_width_barrier : ∀ (L w V C d : ℕ),
  L < 12 * (w + 1) → w + 1 ≤ C * Nat.log 2 (2 + V) → d * (12 * C) ≤ L → 2 ^ d < V + 2
RhoFloor.Track109.signed_stream : ∀ c ≤ 2,
  (RhoFloor.Track109.signedHits c = if c = 0 then 0 else 1) ∧ (c ≤ 1 → 1 - ↑c = if c = 0 then 1 else 0)
RhoFloor.Track109.two_unique : ∀ (a b : ℕ),
  a ≤ 1 → b ≤ 1 → RhoFloor.Track109.signedHits (a + b) = if a = 1 ∨ b = 1 then 1 else 0
RhoFloor.Track109.scan_lookup : ∀ (x : ℕ → Bool) (i n : ℕ), i < n → RhoFloor.Track109.scan x i n = x i
RhoFloor.Track109.streaming_bill : ∀ (n r : ℕ),
  1 ≤ n →
    r ≤ 1 + Nat.log 2 n →
      2 * (4 * r + 8) + 6 ≤ 30 * (1 + Nat.log 2 n) ∧ n * (4 * r + 8) + 4 * r ≤ 16 * n * (1 + Nat.log 2 n)
@RhoFloor.Track109.color_rectangles : ∀ {X Y : Type} (i : X → ℤ) (j : Y → ℤ) {K : ℕ} (color : ℤ → Fin K) (t : ℤ) (x : X)
  (y : Y),
  (∑ c, (if color (i x) = c then 1 else 0) * if color (-j y - t) = c then 1 else 0) =
    if color (i x) = color (-j y - t) then 1 else 0
RhoFloor.Track109.color_mass : ∀ (r T : ℕ),
  have K := 100000 * r;
  ∑ x, ∑ x, ∑ t ∈ Finset.range (T + 1), (100 / 101) ^ t ≤ 10100000 * ↑r ^ 2
@RhoFloor.Track109.color_rounding : ∀ {I : Type} [inst : Fintype I] [Nonempty I] (prod pay : I → ℝ),
  (∀ (i : I), prod i / 1.01 ^ 2 - 1 / (1000 * ↑(Fintype.card I)) ≤ pay i) →
    (∀ (i : I), pay i ≤ prod i + 101 / (100000 * ↑(Fintype.card I))) →
      (∑ i, prod i) / 1.01 ^ 2 - 1e-3 ≤ ∑ i, pay i ∧ ∑ i, pay i ≤ ∑ i, prod i + 101e-5
@RhoFloor.Track109.density_slice : ∀ {h L s : ℝ}, 0 < h → 12 * s * h ≤ 2 * L → L ≤ h * h / 4 → s ≤ h / 10
@RhoFloor.Track109.aggregate_error : ∀ {r loss budget : ℝ},
  r ^ 4 ≤ budget → (10100000 * loss) ^ 2 * budget ≤ 1e-3 ^ 2 → 10100000 * r ^ 2 * loss ≤ 1e-3
@RhoFloor.Track109.retain_term : ∀ {I : Type} [inst : Fintype I] (A B : Finset I) (a b : I → ℝ) (c : I → I → ℝ),
  (∀ (i : I), 0 ≤ a i) →
    (∀ (i : I), 0 ≤ b i) →
      (∀ (i j : I), 0 ≤ c i j) →
        (∀ i ∉ A, a i = 0) →
          (∀ j ∉ B, b j = 0) →
            (∀ (i j : I), j ∉ B → c i j = a i) →
              (∀ (i j : I), i ∉ A → c i j = b j) →
                10 * A.card ≤ Fintype.card I →
                  10 * B.card ≤ Fintype.card I → 0.9 * ↑(Fintype.card I) * (∑ i, a i + ∑ j, b j) ≤ ∑ i, ∑ j, c i j
@RhoFloor.Track109.junta_contradiction : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [Nonempty I]
  (a b : J → I → ℝ) (c : J → I → I → ℝ),
  (∀ (k : J), 0.9 * ↑(Fintype.card I) * (∑ i, a k i + ∑ j, b k j) ≤ ∑ i, ∑ j, c k i j) →
    (∀ (i : I), 0.96 ≤ ∑ k, a k i) → (∀ (i : I), 0.96 ≤ ∑ k, b k i) → (∀ (i j : I), ∑ k, c k i j ≤ 1.02) → False
@RhoFloor.Track109.normalization_gap : ∀ {p single double : ℝ},
  p / 1.01 ^ 2 - 1e-3 - 1e-3 ≤ 1.001 * single → 0.999 * double ≤ 1.00101 → 1.8 * single ≤ double → p ≤ 0.6
@RhoFloor.Track109.completion_rank : ∀ {r L d : ℕ} {p s t : ℝ},
  1 ≤ p →
    (10100000 * (2 ^ (d + 1) / 2 ^ L)) ^ 2 * 2 ^ L ≤ 1e-3 ^ 2 →
      (10100000 * ↑r ^ 2 * (2 ^ (d + 1) / 2 ^ L) ≤ 1e-3 →
          p / 1.01 ^ 2 - 1e-3 - 1e-3 ≤ 1.001 * s ∧ 0.999 * t ≤ 1.00101 ∧ 1.8 * s ≤ t) →
        2 ^ L < r ^ 4
```
