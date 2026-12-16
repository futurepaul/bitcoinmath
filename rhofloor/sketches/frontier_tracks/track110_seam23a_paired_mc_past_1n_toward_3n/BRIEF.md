# Track 110 · Seam 23A

`RhoFloor.Track110.track110_master_capstone` pairs 200 public theorems in
33 supporting modules with their direct proof constants. The four
counting clocks use products per original program. The hierarchy
transfer uses one padded word and the strict bound
`0 ≤ c < 2106926607 / 2106480000`.

The [proof guide](PROOF_DRAFT.md) records the mathematical interfaces and
the referee corrections. The [reproduction record](TRACK110_LEAN_STATUS.md)
contains both audit modes and two identical verifier transcripts.

The audit prints at width 120 and compares the full record below, a second
rendering with explicit arguments and the kernel expression for every type.
Source scanning checks the syntax used by this track and the mutations in
its test suite. It is a bounded analysis of trusted code. Kernel dependencies
and the hashed file inventory provide independent checks.

### Verbatim stdout

```text
@RhoFloor.Track110.symbolic_count : ∀ {s r : ℕ} {K : Type} [Fintype K] (E : Fin s → RhoFloor.Track105.Cube s)
  (c d α : RhoFloor.Track105.Cube s) (P : Finset (RhoFloor.Track105.Cube s)) (f : RhoFloor.Track105.Cube s → ℕ)
  (coords : RhoFloor.Track105.Cube s ≃ (Fin r → RhoFloor.Track105.Bit) × K),
  (∀ x ∈ P, ∃ A, RhoFloor.Track110.passes E c d α x A) →
    RhoFloor.Track110.MaskTree (fun x => {i | (c + d + RhoFloor.Track110.pushRow E x) i = 0}.card) f
        (fun x => {i | (c + d + RhoFloor.Track110.pushRow E x) i = 0 ∧ x i = 0}.card)
        (fun x => {A | RhoFloor.Track110.passes E c d α x A}.card) s (2 ^ s) 0 0 0 P →
      (∀ x ∈ P, {i | (coords x).1 i = 0}.card ≤ {i | (c + d + RhoFloor.Track110.pushRow E x) i = 0}.card) →
        ↑P.card ≤ 2 ^ (↑s - 973 * ↑r / 10000)
RhoFloor.Track110.formal_example : RhoFloor.Track110.MaskTree (fun x => 1) (fun x => 1) (fun x => 1) (fun x => 2) 2 4 0
  0 0 ({false} ∪ {true})
RhoFloor.Track110.rank_example : ∃ K W,
  RhoFloor.Track110.Revealed K W 0 1 1 ∧ Module.finrank RhoFloor.Track105.Bit ↥W = 1
RhoFloor.Track110.exposure_example : ∃ x, RhoFloor.Track110.Exposure 2 x ∧ 0 < x ∧ x ≤ 1
RhoFloor.Track110.low_example : 2 ^ 3 + 2 ^ 3 = 2 ^ 4 ∧ 2 ^ 3 + 2 ^ 3 < 2 ^ 5
@RhoFloor.Track110.count_pairs : ∀ {I : Type} [inst : Fintype I] (w : I → ℕ) (cap : ℕ),
  (∀ (i : I), w i ≤ cap) → {z | ↑z.2 < w z.1}.card = ∑ i, w i
RhoFloor.Track110.fixed_gap_example : 0 < 1 / 2 ∧
  1 / 2 < 1 ∧ ∀ (c : ℝ), 0 < c → ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ k, 1 ≤ (1 - ε) * max 1 (↑k / c)
RhoFloor.Track110.bit_cancel : ∀ (b : RhoFloor.Track105.Bit), b + b = 0
RhoFloor.Track110.bit_square : ∀ (b : RhoFloor.Track105.Bit), b * b = b
@RhoFloor.Track110.sum_bits : ∀ {K : Type} [inst : AddCommMonoid K] (f : RhoFloor.Track105.Bit → K),
  ∑ x, f x = f 0 + f 1
RhoFloor.Track110.cross_term : ∀ (u v w : RhoFloor.Track105.Bit),
  ∑ x, ∑ y, RhoFloor.Track105.signBit (x * y + x * u + y * v + w) = 2 * RhoFloor.Track105.signBit (w + u * v)
RhoFloor.Track110.benchmark_powers : (RhoFloor.Track110.ratioTest 4 1017).2 < (RhoFloor.Track110.ratioTest 4 1017).1 ∧
  (RhoFloor.Track110.ratioTest 4 1018).1 < (RhoFloor.Track110.ratioTest 4 1018).2 ∧
    (RhoFloor.Track110.ratioTest 2 2270).2 < (RhoFloor.Track110.ratioTest 2 2270).1 ∧
      (RhoFloor.Track110.ratioTest 2 2271).1 < (RhoFloor.Track110.ratioTest 2 2271).2
RhoFloor.Track110.clear_divergence : ∀ (d j : ℕ),
  1 < d →
    j < 10000 →
      RhoFloor.Track110.divergence (↑d) (↑j / 10000) ^ 10000 =
        ↑(RhoFloor.Track110.ratioTest d j).1 / ↑(RhoFloor.Track110.ratioTest d j).2
RhoFloor.Track110.bracket_root : ∀ (d j k : ℕ),
  1 < d →
    0 < j →
      j < k →
        k < 10000 →
          (RhoFloor.Track110.ratioTest d j).2 < (RhoFloor.Track110.ratioTest d j).1 →
            (RhoFloor.Track110.ratioTest d k).1 < (RhoFloor.Track110.ratioTest d k).2 →
              ∃ q, ↑j / 10000 < q ∧ q < ↑k / 10000 ∧ RhoFloor.Track110.divergence (↑d) q = 1
RhoFloor.Track110.optimal_brackets : (∃ q, 1017 / 10000 < q ∧ q < 1018 / 10000 ∧ RhoFloor.Track110.divergence 4 q = 1) ∧
  ∃ q, 2270 / 10000 < q ∧ q < 2271 / 10000 ∧ RhoFloor.Track110.divergence 2 q = 1
RhoFloor.Track110.optimal_holder : ∀ (d q : ℝ),
  1 < d →
    0 < q →
      q < 1 / d →
        RhoFloor.Track110.divergence d q = 1 →
          have r := q * (d - 1) / (1 - q);
          0 < r ∧ r < 1 ∧ (r / 2) ^ q = (r + d - 1) / d ∧ ∀ (t : ℝ), 0 < t → (t / 2) ^ q ≤ (t + d - 1) / d
RhoFloor.Track110.rounding : RhoFloor.Track110.bracket 67245052 1145 ∧ RhoFloor.Track110.bracket 74820215 837
RhoFloor.Track110.powers : have q := 100000000;
(67245052 * (q + 67245052)) ^ 2000 < 2 ^ 339 * q ^ 4000 ∧
  (74820215 * (q ^ 2 + 74820215 * 67245052)) ^ 2000 < 2 ^ 339 * q ^ 6000 ∧
    3 ^ 855 < 2 ^ 1356 ∧
      (61796628 - 1) ^ 625 * 2 ^ 434 < q ^ 625 ∧ q ^ 625 ≤ 61796628 ^ 625 * 2 ^ 434 ∧ 61796628 * (q + 61796628) < q ^ 2
RhoFloor.Track110.forced_move : ∀ (k m f k' m' f' : ℝ),
  k' ≤ k → m' ≤ m → m' + f' ≤ m + f → RhoFloor.Track110.price k' m' f' ≤ RhoFloor.Track110.price k m f
RhoFloor.Track110.split_prices : ∀ (k m f : ℝ),
  RhoFloor.Track110.price k m f - RhoFloor.Track110.price (k - 3) (m - 1) f = (2 * 837 + 1145 + 339) / 2000 ∧
    RhoFloor.Track110.price k m f - RhoFloor.Track110.price (k - 1) (m - 1) (f + 1) = (837 + 339) / 2000 ∧
      RhoFloor.Track110.price k m f - RhoFloor.Track110.price (k - 2) (m - 1) (f + 1) = (2 * 837 + 339) / 2000
RhoFloor.Track110.support_choice : ∀ (k m f t d : ℕ), d ≤ 2 * m → t ≤ d → min k (min t (d - t + 2 * f)) ≤ min k (m + f)
RhoFloor.Track110.interpolate : ∀ (k m f K : ℝ),
  K ≤ min k (m + f) → (1145 * K + 339 * m) / 2000 ≤ RhoFloor.Track110.price k m f
RhoFloor.Track110.unary_convex : ∀ (k m L : ℝ), 0 ≤ m → 2 ^ L = 3 → min k (m * L / 4) ≤ (1145 * k + 339 * m) / 2000
RhoFloor.Track110.dual_line : ∀ (s D r : ℝ),
  RhoFloor.Track110.price (3 * s - D) s 0 = (3158 * s - 837 * D) / 2000 ∧
    RhoFloor.Track110.price (2 * s - r) s 0 = (2321 * s - 837 * r) / 2000
RhoFloor.Track110.dispatch : ∀ (s r : ℝ),
  min r ((2321 * s - 837 * r) / 2000) ≤ 2321 * s / 2837 ∧ 2321 / 2837 < 2287 / 2766 ∧ 2287 / 2766 < 643 / 762
RhoFloor.Track110.crossing : ∀ c < 2837 / 2321,
  ∃ ε, 0 < ε ∧ ∀ (n s r : ℝ), s ≤ c * n → min r ((2321 * s - 837 * r) / 2000) ≤ (1 - ε) * n
RhoFloor.Track110.tight_dispatch : ∀ (j : ℕ) (pos : 0 < j),
  let r := 2321 * j;
  have s := 2837 * j;
  have hr := ⋯;
  (∀ (x : RhoFloor.Track105.Cube r),
      ∀ i < s,
        RhoFloor.Track110.chain hr x (i + 1) =
          (RhoFloor.Track110.chain hr x i + x (RhoFloor.Track110.cycleRow hr i)) *
            x (RhoFloor.Track110.cycleRow hr (i + 1))) ∧
    (Function.Injective fun x i => x (RhoFloor.Track110.cycleRow hr ↑i)) ∧
      Fintype.card (RhoFloor.Track105.Cube r) = 2 ^ r ∧
        2837 * r = 2321 * s ∧ RhoFloor.Track110.price (2 * ↑s - ↑r) (↑s) 0 = ↑r
@RhoFloor.Track110.coding : ∀ {n : ℕ} (V : Finset (Fin n)) (S : Finset (Fin n → Bool)) (π : Equiv.Perm (Fin n))
  (F : (Fin n → Bool) → Fin n → Prop),
  RhoFloor.Track110.distinguishes V S →
    (∀ x ∈ S, ∀ i ∈ V, F x i → ∀ y ∈ S, (∀ j ∈ V, π j < π i → x j = y j) → x i = y i) →
      ∑ x ∈ S, 2 ^ {i ∈ V | F x i}.card ≤ 2 ^ V.card
@RhoFloor.Track110.last_count : ∀ {n : ℕ} (A : Finset (Fin n)),
  ∀ i ∈ A, Fintype.card (Equiv.Perm (Fin n)) ≤ A.card * {π | RhoFloor.Track110.lastAt π A i}.card
@RhoFloor.Track110.coding_mean : ∀ {X Y : Type} [inst : Fintype Y] [Nonempty Y] (S : Finset X) (u : X → Y → ℝ)
  (b N : ℝ),
  (∀ x ∈ S, b * ↑(Fintype.card Y) ≤ ∑ y, u x y) → (∀ (y : Y), ∑ x ∈ S, 2 ^ u x y ≤ 2 ^ N) → ↑S.card ≤ 2 ^ (N - b)
@RhoFloor.Track110.separate_bill : ∀ {I : Type} [inst : Fintype I] [Nonempty I] (w : I → ℕ),
  (∀ (i : I), 1 ≤ w i) → ∑ i, (w i - 1) + (Fintype.card I - 1) = ∑ i, w i - 1
@RhoFloor.Track110.grouped_bill : ∀ {I : Type} [inst : Fintype I] (w : I → ℕ) (g b : ℕ),
  (∀ (i : I), 2 ≤ w i) →
    0 < g →
      g + b ≤ Fintype.card I → ∑ i, (w i - 2) + (Fintype.card I - g - b) + g + (g - 1) = ∑ i, (w i - 1) + g - b - 1
RhoFloor.Track110.selector : ∀ (x u v : RhoFloor.Track105.Bit), u + x * (u + v) = if x = 0 then u else v
@RhoFloor.Track110.avoid_mass : ∀ {V : Type} [inst : Fintype V] (p : ℚ) (C : Finset V),
  (∑ x, if ∀ i ∈ C, x i = false then RhoFloor.Track110.draw p x else 0) = p ^ C.card
@RhoFloor.Track110.hitting_set : ∀ {V I : Type} [inst : Fintype V] [inst_1 : Fintype I] (C : I → Finset V) (k : ℕ),
  (∀ (i : I), (C i).card = k) →
    0 < k →
      ∀ (p : ℚ),
        0 ≤ p →
          p ≤ 1 → ∃ H, (∀ (i : I), ∃ v ∈ H, v ∈ C i) ∧ ↑H.card ≤ (1 - p) * ↑(Fintype.card V) + ↑(Fintype.card I) * p ^ k
RhoFloor.Track110.product_test : ∀ (z a b : RhoFloor.Track105.Bit), 1 + z + a * b = 1 ↔ z = a * b
RhoFloor.Track110.xor_bill : ∀ (r t : ℕ),
  0 < r + t → t + (r + t - 1) = 2 * t + r - 1 ∧ (t = 0 → t + (r + t - 1) = r - 1)
RhoFloor.Track110.tseitin : ∀ (a b z : Bool), ((!z || a) && (!z || b) && (!a || !b || z)) = true ↔ z = (a && b)
RhoFloor.Track110.lift_pair : ∀ (a t : RhoFloor.Track105.Bit), t * a + (t + 1) * a = a
RhoFloor.Track110.full_adder : ∀ (a b c : RhoFloor.Track105.Bit),
  ZMod.val a + ZMod.val b + ZMod.val c = ZMod.val (a + b + c) + 2 * ZMod.val (c + (a + c) * (b + c)) ∧
    ZMod.val a + ZMod.val b = ZMod.val (a + b) + 2 * ZMod.val (a * b)
RhoFloor.Track110.column_bill : ∀ (v d : ℕ → ℕ) (m L : ℕ),
  v 0 = m →
    (∀ (i : ℕ), d i ≤ 1) →
      (∀ (i : ℕ), v (i + 1) = (v i + d i) / 2) → m + ∑ i ∈ Finset.range L, v (i + 1) + v L ≤ 2 * m + L
RhoFloor.Track110.threshold : ∀ (m L h a : ℕ),
  m < 2 ^ L → h ≤ m → a ≤ m → (h ≤ a ↔ 2 ^ L ≤ a + (2 ^ L - h)) ∧ a + (2 ^ L - h) < 2 ^ (L + 1)
RhoFloor.Track110.conditional_clock : ∀ (β ε a c : ℝ),
  0 < c → ε < 1 → (β + (1 - ε) * max 1 (a / c) < 1 ↔ β < ε ∧ a * (1 - ε) / (1 - β) < c)
@RhoFloor.Track110.output_count : ∀ {n : ℕ} (read : RhoFloor.Track105.Cube n → RhoFloor.Track105.Bit),
  2 * ↑{x | read x ≠ 0}.card = 2 ^ n - ∑ x, RhoFloor.Track105.signBit (read x)
@RhoFloor.Track110.choose_raw : ∀ {X : Type} (P : Finset X) (s r : ℕ),
  ↑P.card ≤ 2 ^ (↑s - 973 * ↑r / 10000) → min (2 ^ (2 * r)) ↑P.card ≤ 2 ^ (20000 * ↑s / 20973)
@RhoFloor.Track110.paired_work : ∀ {X : Type} (s : ℕ) (S : Finset X) (u C : X → ℝ) (p : Finset (List Bool)),
  InformationTheory.IsPrefixFree ↑p →
    ∀ (q b : List Bool → ℕ),
      (∀ x ∈ p, q x = x.length + b x) →
        ∑ x ∈ S, 2 ^ (u x - ↑s) * 2 ^ (RhoFloor.Track110.lam * C x - RhoFloor.Track110.delta * u x) ≤ 1 →
          ∀ (T : ℕ),
            T = ⌈97300000 * ↑s / 2106926607⌉₊ →
              (∀ x ∈ p, 3 * x.length + b x < T) →
                ∑ x ∈ S with ↑T ≤ C x, 2 ^ (1139 * u x / 1250) +
                    (∑ x ∈ p, 2 ^ (q x + x.length)) * 2 ^ (20000 * ↑s / 20973) ≤
                  3 * 2 ^ (2106480000 * ↑s / 2106926607)
RhoFloor.Track110.formal_instance : ∀ (E : Fin 2 → RhoFloor.Track105.Cube 2) (α : RhoFloor.Track105.Cube 2),
  have P := {0};
  RhoFloor.Track110.MaskTree (fun x => {i | RhoFloor.Track110.pushRow E x i = 0}.card) (fun x => 2)
      (fun x => {i | RhoFloor.Track110.pushRow E x i = 0 ∧ x i = 0}.card)
      (fun x => {A | RhoFloor.Track110.passes E 0 0 α x A}.card) 2 4 0 0 0 P ∧
    ∀ (A : RhoFloor.Track105.Cube 2), RhoFloor.Track110.passes E 0 0 α 0 A
@RhoFloor.Track110.impossible_mixed : ∀ {A : Type} (b u v : ℚ) (aux : A → ℚ) (minimized : Bool → Bool → ℚ),
  (∀ (i j : Bool),
      IsLeast (Set.range fun a => ((b + if i = true then u else 0) + if j = true then v else 0) + aux a)
        (minimized i j)) →
    minimized false false + minimized true true = minimized true false + minimized false true
@RhoFloor.Track110.minimum_order : ∀ {A : Type} (b u v : ℚ) (aux : A → ℚ),
  (¬∀ (i j : Bool),
        IsLeast (Set.range fun a => ((b + if i = true then u else 0) + if j = true then v else 0) + aux a)
          (if (i && j) = true then 1 else 0)) ∧
    ∀ (i j k : RhoFloor.Track105.Bit),
      IsLeast (Set.range (RhoFloor.Track110.penalty i j k)) (RhoFloor.Track110.value (i * j * k))
@RhoFloor.Track110.sat_minimum : ∀ {I : Type} [inst : Fintype I] [Nonempty I] (V : I → ℕ),
  IsLeast (Set.range fun x => RhoFloor.Track110.linearScore (fun i => ↑(V i) - 1) x / ↑(Fintype.card I))
    (-↑{i | V i = 0}.card / ↑(Fintype.card I))
@RhoFloor.Track110.pp_branches : ∀ {I : Type} [inst : Fintype I] (w : I → ℕ) (cap k : ℕ),
  (∀ (i : I), w i ≤ cap) →
    k ≤ Fintype.card I * cap →
      (k < ∑ i, w i ↔ 2 * (Fintype.card I * cap) < 2 * ({z | ↑z.2 < w z.1}.card + (Fintype.card I * cap - k)))
@RhoFloor.Track110.piece_bound : ∀ {n B k : ℕ} {J : Type} (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
  (T : Finset J),
  T.card ≤ n →
    ∀ (S : Finset (RhoFloor.Track110.Table n)),
      RhoFloor.Track110.isolated C p Finset.univ T S →
        (∀ (x : RhoFloor.Track110.Table n), (∀ c ∈ T, ∃ i ∈ C c, x i = p c i) → x ∈ S) →
          ∀ (block : Fin n → Fin B),
            (∀ (b : Fin B), {i | block i = b}.card = k) →
              (∀ x ∈ S, ∀ y ∈ S, ∀ (b : Fin B), Even {i ∈ RhoFloor.Track110.changes x y | block i = b}.card) →
                S.card ≤ 2 ^ (k / 2 * B)
RhoFloor.Track110.disjoint_pairing : ∀ (k : ℕ),
  2 ≤ k →
    2 * (k / 2) + k % 2 = k ∧
      k / 2 + k % 2 = (k + 1) / 2 ∧
        (∀ (a b : RhoFloor.Track105.Cube (k / 2)) (c : RhoFloor.Track105.Cube (k % 2)),
            ∑ i, a i + ∑ i, b i + ∑ i, c i = 0 ↔
              ∃! label,
                ∑ i, label.1 i + ∑ i, label.2 i = 0 ∧ (∀ (i : Fin (k / 2)), a i + b i = label.1 i) ∧ c = label.2) ∧
          0 < (k + 1) / 2
@RhoFloor.Track110.density_one_cover : ∀ {n B k : ℕ} {P : Type} [inst : Fintype P]
  (S : P → Finset (RhoFloor.Track110.Table n)) (block : Fin n → Fin B),
  2 ≤ k →
    (∀ (b : Fin B), {i | block i = b}.card = k) →
      (∀ (i : P),
          ∃ T C p,
            RhoFloor.Track110.isolated C p Finset.univ T (S i) ∧
              (∀ (x : RhoFloor.Track110.Table n), (∀ c ∈ T, ∃ j ∈ C c, x j = p c j) → x ∈ S i) ∧
                ∀ x ∈ S i, ∀ y ∈ S i, ∀ (b : Fin B), Even {j ∈ RhoFloor.Track110.changes x y | block j = b}.card) →
        2 ^ ((k - 1) * B) ≤ (Finset.univ.biUnion S).card → 2 ^ (((k + 1) / 2 - 1) * B) ≤ Fintype.card P
@RhoFloor.Track110.empty_system : ∀ {X : Type} [inst : Fintype X] (Z A B : Fin 0 → X → RhoFloor.Track105.Bit),
  {x | ∀ (i : Fin 0), Z i x = A i x * B i x}.card = Fintype.card X
RhoFloor.Track110.cyclic_split : ∀ (z a b : RhoFloor.Track105.Bit),
  (z = a * b ↔ a = 0 ∧ z = 0 ∨ a = 1 ∧ z = b) ∧ {p | p.2.1 = a ∧ p.1 = a * p.2.2}.card = 2
RhoFloor.Track110.plane_exclusion : ∀ (a b u v : RhoFloor.Track105.Bit), (a, b) ≠ (u, v) ↔ (a + u + 1) * (b + v + 1) = 0
RhoFloor.Track110.forbidden_walsh : ∀ (a b : RhoFloor.Track105.Bit),
  3 + RhoFloor.Track105.signBit a + RhoFloor.Track105.signBit b - RhoFloor.Track105.signBit (a + b) =
    if a * b = 0 then 4 else 0
@RhoFloor.Track110.empty_rank : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  (A : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube (3 * 0)), Module.finrank RhoFloor.Track105.Bit ↥A.range = 0
@RhoFloor.Track110.split_drop : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track105.Bit V]
  [FiniteDimensional RhoFloor.Track105.Bit V] (pin : V →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube 2),
  Function.Surjective ⇑pin →
    ∀ {Y : Type} [inst_3 : AddCommGroup Y] [inst_4 : _root_.Module RhoFloor.Track105.Bit Y]
      (project : ↥pin.ker →ₗ[RhoFloor.Track105.Bit] Y),
      Module.finrank RhoFloor.Track105.Bit ↥project.range + 2 ≤ Module.finrank RhoFloor.Track105.Bit V
RhoFloor.Track110.cyclic_terminal : ∀ (t d : ℝ),
  0 ≤ d →
    min (434 * d / 625) (2 * t - d) ≤ (11 * d + 28 * t) / 50 ∧
      25 * (72 * t / 61) / 36 = (11 * (72 * t / 61) + 28 * t) / 50 ∧
        2 * t - 72 * t / 61 = (11 * (72 * t / 61) + 28 * t) / 50
RhoFloor.Track110.cyclic_clock : ∀ (u D : ℝ),
  0 < u →
    (399 * u ≤ 250 * D → (3158 * u - 837 * D) / 2000 ≤ 911074 * u / 1000000 ∧ 911074 * u / 1000000 < 1139 * u / 1250) ∧
      (250 * D ≤ 399 * u → (11 * D + 28 * u) / 50 ≤ 91112 * u / 100000 ∧ 91112 * u / 100000 < 1139 * u / 1250)
RhoFloor.Track110.binary_prefix : ∀ (paths : Finset (List Bool)),
  InformationTheory.IsPrefixFree ↑paths → ∑ p ∈ paths, (1 / 2) ^ p.length ≤ 1
RhoFloor.Track110.cyclic_tree : ∀ (paths : Finset (List Bool)),
  InformationTheory.IsPrefixFree ↑paths →
    ∀ (u D : ℝ),
      250 * D ≤ 399 * u →
        (∀ p ∈ paths, 2 * ↑p.length ≤ D) →
          ∑ p ∈ paths, 2 ^ ((11 * (D - 2 * ↑p.length) + 28 * (u - ↑p.length)) / 50) ≤ 2 ^ (1139 * u / 1250)
@RhoFloor.Track110.triple_test : ∀ {n : ℕ} (F : Finset (Finset (Fin n))),
  (∀ C ∈ F, C.card = 3) →
    ∀ (C : Finset (Fin n)), C.card = 3 → ((RhoFloor.Track110.positiveCNF F fun i => decide (i ∉ C)) ↔ C ∉ F)
RhoFloor.Track110.description_bits : ∀ (n s : ℕ),
  2 * ∑ i ∈ Finset.range s, (n + i + 1) + n + s + 1 = s ^ 2 + 2 * s * n + 2 * s + n + 1
RhoFloor.Track110.description_count : ∀ (n s extra : ℕ) {D : Type} [inst : Fintype D],
  Fintype.card D ≤ 2 ^ (s ^ 2 + 2 * s * n + 2 * s + n + 1 + extra) →
    ∀ (eval : D → (Fin n → Bool) → Prop),
      (∀ (F : Finset (Finset (Fin n))), (∀ C ∈ F, C.card = 3) → ∃ d, eval d = RhoFloor.Track110.positiveCNF F) →
        n.choose 3 ≤ s ^ 2 + 2 * s * n + 2 * s + n + 1 + extra
RhoFloor.Track110.cubic_obstruction : ∀ (n s : ℕ),
  2 ≤ n → n.choose 3 ≤ s ^ 2 + 2 * s * n + 2 * s + n + 1 → ↑n * √↑n / √6 - ↑n - 1 ≤ ↑s
@RhoFloor.Track110.high_work : ∀ {X : Type} (S : Finset X) (u C : X → ℝ) (i T : ℝ),
  ∑ x ∈ S, 2 ^ (u x - i) * 2 ^ (RhoFloor.Track110.lam * C x - RhoFloor.Track110.delta * u x) ≤ 1 →
    ∑ x ∈ S with T ≤ C x, 2 ^ (1139 * u x / 1250) ≤ 2 ^ (i - RhoFloor.Track110.lam * T)
@RhoFloor.Track110.traversal : ∀ {X : Type} (S : Finset X) (u C : X → ℝ) (i s T : ℝ),
  i ≤ s →
    (∀ x ∈ S, 0 ≤ u x) →
      ∑ x ∈ S, 2 ^ (u x - i) * 2 ^ (RhoFloor.Track110.lam * C x - RhoFloor.Track110.delta * u x) ≤ 1 →
        ↑{x ∈ S | T ≤ C x + 6 * (s - i)}.card ≤
            2 ^ (i - RhoFloor.Track110.lam * T + 6 * RhoFloor.Track110.lam * (s - i)) ∧
          2 ^ (i - RhoFloor.Track110.lam * T + 6 * RhoFloor.Track110.lam * (s - i)) ≤
            2 ^ (s - RhoFloor.Track110.lam * T)
RhoFloor.Track110.low_charge : ∀ (P : Finset (List Bool)),
  InformationTheory.IsPrefixFree ↑P →
    ∀ (b q : List Bool → ℕ) (T : ℕ),
      (∀ p ∈ P, q p = p.length + b p) →
        (∀ p ∈ P, 3 * p.length + b p < T) →
          ∑ p ∈ P, 2 ^ (q p + p.length) = ∑ p ∈ P, (1 / 2) ^ p.length * 2 ^ (3 * p.length + b p) ∧
            ∑ p ∈ P, 2 ^ (q p + p.length) ≤ 2 ^ T
@RhoFloor.Track110.shared_substitution : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] {q : ℕ} (K : V →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube q)
  (z z' : V) (w : RhoFloor.Track105.Cube q),
  K (z + z') = w →
    ∃! y, K z = y ∧ ∀ (h : Module.Dual RhoFloor.Track105.Bit (RhoFloor.Track105.Cube q)), h (K z') = h (y + w)
@RhoFloor.Track110.low_characters : ∀ {q f : ℕ}
  [inst : Fintype (Module.Dual RhoFloor.Track105.Bit (RhoFloor.Track105.Cube q × RhoFloor.Track105.Cube f))]
  (A B : RhoFloor.Track105.Cube q → RhoFloor.Track105.Cube q × RhoFloor.Track105.Cube f)
  (cost : RhoFloor.Track105.Cube q → ℤ),
  ∑ φ, ∑ y, cost y * (RhoFloor.Track105.signBit (φ (A y)) * RhoFloor.Track105.signBit (φ (B y))) =
    (∑ y, if A y = B y then cost y else 0) * 2 ^ (q + f)
RhoFloor.Track110.pair_crossing : ∀ (s : ℝ),
  0 ≤ s →
    have t := 97300000 * s / 2106926607;
    have T := ⌈t⌉₊;
    s - RhoFloor.Track110.lam * t = 2106480000 * s / 2106926607 ∧
      20000 * s / 20973 + t = 2106480000 * s / 2106926607 ∧
        s - RhoFloor.Track110.lam * ↑T ≤ 2106480000 * s / 2106926607 ∧
          20000 * s / 20973 + ↑T < 2106480000 * s / 2106926607 + 1
RhoFloor.Track110.boost : 111 < (1 - 2106480000 / 2106926607) / (1 - 524287 / 524288) ∧
  2106926607 / 2106480000 < 101 / 100
@RhoFloor.Track110.ranks : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track105.Bit V]
  [FiniteDimensional RhoFloor.Track105.Bit V] {K W : Submodule RhoFloor.Track105.Bit V} {f b u : ℕ},
  RhoFloor.Track110.Revealed K W f b u →
    K ≤ W ∧ Module.finrank RhoFloor.Track105.Bit ↥K = f + b ∧ Module.finrank RhoFloor.Track105.Bit ↥W = f + u
@RhoFloor.Track110.dependent_limit : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] [FiniteDimensional RhoFloor.Track105.Bit V]
  {K W : Submodule RhoFloor.Track105.Bit V} {f b u : ℕ}, RhoFloor.Track110.Revealed K W f b u → b ≤ u
@RhoFloor.Track110.later_unit : ∀ {s : ℕ} (W : Submodule RhoFloor.Track105.Bit (RhoFloor.Track105.Cube s)) (i : Fin s),
  (∀ r ∈ W, r i = 0) → Pi.single i 1 ∉ W
@RhoFloor.Track110.condition_uniform : ∀ {X : Type} (S : Finset X) (mass : X → ℝ) (w : ℝ),
  (∀ x ∈ S, mass x = w) →
    ∀ (r : X → RhoFloor.Track105.Bit) (a : RhoFloor.Track105.Bit), ∀ x ∈ {y ∈ S | r y = a}, mass x = w
@RhoFloor.Track110.append_uniform : ∀ {X : Type} (S : Finset X) (mass : X → ℝ) (w : ℝ),
  (∀ x ∈ S, mass x = w) →
    ∀ (idle : Bool),
      have T := if idle = true then {0} else Finset.univ;
      (∀ z ∈ S ×ˢ T, mass z.1 / ↑T.card = if idle = true then w else w / 2) ∧
        ∑ z ∈ S ×ˢ T, mass z.1 / ↑T.card = ∑ x ∈ S, mass x
@RhoFloor.Track110.fair_row : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track105.Bit V]
  [FiniteDimensional RhoFloor.Track105.Bit V] [inst_3 : Fintype V]
  (W : Submodule RhoFloor.Track105.Bit (Module.Dual RhoFloor.Track105.Bit V)),
  ∀ r ∉ W,
    ∀ (x : V) (a : RhoFloor.Track105.Bit),
      {y | y - x ∈ W.dualCoannihilator ∧ r y = a}.card = {y | y - x ∈ W.dualCoannihilator ∧ r y ≠ a}.card
@RhoFloor.Track110.omit_checks : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track105.Bit V]
  {q : ℕ} (K : Fin q → Module.Dual RhoFloor.Track105.Bit V) (R : Finset (Fin q))
  (I : Set (Module.Dual RhoFloor.Track105.Bit V)) (d d' : V),
  (∀ r ∈ I, r d = r d') →
    (∀ j ∈ R, (K j) d = (K j) d') →
      (∀ i ∉ R, K i ∈ Submodule.span RhoFloor.Track105.Bit (I ∪ K '' {j | j < i})) → ∀ (i : Fin q), (K i) d = (K i) d'
@RhoFloor.Track110.unique_coefficients : ∀ {s : ℕ} (E : Fin s → RhoFloor.Track105.Cube s)
  (c d A α : RhoFloor.Track105.Cube s),
  (∀ (j i : Fin s), j ≤ i → E j i = 0) →
    ∃! x,
      ∀ (i : Fin s),
        x i =
          (RhoFloor.Track110.coefficients E c A (fun j => (x j).1) i,
            RhoFloor.Track110.coefficients E d (A + α) (fun j => (x j).2) i)
@RhoFloor.Track110.affine_tests : ∀ {s : ℕ} (E : Fin s → RhoFloor.Track105.Cube s)
  (c l x y z : RhoFloor.Track105.Cube s),
  RhoFloor.Track110.coefficients E c (x + y + z) l =
    RhoFloor.Track110.coefficients E c x l + RhoFloor.Track110.coefficients E c y l +
      RhoFloor.Track110.coefficients E c z l
@RhoFloor.Track110.guess_phase : ∀ {s : ℕ} (E : Fin s → RhoFloor.Track105.Cube s)
  (c A B l z : RhoFloor.Track105.Cube s),
  (∀ (i : Fin s), z i = A i * (B i + RhoFloor.Track110.dot (E i) z)) →
    l = RhoFloor.Track110.coefficients E c A l → RhoFloor.Track110.dot c z = ∑ i, l i * A i * B i
@RhoFloor.Track110.guess_count : ∀ {s : ℕ}
  (E : RhoFloor.Track105.Cube s →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube s) [inst : Fintype ↥E.range],
  Fintype.card (↥E.range × ↥E.range) = 2 ^ (2 * Module.finrank RhoFloor.Track105.Bit ↥E.range)
@RhoFloor.Track110.skip_free : ∀ {s : ℕ} (E : Fin s → RhoFloor.Track105.Cube s)
  (c d α p A A' : RhoFloor.Track105.Cube s),
  RhoFloor.Track110.passes E c d α p A →
    (∀ (i : Fin s), A' i = A i ∨ (c + d + RhoFloor.Track110.pushRow E p) i = 0 ∧ p i = 0) →
      RhoFloor.Track110.passes E c d α p A'
@RhoFloor.Track110.formal_fiber : ∀ {s : ℕ} (E : Fin s → RhoFloor.Track105.Cube s)
  (c d α p A : RhoFloor.Track105.Cube s),
  RhoFloor.Track110.passes E c d α p A →
    ∀ (f : ℕ),
      {x | RhoFloor.Track110.passes E c d α p x}.card = 2 ^ f →
        {i | (c + d + RhoFloor.Track110.pushRow E p) i = 0 ∧ p i = 0}.card ≤ f
RhoFloor.Track110.skip_example : have E := 0;
∀ (A : RhoFloor.Track105.Cube 1), RhoFloor.Track110.passes E 0 0 0 0 A
@RhoFloor.Track110.interpolate_sums : ∀ {X : Type} (D : Finset X) (f g : X → ℝ) (θ : ℝ),
  0 < θ →
    θ < 1 →
      (∀ x ∈ D, 0 ≤ f x) →
        (∀ x ∈ D, 0 ≤ g x) → ∑ x ∈ D, f x ^ (1 - θ) * g x ^ θ ≤ (∑ x ∈ D, f x) ^ (1 - θ) * (∑ x ∈ D, g x) ^ θ
@RhoFloor.Track110.holder_cost : ∀ {X : Type} (D : Finset X) (u : X → ℝ) (s a : ℝ),
  0 < a →
    ∑ d ∈ D, 2 ^ u d ≤ 2 ^ s →
      have θ := 111 / 1250 / (1 + a);
      ∑ d ∈ D, 2 ^ (1139 * u d / 1250) ≤ 2 ^ (s * (1 - θ)) * (∑ d ∈ D, 2 ^ (-a * u d)) ^ θ
RhoFloor.Track110.golden_powers : 161804 ^ 7 * 100000 ^ 2 < 47628 ^ 2 * 200000 ^ 7 ∧
  147628 ^ 20000 * 2 ^ 8757 < 200000 ^ 20000 ∧ 100000 ^ 2 + 100000 * 161804 < 161804 ^ 2
RhoFloor.Track110.golden_rate : (1 + RhoFloor.Track110.rho ^ (7 / 2)) / 2 ≤ 2 ^ (-8757 / 20000)
@RhoFloor.Track110.independent_moment : ∀ {X Y K : Type} [inst : Fintype X] [inst_1 : Fintype Y] [Fintype K]
  [Nonempty Y] (g : ℕ) (e : X ≃ (Fin g → Y) × K) (w : Y → ℝ) (q : ℝ),
  ∑ y, w y = ↑(Fintype.card Y) * q → ∑ x, ∏ i, w ((e x).1 i) = ↑(Fintype.card X) * q ^ g
@RhoFloor.Track110.rank_moment : ∀ {s r : ℕ} {K : Type} [Fintype K] (P : Finset (RhoFloor.Track105.Cube s))
  (e : RhoFloor.Track105.Cube s ≃ (Fin r → RhoFloor.Track105.Bit) × K) (m : RhoFloor.Track105.Cube s → ℕ),
  (∀ x ∈ P, {i | (e x).1 i = 0}.card ≤ m x) →
    ∑ x ∈ P, (RhoFloor.Track110.rho ^ (7 / 2)) ^ m x ≤ 2 ^ s * ((1 + RhoFloor.Track110.rho ^ (7 / 2)) / 2) ^ r
@RhoFloor.Track110.feasible_count : ∀ {X : Type} (P : Finset X) (m : X → ℕ) (s r : ℕ),
  ∑ x ∈ P, RhoFloor.Track110.rho⁻¹ ^ m x ≤ 2 ^ s →
    ∑ x ∈ P, (RhoFloor.Track110.rho ^ (7 / 2)) ^ m x ≤ 2 ^ s * ((1 + RhoFloor.Track110.rho ^ (7 / 2)) / 2) ^ r →
      ↑P.card ≤ 2 ^ (↑s - 973 * ↑r / 10000)
RhoFloor.Track110.merged_exceptions : ∀ (j : ℤ),
  j = 2 ∨ j = 3 →
    ∀ (a b c d e : RhoFloor.Track105.Bit),
      RhoFloor.Track110.unaryWeight j a * RhoFloor.Track110.unaryWeight j b * RhoFloor.Track110.unaryWeight j c *
            RhoFloor.Track110.unaryWeight j d *
          RhoFloor.Track110.unaryWeight j e =
        RhoFloor.Track110.correction j a b c d e
RhoFloor.Track110.graph_table : ∀ (t : RhoFloor.Track105.Port),
  ∑ a, ∑ b, RhoFloor.Track105.signBit (t.1 * (a * b) + t.2.1 * a + t.2.2 * b) = 2 * RhoFloor.Track110.coeff t
RhoFloor.Track110.all_images : have flats := List.filter RhoFloor.Track105.affineMask (List.range 256);
flats.length = 51 ∧ flats.all RhoFloor.Track110.reductions = true
RhoFloor.Track110.line_return : ∀ (a b l : RhoFloor.Track105.Bit),
  RhoFloor.Track110.coeff (l, a * l, b * l) = RhoFloor.Track110.unaryWeight 2 l * RhoFloor.Track105.signBit (a * b * l)
RhoFloor.Track110.plane_return : ∀ (a b l c : RhoFloor.Track105.Bit),
  RhoFloor.Track110.coeff (l, c, a * l + b * c) =
      RhoFloor.Track110.binaryWeight l c * RhoFloor.Track105.signBit ((a + b) * c) ∧
    RhoFloor.Track110.coeff (l, a * l + b * c, c) =
      RhoFloor.Track110.binaryWeight l c * RhoFloor.Track105.signBit ((a + b) * c)
RhoFloor.Track110.fixed_return : ∀ (a b : RhoFloor.Track105.Bit),
  RhoFloor.Track110.coeff (1, a, b) = RhoFloor.Track105.signBit (a * b) ∧
    RhoFloor.Track110.coeff (0, a, b) = if (a, b) = (0, 0) then 2 else 0
@RhoFloor.Track110.short_code : ∀ {n : ℕ} (V : Finset (Fin n)) (S : Finset (Fin n → Bool)) (L : ℕ),
  0 < L →
    RhoFloor.Track110.distinguishes V S →
      ∀ (A : (Fin n → Bool) → Fin n → Finset (Fin n)),
        (∀ x ∈ S,
            ∀ i ∈ V, i ∈ A x i ∧ (A x i).card ≤ L ∧ A x i ⊆ V ∧ ∀ y ∈ S, (∀ j ∈ A x i, j ≠ i → x j = y j) → x i = y i) →
          ↑S.card ≤ 2 ^ ((1 - 1 / ↑L) * ↑V.card)
@RhoFloor.Track110.narrow : ∀ {n : ℕ} {J : Type} (C : J → Finset (Fin n)) (p : J → Fin n → Bool) (V : Finset (Fin n))
  (T : Finset J) (S : Finset (Fin n → Bool)) (L : ℕ),
  0 < L → RhoFloor.Track110.isolated C p V T S → (∀ c ∈ T, (C c ∩ V).card ≤ L) → ↑S.card ≤ 2 ^ ((1 - 1 / ↑L) * ↑V.card)
RhoFloor.Track110.long_discount : ∀ (L d : ℕ),
  2 ≤ L → L < d → ↑d ≤ 2 ^ (RhoFloor.Track110.baseCost L * ↑d) * RhoFloor.Track110.extraCost L
@RhoFloor.Track110.triangular_mass : ∀ {s : ℕ} (idle : Fin s → RhoFloor.Track105.Cube s → Bool),
  (∀ (i : Fin s) (d e : RhoFloor.Track105.Cube s), (∀ j < i, d j = e j) → idle i d = idle i e) →
    ∀ (I : Finset (Fin s)), ∑ d, ∏ i ∈ I, RhoFloor.Track110.localMass idle i d = 2 ^ s
@RhoFloor.Track110.prefix_mass : ∀ {s : ℕ} (idle : Fin s → RhoFloor.Track105.Cube s → Bool),
  (∀ (i : Fin s) (d e : RhoFloor.Track105.Cube s), (∀ j < i, d j = e j) → idle i d = idle i e) →
    ∀ (I : Finset (Fin s)), ∑ d with ∀ i ∈ I, idle i d = true → d i = 0, 2 ^ {i ∈ I | idle i d = true}.card = 2 ^ s
@RhoFloor.Track110.full_mass : ∀ {s : ℕ} (idle : Fin s → RhoFloor.Track105.Cube s → Bool),
  (∀ (i : Fin s) (d e : RhoFloor.Track105.Cube s), (∀ j < i, d j = e j) → idle i d = idle i e) →
    ∑ d with ∀ (i : Fin s), idle i d = true → d i = 0, 2 ^ {i | idle i d = true}.card = 2 ^ s
RhoFloor.Track110.moment_powers : 2 ^ 1377 * 1000000 ^ 100000 < 1009591 ^ 100000 ∧
  1000000 ^ 100000 < 943301 ^ 100000 * 2 ^ 8421
RhoFloor.Track110.moment_rates : 2 ^ (3 * RhoFloor.Track110.lam) < 1009591 / 1000000 ∧
  2 ^ (-(RhoFloor.Track110.delta - RhoFloor.Track110.lam)) < 943301 / 1000000
RhoFloor.Track110.strict_slack : have B := 2 ^ (3 * RhoFloor.Track110.lam);
have Z := 2 ^ (-(RhoFloor.Track110.delta - RhoFloor.Track110.lam));
B * (1 + Z) / 2 < 1 ∧ B / 2 + B ^ 2 * (1 + Z) / 4 < 1 ∧ Z < 1 ∧ 6 * RhoFloor.Track110.lam < 1
@RhoFloor.Track110.moment_induction : ∀ {i : ℕ} {x : ℝ}, RhoFloor.Track110.Exposure i x → x ≤ 1
@RhoFloor.Track110.valid_moment : ∀ {X : Type} (S : Finset X) (p f b u : X → ℝ) (i : ℕ),
  (∀ x ∈ S, 0 ≤ p x) →
    (∀ x ∈ S, b x ≤ u x) →
      RhoFloor.Track110.Exposure i
          (∑ x ∈ S,
            p x * 2 ^ (3 * RhoFloor.Track110.lam * f x - (RhoFloor.Track110.delta - RhoFloor.Track110.lam) * u x)) →
        ∑ x ∈ S, p x * 2 ^ (RhoFloor.Track110.lam * (3 * f x + b x) - RhoFloor.Track110.delta * u x) ≤ 1
RhoFloor.Track110.delta_gate : ∀ (A B α β : RhoFloor.Track105.Bit), A * B + (A + α) * (B + β) = β * A + α * B + α * β
RhoFloor.Track110.active_pin : ∀ (A B α β z d : RhoFloor.Track105.Bit),
  (α, β) ≠ (0, 0) → (z = A * B ∧ z + d = (A + α) * (B + β) ↔ d = β * A + α * B + α * β ∧ z = d * if α = 1 then A else B)
RhoFloor.Track110.inactive_pin : ∀ (A B z d : RhoFloor.Track105.Bit), z = A * B ∧ z + d = A * B ↔ z = A * B ∧ d = 0
@RhoFloor.Track110.checked_trace : ∀ {s : ℕ} {G : Type}
  (gate : Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit),
  (∀ (i : Fin s) (z w : RhoFloor.Track105.Cube s), (∀ j < i, z j = w j) → gate i z = gate i w) →
    ∀ (read : RhoFloor.Track105.Cube s → G) (run : G → RhoFloor.Track105.Cube s),
      (∀ (b : G), read (run b) = b → ∀ (i : Fin s), run b i = gate i (run b)) →
        (∀ (z : RhoFloor.Track105.Cube s), (∀ (i : Fin s), z i = gate i z) → run (read z) = z) → ∃! b, read (run b) = b
@RhoFloor.Track110.guessed_characters : ∀ {G : Type} [inst : AddCommGroup G]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit G] [inst_2 : Fintype G]
  [inst_3 : Fintype (Module.Dual RhoFloor.Track105.Bit G)] (check : G → G) (cost : G → ℤ) (b : G),
  (∀ (g : G), check g = g ↔ g = b) →
    ∑ g, ∑ φ, cost g * (RhoFloor.Track105.signBit (φ (check g)) * RhoFloor.Track105.signBit (φ g)) =
      cost b * ↑(Fintype.card (Module.Dual RhoFloor.Track105.Bit G))
RhoFloor.Track110.shear : ∀ (A B α β : RhoFloor.Track105.Bit),
  A * B = (A + B + 1) * B ∧
    A * B = B * A ∧ ((α, β) = (0, 0) ↔ (α + β, β) = (0, 0)) ∧ ((α, β) = (0, 0) ↔ (β, α) = (0, 0))
RhoFloor.Track110.orient_raw : ∀ (α β : RhoFloor.Track105.Bit), α = 1 ∨ α = 0 ∧ (β = 1 ∨ β = 0)
@RhoFloor.Track110.critical_bijection : ∀ {n : ℕ} {J : Type} (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
  (T : Finset J),
  T.card ≤ n →
    ∀ (x : RhoFloor.Track110.Table n),
      (∀ (i : Fin n), ∃ c ∈ T, RhoFloor.Track110.critical (C c) (p c) x i) →
        T.card = n ∧ ∀ c ∈ T, ∃ i, RhoFloor.Track110.critical (C c) (p c) x i
@RhoFloor.Track110.flip_subtract : ∀ {n : ℕ} (C : Finset (Fin n)) (p x y z : RhoFloor.Track110.Table n),
  (∃ i, RhoFloor.Track110.critical C p x i) →
    (∃ i, RhoFloor.Track110.critical C p z i) →
      (∃ j ∈ C, y j = p j) →
        (∃ j ∈ C, (if z j = x j then y j else x j) = p j) ∧
          (RhoFloor.Track110.changes x fun j => if z j = x j then y j else x j) =
            RhoFloor.Track110.changes x y \ RhoFloor.Track110.changes x z
@RhoFloor.Track110.remove_even : ∀ {n B : ℕ} (block : Fin n → Fin B) (V D : Finset (Fin n)),
  D ⊆ V →
    D.Nonempty →
      (∀ (b : Fin B), Even {i ∈ D | block i = b}.card) →
        RhoFloor.Track110.places block (V \ D) < RhoFloor.Track110.places block V
@RhoFloor.Track110.flip_bound : ∀ {n B : ℕ} (block : Fin n → Fin B) (V : Finset (Fin n)) (F : Finset (Finset (Fin n))),
  (∀ D ∈ F, D ⊆ V) →
    (∀ D ∈ F, ∀ E ∈ F, D \ E ∈ F) →
      (∀ D ∈ F, ∀ (b : Fin B), Even {i ∈ D | block i = b}.card) → F.card ≤ 2 ^ RhoFloor.Track110.places block V
RhoFloor.Track110.parity_minimum : ∀ (k B pieces : ℕ),
  2 ≤ k →
    2 ^ ((k - 1) * B) ≤ pieces * 2 ^ (k / 2 * B) →
      2 ^ (((k + 1) / 2 - 1) * B) ≤ pieces ∧ 2 ^ (((k + 1) / 2 - 1) * B) * 2 ^ (k / 2 * B) = 2 ^ ((k - 1) * B)
RhoFloor.Track110.pair_clauses : ∀ (x y t : Bool), (x ^^ y) = t ↔ ((x || !(y ^^ t)) && (!x || y ^^ t)) = true
RhoFloor.Track110.parity_labels : ∀ (b m : ℕ),
  Fintype.card (Fin b → RhoFloor.Track105.Cube m) = 2 ^ (m * b) ∧
    ∀ (y : RhoFloor.Track105.Cube m), ∃! t, ∑ i, y i + t = 0
RhoFloor.Track110.absorb : ∀ (l c a b d e : RhoFloor.Track105.Bit),
  RhoFloor.Track110.binaryWeight l c ≠ 0 →
    l * c = c ∧ (a * l + b * c) * (d * l + e * c) = a * d * l + (a * e + b * d + b * e) * c
RhoFloor.Track110.return_binary : ∀ (u v : RhoFloor.Track105.Bit),
  ∑ l, ∑ c, RhoFloor.Track110.binaryWeight l c * RhoFloor.Track105.signBit (u * l + v * c) =
    2 * RhoFloor.Track110.binaryWeight v u
RhoFloor.Track110.return_unary : ∀ (u : RhoFloor.Track105.Bit),
  ∑ l, RhoFloor.Track110.unaryWeight 2 l * RhoFloor.Track105.signBit (u * l) = RhoFloor.Track110.unaryWeight 3 u
RhoFloor.Track110.restore : ∀ (j : ℤ) (x : RhoFloor.Track105.Bit),
  RhoFloor.Track110.unaryWeight j x * RhoFloor.Track110.unaryWeight j (1 + x) = j
RhoFloor.Track110.even_six : ∀ (j : ℤ) (h : ℕ),
  j = 2 ∨ j = 3 → h ≤ 6 → h % 2 = 0 → j ^ (6 - h) = RhoFloor.Track110.block j h
RhoFloor.Track110.five_unary : ∀ (j : ℤ) (k : ℕ),
  j = 2 ∨ j = 3 → k ≤ 5 → j * j ^ (5 - k) = RhoFloor.Track110.block j (k + k % 2) * j ^ (k % 2)
@RhoFloor.Track110.radical_shift : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {f : ℕ} (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f) (a b : RhoFloor.Track105.Cube f)
  (L : Module.Dual RhoFloor.Track105.Bit X) (u : ↥(P.prod Q).ker) (x : X),
  RhoFloor.Track110.quad P Q a b L (x + ↑u) = RhoFloor.Track110.quad P Q a b L x + L ↑u
@RhoFloor.Track110.radical_rank : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {f : ℕ} [FiniteDimensional RhoFloor.Track105.Bit X] (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f),
  Module.finrank RhoFloor.Track105.Bit X ≤ Module.finrank RhoFloor.Track105.Bit ↥(P.prod Q).ker + 2 * f
@RhoFloor.Track110.frequency_test : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {f d : ℕ} [inst_2 : Fintype X]
  (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f) (a b : RhoFloor.Track105.Cube f)
  (L : Module.Dual RhoFloor.Track105.Bit X) (Y : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube d)
  (w : Module.Dual RhoFloor.Track105.Bit (RhoFloor.Track105.Cube d)),
  ∑ x, RhoFloor.Track105.signBit (RhoFloor.Track110.quad P Q a b L x + w (Y x)) ≠ 0 →
    (Y ∘ₗ (P.prod Q).ker.subtype).dualMap w = -L ∘ₗ (P.prod Q).ker.subtype
@RhoFloor.Track110.frequency_dimension : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {f d : ℕ} [FiniteDimensional RhoFloor.Track105.Bit X]
  (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f)
  (Y : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube d),
  Module.finrank RhoFloor.Track105.Bit ↥(Y ∘ₗ (P.prod Q).ker.subtype).dualMap.ker ≤
    d - Module.finrank RhoFloor.Track105.Bit ↥Y.range + 2 * f
RhoFloor.Track110.three_rows : ∀ (α t p A l : RhoFloor.Track105.Bit),
  (RhoFloor.Track110.scanTest α t p A l ↔ p = t * A + α * l) ∧
    (RhoFloor.Track110.scanTest α t p A l → RhoFloor.Track110.propagate α t p A l = if α = 0 then 0 else l * (A + α)) ∧
      (t = 0 → (t * A + α * l = 0 ↔ α = 0 ∨ l = 0))
RhoFloor.Track110.reverse_step : ∀ (α β t p A B l u v : RhoFloor.Track105.Bit),
  (α = 0 → β = 0 ∧ u = 0 ∧ v = 0) →
    RhoFloor.Track110.scanTest α t p A l →
      have q := RhoFloor.Track110.propagate α t p A l;
      (t + l) * (A * (B + u)) + l * ((A + α) * (B + β + v)) = p * B + β * q + (p + q) * u + q * v
@RhoFloor.Track110.transpose_scan : ∀ {m : ℕ} (E : Fin m → RhoFloor.Track105.Cube m) (x p : RhoFloor.Track105.Cube m),
  RhoFloor.Track110.dot (RhoFloor.Track110.pushRow E p) x = ∑ i, p i * RhoFloor.Track110.dot (E i) x
@RhoFloor.Track110.reverse_phase : ∀ {m : ℕ} (E : Fin m → RhoFloor.Track105.Cube m)
  (c₀ c₁ z₀ z₁ p v t l B β : RhoFloor.Track105.Cube m),
  t = c₀ + c₁ + RhoFloor.Track110.pushRow E p →
    l = c₁ + RhoFloor.Track110.pushRow E v →
      (∀ (i : Fin m),
          (t i + l i) * z₀ i + l i * z₁ i =
            p i * B i + β i * v i + (p i + v i) * RhoFloor.Track110.dot (E i) z₀ +
              v i * RhoFloor.Track110.dot (E i) z₁) →
        RhoFloor.Track110.dot c₀ z₀ + RhoFloor.Track110.dot c₁ z₁ = ∑ i, (p i * B i + β i * v i)
RhoFloor.Track110.clause_gap : ∀ (a b c z : RhoFloor.Track105.Bit),
  RhoFloor.Track110.value (a * b * c) ≤ RhoFloor.Track110.penalty a b c z ∧
    RhoFloor.Track110.penalty a b c (a * b) = RhoFloor.Track110.value (a * b * c) ∧
      2 * RhoFloor.Track110.penalty a b c z =
        -RhoFloor.Track110.value a - RhoFloor.Track110.value b + RhoFloor.Track110.value c +
                  3 * RhoFloor.Track110.value z -
                RhoFloor.Track110.value (a + b) +
              2 * RhoFloor.Track110.value (a + z) +
            2 * RhoFloor.Track110.value (b + z) -
          RhoFloor.Track110.value (z + c)
@RhoFloor.Track110.route_shift : ∀ {X I : Type} (old new : X → I → RhoFloor.Track105.Bit) (slot : I),
  (∀ (x : X) (i : I), i ≠ slot → new x i = old x i) →
    ∀ (bits : X → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit)
      (first last : RhoFloor.Track105.Bit → RhoFloor.Track105.Bit),
      (∀ (x : X), old x slot = first (bits x).1) →
        (∀ (x : X), new x slot = last (bits x).2) →
          ∀ (tag tag' : RhoFloor.Track105.Bit),
            Fintype.card (RhoFloor.Track105.Bit × RhoFloor.Track105.Bit) = 4 ∧
              ∀ (y : RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
                ∃ δ, ∀ (x : X), bits x = y → (tag', new x) = (tag, old x) + δ
RhoFloor.Track110.travel_cons : ∀ (x y : RhoFloor.Track105.Bit) (ys : List RhoFloor.Track105.Bit),
  RhoFloor.Track110.travel x (y :: ys) = RhoFloor.Track110.value (x + y) + RhoFloor.Track110.travel y ys
RhoFloor.Track110.route_cost : ∀ (x : RhoFloor.Track105.Bit) (ys : List RhoFloor.Track105.Bit),
  RhoFloor.Track110.value (x + ys.getLastD x) ≤ RhoFloor.Track110.travel x ys
RhoFloor.Track110.routed_clause : ∀ (a b c z : RhoFloor.Track105.Bit) (A B C : List RhoFloor.Track105.Bit),
  RhoFloor.Track110.value (A.getLastD a * B.getLastD b * C.getLastD c) ≤
    RhoFloor.Track110.travel a A + RhoFloor.Track110.travel b B + RhoFloor.Track110.travel c C +
      RhoFloor.Track110.penalty a b c z
RhoFloor.Track110.honest_route : ∀ (x : RhoFloor.Track105.Bit) (n : ℕ),
  RhoFloor.Track110.travel x (List.replicate n x) = 0
@RhoFloor.Track110.routed_sound : ∀ {S I : Type} [inst : Fintype S] [inst_1 : Fintype I] [Nonempty S] (fail : S → Bool)
  (cost : S → I → ℤ),
  (∀ (x : S) (i : I), 0 ≤ cost x i) →
    (∀ (x : S), fail x = true → ∃ i, 1 ≤ cost x i) →
      Fintype.card S ≤ 2 * {x | fail x = true}.card → 1 / 2 ≤ (∑ x, ∑ i, ↑(cost x i)) / ↑(Fintype.card S)
RhoFloor.Track110.routed_witness : RhoFloor.Track110.penalty 1 1 0 1 = 0 ∧
  RhoFloor.Track110.penalty 1 1 1 1 = 1 ∧ RhoFloor.Track110.travel 1 [1, 0, 0] = 1
@RhoFloor.Track110.reverse_solution : ∀ {m : ℕ}
  (step :
    Fin m → (Fin m → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit) → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
  (∀ (i : Fin m) (x y : Fin m → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
      (∀ (j : Fin m), i < j → x j = y j) → step i x = step i y) →
    ∃! x, ∀ (i : Fin m), x i = step i x
@RhoFloor.Track110.reverse_masks : ∀ {m : ℕ} (E : Fin m → RhoFloor.Track105.Cube m)
  (c₀ c₁ A α : RhoFloor.Track105.Cube m),
  (∀ (j i : Fin m), j ≤ i → E j i = 0) →
    ∃! x,
      ∀ (i : Fin m),
        have t := c₀ i + c₁ i + RhoFloor.Track110.pushRow E (fun j => (x j).1) i;
        have l := c₁ i + RhoFloor.Track110.pushRow E (fun j => (x j).2) i;
        RhoFloor.Track110.scanTest (α i) t (x i).1 (A i) l ∧
          (x i).2 = RhoFloor.Track110.propagate (α i) t (x i).1 (A i) l
@RhoFloor.Track110.record_bound : ∀ {M : ℕ} {R : Type} [inst : Fintype R] (record : RhoFloor.Track110.Table M → R)
  (d : ℕ),
  (∀ (x y : RhoFloor.Track110.Table M), record x = record y → (RhoFloor.Track110.changes x y).card ≤ d) →
    2 ^ M ≤ Fintype.card R * ∑ j ∈ Finset.range (d + 1), M.choose j
@RhoFloor.Track110.adaptive_splice : ∀ {M N Q B : ℕ} {Aux : Type} (d : ℕ)
  (query : RhoFloor.Track110.Table B → RhoFloor.Track110.Answers N Q → Fin Q → Finset (Fin M))
  (other : RhoFloor.Track110.Table M → Aux → RhoFloor.Track110.Table B → RhoFloor.Track110.Answers N Q → Fin Q → ℕ)
  (accept : RhoFloor.Track110.Table B → RhoFloor.Track110.Answers N Q → Prop),
  (∀ (x : RhoFloor.Track110.Table M),
      ∃ a g t,
        accept g t ∧ ∀ (i : Fin Q), ↑(t i) = other x a g t i + ↑(RhoFloor.Track110.contribution (query g t i) x)) →
    (∀ (x y : RhoFloor.Track110.Table M) (a : Aux) (g : RhoFloor.Track110.Table B) (t : RhoFloor.Track110.Answers N Q),
        accept g t →
          (∀ (i : Fin Q), ↑(t i) = other x a g t i + ↑(RhoFloor.Track110.contribution (query g t i) y)) →
            (RhoFloor.Track110.changes x y).card ≤ d) →
      2 ^ M ≤ 2 ^ B * (2 ^ N + 1) ^ Q * (M + 1) ^ Q * ∑ j ∈ Finset.range (d + 1), M.choose j
RhoFloor.Track110.splice_witness : ∀ (x y : RhoFloor.Track110.Table 2),
  (∀ (i : Fin 2), RhoFloor.Track110.contribution {i} x = RhoFloor.Track110.contribution {i} y) → x = y
@RhoFloor.Track110.simultaneous_balance : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] [inst_2 : Fintype V] [Fintype (Module.Dual RhoFloor.Track105.Bit V)]
  {I : Type} [inst_4 : Fintype I] (W : I → Submodule RhoFloor.Track105.Bit V),
  ∑ i, 2 ^ (-↑(Module.finrank RhoFloor.Track105.Bit ↥(W i))) < 1 →
    ∃ r, ∀ (i : I) (x : V), ∑ y, RhoFloor.Track105.signBit (r (x + ↑y)) = 0
RhoFloor.Track110.discount_add : ∀ (m n : ℕ),
  RhoFloor.Track110.discount (m + n) = RhoFloor.Track110.discount m * RhoFloor.Track110.discount n
RhoFloor.Track110.rounded_upper : ∀ (u p : ℕ),
  RhoFloor.Track110.bracket u p → RhoFloor.Track110.discount p ≤ ↑u / 100000000
RhoFloor.Track110.paid : ∀ (u v p : ℕ),
  0 < v → u ^ 2000 < 2 ^ p * v ^ 2000 → RhoFloor.Track110.discount p * (↑u / ↑v) < 1
RhoFloor.Track110.rank_two_price : RhoFloor.Track110.discount (339 + 1145) +
    RhoFloor.Track110.discount (339 + 1145 + 1145) <
  1
RhoFloor.Track110.rank_three_price : RhoFloor.Track110.discount (339 + 837) +
    RhoFloor.Track110.discount (339 + 837 + (837 + 1145)) <
  1
RhoFloor.Track110.fibonacci_price : have v := 2 ^ (-434 / 625);
v + v ^ 2 < 1
RhoFloor.Track110.paid_tree : ∀ (work : ℕ → ℝ → ℝ),
  (∀ (v : ℝ), work 0 v ≤ 2 ^ v) →
    (∀ (n : ℕ) (v : ℝ),
        work (n + 1) v ≤ 2 ^ v ∨
          ∃ J child, work (n + 1) v ≤ ∑ j ∈ J, work n (child j) ∧ ∑ j ∈ J, 2 ^ (child j - v) ≤ 1) →
      ∀ (n : ℕ) (v : ℝ), work n v ≤ 2 ^ v
RhoFloor.Track110.cell_exact : ∀ (A B α β z d : RhoFloor.Track105.Bit),
  RhoFloor.Track110.cell A B α β z d ↔ z = A * B ∧ z + d = (A + α) * (B + β)
@RhoFloor.Track110.pair_sum : ∀ {s : ℕ} (A B α β g h : Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit),
  RhoFloor.Track110.triangular g →
    RhoFloor.Track110.triangular h →
      (∀ (i : Fin s) (z : RhoFloor.Track105.Cube s), g i z = A i z * B i z) →
        (∀ (i : Fin s) (z d : RhoFloor.Track105.Cube s), h i (z + d) = (A i z + α i d) * (B i z + β i d)) →
          ∀ (F : RhoFloor.Track105.Cube s → RhoFloor.Track105.Cube s → ℤ),
            ∃ u v,
              (∀ (i : Fin s), u i = g i u) ∧
                (∀ (i : Fin s), v i = h i v) ∧
                  (∑ d,
                      ∑ z,
                        if ∀ (i : Fin s), RhoFloor.Track110.cell (A i z) (B i z) (α i d) (β i d) (z i) (d i) then
                          F z (z + d)
                        else 0) =
                    F u v
@RhoFloor.Track110.triangular_substitution : ∀ {s : ℕ} {G : Type} (read : RhoFloor.Track105.Cube s → G)
  (gate : Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit)
  (sub : G → Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit),
  RhoFloor.Track110.triangular gate →
    (∀ (g : G), RhoFloor.Track110.triangular (sub g)) →
      (∀ (i : Fin s) (z : RhoFloor.Track105.Cube s), sub (read z) i z = gate i z) →
        ∃ run,
          (∀ (g : G) (i : Fin s), run g i = sub g i (run g)) ∧
            (∃! g, read (run g) = g) ∧ ∀ (g : G), read (run g) = g → ∀ (i : Fin s), run g i = gate i (run g)
RhoFloor.Track110.one_raw_form : ∀ (A B α β u v : RhoFloor.Track105.Bit),
  (α = 0 → u = 0 ∧ v = 0) →
    α = 1 ∧ (A + α) * (B + β + v) = (A + 1) * (B + β + v) ∨
      α = 0 ∧ β = 1 ∧ A * (B + u) = B * A ∧ (A + α) * (B + β + v) = (B + 1) * A ∨
        α = 0 ∧ β = 0 ∧ A * (B + u) = A * B ∧ (A + α) * (B + β + v) = A * B
RhoFloor.Track110.verifier_clock : ∀ (c : ℝ),
  0 ≤ c →
    c < 2106926607 / 2106480000 →
      ∃ ε, 0 < ε ∧ ∀ (n s : ℕ), s ≤ ⌊c * ↑n⌋₊ → max (2321 * ↑s / 2837) (2106480000 * ↑s / 2106926607) ≤ (1 - ε) * ↑n
RhoFloor.Track110.unary_gap : ∀ (m : ℕ) (N overhead cost ε : ℝ),
  0 < m →
    cost ≤ (1 - ε) * N →
      N - ↑m + overhead ≤ ε * N / 2 → 2 * ↑(Nat.clog 2 m) ≤ ε * N → cost + overhead ≤ ↑m - ↑(Nat.clog 2 m)
RhoFloor.Track110.hierarchy_transfer : ∀ (C : ℕ → Type) (size : (n : ℕ) → C n → ℕ)
  (eval : (n : ℕ) → C n → RhoFloor.Track105.Cube n → RhoFloor.Track105.Bit) (ENP : Set RhoFloor.Track110.Language),
  ∀ W ∈ ENP,
    ∀ (N : ℕ → ℕ),
      Filter.Tendsto N Filter.atTop Filter.atTop →
        ∀ (yes : ℕ → Prop) (score : (m : ℕ) → (RhoFloor.Track105.Cube (N m) → RhoFloor.Track105.Bit) → ℝ),
          (∀ᶠ (m : ℕ) in Filter.atTop,
              (yes m → score m (W (N m)) = 0) ∧
                (¬yes m → ∀ (word : RhoFloor.Track105.Cube (N m) → RhoFloor.Track105.Bit), 1 / 2 ≤ score m word)) →
            ∀ (fast : Set (ℕ → Prop)),
              (∀ (q : ℚ),
                  0 ≤ q →
                    (∃ ε,
                        0 < ε ∧
                          ∀ (n s : ℕ),
                            s ≤ ⌊↑q * ↑n⌋₊ → max (2321 * ↑s / 2837) (2106480000 * ↑s / 2106926607) ≤ (1 - ε) * ↑n) →
                      RhoFloor.Track110.accepts C size eval N score q ∈ fast) →
                (∀ L ∈ fast, ¬∀ᶠ (m : ℕ) in Filter.atTop, yes m ↔ L m) →
                  ∀ (c : ℝ), 0 ≤ c → c < 2106926607 / 2106480000 → ¬ENP ⊆ {V | RhoFloor.Track110.MCAt C size eval c V}
RhoFloor.Track110.binary_inverse : ∀ (l c : RhoFloor.Track105.Bit),
  ∑ t, RhoFloor.Track110.binaryWeight t.2 t.1 * RhoFloor.Track105.signBit (t.1 * l + t.2 * c) =
    2 * RhoFloor.Track110.binaryWeight l c
RhoFloor.Track110.unary_inverse : ∀ (l : RhoFloor.Track105.Bit),
  ∑ t, RhoFloor.Track110.unaryWeight 3 t * RhoFloor.Track105.signBit (t * l) = 2 * RhoFloor.Track110.unaryWeight 2 l
@RhoFloor.Track110.second_pass : ∀ {X : Type} [inst : Fintype X] {p q : ℕ} (L C : X → RhoFloor.Track105.Cube p)
  (U : X → RhoFloor.Track105.Cube q) (phase : X → ℤ),
  2 ^ (p + q) *
      ∑ x,
        (phase x * ∏ i, RhoFloor.Track110.binaryWeight (L x i) (C x i)) * ∏ j, RhoFloor.Track110.unaryWeight 2 (U x j) =
    ∑ t,
      ∑ v,
        ((∏ i, RhoFloor.Track110.binaryWeight (t i).2 (t i).1) * ∏ j, RhoFloor.Track110.unaryWeight 3 (v j)) *
          ∑ x, phase x * RhoFloor.Track105.signBit (∑ i, ((t i).1 * L x i + (t i).2 * C x i) + ∑ j, v j * U x j)
RhoFloor.Track110.cyclic_example : {p | p.1 = p.2 * p.2 ∧ p.2 = p.1 * p.2}.card = 2
RhoFloor.Track110.translated_example : ∑ p, RhoFloor.Track105.signBit (p.1 * p.2 + (p.1 + 1) * p.2) = 0 ∧
  ∑ p, RhoFloor.Track105.signBit (p.1 * p.2) = 2
@RhoFloor.Track110.sign_floor : ∀ {I : Type} [inst : Fintype I] (w : I → ℚ) (x : I → Bool),
  RhoFloor.Track110.best w ≤ RhoFloor.Track110.linearScore w x
@RhoFloor.Track110.sign_rule : ∀ {I : Type} [inst : Fintype I] (w : I → ℚ) (x : I → Bool),
  RhoFloor.Track110.linearScore w x = RhoFloor.Track110.best w ↔
    ∀ (i : I), w i ≠ 0 → x i = RhoFloor.Track110.minimizer w i
@RhoFloor.Track110.optimum : ∀ {I : Type} [inst : Fintype I] (w : I → ℚ),
  RhoFloor.Track110.linearScore w (RhoFloor.Track110.minimizer w) = RhoFloor.Track110.best w
@RhoFloor.Track110.empty_or_subcube : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (b : ℚ) (w : I → ℚ)
  (v : J → ℚ),
  (∀ (x : I → Bool) (y : J → Bool), 0 ≤ b + RhoFloor.Track110.linearScore w x + RhoFloor.Track110.linearScore v y) →
    RhoFloor.Track110.zeroSet b w v = ∅ ∨ RhoFloor.Track110.Subcube (RhoFloor.Track110.zeroSet b w v)
RhoFloor.Track110.constant_one : have w := 0;
have v := 0;
(∀ (x : Fin 1 → Bool) (y : Fin 0 → Bool),
    1 + RhoFloor.Track110.linearScore w x + RhoFloor.Track110.linearScore v y = 1) ∧
  RhoFloor.Track110.zeroSet 1 w v = ∅ ∧ ¬RhoFloor.Track110.Subcube (RhoFloor.Track110.zeroSet 1 w v)
@RhoFloor.Track110.pins_realized : ∀ {I : Type} [inst : Fintype I] (p : Set I) (a x : I → Bool),
  (∑ i, if i ∈ p ∧ x i ≠ a i then 1 else 0) = 0 ↔ ∀ i ∈ p, x i = a i
@RhoFloor.Track110.free_cube : ∀ {I : Type} (S : Set (I → Bool)),
  RhoFloor.Track110.Subcube S → (∀ (i : I), ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i) → ∀ (x : I → Bool), x ∈ S
@RhoFloor.Track110.unary_obstructions : ∀ {J : Type} [inst : Fintype J] (b : ℚ) (v : J → ℚ) (w : Fin 2 → ℚ)
  (u : Fin 3 → ℚ),
  (∀ (x : Fin 2 → Bool) (y : J → Bool), 0 ≤ b + RhoFloor.Track110.linearScore w x + RhoFloor.Track110.linearScore v y) →
    (∀ (x : Fin 3 → Bool) (y : J → Bool),
        0 ≤ b + RhoFloor.Track110.linearScore u x + RhoFloor.Track110.linearScore v y) →
      RhoFloor.Track110.zeroSet b w v ≠ {x | x 0 = x 1} ∧ RhoFloor.Track110.zeroSet b u v ≠ {x | ∃ i, x i = true}
RhoFloor.Track110.order_two : (∀ (a b c z : RhoFloor.Track105.Bit),
    RhoFloor.Track110.value (a * b * c) ≤ RhoFloor.Track110.penalty a b c z ∧
      RhoFloor.Track110.penalty a b c (a * b) = RhoFloor.Track110.value (a * b * c)) ∧
  ¬∃ x y z, x = 0 ∧ x + y = 0 ∧ x + z = 0 ∧ x + y + z = 1
@RhoFloor.Track110.one_query : ∀ {A S : Type} (addr : S → A) (ok : S → Bool → Prop),
  (¬∃ w, ∀ (s : S), ok s (w (addr s))) ↔ ∃ s t, addr s = addr t ∧ ¬ok s false ∧ ¬ok t true
@RhoFloor.Track110.sat_score : ∀ {I : Type} [inst : Fintype I] (V : I → ℕ),
  (RhoFloor.Track110.best fun i => ↑(V i) - 1) = -↑{i | V i = 0}.card
RhoFloor.Track110.majority_padding : ∀ (a threshold cap : ℕ),
  threshold ≤ cap → (threshold < a ↔ 2 * cap < 2 * (a + (cap - threshold)))
RhoFloor.Track110.gate_expansion : ∀ (z a b : RhoFloor.Track105.Bit),
  ∑ t, RhoFloor.Track110.coeff t * RhoFloor.Track105.signBit (t.1 * z + t.2.1 * a + t.2.2 * b) =
    if z = a * b then 4 else 0
@RhoFloor.Track110.affine_expansion : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {s : ℕ} (Z A B : Fin s → Module.Dual RhoFloor.Track105.Bit X)
  (z a b : RhoFloor.Track105.Cube s) (L : Module.Dual RhoFloor.Track105.Bit X) (c : RhoFloor.Track105.Bit) (x : X),
  ∑ t, RhoFloor.Track110.amplitude z a b c t * RhoFloor.Track105.signBit ((RhoFloor.Track110.systemRows Z A B L t) x) =
    if ∀ (i : Fin s), (Z i) x + z i = ((A i) x + a i) * ((B i) x + b i) then RhoFloor.Track105.signBit (L x + c) * 4 ^ s
    else 0
@RhoFloor.Track110.system_walsh : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} (Z A B : Fin s → Module.Dual RhoFloor.Track105.Bit X) (z a b : RhoFloor.Track105.Cube s)
  (L : Module.Dual RhoFloor.Track105.Bit X) (c : RhoFloor.Track105.Bit) [inst_2 : Fintype X] (v : ℕ),
  Fintype.card X = 2 ^ v →
    (∑ x,
          if ∀ (i : Fin s), (Z i) x + z i = ((A i) x + a i) * ((B i) x + b i) then RhoFloor.Track105.signBit (L x + c)
          else 0) *
        4 ^ s =
      2 ^ v * ∑ t, if RhoFloor.Track110.systemRows Z A B L t = 0 then RhoFloor.Track110.amplitude z a b c t else 0
@RhoFloor.Track110.joint_rank : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} {Y : Type} [inst_2 : AddCommGroup Y] [inst_3 : _root_.Module RhoFloor.Track105.Bit Y]
  [FiniteDimensional RhoFloor.Track105.Bit X] (R : X →ₗ[RhoFloor.Track105.Bit] Y)
  (E : RhoFloor.Track105.Cube s →ₗ[RhoFloor.Track105.Bit] Y),
  have J := (LinearMap.snd RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s)).prod (R.coprod E);
  Module.finrank RhoFloor.Track105.Bit ↥J.range = s + Module.finrank RhoFloor.Track105.Bit ↥R.range
@RhoFloor.Track110.fiber_cancellation : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] (L : Module.Dual RhoFloor.Track105.Bit X) {Y : Type}
  [inst_2 : AddCommGroup Y] [inst_3 : _root_.Module RhoFloor.Track105.Bit Y] [inst_4 : Fintype X]
  (R : X →ₗ[RhoFloor.Track105.Bit] Y) (f : Y → RhoFloor.Track105.Bit) (x y : X),
  R x = R y → L x ≠ L y → ∑ u, RhoFloor.Track105.signBit (f (R u) + L u) = 0
@RhoFloor.Track110.scan_weight : ∀ {X : Type} [inst : DecidableEq X] (m f u size : X → ℕ) (φ : ℝ),
  1 ≤ φ →
    1 + 1 / φ ≤ φ →
      ∀ {n k a b c : ℕ} {P : Finset X},
        RhoFloor.Track110.MaskTree m f u size n k a b c P →
          ∑ x ∈ P, RhoFloor.Track110.weightAt φ (m x) (f x) (u x) ≤ 2 ^ n * RhoFloor.Track110.weightAt φ a b c
@RhoFloor.Track110.scan_dimension : ∀ {X : Type} [inst : DecidableEq X] (m f u size : X → ℕ) {n k a b c : ℕ}
  {P : Finset X}, RhoFloor.Track110.MaskTree m f u size n k a b c P → k = 2 ^ (n + b) → ∀ x ∈ P, size x = 2 ^ f x
@RhoFloor.Track110.weighted_masks : ∀ {X : Type} [inst : DecidableEq X] (m f u size : X → ℕ) (s : ℕ) (P : Finset X),
  RhoFloor.Track110.MaskTree m f u size s (2 ^ s) 0 0 0 P →
    (∀ x ∈ P, 2 ^ u x ≤ size x) → ∑ x ∈ P, (161804 / 200000)⁻¹ ^ m x ≤ 2 ^ s
RhoFloor.Track110.raw_crossing : ∀ (s r : ℝ),
  min (2 * r) (s - 973 * r / 10000) ≤ 20000 * s / 20973 ∧ (20973 * r = 10000 * s → 2 * r = s - 973 * r / 10000)
@RhoFloor.Track110.iso_bound : ∀ {n : ℕ} {J : Type} (C : J → Finset (Fin n)) (p : J → Fin n → Bool) (V : Finset (Fin n))
  (T : Finset J) (S : Finset (Fin n → Bool)) (L : ℕ),
  2 ≤ L →
    RhoFloor.Track110.isolated C p V T S →
      ↑S.card ≤ 2 ^ (RhoFloor.Track110.baseCost L * ↑V.card) * (1 + RhoFloor.Track110.extraCost L) ^ T.card
@RhoFloor.Track110.width_independent : ∀ {n : ℕ} {J : Type} (C : J → Finset (Fin n)) (p : J → Fin n → Bool)
  (T : Finset J) (S : Finset (Fin n → Bool)) (L : ℕ),
  2 ≤ L →
    RhoFloor.Track110.isolated C p Finset.univ T S →
      ↑S.card ≤ 2 ^ ((1 - 1 / ↑L) * ↑n) * (1 + (1 + ↑L) * 2 ^ (1 - ↑L)) ^ T.card
RhoFloor.Track110.density_certificate : 8207 ^ 336 < 2 * 8192 ^ 336
RhoFloor.Track110.density_three : ∀ (n : ℕ),
  0 < n → 2 ^ ((1 - 1 / 14) * ↑n) * (1 + RhoFloor.Track110.extraCost 14) ^ (3 * n) < 2 ^ (15 / 16 * ↑n)
RhoFloor.Track110.width64 : ∀ (n : ℕ),
  0 < n →
    ∀ m ≤ 2 ^ ((1 - 1 / 14) * ↑n) * (1 + RhoFloor.Track110.extraCost 14) ^ (3 * n),
      2 ^ (3 * ↑n / 64) * m < 2 ^ (63 * ↑n / 64)
```
