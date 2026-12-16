# Track 108 · Seam 22A

The sole umbrella theorem is `RhoFloor.Track108.track108_master_capstone`.
It pairs 169 direct proof constants with their kernel statements from 24
supporting modules. The namespace uses the bit and cube conventions of Track 105.
See the [proof guide](PROOF_DRAFT.md) for the algorithmic interpretation,
the assumptions of the hierarchy transfer and the boundary of the finite results.
The [verification record](TRACK108_LEAN_STATUS.md) gives the reproduction commands.

The audit compares the entire text below at width 120 in declaration order.
It also recomputes the fully explicit printer hash, the constructor hash for
each type, the proof leaves, reachability, module inventory and foundations.

### Verbatim stdout

```text
RhoFloor.Track108.bidiagonal : ∀ (x y : ℕ → RhoFloor.Track105.Bit) (m : ℕ),
  ∑ i ∈ Finset.range m, (x i + x (i + 1)) * ∑ j ∈ Finset.range (i + 1), y j =
    ∑ i ∈ Finset.range m, x i * y i + x m * ∑ j ∈ Finset.range m, y j
RhoFloor.Track108.bilinear_cancel : ∀ (x y : ℕ → RhoFloor.Track105.Bit) (m : ℕ),
  x m = 0 →
    ∑ i ∈ Finset.range m, x i * y i + ∑ i ∈ Finset.range m, (x i + x (i + 1)) * ∑ j ∈ Finset.range (i + 1), y j = 0
RhoFloor.Track108.matched_mass : ∀ (m : ℕ) (a b : RhoFloor.Track105.Cube m),
  Fintype.card (RhoFloor.Track105.Cube m × RhoFloor.Track105.Cube m) = 2 ^ (2 * m) ∧
    (∏ i, RhoFloor.Track108.spectral (a i) (b i)) ^ 2 = 2 ^ (2 * m)
RhoFloor.Track108.support_block : ∀ (a : RhoFloor.Track105.Bit),
  ∑ b, RhoFloor.Track105.weight (1 + a, b, 0) * RhoFloor.Track105.signBit (a * b) = 2
RhoFloor.Track108.support_masses : ∀ (m : ℕ) (a : RhoFloor.Track105.Cube m),
  Fintype.card (RhoFloor.Track105.Cube m) = 2 ^ m ∧
    ∑ b, ∏ i, RhoFloor.Track105.weight (1 + a i, b i, 0) * RhoFloor.Track105.signBit (a i * b i) = 2 ^ m
RhoFloor.Track108.retain_error : ∀ (n k : ℕ), k ≤ 2 ^ n → |1 / 2 - ↑k / (2 * 2 ^ n)| = (1 - ↑k / 2 ^ n) / 2
RhoFloor.Track108.repeated_abs : ∀ (m : ℕ),
  2 ≤ m →
    ↑(Fintype.card (RhoFloor.Track105.Cube (m - 1) × RhoFloor.Track105.Cube (m - 1))) / 2 ^ m = 2 ^ (m - 2) ∧
      (Even m → ∀ (x y : RhoFloor.Track105.Bit), ∑ x_1, x * y = 0)
@RhoFloor.Track108.law_lift : ∀ {X : Type} [inst : Fintype X] (μ f p : X → ℝ) (ξ : ℝ),
  (∀ (x : X), 0 ≤ μ x) → ∑ x, μ x = 1 → (∀ (x : X), |f x - p x| ≤ ξ) → |∑ x, μ x * f x - ∑ x, μ x * p x| ≤ ξ
RhoFloor.Track108.additive_lift : ∀ (truth approx generator estimate ε ξ : ℝ),
  |truth - approx| ≤ ξ → |approx - generator| ≤ ε → |generator - estimate| ≤ ξ → |truth - estimate| ≤ ε + 2 * ξ
RhoFloor.Track108.bit_cancel : ∀ (b : RhoFloor.Track105.Bit), b + b = 0
RhoFloor.Track108.bit_square : ∀ (b : RhoFloor.Track105.Bit), b * b = b
@RhoFloor.Track108.sum_bits : ∀ {K : Type} [inst : AddCommMonoid K] (f : RhoFloor.Track105.Bit → K),
  ∑ x, f x = f 0 + f 1
RhoFloor.Track108.cross_term : ∀ (u v w : RhoFloor.Track105.Bit),
  ∑ x, ∑ y, RhoFloor.Track105.signBit (x * y + x * u + y * v + w) = 2 * RhoFloor.Track105.signBit (w + u * v)
RhoFloor.Track108.rounding : RhoFloor.Track108.bracket 6935155 1056 ∧
  RhoFloor.Track108.bracket 7668414 766 ∧
    RhoFloor.Track108.bracket 6155723 1400 ∧ RhoFloor.Track108.bracket 7071068 1000
RhoFloor.Track108.powers : have q := 10000000;
(6935155 * (q + 6935155)) ^ 2000 < 2 ^ 465 * q ^ 4000 ∧
  (7668414 * (q ^ 2 + 7668414 * 6935155)) ^ 2000 < 2 ^ 465 * q ^ 6000 ∧
    (2 * (q + 7071068)) ^ 1000 < 2 ^ 1772 * q ^ 1000 ∧ 6155723 * (q + 6155723) < q ^ 2
RhoFloor.Track108.forced_move : ∀ (k m f k' m' f' : ℝ),
  k' ≤ k → m' ≤ m → m' + f' ≤ m + f → RhoFloor.Track108.price k' m' f' ≤ RhoFloor.Track108.price k m f
RhoFloor.Track108.split_prices : ∀ (k m f : ℝ),
  RhoFloor.Track108.price k m f - RhoFloor.Track108.price (k - 3) (m - 1) f = (2 * 766 + 1056 + 465) / 2000 ∧
    RhoFloor.Track108.price k m f - RhoFloor.Track108.price (k - 1) (m - 1) (f + 1) = (766 + 465) / 2000 ∧
      RhoFloor.Track108.price k m f - RhoFloor.Track108.price (k - 2) (m - 1) (f + 1) = (2 * 766 + 465) / 2000
RhoFloor.Track108.support_choice : ∀ (k m f t d : ℕ), d ≤ 2 * m → t ≤ d → min k (min t (d - t + 2 * f)) ≤ min k (m + f)
RhoFloor.Track108.interpolate : ∀ (k m f K : ℝ),
  K ≤ min k (m + f) → (1056 * K + 465 * m) / 2000 ≤ RhoFloor.Track108.price k m f
RhoFloor.Track108.unary_convex : ∀ (k m : ℝ), 0 ≤ m → min k (k / 10 + 443 * m / 1000) ≤ (1056 * k + 465 * m) / 2000
RhoFloor.Track108.dual_line : ∀ (s D r : ℝ),
  RhoFloor.Track108.price (3 * s - D) s 0 = (3053 * s - 766 * D) / 2000 ∧
    RhoFloor.Track108.price (2 * s - r) s 0 = (2287 * s - 766 * r) / 2000
RhoFloor.Track108.dispatch : ∀ (s r : ℝ),
  min r ((2287 * s - 766 * r) / 2000) ≤ 2287 * s / 2766 ∧ 2287 / 2766 < 643 / 762
RhoFloor.Track108.crossing : ∀ c < 2766 / 2287,
  ∃ ε, 0 < ε ∧ ∀ (n s r : ℝ), s ≤ c * n → min r ((2287 * s - 766 * r) / 2000) ≤ (1 - ε) * n
RhoFloor.Track108.tight_dispatch : ∀ (j : ℕ) (pos : 0 < j),
  let r := 2287 * j;
  have s := 2766 * j;
  have hr := ⋯;
  (∀ (x : RhoFloor.Track105.Cube r),
      ∀ i < s,
        RhoFloor.Track108.chain hr x (i + 1) =
          (RhoFloor.Track108.chain hr x i + x (RhoFloor.Track108.cycleRow hr i)) *
            x (RhoFloor.Track108.cycleRow hr (i + 1))) ∧
    (Function.Injective fun x i => x (RhoFloor.Track108.cycleRow hr ↑i)) ∧
      Fintype.card (RhoFloor.Track105.Cube r) = 2 ^ r ∧
        2766 * r = 2287 * s ∧ RhoFloor.Track108.price (2 * ↑s - ↑r) (↑s) 0 = ↑r
@RhoFloor.Track108.many_pairs : ∀ {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ) (g : ℕ),
  s / 2048 ≤ ↑g →
    ∑ d ∈ D, 2 ^ u d ≤ 2 ^ s →
      ∑ d ∈ D, 2 ^ (-u d) ≤ 2 ^ s * (7 / 8) ^ g → ∑ d ∈ D, 2 ^ (23 * u d / 24) ≤ 2 ^ (524287 * s / 524288)
@RhoFloor.Track108.conditional_pairs : ∀ {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ),
  0 ≤ s →
    ∑ d ∈ D, 2 ^ u d ≤ 2 ^ s →
      ∑ d ∈ D, 2 ^ (-u d) ≤ 2 ^ s * (3 / 4) ^ (s / 512) → ∑ d ∈ D, 2 ^ (23 * u d / 24) ≤ 2 ^ (524287 * s / 524288)
@RhoFloor.Track108.late_prefix : ∀ {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ),
  0 ≤ s →
    ∑ d ∈ D, 2 ^ u d ≤ 2 ^ s →
      ∑ d ∈ D, 2 ^ (-u d) ≤ 2 ^ s * (3 / 4) ^ (s / 2048) →
        ↑D.card ≤ 2 ^ s * (3 / 4) ^ (s / 4096) ∧ 2 ^ s * (3 / 4) ^ (s / 4096) ≤ 2 ^ (s - s / 16384)
RhoFloor.Track108.raw_cost : ∀ (s r : ℕ),
  ∀ work ≤ 2 ^ ((2287 * ↑s - 766 * ↑r) / 2000), (if 2766 * r ≤ 2287 * s then 2 ^ r else work) ≤ 2 ^ (2287 * ↑s / 2766)
@RhoFloor.Track108.empty_system : ∀ {X : Type} [inst : Fintype X] (Z A B : Fin 0 → X → RhoFloor.Track105.Bit),
  {x | ∀ (i : Fin 0), Z i x = A i x * B i x}.card = Fintype.card X
RhoFloor.Track108.cyclic_split : ∀ (z a b : RhoFloor.Track105.Bit),
  (z = a * b ↔ a = 0 ∧ z = 0 ∨ a = 1 ∧ z = b) ∧ {p | p.2.1 = a ∧ p.1 = a * p.2.2}.card = 2
RhoFloor.Track108.plane_exclusion : ∀ (a b u v : RhoFloor.Track105.Bit), (a, b) ≠ (u, v) ↔ (a + u + 1) * (b + v + 1) = 0
RhoFloor.Track108.forbidden_walsh : ∀ (a b : RhoFloor.Track105.Bit),
  3 + RhoFloor.Track105.signBit a + RhoFloor.Track105.signBit b - RhoFloor.Track105.signBit (a + b) =
    if a * b = 0 then 4 else 0
RhoFloor.Track108.cyclic_terminal : ∀ (t d : ℝ),
  0 ≤ t → min (7 * d / 10) (2 * t - d) ≤ 14 * t / 17 ∧ 14 * t / 17 ≤ 5 * t / 6 ∧ (0 < t → 14 * t / 17 < 5 * t / 6)
RhoFloor.Track108.cyclic_clock : ∀ (u D j : ℝ),
  0 ≤ u →
    2 * j ≤ D →
      (3 * u ≤ 2 * D → (3053 * u - 766 * D) / 2000 ≤ 952 * u / 1000 ∧ 952 * u / 1000 ≤ 23 * u / 24) ∧
        (2 * D < 3 * u → j + 5 * (u - j) / 6 ≤ 23 * u / 24)
RhoFloor.Track108.binary_prefix : ∀ (paths : Finset (List Bool)),
  InformationTheory.IsPrefixFree ↑paths → ∑ p ∈ paths, (1 / 2) ^ p.length ≤ 1
RhoFloor.Track108.cyclic_tree : ∀ (paths : Finset (List Bool)),
  InformationTheory.IsPrefixFree ↑paths →
    ∀ (u D : ℝ),
      0 ≤ u →
        2 * D < 3 * u →
          (∀ p ∈ paths, 2 * ↑p.length ≤ D) → ∑ p ∈ paths, 2 ^ (5 * (u - ↑p.length) / 6) ≤ 2 ^ (23 * u / 24)
RhoFloor.Track108.many_clock : ∀ (s g : ℝ),
  s / 2048 ≤ g → s - 3 * g / 16 / 48 = s - g / 256 ∧ s - g / 256 ≤ 524287 * s / 524288
RhoFloor.Track108.conditional_clock : ∀ (s h j i : ℝ),
  0 ≤ s →
    h < s / 1024 →
      s / 512 ≤ j →
        s - j / 4 / 48 ≤ 524287 * s / 524288 ∧
          (3 * s / 2048 ≤ s - i → h + i ≤ s - s / 2048) ∧
            (s - i < 3 * s / 2048 → s / 2048 ≤ j - (s - i)) ∧ s - s / 16384 ≤ 524287 * s / 524288
RhoFloor.Track108.class_charge : ∀ (h q s j : ℕ),
  q = h + j → 1024 * h < s → 512 * j < s → 2 ^ h * 2 ^ (2 * q - h) * 2 ^ (2 * q) = 2 ^ (4 * q) ∧ 1024 * (4 * q) ≤ 12 * s
RhoFloor.Track108.low_clock : ∀ (s : ℝ),
  0 ≤ s → 79 * s / 80 + 12 * s / 1024 = (1 - 1 / 1280) * s ∧ (1 - 1 / 1280) * s ≤ 524287 * s / 524288
RhoFloor.Track108.pair_dispatch : ∀ (s g h j : ℝ),
  0 ≤ s →
    h = 2 * g →
      (if s / 2048 ≤ g then s - g / 256 else if s / 512 ≤ j then s - j / 192 else 79 * s / 80 + 4 * (h + j)) ≤
        524287 * s / 524288
@RhoFloor.Track108.consistent_class : ∀ {h q : ℕ}
  (H : RhoFloor.Track105.Cube q →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube h),
  Function.Surjective ⇑H → ∀ (b : RhoFloor.Track105.Cube h), Nat.card { p // H (p.1 + p.2) = b } = 2 ^ (2 * q - h)
@RhoFloor.Track108.layer_one : ∀ {X : Type} [inst : AddCommGroup X] (A B : X → RhoFloor.Track105.Bit)
  (α β : RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree 1 A →
    RhoFloor.Track105.Degree 1 B →
      (RhoFloor.Track105.Degree 2 fun x => A x * B x) ∧
        RhoFloor.Track105.Degree 1 fun x => A x * B x + (A x + α) * (B x + β)
RhoFloor.Track108.layer_two : ∀ (p q : ℝ), min p (2 * q) ≤ 2 * (p + q) / 3
RhoFloor.Track108.layer_three : ∀ (p q : ℝ), min (p + 2 * q / 3) (4 * q) ≤ 12 * (p + q) / 13
RhoFloor.Track108.gamma_next : ∀ (n : ℕ), RhoFloor.Track108.gamma (n + 1) = 4 / (5 - RhoFloor.Track108.gamma n)
RhoFloor.Track108.depth_step : ∀ (n : ℕ) (p q : ℝ),
  0 ≤ RhoFloor.Track108.gamma n ∧
    RhoFloor.Track108.gamma n < 1 ∧
      min (p + RhoFloor.Track108.gamma n * q) (4 * q) ≤ RhoFloor.Track108.gamma (n + 1) * (p + q)
RhoFloor.Track108.root_exists : ∃ z, z ≠ 0 ∧ z ≠ 1 ∧ z ^ 3 = 1
RhoFloor.Track108.cancel_outside : ∀ (z : RhoFloor.Track108.Four),
  z ^ 3 = 1 → ∀ (u v : ℕ), ((z ^ (v + u) * (z ^ v) ^ 2) ^ 2) ^ 2 = z ^ u
@RhoFloor.Track108.character_span : ∀ {n : ℕ} {T : Type} [Fintype T] (x : T → Fin n → Bool),
  Function.Injective x →
    ∀ (a : ℕ),
      n = 2 * a + 1 →
        ∀ (z : RhoFloor.Track108.Four),
          z ≠ 0 →
            z ≠ 1 →
              ∀ (W : Submodule RhoFloor.Track108.Four (T → RhoFloor.Track108.Four)),
                RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four a ≤ W →
                  (∀ f ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four a,
                      RhoFloor.Track105.character x z Finset.univ * f ∈ W) →
                    W = ⊤
@RhoFloor.Track108.tail_contradiction : ∀ {n : ℕ} {T : Type} [inst : Fintype T] (x : T → Fin n → Bool),
  Function.Injective x →
    ∀ (a e : ℕ),
      n = 2 * a + 1 →
        ∀ (z : RhoFloor.Track108.Four),
          z ≠ 0 →
            z ≠ 1 →
              ∀ (N c : ℝ),
                0 < N →
                  Real.log 16 ≤ c * Real.log N →
                    c * Real.log N ≤ ↑n →
                      ↑e < √(c * ↑n * Real.log N) / 8 →
                        RhoFloor.Track105.character x z Finset.univ ∈
                            RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four e →
                          2 ^ n / N ^ c < 2 ^ n - ↑(Fintype.card T)
@RhoFloor.Track108.interpolate_trit : ∀ {n : ℕ} {T : Type} (x : T → Fin n → Bool) (d : ℕ) (z : RhoFloor.Track108.Four)
  (f : T → ZMod 3) (a : ZMod 3),
  a ≠ 0 →
    RhoFloor.Track108.tritTest 0 f ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four d →
      RhoFloor.Track108.tritTest a f ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four d →
        RhoFloor.Track108.tritPhase z f ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four d
@RhoFloor.Track108.four_test_recovery : ∀ {n : ℕ} {T : Type} (x : T → Fin n → Bool) (d : ℕ)
  (z : RhoFloor.Track108.Four),
  z ^ 3 = 1 →
    ∀ (r t : T → ZMod 3) (a b : ZMod 3),
      a ≠ 0 →
        b ≠ 0 →
          RhoFloor.Track108.tritTest 0 r ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four d →
            RhoFloor.Track108.tritTest a r ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four d →
              RhoFloor.Track108.tritTest 0 t ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four d →
                RhoFloor.Track108.tritTest b t ∈ RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four d →
                  ∀ (offset : ℕ),
                    (∀ (y : T), (r y).val + 2 * (t y).val + offset ≡ 2 * {i | x y i = true}.card [MOD 3]) →
                      RhoFloor.Track105.character x z Finset.univ ∈
                        RhoFloor.Track105.lowSpace x RhoFloor.Track108.Four (6 * d)
@RhoFloor.Track108.easy_cosets : ∀ {Z : Type} [inst : Fintype Z] [Nonempty Z] (N c k ε mass : ℝ),
  0 < N →
    Real.log 16 ≤ c * Real.log N →
      ∀ (offsets : Z → ℝ),
        ∑ z, offsets z = ↑(Fintype.card Z) * 2 ^ k * mass →
          (∀ (z : Z), 2 ^ (ε * k) < offsets z → RhoFloor.Track108.fourTests N c) → mass ≤ 2 ^ (-(1 - ε) * k)
@RhoFloor.Track108.direction_count : ∀ {I : Type} [inst : Fintype I] (h ε mass : ℝ) (cover : I → ℝ),
  mass ≤ ∑ i, cover i → (∀ (i : I), cover i ≤ 2 ^ (-(1 - ε) * h)) → mass * 2 ^ ((1 - ε) * h) ≤ ↑(Fintype.card I)
RhoFloor.Track108.small_ball : ∀ (d k a b c : ℕ) (z : ℝ),
  0 < z →
    z ≤ 1 →
      b ≠ 0 →
        k ≤ d + 1 →
          b * (k - 1) ≤ c * d → (z + 1) ^ b ≤ 2 ^ a * z ^ c → ∑ j ∈ Finset.range k, ↑(d.choose j) ≤ 2 ^ (↑a * ↑d / ↑b)
RhoFloor.Track108.first_ball : ∀ (r w : ℕ),
  w ≤ r → 16 * (w - 1) < 5 * r → ∑ j ∈ Finset.range w, ↑(r.choose j) ≤ 2 ^ (9 * ↑r / 10)
RhoFloor.Track108.second_ball : ∀ (w τ : ℕ),
  τ ≤ w → 5 * (τ - 1) < w → ∑ j ∈ Finset.range τ, ↑(w.choose j) ≤ 2 ^ (3 * ↑w / 4)
RhoFloor.Track108.reverse_clock : ∀ (s b m r w τ : ℝ),
  b + m = s →
    s < 5 * r →
      s ≤ 16 * w →
        s ≤ 80 * τ →
          0 ≤ s → b + (m - r) + 9 * r / 10 ≤ 79 * s / 80 ∧ b + (m - w) + 3 * w / 4 ≤ 79 * s / 80 ∧ s - τ ≤ 79 * s / 80
@RhoFloor.Track108.triangular_mass : ∀ {s : ℕ} (idle : Fin s → RhoFloor.Track105.Cube s → Bool),
  (∀ (i : Fin s) (d e : RhoFloor.Track105.Cube s), (∀ j < i, d j = e j) → idle i d = idle i e) →
    ∀ (I : Finset (Fin s)), ∑ d, ∏ i ∈ I, RhoFloor.Track108.localMass idle i d = 2 ^ s
@RhoFloor.Track108.prefix_mass : ∀ {s : ℕ} (idle : Fin s → RhoFloor.Track105.Cube s → Bool),
  (∀ (i : Fin s) (d e : RhoFloor.Track105.Cube s), (∀ j < i, d j = e j) → idle i d = idle i e) →
    ∀ (I : Finset (Fin s)), ∑ d with ∀ i ∈ I, idle i d = true → d i = 0, 2 ^ {i ∈ I | idle i d = true}.card = 2 ^ s
@RhoFloor.Track108.full_mass : ∀ {s : ℕ} (idle : Fin s → RhoFloor.Track105.Cube s → Bool),
  (∀ (i : Fin s) (d e : RhoFloor.Track105.Cube s), (∀ j < i, d j = e j) → idle i d = idle i e) →
    ∑ d with ∀ (i : Fin s), idle i d = true → d i = 0, 2 ^ {i | idle i d = true}.card = 2 ^ s
@RhoFloor.Track108.prefix_cauchy : ∀ {X : Type} (D : Finset X) (u : X → ℝ),
  ↑D.card ^ 2 ≤ (∑ d ∈ D, 2 ^ u d) * ∑ d ∈ D, 2 ^ (-u d)
@RhoFloor.Track108.holder_cost : ∀ {X : Type} (D : Finset X) (u : X → ℝ) (width : ℝ),
  ∑ d ∈ D, 2 ^ u d ≤ 2 ^ width →
    ∑ d ∈ D, 2 ^ (23 * u d / 24) ≤ (2 ^ width) ^ (47 / 48) * (∑ d ∈ D, 2 ^ (-u d)) ^ (1 / 48)
RhoFloor.Track108.compress_three : ∀ (a b c : RhoFloor.Track105.Bit),
  (ZMod.val (a + b + c) + ZMod.val (1 + RhoFloor.Track108.carry a b c)) % 3 =
    (ZMod.val a + ZMod.val b + ZMod.val c + 1) % 3
RhoFloor.Track108.final_pair : ∀ (x y : RhoFloor.Track105.Bit),
  (ZMod.val x + ZMod.val y = 0 ↔ (x + 1) * (y + 1) = 1) ∧
    (ZMod.val x + ZMod.val y = 1 ↔ x + y = 1) ∧ (ZMod.val x + ZMod.val y = 2 ↔ x * y = 1)
RhoFloor.Track108.compress_step : ∀ (n : ℕ) (a b c : RhoFloor.Track105.Bit) (xs : List RhoFloor.Track105.Bit),
  RhoFloor.Track108.compress (n + 1) (a :: b :: c :: xs) =
    RhoFloor.Track108.compress n ((a + b + c) :: (1 + RhoFloor.Track108.carry a b c) :: xs)
RhoFloor.Track108.modular_gadget : ∀ (n : ℕ) (xs : List RhoFloor.Track105.Bit),
  xs.length = n + 2 →
    (RhoFloor.Track108.compress n xs).length = 2 ∧
      n + 1 = xs.length - 1 ∧
        (List.map ZMod.val (RhoFloor.Track108.compress n xs)).sum % 3 = ((List.map ZMod.val xs).sum + n) % 3
RhoFloor.Track108.leaf_shape : (∀ (p : RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
    ↑(RhoFloor.Track108.leafKey p) = ZMod.val p.1 + ZMod.val p.2) ∧
  ∀ (i : Fin 3), {p | RhoFloor.Track108.leafKey p = i}.card = if i = 1 then 2 else 1
RhoFloor.Track108.tree_size : ∀ (m : ℕ), Fintype.card (Fin m → Fin 3) = 3 ^ m
RhoFloor.Track108.leaf_fiber : ∀ (m : ℕ) (key : Fin m → Fin 3),
  {p | ∀ (i : Fin m), RhoFloor.Track108.leafKey (p i) = key i}.card = 2 ^ {i | key i = 1}.card
@RhoFloor.Track108.label_set : ∀ {m : ℕ} (S : Finset (Fin m)) (x : ↥(Finset.univ \ S) → Bool),
  {i | RhoFloor.Track108.label S x i = 1} = S
RhoFloor.Track108.leaf_distribution : ∀ (m j : ℕ), {k | {i | k i = 1}.card = j}.card = m.choose j * 2 ^ (m - j)
@RhoFloor.Track108.independent_moment : ∀ {X Y K : Type} [inst : Fintype X] [inst_1 : Fintype Y] [Fintype K]
  [Nonempty Y] (g : ℕ) (e : X ≃ (Fin g → Y) × K) (w : Y → ℝ) (q : ℝ),
  ∑ y, w y = ↑(Fintype.card Y) * q → ∑ x, ∏ i, w ((e x).1 i) = ↑(Fintype.card X) * q ^ g
RhoFloor.Track108.pair_law : {x | x = (0, 0)}.card * 4 = Fintype.card (RhoFloor.Track105.Bit × RhoFloor.Track105.Bit) ∧
  (∑ x, if x = (0, 0) then 1 / 2 else 1) = ↑(Fintype.card (RhoFloor.Track105.Bit × RhoFloor.Track105.Bit)) * (7 / 8) ∧
    (∑ x, if x = 0 then 1 / 2 else 1) = ↑(Fintype.card RhoFloor.Track105.Bit) * (3 / 4)
@RhoFloor.Track108.negative_moment : ∀ {X Y K : Type} [inst : Fintype X] [inst_1 : Fintype Y] [Fintype K] [Nonempty Y]
  (D : Finset X) (g : ℕ) (e : X ≃ (Fin g → Y) × K) (flag : Y → Prop) (u : X → ℕ) (q : ℝ),
  (∑ y, if flag y then 1 / 2 else 1) = ↑(Fintype.card Y) * q →
    (∀ x ∈ D, {i | flag ((e x).1 i)}.card ≤ u x) → ∑ x ∈ D, 2 ^ (-↑(u x)) ≤ ↑(Fintype.card X) * q ^ g
RhoFloor.Track108.moment_powers : 2 ^ 3 * 7 ^ 16 < 8 ^ 16 ∧ 2 * 3 ^ 4 < 4 ^ 4
RhoFloor.Track108.rate_78 : 7 / 8 ≤ 2 ^ (-3 / 16)
RhoFloor.Track108.rate_34 : 3 / 4 ≤ 2 ^ (-1 / 4)
@RhoFloor.Track108.holder_saving : ∀ {X : Type} (D : Finset X) (u : X → ℝ) (s loss : ℝ),
  ∑ d ∈ D, 2 ^ u d ≤ 2 ^ s → ∑ d ∈ D, 2 ^ (-u d) ≤ 2 ^ (s - loss) → ∑ d ∈ D, 2 ^ (23 * u d / 24) ≤ 2 ^ (s - loss / 48)
@RhoFloor.Track108.prefix_saving : ∀ {X : Type} (D : Finset X) (u : X → ℝ) (s : ℝ),
  ∑ d ∈ D, 2 ^ u d ≤ 2 ^ s → ∑ d ∈ D, 2 ^ (-u d) ≤ 2 ^ (s - s / 8192) → ↑D.card ≤ 2 ^ (s - s / 16384)
@RhoFloor.Track108.class_mixture : ∀ {B : Type} (high : Finset B) (weight charge : B → ℝ) (q : ℝ),
  0 ≤ q → ∑ b ∈ high, weight b ≤ 1 → (∀ b ∈ high, charge b ≤ weight b * q) → ∑ b ∈ high, charge b ≤ q
@RhoFloor.Track108.prefix_charge : ∀ {P D : Type} [inst : Fintype P] [inst_1 : Fintype D] {B W : Type} (extend : P → D)
  (cls : D → B) (pre : D → W) (keys : P → B × W),
  Function.Injective keys → (∀ (p : P), (cls (extend p), pre (extend p)) = keys p) → Fintype.card P ≤ Fintype.card D
@RhoFloor.Track108.greedy_pack : ∀ {X : Type} (A : Finset X) (ball : X → Finset X) (B : ℕ),
  (∀ (x : X), x ∈ ball x) →
    (∀ (x y : X), x ∈ ball y → y ∈ ball x) →
      (∀ (x : X), (ball x).card ≤ B) → ∃ P ⊆ A, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → x ∉ ball y) ∧ A.card ≤ P.card * B
@RhoFloor.Track108.four_cauchy : ∀ {k : ℕ} (p : Fin k → ℝ),
  (∑ i, 2 * p i * (1 - p i)) ^ 2 ≤ 2 * ↑k * ∑ i, 2 * p i ^ 2 * (1 - p i) ^ 2
@RhoFloor.Track108.four_offsets : ∀ {X : Type} {k : ℕ} (p : Fin k → ℝ) (draw : Finset X) (good : X → Prop)
  (score : X → ℝ) (target : ℝ),
  0 < draw.card →
    0 < k →
      ↑draw.card * ∑ i, 2 * p i ^ 2 * (1 - p i) ^ 2 = ∑ x ∈ draw, score x →
        ∑ x ∈ draw with ¬good x, score x ≤ ↑draw.card * target →
          4 * ↑k * target < (∑ i, 2 * p i * (1 - p i)) ^ 2 → 0 ≤ target → ∃ x ∈ draw, good x ∧ target < score x
RhoFloor.Track108.fair_step : ∀ (n : ℕ) (r : ZMod 3),
  RhoFloor.Track108.signWalk (n + 1) r = RhoFloor.Track108.signWalk n (r - 1) + RhoFloor.Track108.signWalk n (r + 1)
RhoFloor.Track108.three_eighths : ∀ (n : ℕ), 3 ≤ n → ∀ (r : ZMod 3), 8 * RhoFloor.Track108.signWalk n r ≤ 3 * 2 ^ n
RhoFloor.Track108.simultaneous_trits : ∀ (n a b : ℕ), 0 < n → 8 * a ≤ 3 * n → 8 * b ≤ 3 * n → a + b < n
RhoFloor.Track108.recover_trit : ∀ (u v shift : ZMod 3),
  shift ≠ 0 → (u = 0 ↔ v = 0) → (u + shift = 0 ↔ v + shift = 0) → u = v
RhoFloor.Track108.delta_gate : ∀ (A B α β : RhoFloor.Track105.Bit), A * B + (A + α) * (B + β) = β * A + α * B + α * β
RhoFloor.Track108.active_pin : ∀ (A B α β z d : RhoFloor.Track105.Bit),
  (α, β) ≠ (0, 0) → (z = A * B ∧ z + d = (A + α) * (B + β) ↔ d = β * A + α * B + α * β ∧ z = d * if α = 1 then A else B)
RhoFloor.Track108.inactive_pin : ∀ (A B z d : RhoFloor.Track105.Bit), z = A * B ∧ z + d = A * B ↔ z = A * B ∧ d = 0
@RhoFloor.Track108.fresh_span : ∀ {X : Type} (g h : X → RhoFloor.Track105.Bit),
  (∃ u v, g u + h u ≠ g v + h v) →
    ¬∃ old a b c, ∀ (u : X) (x y : RhoFloor.Track105.Bit), (h u + x) * y = old u + a * x + b * y + c * ((g u + x) * y)
RhoFloor.Track108.greedy_next : ∀ (u t v : RhoFloor.Track105.Bit) (x y : ℕ → RhoFloor.Track105.Bit) (i : ℕ),
  RhoFloor.Track108.greedyTrace u t v x y (i + 1) = (RhoFloor.Track108.greedyTrace u t v x y i + x i) * y i
RhoFloor.Track108.greedy_obstruction : ∀ (i : ℕ) (u : RhoFloor.Track105.Bit) (x : ℕ → RhoFloor.Track105.Bit),
  have G := fun v => RhoFloor.Track108.greedyTrace u 0 v x (fun x => 1) i;
  have H := fun v => RhoFloor.Track108.greedyTrace u 1 v x (fun x => 1) i;
  (∀ (v : RhoFloor.Track105.Bit), G v + H v = v) ∧
    (¬∃ old a b c, ∀ (v X Y : RhoFloor.Track105.Bit), (H v + X) * Y = old v + a * X + b * Y + c * ((G v + X) * Y)) ∧
      1 + 2 * i = 2 * (i + 1) - 1
RhoFloor.Track108.low_suffix : ∀ (s r : ℕ), 5 * r ≤ s → 40 * (s - 7 * s / 8 + 4 * r) ≤ 37 * s + 40
@RhoFloor.Track108.checked_trace : ∀ {s : ℕ} {G : Type}
  (gate : Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit),
  (∀ (i : Fin s) (z w : RhoFloor.Track105.Cube s), (∀ j < i, z j = w j) → gate i z = gate i w) →
    ∀ (read : RhoFloor.Track105.Cube s → G) (run : G → RhoFloor.Track105.Cube s),
      (∀ (b : G), read (run b) = b → ∀ (i : Fin s), run b i = gate i (run b)) →
        (∀ (z : RhoFloor.Track105.Cube s), (∀ (i : Fin s), z i = gate i z) → run (read z) = z) → ∃! b, read (run b) = b
@RhoFloor.Track108.guessed_characters : ∀ {G : Type} [inst : AddCommGroup G]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit G] [inst_2 : Fintype G]
  [inst_3 : Fintype (Module.Dual RhoFloor.Track105.Bit G)] (check : G → G) (cost : G → ℤ) (b : G),
  (∀ (g : G), check g = g ↔ g = b) →
    ∑ g, ∑ φ, cost g * (RhoFloor.Track105.signBit (φ (check g)) * RhoFloor.Track105.signBit (φ g)) =
      cost b * ↑(Fintype.card (Module.Dual RhoFloor.Track105.Bit G))
RhoFloor.Track108.shear : ∀ (A B α β : RhoFloor.Track105.Bit),
  A * B = (A + B + 1) * B ∧
    A * B = B * A ∧ ((α, β) = (0, 0) ↔ (α + β, β) = (0, 0)) ∧ ((α, β) = (0, 0) ↔ (β, α) = (0, 0))
RhoFloor.Track108.orient_raw : ∀ (α β : RhoFloor.Track105.Bit), α = 1 ∨ α = 0 ∧ (β = 1 ∨ β = 0)
RhoFloor.Track108.absorb : ∀ (l c a b d e : RhoFloor.Track105.Bit),
  RhoFloor.Track108.binaryWeight l c ≠ 0 →
    l * c = c ∧ (a * l + b * c) * (d * l + e * c) = a * d * l + (a * e + b * d + b * e) * c
RhoFloor.Track108.return_binary : ∀ (u v : RhoFloor.Track105.Bit),
  ∑ l, ∑ c, RhoFloor.Track108.binaryWeight l c * RhoFloor.Track105.signBit (u * l + v * c) =
    2 * RhoFloor.Track108.binaryWeight v u
RhoFloor.Track108.return_unary : ∀ (u : RhoFloor.Track105.Bit),
  ∑ l, RhoFloor.Track108.unaryWeight 2 l * RhoFloor.Track105.signBit (u * l) = RhoFloor.Track108.unaryWeight 3 u
RhoFloor.Track108.restore : ∀ (j : ℤ) (x : RhoFloor.Track105.Bit),
  RhoFloor.Track108.unaryWeight j x * RhoFloor.Track108.unaryWeight j (1 + x) = j
RhoFloor.Track108.even_six : ∀ (j : ℤ) (h : ℕ),
  j = 2 ∨ j = 3 → h ≤ 6 → h % 2 = 0 → j ^ (6 - h) = RhoFloor.Track108.block j h
RhoFloor.Track108.five_unary : ∀ (j : ℤ) (k : ℕ),
  j = 2 ∨ j = 3 → k ≤ 5 → j * j ^ (5 - k) = RhoFloor.Track108.block j (k + k % 2) * j ^ (k % 2)
@RhoFloor.Track108.radical_shift : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {f : ℕ} (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f) (a b : RhoFloor.Track105.Cube f)
  (L : Module.Dual RhoFloor.Track105.Bit X) (u : ↥(P.prod Q).ker) (x : X),
  RhoFloor.Track108.quad P Q a b L (x + ↑u) = RhoFloor.Track108.quad P Q a b L x + L ↑u
@RhoFloor.Track108.radical_rank : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {f : ℕ} [FiniteDimensional RhoFloor.Track105.Bit X] (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f),
  Module.finrank RhoFloor.Track105.Bit X ≤ Module.finrank RhoFloor.Track105.Bit ↥(P.prod Q).ker + 2 * f
@RhoFloor.Track108.frequency_test : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {f d : ℕ} [inst_2 : Fintype X]
  (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f) (a b : RhoFloor.Track105.Cube f)
  (L : Module.Dual RhoFloor.Track105.Bit X) (Y : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube d)
  (w : Module.Dual RhoFloor.Track105.Bit (RhoFloor.Track105.Cube d)),
  ∑ x, RhoFloor.Track105.signBit (RhoFloor.Track108.quad P Q a b L x + w (Y x)) ≠ 0 →
    (Y ∘ₗ (P.prod Q).ker.subtype).dualMap w = -L ∘ₗ (P.prod Q).ker.subtype
@RhoFloor.Track108.frequency_dimension : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {f d : ℕ} [FiniteDimensional RhoFloor.Track105.Bit X]
  (P Q : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube f)
  (Y : X →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube d),
  Module.finrank RhoFloor.Track105.Bit ↥(Y ∘ₗ (P.prod Q).ker.subtype).dualMap.ker ≤
    d - Module.finrank RhoFloor.Track105.Bit ↥Y.range + 2 * f
RhoFloor.Track108.three_rows : ∀ (α t p A l : RhoFloor.Track105.Bit),
  (RhoFloor.Track108.scanTest α t p A l ↔ p = t * A + α * l) ∧
    (RhoFloor.Track108.scanTest α t p A l → RhoFloor.Track108.propagate α t p A l = if α = 0 then 0 else l * (A + α)) ∧
      (t = 0 → (t * A + α * l = 0 ↔ α = 0 ∨ l = 0))
RhoFloor.Track108.reverse_step : ∀ (α β t p A B l u v : RhoFloor.Track105.Bit),
  (α = 0 → β = 0 ∧ u = 0 ∧ v = 0) →
    RhoFloor.Track108.scanTest α t p A l →
      have q := RhoFloor.Track108.propagate α t p A l;
      (t + l) * (A * (B + u)) + l * ((A + α) * (B + β + v)) = p * B + β * q + (p + q) * u + q * v
@RhoFloor.Track108.transpose_scan : ∀ {m : ℕ} (E : Fin m → RhoFloor.Track105.Cube m) (x p : RhoFloor.Track105.Cube m),
  RhoFloor.Track108.dot (RhoFloor.Track108.pushRow E p) x = ∑ i, p i * RhoFloor.Track108.dot (E i) x
@RhoFloor.Track108.reverse_phase : ∀ {m : ℕ} (E : Fin m → RhoFloor.Track105.Cube m)
  (c₀ c₁ z₀ z₁ p v t l B β : RhoFloor.Track105.Cube m),
  t = c₀ + c₁ + RhoFloor.Track108.pushRow E p →
    l = c₁ + RhoFloor.Track108.pushRow E v →
      (∀ (i : Fin m),
          (t i + l i) * z₀ i + l i * z₁ i =
            p i * B i + β i * v i + (p i + v i) * RhoFloor.Track108.dot (E i) z₀ +
              v i * RhoFloor.Track108.dot (E i) z₁) →
        RhoFloor.Track108.dot c₀ z₀ + RhoFloor.Track108.dot c₁ z₁ = ∑ i, (p i * B i + β i * v i)
RhoFloor.Track108.stopped_depth : ∀ (m τ i skips : ℕ),
  i ≤ m → skips ≤ i → i = 0 ∨ τ ≤ skips + (m - i) + 1 → i - skips ≤ m - τ + 1 ∧ (τ ≤ skips → i - skips ≤ m - τ)
RhoFloor.Track108.stopped_leaves : ∀ (m τ : ℕ) (paths : Finset (List Bool)),
  InformationTheory.IsPrefixFree ↑paths → (∀ p ∈ paths, p.length ≤ m - τ + 1) → ↑paths.card ≤ 2 * 2 ^ (m - τ)
RhoFloor.Track108.thresholds : ∀ (s r : ℕ),
  1 ≤ s →
    s < 5 * r →
      have w := (s + 15) / 16;
      have τ := (s + 79) / 80;
      1 ≤ τ ∧ τ ≤ w ∧ w ≤ r ∧ 16 * (w - 1) < 5 * r ∧ 5 * (τ - 1) < w ∧ s ≤ 80 * τ ∧ s ≤ 8 * r ∧ s ≤ 20 * w
RhoFloor.Track108.entropy_powers : 16 ^ 160 < 2 ^ 144 * (5 ^ 5 * 11 ^ 11) ^ 10 ∧ 5 ^ 20 < 2 ^ 15 * 4 ^ 16
RhoFloor.Track108.clause_gap : ∀ (a b c z : RhoFloor.Track105.Bit),
  RhoFloor.Track108.value (a * b * c) ≤ RhoFloor.Track108.penalty a b c z ∧
    RhoFloor.Track108.penalty a b c (a * b) = RhoFloor.Track108.value (a * b * c) ∧
      2 * RhoFloor.Track108.penalty a b c z =
        -RhoFloor.Track108.value a - RhoFloor.Track108.value b + RhoFloor.Track108.value c +
                  3 * RhoFloor.Track108.value z -
                RhoFloor.Track108.value (a + b) +
              2 * RhoFloor.Track108.value (a + z) +
            2 * RhoFloor.Track108.value (b + z) -
          RhoFloor.Track108.value (z + c)
@RhoFloor.Track108.route_shift : ∀ {X I : Type} (old new : X → I → RhoFloor.Track105.Bit) (slot : I),
  (∀ (x : X) (i : I), i ≠ slot → new x i = old x i) →
    ∀ (bits : X → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit)
      (first last : RhoFloor.Track105.Bit → RhoFloor.Track105.Bit),
      (∀ (x : X), old x slot = first (bits x).1) →
        (∀ (x : X), new x slot = last (bits x).2) →
          ∀ (tag tag' : RhoFloor.Track105.Bit),
            Fintype.card (RhoFloor.Track105.Bit × RhoFloor.Track105.Bit) = 4 ∧
              ∀ (y : RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
                ∃ δ, ∀ (x : X), bits x = y → (tag', new x) = (tag, old x) + δ
RhoFloor.Track108.travel_cons : ∀ (x y : RhoFloor.Track105.Bit) (ys : List RhoFloor.Track105.Bit),
  RhoFloor.Track108.travel x (y :: ys) = RhoFloor.Track108.value (x + y) + RhoFloor.Track108.travel y ys
RhoFloor.Track108.route_cost : ∀ (x : RhoFloor.Track105.Bit) (ys : List RhoFloor.Track105.Bit),
  RhoFloor.Track108.value (x + ys.getLastD x) ≤ RhoFloor.Track108.travel x ys
RhoFloor.Track108.routed_clause : ∀ (a b c z : RhoFloor.Track105.Bit) (A B C : List RhoFloor.Track105.Bit),
  RhoFloor.Track108.value (A.getLastD a * B.getLastD b * C.getLastD c) ≤
    RhoFloor.Track108.travel a A + RhoFloor.Track108.travel b B + RhoFloor.Track108.travel c C +
      RhoFloor.Track108.penalty a b c z
RhoFloor.Track108.honest_route : ∀ (x : RhoFloor.Track105.Bit) (n : ℕ),
  RhoFloor.Track108.travel x (List.replicate n x) = 0
@RhoFloor.Track108.routed_sound : ∀ {S I : Type} [inst : Fintype S] [inst_1 : Fintype I] [Nonempty S] (fail : S → Bool)
  (cost : S → I → ℤ),
  (∀ (x : S) (i : I), 0 ≤ cost x i) →
    (∀ (x : S), fail x = true → ∃ i, 1 ≤ cost x i) →
      Fintype.card S ≤ 2 * {x | fail x = true}.card → 1 / 2 ≤ (∑ x, ∑ i, ↑(cost x i)) / ↑(Fintype.card S)
RhoFloor.Track108.routed_witness : RhoFloor.Track108.penalty 1 1 0 1 = 0 ∧
  RhoFloor.Track108.penalty 1 1 1 1 = 1 ∧ RhoFloor.Track108.travel 1 [1, 0, 0] = 1
@RhoFloor.Track108.reverse_solution : ∀ {m : ℕ}
  (step :
    Fin m → (Fin m → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit) → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
  (∀ (i : Fin m) (x y : Fin m → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
      (∀ (j : Fin m), i < j → x j = y j) → step i x = step i y) →
    ∃! x, ∀ (i : Fin m), x i = step i x
@RhoFloor.Track108.reverse_masks : ∀ {m : ℕ} (E : Fin m → RhoFloor.Track105.Cube m)
  (c₀ c₁ A α : RhoFloor.Track105.Cube m),
  (∀ (j i : Fin m), j ≤ i → E j i = 0) →
    ∃! x,
      ∀ (i : Fin m),
        have t := c₀ i + c₁ i + RhoFloor.Track108.pushRow E (fun j => (x j).1) i;
        have l := c₁ i + RhoFloor.Track108.pushRow E (fun j => (x j).2) i;
        RhoFloor.Track108.scanTest (α i) t (x i).1 (A i) l ∧
          (x i).2 = RhoFloor.Track108.propagate (α i) t (x i).1 (A i) l
RhoFloor.Track108.two_copies : ∀ (f u v prediction : Bool),
  RhoFloor.Track108.miss prediction f ≤
    RhoFloor.Track108.miss u f + RhoFloor.Track108.miss v f +
      if prediction = true then RhoFloor.Track108.miss u true else RhoFloor.Track108.miss v false
RhoFloor.Track108.shared_failure : ∀ (f u v prediction : Bool),
  RhoFloor.Track108.miss prediction f ≤
    (if u = f ∧ v = f then 0 else 1) +
      if prediction = true then RhoFloor.Track108.miss u true else RhoFloor.Track108.miss v false
RhoFloor.Track108.perfect_extension : ∀ (f : Bool),
  (RhoFloor.Track108.miss f f + RhoFloor.Track108.miss f f +
      if f = true then RhoFloor.Track108.miss f true else RhoFloor.Track108.miss f false) =
    0
@RhoFloor.Track108.universal_selector : ∀ {X : Type} [inst : Fintype X] [Nonempty X] (target u v choose : X → Bool)
  (cost : X → ℕ),
  (∀ (x : X),
      ((if u x = target x ∧ v x = target x then 0 else 1) +
          if choose x = true then RhoFloor.Track108.miss (u x) true else RhoFloor.Track108.miss (v x) false) ≤
        cost x) →
    ∀ (small : Finset X),
      7 * (Fintype.card X - small.card) ≤ 16 * ∑ x, RhoFloor.Track108.miss (choose x) (target x) →
        4 * ∑ x, cost x < Fintype.card X → 3 * Fintype.card X < 7 * small.card
RhoFloor.Track108.small_leaf_mass : ∀ (U large small : ℝ),
  large + small = 1 → 7 * large / 16 ≤ U → U < 1 / 4 → 3 / 7 < small
RhoFloor.Track108.padded_leaves : ∀ (r N k overhead leaves : ℕ),
  N ≤ r + overhead → 3 * 2 ^ r < 7 * (leaves * 2 ^ k) → 2 ^ N < leaves * 2 ^ (k + overhead + 2)
@RhoFloor.Track108.query_obstruction : ∀ {X : Type} [inst : Fintype X] (queries : Finset X)
  (accept : (X → Bool) → Prop),
  (accept fun x => false) →
    (∀ (f g : X → Bool), accept f → (∀ x ∈ queries, g x = f x) → accept g) →
      (∀ (f : X → Bool), Fintype.card X ≤ 2 * {x | f x = true}.card → ¬accept f) → Fintype.card X < 2 * queries.card
RhoFloor.Track108.discount_add : ∀ (m n : ℕ),
  RhoFloor.Track108.discount (m + n) = RhoFloor.Track108.discount m * RhoFloor.Track108.discount n
RhoFloor.Track108.rounded_upper : ∀ (u p : ℕ),
  RhoFloor.Track108.bracket u p → RhoFloor.Track108.discount p ≤ ↑u / 10000000
RhoFloor.Track108.paid : ∀ (u v p : ℕ),
  0 < v → u ^ 2000 < 2 ^ p * v ^ 2000 → RhoFloor.Track108.discount p * (↑u / ↑v) < 1
RhoFloor.Track108.rank_two_price : RhoFloor.Track108.discount (465 + 1056) +
    RhoFloor.Track108.discount (465 + 1056 + 1056) <
  1
RhoFloor.Track108.rank_three_price : RhoFloor.Track108.discount (465 + 766) +
    RhoFloor.Track108.discount (465 + 766 + (766 + 1056)) <
  1
RhoFloor.Track108.unary_price : 2 * RhoFloor.Track108.discount 3544 + 2 * RhoFloor.Track108.discount (3544 + 1000) < 1
RhoFloor.Track108.fibonacci_price : RhoFloor.Track108.discount 1400 + RhoFloor.Track108.discount (1400 + 1400) < 1
RhoFloor.Track108.paid_tree : ∀ (work : ℕ → ℝ → ℝ),
  (∀ (v : ℝ), work 0 v ≤ 2 ^ v) →
    (∀ (n : ℕ) (v : ℝ),
        work (n + 1) v ≤ 2 ^ v ∨
          ∃ J child, work (n + 1) v ≤ ∑ j ∈ J, work n (child j) ∧ ∑ j ∈ J, 2 ^ (child j - v) ≤ 1) →
      ∀ (n : ℕ) (v : ℝ), work n v ≤ 2 ^ v
RhoFloor.Track108.partition_cons : ∀ (t : List Bool → Bool) (past : List Bool) (w : ℕ) (b : Bool) (bs : List Bool),
  RhoFloor.Track108.partitionBits t past w (b :: bs) =
    if t past = false ∧ 0 < w then
      have z := RhoFloor.Track108.partitionBits t (b :: past) (w - 1) bs;
      (b :: z.1, z.2)
    else
      have z := RhoFloor.Track108.partitionBits t (b :: past) w bs;
      (z.1, b :: z.2)
RhoFloor.Track108.partition_nil : ∀ (t : List Bool → Bool) (past : List Bool) (w : ℕ),
  RhoFloor.Track108.partitionBits t past w [] = ([], [])
RhoFloor.Track108.stats_cons : ∀ (t : List Bool → Bool) (past : List Bool) (b : Bool) (bs : List Bool),
  RhoFloor.Track108.zeroStats t past (b :: bs) =
    have z := RhoFloor.Track108.zeroStats t (b :: past) bs;
    if t past = true then z else (z.1 + 1, z.2 + if b = true then 0 else 1)
RhoFloor.Track108.stream_unique : ∀ (t : List Bool → Bool) (past : List Bool) (w : ℕ),
  Function.Injective (RhoFloor.Track108.partitionBits t past w)
RhoFloor.Track108.stream_size : ∀ (t : List Bool → Bool) (past p : List Bool) (w : ℕ),
  have z := RhoFloor.Track108.partitionBits t past w p;
  have a := RhoFloor.Track108.zeroStats t past p;
  z.1.length = min w a.1 ∧ z.2.length + z.1.length = p.length ∧ List.count false z.1 ≤ a.2
RhoFloor.Track108.mask_partition : ∀ (t : List Bool → Bool) (p : List Bool) (w τ : ℕ),
  have a := RhoFloor.Track108.zeroStats t [] p;
  have z := RhoFloor.Track108.partitionBits t [] w p;
  (a.2 < τ ↔ a.1 < w ∧ a.2 < τ ∨ w ≤ a.1 ∧ a.2 < τ) ∧
    ¬(a.1 < w ∧ w ≤ a.1) ∧ (w ≤ a.1 → a.2 < τ → z.1.length = w ∧ z.2.length = p.length - w ∧ List.count false z.1 < τ)
RhoFloor.Track108.pattern_count : ∀ (d k : ℕ), {s | s.card < k}.card ≤ ∑ j ∈ Finset.range k, d.choose j
@RhoFloor.Track108.sparse_stream : ∀ {m r : ℕ} (S : Finset (RhoFloor.Track105.Cube m)) (w : ℕ)
  (pattern : RhoFloor.Track105.Cube m → Finset (Fin r))
  (free : RhoFloor.Track105.Cube m → RhoFloor.Track105.Cube (m - r)),
  (∀ p ∈ S, (pattern p).card < w) →
    (Function.Injective fun p => (pattern p, free p)) → S.card ≤ (∑ j ∈ Finset.range w, r.choose j) * 2 ^ (m - r)
RhoFloor.Track108.cell_exact : ∀ (A B α β z d : RhoFloor.Track105.Bit),
  RhoFloor.Track108.cell A B α β z d ↔ z = A * B ∧ z + d = (A + α) * (B + β)
@RhoFloor.Track108.pair_sum : ∀ {s : ℕ} (A B α β g h : Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit),
  RhoFloor.Track108.triangular g →
    RhoFloor.Track108.triangular h →
      (∀ (i : Fin s) (z : RhoFloor.Track105.Cube s), g i z = A i z * B i z) →
        (∀ (i : Fin s) (z d : RhoFloor.Track105.Cube s), h i (z + d) = (A i z + α i d) * (B i z + β i d)) →
          ∀ (F : RhoFloor.Track105.Cube s → RhoFloor.Track105.Cube s → ℤ),
            ∃ u v,
              (∀ (i : Fin s), u i = g i u) ∧
                (∀ (i : Fin s), v i = h i v) ∧
                  (∑ d,
                      ∑ z,
                        if ∀ (i : Fin s), RhoFloor.Track108.cell (A i z) (B i z) (α i d) (β i d) (z i) (d i) then
                          F z (z + d)
                        else 0) =
                    F u v
@RhoFloor.Track108.triangular_substitution : ∀ {s : ℕ} {G : Type} (read : RhoFloor.Track105.Cube s → G)
  (gate : Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit)
  (sub : G → Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit),
  RhoFloor.Track108.triangular gate →
    (∀ (g : G), RhoFloor.Track108.triangular (sub g)) →
      (∀ (i : Fin s) (z : RhoFloor.Track105.Cube s), sub (read z) i z = gate i z) →
        ∃ run,
          (∀ (g : G) (i : Fin s), run g i = sub g i (run g)) ∧
            (∃! g, read (run g) = g) ∧ ∀ (g : G), read (run g) = g → ∀ (i : Fin s), run g i = gate i (run g)
RhoFloor.Track108.one_raw_form : ∀ (A B α β u v : RhoFloor.Track105.Bit),
  (α = 0 → u = 0 ∧ v = 0) →
    α = 1 ∧ (A + α) * (B + β + v) = (A + 1) * (B + β + v) ∨
      α = 0 ∧ β = 1 ∧ A * (B + u) = B * A ∧ (A + α) * (B + β + v) = (B + 1) * A ∨
        α = 0 ∧ β = 0 ∧ A * (B + u) = A * B ∧ (A + α) * (B + β + v) = A * B
RhoFloor.Track108.verifier_clock : ∀ (c : ℝ),
  0 ≤ c →
    c < 524288 / 524287 →
      ∃ ε, 0 < ε ∧ ∀ (n s : ℕ), s ≤ ⌊c * ↑n⌋₊ → max (2287 * ↑s / 2766) (524287 * ↑s / 524288) ≤ (1 - ε) * ↑n
RhoFloor.Track108.unary_gap : ∀ (m N overhead cost ε : ℝ),
  cost ≤ (1 - ε) * N → N - m + overhead ≤ ε * N / 2 → 2 * Real.log m ≤ ε * N → cost + overhead ≤ m - Real.log m
RhoFloor.Track108.hierarchy_transfer : ∀ (C : ℕ → Type) (size : (n : ℕ) → C n → ℕ)
  (eval : (n : ℕ) → C n → RhoFloor.Track105.Cube n → RhoFloor.Track105.Bit) (ENP : Set RhoFloor.Track108.Language),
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
                          ∀ (n s : ℕ), s ≤ ⌊↑q * ↑n⌋₊ → max (2287 * ↑s / 2766) (524287 * ↑s / 524288) ≤ (1 - ε) * ↑n) →
                      RhoFloor.Track108.accepts C size eval N score q ∈ fast) →
                (∀ L ∈ fast, ¬∀ᶠ (m : ℕ) in Filter.atTop, yes m ↔ L m) →
                  ∀ (c : ℝ), 0 ≤ c → c < 524288 / 524287 → ¬ENP ⊆ {V | RhoFloor.Track108.MCAt C size eval c V}
RhoFloor.Track108.binary_inverse : ∀ (l c : RhoFloor.Track105.Bit),
  ∑ t, RhoFloor.Track108.binaryWeight t.2 t.1 * RhoFloor.Track105.signBit (t.1 * l + t.2 * c) =
    2 * RhoFloor.Track108.binaryWeight l c
RhoFloor.Track108.unary_inverse : ∀ (l : RhoFloor.Track105.Bit),
  ∑ t, RhoFloor.Track108.unaryWeight 3 t * RhoFloor.Track105.signBit (t * l) = 2 * RhoFloor.Track108.unaryWeight 2 l
@RhoFloor.Track108.second_pass : ∀ {X : Type} [inst : Fintype X] {p q : ℕ} (L C : X → RhoFloor.Track105.Cube p)
  (U : X → RhoFloor.Track105.Cube q) (phase : X → ℤ),
  2 ^ (p + q) *
      ∑ x,
        (phase x * ∏ i, RhoFloor.Track108.binaryWeight (L x i) (C x i)) * ∏ j, RhoFloor.Track108.unaryWeight 2 (U x j) =
    ∑ t,
      ∑ v,
        ((∏ i, RhoFloor.Track108.binaryWeight (t i).2 (t i).1) * ∏ j, RhoFloor.Track108.unaryWeight 3 (v j)) *
          ∑ x, phase x * RhoFloor.Track105.signBit (∑ i, ((t i).1 * L x i + (t i).2 * C x i) + ∑ j, v j * U x j)
RhoFloor.Track108.cyclic_example : {p | p.1 = p.2 * p.2 ∧ p.2 = p.1 * p.2}.card = 2
RhoFloor.Track108.translated_example : ∑ p, RhoFloor.Track105.signBit (p.1 * p.2 + (p.1 + 1) * p.2) = 0 ∧
  ∑ p, RhoFloor.Track105.signBit (p.1 * p.2) = 2
RhoFloor.Track108.gate_expansion : ∀ (z a b : RhoFloor.Track105.Bit),
  ∑ t, RhoFloor.Track108.coeff t * RhoFloor.Track105.signBit (t.1 * z + t.2.1 * a + t.2.2 * b) =
    if z = a * b then 4 else 0
@RhoFloor.Track108.affine_expansion : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {s : ℕ} (Z A B : Fin s → Module.Dual RhoFloor.Track105.Bit X)
  (z a b : RhoFloor.Track105.Cube s) (L : Module.Dual RhoFloor.Track105.Bit X) (c : RhoFloor.Track105.Bit) (x : X),
  ∑ t, RhoFloor.Track108.amplitude z a b c t * RhoFloor.Track105.signBit ((RhoFloor.Track108.systemRows Z A B L t) x) =
    if ∀ (i : Fin s), (Z i) x + z i = ((A i) x + a i) * ((B i) x + b i) then RhoFloor.Track105.signBit (L x + c) * 4 ^ s
    else 0
@RhoFloor.Track108.system_walsh : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} (Z A B : Fin s → Module.Dual RhoFloor.Track105.Bit X) (z a b : RhoFloor.Track105.Cube s)
  (L : Module.Dual RhoFloor.Track105.Bit X) (c : RhoFloor.Track105.Bit) [inst_2 : Fintype X] (v : ℕ),
  Fintype.card X = 2 ^ v →
    (∑ x,
          if ∀ (i : Fin s), (Z i) x + z i = ((A i) x + a i) * ((B i) x + b i) then RhoFloor.Track105.signBit (L x + c)
          else 0) *
        4 ^ s =
      2 ^ v * ∑ t, if RhoFloor.Track108.systemRows Z A B L t = 0 then RhoFloor.Track108.amplitude z a b c t else 0
@RhoFloor.Track108.joint_rank : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} {Y : Type} [inst_2 : AddCommGroup Y] [inst_3 : _root_.Module RhoFloor.Track105.Bit Y]
  [FiniteDimensional RhoFloor.Track105.Bit X] (R : X →ₗ[RhoFloor.Track105.Bit] Y)
  (E : RhoFloor.Track105.Cube s →ₗ[RhoFloor.Track105.Bit] Y),
  have J := (LinearMap.snd RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s)).prod (R.coprod E);
  Module.finrank RhoFloor.Track105.Bit ↥J.range = s + Module.finrank RhoFloor.Track105.Bit ↥R.range
@RhoFloor.Track108.fiber_cancellation : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] (L : Module.Dual RhoFloor.Track105.Bit X) {Y : Type}
  [inst_2 : AddCommGroup Y] [inst_3 : _root_.Module RhoFloor.Track105.Bit Y] [inst_4 : Fintype X]
  (R : X →ₗ[RhoFloor.Track105.Bit] Y) (f : Y → RhoFloor.Track105.Bit) (x y : X),
  R x = R y → L x ≠ L y → ∑ u, RhoFloor.Track105.signBit (f (R u) + L u) = 0
```
