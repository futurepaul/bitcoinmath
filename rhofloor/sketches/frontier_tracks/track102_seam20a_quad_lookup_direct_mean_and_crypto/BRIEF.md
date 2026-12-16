# Track 102 · Seam 20A

The master theorem in `RhoFloor.Frontier.Track102` is a conjunction of the
public statements below, in module order. Run from the Lean project directory.
No module outside Mathlib and this track is required by the library.

| Question | What Lean checks | What remains an input |
| --- | --- | --- |
| Can a verifier use an upper bound for just one word? | Edge stability, the gap, padding and infinitely many uncovered YES lengths | The machine hierarchy, PCP compiler and the actual time bound |
| Can a short quadratic list or a bounded-rank prefix compute a directional obstruction? | The collision flat, weighted errors, exact adaptive extension, table charge, gate-list cuts, pinning and the five-bit counterexample | A sampled family with the specified failure budget for the asymptotic upper bound |
| Can the signed mean still be estimated? | Finite-field bias, independent XOR recursion, lifting, slice averaging and the conditional chart formula | The recent short-seed theorem for the quasipolynomial version and implementation costs |
| Do ordinary cryptographic assumptions preclude additive counting? | Finite reductions, conditional rate infima, exact vector product rank, sampling and the adaptive error bound | Existence and preservation of security under the named reductions, including the stretch hypothesis |

The signed averages are over finite populations. Quantitative claims about time use
explicit cost parameters. The proof draft describes the interfaces and the scope
of the finite examples. No unrestricted 3N influence algorithm or complexity
class separation follows.

### Verbatim stdout

```text
@RhoFloor.Track102.cut_bound : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [FiniteDimensional RhoFloor.Track102.Bit V] (U W : Submodule RhoFloor.Track102.Bit V),
  Module.finrank RhoFloor.Track102.Bit ↥U + Module.finrank RhoFloor.Track102.Bit ↥W ≤
    Module.finrank RhoFloor.Track102.Bit V + Module.finrank RhoFloor.Track102.Bit ↥(U ⊓ W)
@RhoFloor.Track102.kernel_cut : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [FiniteDimensional RhoFloor.Track102.Bit V] {E : Type} [inst_3 : AddCommGroup E]
  [inst_4 : _root_.Module RhoFloor.Track102.Bit E] [FiniteDimensional RhoFloor.Track102.Bit E]
  (W : Submodule RhoFloor.Track102.Bit V) (A : V →ₗ[RhoFloor.Track102.Bit] E),
  Module.finrank RhoFloor.Track102.Bit ↥W ≤
    Module.finrank RhoFloor.Track102.Bit ↥(W ⊓ A.ker) + Module.finrank RhoFloor.Track102.Bit E
@RhoFloor.Track102.quad_change : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  {E : Type} [inst_2 : AddCommGroup E] [inst_3 : _root_.Module RhoFloor.Track102.Bit E] (Q : V → E),
  RhoFloor.Track102.Quad Q → ∀ (x v : V), ∃ A, ∀ (u : V), Q (x + u + v) - Q (x + u) = A u + (Q (x + v) - Q x)
@RhoFloor.Track102.collision_cut : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [FiniteDimensional RhoFloor.Track102.Bit V] {E : Type} [inst_3 : AddCommGroup E]
  [inst_4 : _root_.Module RhoFloor.Track102.Bit E] [FiniteDimensional RhoFloor.Track102.Bit E] (Q : V → E),
  RhoFloor.Track102.Quad Q →
    ∀ (x v : V),
      Q (x + v) = Q x →
        ∀ (W : Submodule RhoFloor.Track102.Bit V),
          v ∈ W →
            ∃ U ≤ W,
              v ∈ U ∧
                Module.finrank RhoFloor.Track102.Bit ↥W ≤
                    Module.finrank RhoFloor.Track102.Bit ↥U + Module.finrank RhoFloor.Track102.Bit E ∧
                  ∀ u ∈ W, u ∈ U ↔ Q (x + u + v) = Q (x + u)
@RhoFloor.Track102.quadratic_lookup : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [FiniteDimensional RhoFloor.Track102.Bit V] [Fintype V] {k : ℕ}
  (Q : V → RhoFloor.Track102.Cube k) (q f : V → RhoFloor.Track102.Bit)
  (T : RhoFloor.Track102.Cube k → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Quad Q →
    RhoFloor.Track102.Quad q →
      (∀ (x : V), f x = q x + T (Q x)) →
        k < Module.finrank RhoFloor.Track102.Bit V →
          ∃ x v W L c,
            v ≠ 0 ∧
              v ∈ W ∧
                Module.finrank RhoFloor.Track102.Bit V ≤ Module.finrank RhoFloor.Track102.Bit ↥W + k ∧
                  (∀ (u : V), u ∈ W ↔ Q (x + u + v) = Q (x + u)) ∧
                    ∀ u ∈ W,
                      RhoFloor.Track102.derivBit f v (x + u) = RhoFloor.Track102.derivBit q v (x + u) ∧
                        RhoFloor.Track102.derivBit q v (x + u) = L u + c
@RhoFloor.Track102.star_price : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [FiniteDimensional RhoFloor.Track102.Bit V] [Fintype V] {k r : ℕ} (Q : V → RhoFloor.Track102.Cube k)
  (q f : V → RhoFloor.Track102.Bit) (T : RhoFloor.Track102.Cube k → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Quad Q →
    RhoFloor.Track102.Quad q →
      (∀ (x : V), f x = q x + T (Q x)) →
        0 < r → RhoFloor.Track102.Star r f → Module.finrank RhoFloor.Track102.Bit V < k + r
@RhoFloor.Track102.line_cases : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  {W : Submodule RhoFloor.Track102.Bit V} {v z : V}, z ∈ W ⊔ RhoFloor.Track102.Bit ∙ v → z ∈ W ∨ ∃ u ∈ W, z = u + v
@RhoFloor.Track102.polar_growth : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [FiniteDimensional RhoFloor.Track102.Bit V] {q : ℕ} (Q : V → RhoFloor.Track102.Cube q),
  RhoFloor.Track102.Quad Q →
    ∀ (x : V) (H : Submodule RhoFloor.Track102.Bit V) (j : ℕ),
      (q + 1) * j + q ≤ Module.finrank RhoFloor.Track102.Bit ↥H →
        ∃ U ≤ H, Module.finrank RhoFloor.Track102.Bit ↥U = j ∧ ∀ u ∈ U, Q (x + u) = Q x
@RhoFloor.Track102.invariant_flat : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [FiniteDimensional RhoFloor.Track102.Bit V] {q r : ℕ}
  (Q : V → RhoFloor.Track102.Cube q),
  RhoFloor.Track102.Quad Q →
    ∀ (x v : V) (W : Submodule RhoFloor.Track102.Bit V),
      v ∈ W →
        v ≠ 0 →
          (∀ u ∈ W, Q (x + u + v) = Q (x + u)) →
            0 < r →
              (q + 1) * r ≤ Module.finrank RhoFloor.Track102.Bit ↥W →
                ∃ U ≤ W, v ∈ U ∧ Module.finrank RhoFloor.Track102.Bit ↥U = r ∧ ∀ u ∈ U, Q (x + u) = Q x
@RhoFloor.Track102.adaptive_collision : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [FiniteDimensional RhoFloor.Track102.Bit V] {q k r : ℕ}
  (f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Star r f →
    0 < r →
      ∀ (P : V → RhoFloor.Track102.Cube q) (Q : V → RhoFloor.Track102.Cube k) (g : V → RhoFloor.Track102.Bit)
        (T : RhoFloor.Track102.Cube k → RhoFloor.Track102.Bit),
        RhoFloor.Track102.Quad P →
          RhoFloor.Track102.Quad Q →
            RhoFloor.Track102.Quad g →
              ∀ (B : Submodule RhoFloor.Track102.Bit V) (x v : V),
                v ≠ 0 →
                  v ∈ B →
                    P (x + v) = P x →
                      Q (x + v) = Q x →
                        (∀ u ∈ B, P (x + u) = P x → f (x + u) = g (x + u) + T (Q (x + u))) →
                          Module.finrank RhoFloor.Track102.Bit ↥B < k + q + (q + 1) * r
@RhoFloor.Track102.terminal_price : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [FiniteDimensional RhoFloor.Track102.Bit V] {q q' k r : ℕ}
  (f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Star r f →
    0 < r →
      ∀ (P : V → RhoFloor.Track102.Cube q') (Q : V → RhoFloor.Track102.Cube k) (g : V → RhoFloor.Track102.Bit)
        (T : RhoFloor.Track102.Cube k → RhoFloor.Track102.Bit),
        RhoFloor.Track102.Quad P →
          RhoFloor.Track102.Quad Q →
            RhoFloor.Track102.Quad g →
              ∀ (B : Submodule RhoFloor.Track102.Bit V) (a : V) (b : RhoFloor.Track102.Cube q') (S : Finset V),
                (∀ (x : V), x ∈ S ↔ x - a ∈ B ∧ P x = b) →
                  (∀ x ∈ S, f x = g x + T (Q x)) → q' ≤ q → S.card ≤ 2 ^ k * 2 ^ (q + (q + 1) * r)
@RhoFloor.Track102.terminal_charge : ∀ {I : Type} (leaves : Finset I) (mass k : I → ℕ) (n q r : ℕ),
  2 ^ n ≤ ∑ i ∈ leaves, mass i →
    (∀ i ∈ leaves, mass i ≤ 2 ^ k i * 2 ^ (q + (q + 1) * r)) → 2 ^ n / 2 ^ (q + (q + 1) * r) ≤ ∑ i ∈ leaves, 2 ^ k i
RhoFloor.Track102.extension_model : ∃ U,
  (fun x => 1) ∈ U ∧ Module.finrank RhoFloor.Track102.Bit ↥U = 2 ∧ ∀ u ∈ U, (fun x x_1 => x 0 + x 1) u = 0
@RhoFloor.Track102.normalized_edge : ∀ {X : Type} [inst : Fintype X] (g : X → RhoFloor.Track102.Bit),
  have C := fun z => z.2 * g z.1;
  (∀ (x : X), C (x, 0) = 0) ∧
    ((Finset.univ.expect fun x => RhoFloor.Track102.bitVal (C (x, 0) + C (x, 1))) =
        Finset.univ.expect fun x => RhoFloor.Track102.bitVal (g x)) ∧
      ((∀ (x : X) (t : RhoFloor.Track102.Bit), C (x, t) = 0) ↔ ∀ (x : X), g x = 0)
RhoFloor.Track102.padded_clock : ∀ (K : ℕ) (bill : ℕ → ℕ),
  (∀ (a : ℕ), ∀ᶠ (m : ℕ) in Filter.atTop, bill m * RhoFloor.Track102.pad K m ^ a ≤ 2 ^ RhoFloor.Track102.pad K m) →
    ∀ (a : ℕ), ∀ᶠ (m : ℕ) in Filter.atTop, bill m * m ^ a ≤ 2 ^ m
@RhoFloor.Track102.prefix_cell : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  {q h : ℕ} (answers : V → RhoFloor.Track102.Cube h) (P : V → RhoFloor.Track102.Cube q)
  (A : V →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube h)
  (M : RhoFloor.Track102.Cube q →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube h) (c : RhoFloor.Track102.Cube h),
  (∀ (z : V), answers z = A z + M (P z) + c) →
    (∀ (x y : V), answers x = answers y → P x = P y) → ∀ (x y : V), answers y = answers x ↔ y - x ∈ A.ker ∧ P y = P x
@RhoFloor.Track102.adaptive_tables : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [Fintype V] [FiniteDimensional RhoFloor.Track102.Bit V] {L : Type}
  (leaves : Finset L) (S : L → Finset V) (k : L → ℕ) (q r : ℕ),
  0 < r →
    ∀ (f : V → RhoFloor.Track102.Bit),
      RhoFloor.Track102.Star r f →
        (∀ (x : V), ∃ i ∈ leaves, x ∈ S i) →
          (∀ i ∈ leaves,
              ∃ h j answers P A M c x Q g T,
                j ≤ q ∧
                  RhoFloor.Track102.Quad P ∧
                    RhoFloor.Track102.Quad Q ∧
                      RhoFloor.Track102.Quad g ∧
                        (∀ (z : V), answers z = A z + M (P z) + c) ∧
                          (∀ (y z : V), answers y = answers z → P y = P z) ∧
                            (∀ (y : V), y ∈ S i ↔ answers y = answers x) ∧ ∀ y ∈ S i, f y = g y + T (Q y)) →
            2 ^ Module.finrank RhoFloor.Track102.Bit V / 2 ^ (q + (q + 1) * r) ≤ ∑ i ∈ leaves, 2 ^ k i
RhoFloor.Track102.cubic_circuit : RhoFloor.Track102.Star 3 RhoFloor.Track102.cubic ∧
  RhoFloor.Track102.Circuit 2 RhoFloor.Track102.cubic
@RhoFloor.Track102.distinct_support : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] [Fintype (Module.Dual RhoFloor.Track102.Bit V)]
  {I : Type} [inst_4 : Fintype I] [Nonempty I] (X : I → V) (β : ℝ),
  RhoFloor.Track102.Bias X β →
    ↑(Fintype.card V) ≤ ↑(Finset.image X Finset.univ).card * (1 + (↑(Fintype.card V) - 1) * β ^ 2)
RhoFloor.Track102.bent_failure : ∀ (m : ℕ) (a : Fin m → RhoFloor.Track102.Pair),
  a ≠ 0 →
    have s := fun x => ∏ i, RhoFloor.Track102.bentSign (x i);
    have c := fun x => ∏ i, RhoFloor.Track102.pairChar (a i) (x i);
    have w := fun x => (1 + s x) / 2;
    |(∑ x, w x * c x) / ∑ x, w x| = 1 / (2 ^ m + 1) ∧ (∑ x, w x * s x) / ∑ x, w x = 1
RhoFloor.Track102.deficient_image : ∀ (n s Δ : ℕ)
  (A : RhoFloor.Track102.Cube (n + s) →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube (n + Δ)),
  ¬Function.Surjective ⇑A →
    ∀ (c : RhoFloor.Track102.Cube (n + Δ)), ∃ L, L ≠ 0 ∧ ∀ (x : RhoFloor.Track102.Cube (n + s)), L (A x + c) = L c
@RhoFloor.Track102.polynomial_simulation : ∀ {A S : Type} [inst : Fintype A] [Nonempty A] (m q : ℕ) (f : S → A → ℝ)
  (next : S → ℝ → S),
  (∀ (s : S) (i j : A), |f s i - f s j| ≤ 1) →
    ∀ (ε gap : ℝ),
      0 < ε → 0 < gap → 8 * ↑q < gap * ↑m * ε ^ 2 → ∀ (s : S), RhoFloor.Track102.risk m ε f next q s < gap / 2
RhoFloor.Track102.simulation_gap : ∀ (p p' r r' gap e₀ e₁ : ℝ),
  gap ≤ p - r → |p - p'| ≤ e₀ → |r - r'| ≤ e₁ → e₀ < gap / 4 → e₁ < gap / 4 → gap / 2 < p' - r'
RhoFloor.Track102.code_volume : ∀ (b w : ℕ),
  {z | {i | z i ≠ 0}.card ≤ w}.card ≤ ∑ j ∈ Finset.range (w + 1), b.choose j * 3 ^ j
@RhoFloor.Track102.distance_union : ∀ {I : Type} [inst : Fintype I] (n h b w : ℕ)
  (rows : I → RhoFloor.Track102.Cube (n + h) → Fin b → Fin 4),
  (∀ (x : RhoFloor.Track102.Cube (n + h)),
      x ≠ 0 → ∀ (z : Fin b → Fin 4), {i | rows i x = z}.card * 2 ^ (2 * b) ≤ Fintype.card I) →
    {i | ∃ x, x ≠ 0 ∧ {j | rows i x j ≠ 0}.card ≤ w}.card * 2 ^ (2 * b) ≤
      (2 ^ (n + h) * ∑ j ∈ Finset.range (w + 1), b.choose j * 3 ^ j) * Fintype.card I
@RhoFloor.Track102.changed_anchor : ∀ {n h b w : ℕ} (Z : RhoFloor.Track102.Cube n → RhoFloor.Track102.Cube h)
  (code : RhoFloor.Track102.Cube n × RhoFloor.Track102.Cube h → Fin b → RhoFloor.Track102.Pair),
  (∀ (z : RhoFloor.Track102.Cube n × RhoFloor.Track102.Cube h), z ≠ 0 → w ≤ {j | code z j ≠ 0}.card) →
    ∀ (x v : RhoFloor.Track102.Cube n), v ≠ 0 → w ≤ {j | code (v, Z (x + v) - Z x) j ≠ 0}.card
RhoFloor.Track102.active_variation : ∀ (L M l u z : RhoFloor.Track102.Bit),
  (L + l) * (M + z + u) - L * (M + z) - ((L + l) * (M + u) - L * M) = l * z
@RhoFloor.Track102.variation_rank : ∀ {V E : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [FiniteDimensional RhoFloor.Track102.Bit V] [inst_3 : AddCommGroup E]
  [inst_4 : _root_.Module RhoFloor.Track102.Bit E] [FiniteDimensional RhoFloor.Track102.Bit E] (r : ℕ)
  (diff : V →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube (r + 1)) (mask : V →ₗ[RhoFloor.Track102.Bit] E),
  Module.finrank RhoFloor.Track102.Bit ↥mask.range ≤
    Module.finrank RhoFloor.Track102.Bit ↥(mask.domRestrict diff.ker).range + (r + 1)
RhoFloor.Track102.difference_failures : ∀ (b active T r : ℕ) (rank : ℕ → ℕ) (changed failed : Finset ℕ),
  changed ⊆ Finset.range b →
    active ≤ changed.card →
      rank b ≤ T * r →
        Monotone rank → (∀ i ∈ changed, i ∉ failed → rank i < rank (i + 1)) → active ≤ failed.card + T * r
RhoFloor.Track102.bank_bill : ∀ (p b g t J n : ℕ) (lam : ℝ),
  ↑p ≤ (1 + lam) * ↑n + 1 →
    ↑b ≤ (1 / 2 + 2 * lam) * ↑n + 1 →
      ↑g ≤ lam * ↑n →
        ↑t ≤ lam * ↑n →
          ∀ degree ≤ 3 * max 4 (2 * J), ↑p + ↑b + ↑g + 2 * ↑t ≤ (3 / 2 + 6 * lam) * ↑n + 2 ∧ degree ≤ 12 + 6 * J
@RhoFloor.Track102.system_error : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [Fintype V] [inst_3 : Fintype (Module.Dual RhoFloor.Track102.Bit V)] (j : ℕ) (v : V),
  (Finset.univ.expect fun a => if ∏ i, (1 + (a i) v) = if v = 0 then 1 else 0 then 0 else 1) ≤ (1 / 2) ^ j
@RhoFloor.Track102.xor_systems : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [Fintype V] [Fintype (Module.Dual RhoFloor.Track102.Bit V)] {X I : Type} [inst_4 : AddCommGroup X]
  [inst_5 : Fintype X] [inst_6 : Fintype I] [Nonempty I] (S j d : ℕ) (Q : Fin S → X → V),
  (∀ (s : Fin S) (a : Module.Dual RhoFloor.Track102.Bit V), RhoFloor.Track102.Degree d fun x => a (Q s x)) →
    ∀ (G : I → X) (ε : ℝ),
      (∀ (p : X → RhoFloor.Track102.Bit),
          RhoFloor.Track102.Degree (j * d) p →
            |(Finset.univ.expect fun i => RhoFloor.Track102.bitVal (p (G i))) -
                  Finset.univ.expect fun x => RhoFloor.Track102.bitVal (p x)| ≤
              ε) →
        have F := fun x => ∑ s, if Q s x = 0 then 1 else 0;
        |(Finset.univ.expect fun i => RhoFloor.Track102.bitVal (F (G i))) -
              Finset.univ.expect fun x => RhoFloor.Track102.bitVal (F x)| ≤
          ε + 2 * (↑S * (1 / 2) ^ j)
RhoFloor.Track102.slice_tolerance : ∀ (S j : ℕ) (τ : ℝ), 16 * ↑S ≤ τ * 2 ^ j → τ / 2 + 2 * (2 * ↑S * (1 / 2) ^ j) ≤ τ
@RhoFloor.Track102.noncoverage_distance : ∀ {I X : Type} [inst : Fintype I] (a : I → ℝ) (l r : I → X)
  (b : I → RhoFloor.Track102.Bit) (C D : X → RhoFloor.Track102.Bit) (B estimate : ℝ),
  0 < ∑ i, |a i| →
    ∑ i, |a i| ≤ B →
      RhoFloor.Track102.penaltyScore a l r b D = 0 →
        |estimate - RhoFloor.Track102.penaltyScore a l r b C| ≤ 1 / 8 →
          1 / 4 ≤ estimate →
            1 / 8 ≤ RhoFloor.Track102.penaltyScore a l r b C ∧ 1 / (16 * B) ≤ RhoFloor.Track102.endpoint a l r C D
RhoFloor.Track102.enumeration_margin : ∀ (s Δ : ℕ → ℕ),
  (∀ (k : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, n ^ k < 2 ^ (s n - Δ n)) →
    ∀ (k : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, Δ n + k * Nat.clog 2 n < s n
RhoFloor.Track102.transcript_model : Nat.card { x // (fun i => x i.castSucc) = 0 } = 2
RhoFloor.Track102.pair_model : have l := ![0, 1];
have r := ![3, 4];
∀ (s : ℕ) (g : RhoFloor.Track102.Cube 5 → RhoFloor.Track102.Cube s)
  (A : RhoFloor.Track102.Cube 5 →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube 2)
  (B : RhoFloor.Track102.Cube s →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube 2) (c : RhoFloor.Track102.Cube 2),
  (∀ (x : RhoFloor.Track102.Cube 5), RhoFloor.Track102.pairs l r x = A x + B (g x) + c) → 2 ≤ s
RhoFloor.Track102.slice_saving : ∀ (N h overhead : ℕ → ℕ),
  (∀ᶠ (n : ℕ) in Filter.atTop, h n ≤ N n) →
    (∀ (a : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, a * Nat.clog 2 (N n) ≤ h n) →
      (∀ (a : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, a * overhead n ≤ h n) →
        ∀ (a : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, 2 ^ (N n - h n + overhead n) * N n ^ a ≤ 2 ^ N n
@RhoFloor.Track102.adaptive_cover : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [Fintype V] {L : Type} (leaves : Finset L) (k : L → ℕ)
  (S : L → Finset V) (q r : ℕ),
  (∀ (x : V), ∃ i ∈ leaves, x ∈ S i) →
    (∀ i ∈ leaves, (S i).card ≤ 2 ^ k i * 2 ^ (q + (q + 1) * r)) →
      2 ^ Module.finrank RhoFloor.Track102.Bit V / 2 ^ (q + (q + 1) * r) ≤ ∑ i ∈ leaves, 2 ^ k i
RhoFloor.Track102.coefficient_count : ∀ (r D m : ℕ)
  (encode : RhoFloor.Track102.Cube (2 ^ m) → RhoFloor.Track102.Cube (RhoFloor.Track102.capacity r D)),
  Function.Injective encode → 2 ^ m ≤ RhoFloor.Track102.capacity r D
RhoFloor.Track102.binomial_tail : ∀ (r D : ℕ) (t : ℝ),
  0 < r → 0 ≤ t → ↑D + t ≤ ↑r / 2 → ↑(RhoFloor.Track102.capacity r D) / 2 ^ r ≤ Real.exp (-2 * t ^ 2 / ↑r)
RhoFloor.Track102.capacity_slack : ∀ (m r D : ℕ) (t : ℝ),
  0 < r → 0 ≤ t → ↑D + t ≤ ↑r / 2 → 2 ^ m ≤ RhoFloor.Track102.capacity r D → 2 * t ^ 2 ≤ ↑r * (↑r - ↑m) * Real.log 2
RhoFloor.Track102.logarithmic_redundancy : ∀ (m r D : ℕ) (K t : ℝ),
  0 < r →
    0 ≤ t →
      ↑D + t ≤ ↑r / 2 →
        2 ^ m ≤ RhoFloor.Track102.capacity r D →
          ↑r - ↑m ≤ K * Real.log ↑r → t ≤ √(↑r * (K * Real.log ↑r) * Real.log 2 / 2)
RhoFloor.Track102.capacity_example : RhoFloor.Track102.capacity 5 2 = 2 ^ 4 ∧ RhoFloor.Track102.capacity 5 1 < 2 ^ 4
@RhoFloor.Track102.chart_mean : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] (φ ψ : V ≃ V) (τ : V → V)
  (δ : V) (P R : V → RhoFloor.Track102.Bit) (H : V → Prop) (b : ℕ),
  {x | H x}.card * 2 ^ b = Fintype.card V →
    (∀ (z : V), ψ (τ z) = φ z + δ) →
      ((Finset.filter H Finset.univ).expect fun y => RhoFloor.Track102.χ (P (φ.symm y) + R (ψ.symm (y + δ)))) =
        2 ^ b * Finset.univ.expect fun z => if H (φ z) then RhoFloor.Track102.χ (P z + R (τ z)) else 0
RhoFloor.Track102.chart_round : ∀ (p q a c B : ℝ) (b : ℕ),
  0 < B →
    |a - p| ≤ 1 / (2 ^ b * 16 * B) → |c - q| ≤ 1 / (2 ^ b * 16 * B) → |2 ^ b * (a - c) - 2 ^ b * (p - q)| ≤ 1 / (8 * B)
RhoFloor.Track102.shear_model : Function.Involutive RhoFloor.Track102.shear ∧
  ∀ (u v w a b c : RhoFloor.Track102.Bit),
    RhoFloor.Track102.shear (u + a, v + b, w + c + u * b + v * a + a * b) =
      RhoFloor.Track102.shear (u, v, w) + (a, b, c)
RhoFloor.Track102.all_bits_degree : ∀ (n cap : ℕ), (RhoFloor.Track102.Degree cap fun x => ∏ i, x i) → n ≤ cap
RhoFloor.Track102.all_bits_system : ∀ (n : ℕ) (x : RhoFloor.Track102.Cube n), ∏ i, x i = 1 ↔ ∀ (i : Fin n), x i + 1 = 0
@RhoFloor.Track102.affine_operands : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] (L : ℕ → Module.Dual RhoFloor.Track102.Bit V)
  (b : ℕ → RhoFloor.Track102.Bit) (w : ℕ → ℕ → RhoFloor.Track102.Bit) (g : ℕ → V → RhoFloor.Track102.Bit) (row i : ℕ)
  (x : V) (U : Submodule RhoFloor.Track102.Bit V),
  (∀ j < i, RhoFloor.Track102.OnFlat x U (g j)) → RhoFloor.Track102.OnFlat x U (RhoFloor.Track102.operand L b w g row i)
@RhoFloor.Track102.circuit_cuts : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  {s : ℕ} (f : V → RhoFloor.Track102.Bit), RhoFloor.Track102.Circuit s f → RhoFloor.Track102.Costed s f
RhoFloor.Track102.circuit_lower : ∀ (n r s : ℕ),
  r ≤ n →
    0 < n →
      ∀ (f : RhoFloor.Track102.Cube n → RhoFloor.Track102.Bit),
        RhoFloor.Track102.Circuit s f → RhoFloor.Track102.Star r f → n - r + (n + 1) / 2 ≤ s
RhoFloor.Track102.sharp_infimum : ∀ (r : ℕ → ℕ),
  (∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, ↑(r n) ≤ ε * ↑n) →
    (∀ (η : ℝ),
        0 < η →
          ∀ᶠ (n : ℕ) in Filter.atTop,
            ∃ s pool bad f,
              ↑s ≤ (3 / 2 + η) * ↑n ∧
                bad.card < pool.card ∧
                  (∀ i ∈ pool, RhoFloor.Track102.Circuit s (f i)) ∧
                    ∀ i ∈ pool, i ∉ bad → RhoFloor.Track102.Star (r n) (f i)) →
      IsGLB (RhoFloor.Track102.starRates r) (3 / 2)
RhoFloor.Track102.pad_schedule : ∀ (K : ℕ),
  StrictMono (RhoFloor.Track102.pad K) ∧
    ∀ (m : ℕ), m ≤ RhoFloor.Track102.pad K m ∧ 2 ^ RhoFloor.Track102.pad K m ≤ 2 ^ m * (4 * (m + 1)) ^ K
@RhoFloor.Track102.endpoint_stability : ∀ {I X : Type} [inst : Fintype I] (a : I → ℝ) (l r : I → X)
  (b : I → RhoFloor.Track102.Bit) (C D : X → RhoFloor.Track102.Bit),
  0 < ∑ i, |a i| →
    |RhoFloor.Track102.penaltyScore a l r b C - RhoFloor.Track102.penaltyScore a l r b D| ≤
      (2 * ∑ i, |a i|) * RhoFloor.Track102.endpoint a l r C D
@RhoFloor.Track102.near_perfect : ∀ {I X : Type} [inst : Fintype I] (a : I → ℝ) (l r : I → X)
  (b : I → RhoFloor.Track102.Bit) (C D : X → RhoFloor.Track102.Bit) (B : ℝ),
  0 < ∑ i, |a i| →
    ∑ i, |a i| ≤ B →
      RhoFloor.Track102.penaltyScore a l r b D = 0 →
        RhoFloor.Track102.endpoint a l r C D < 1 / (16 * B) → RhoFloor.Track102.penaltyScore a l r b C < 1 / 8
@RhoFloor.Track102.aggregate_accuracy : ∀ {I : Type} [inst : Fintype I] (a p est : I → ℝ) (B : ℝ),
  0 < B →
    ∑ i, |a i| ≤ B →
      (∀ (i : I), |est i - p i| ≤ 1 / (8 * B) ∨ |1 - 2 * est i - (1 - 2 * p i)| ≤ 1 / (4 * B)) →
        |∑ i, a i * est i - ∑ i, a i * p i| ≤ 1 / 8
RhoFloor.Track102.separation : ∀ (s e : ℝ),
  |e - s| ≤ 1 / 8 → (s < 1 / 8 → e < 1 / 4) ∧ (1 / 2 ≤ s → 1 / 4 ≤ e) ∧ s ≤ e + 1 / 8
RhoFloor.Track102.one_sided : ∀ (K : ℕ) (H : ℕ → Prop) (Fast : (ℕ → Prop) → Prop),
  ¬Fast H →
    ∀ (W : ℕ → Type) (supported : (m : ℕ) → W m → Prop) (score upper : (m : ℕ) → W m → ℝ) (bill : ℕ → ℕ),
      (∀ (a : ℕ), ∀ᶠ (m : ℕ) in Filter.atTop, bill m * RhoFloor.Track102.pad K m ^ a ≤ 2 ^ RhoFloor.Track102.pad K m) →
        ((∀ (a : ℕ),
              ∀ᶠ (m : ℕ) in Filter.atTop, bill m * RhoFloor.Track102.pad K m ^ a ≤ 2 ^ RhoFloor.Track102.pad K m) →
            (∀ᶠ (m : ℕ) in Filter.atTop, H m ↔ ∃ w, supported m w ∧ upper m w < 1 / 4) → Fast H) →
          (∀ (m : ℕ), ¬H m → ∀ (w : W m), 1 / 2 ≤ score m w) →
            (∀ (m : ℕ) (w : W m), supported m w → score m w ≤ upper m w) →
              ∃ᶠ (m : ℕ) in Filter.atTop, H m ∧ ∀ (w : W m), supported m w → 1 / 4 ≤ upper m w
RhoFloor.Track102.contract_example : have a := fun x => 1;
have C := fun x => x;
have D := fun x => 0;
RhoFloor.Track102.penaltyScore a (fun x => 0) (fun x => 1) 0 D = 0 ∧
  RhoFloor.Track102.penaltyScore a (fun x => 0) (fun x => 1) 0 C = 1 ∧
    RhoFloor.Track102.endpoint a (fun x => 0) (fun x => 1) C D = 1 / 2 ∧ RhoFloor.Track102.pad 2 7 = 15
RhoFloor.Track102.public_comparator : ∀ (p g : RhoFloor.Track102.Bit),
  RhoFloor.Track102.bitVal p + RhoFloor.Track102.bitVal g -
        2 * RhoFloor.Track102.bitVal p * RhoFloor.Track102.bitVal g =
      RhoFloor.Track102.bitVal (p - g) ∧
    (RhoFloor.Track102.bitVal (p - g) = 0 ↔ p = g)
RhoFloor.Track102.tag_bill : ∀ (n s h : ℕ),
  s ≤ 3 * n → s + 1 + h ≤ 3 * (n + 1 + h) ∧ ∀ (t g : RhoFloor.Track102.Bit), t * g + (1 + t) * g + g = 0
RhoFloor.Track102.strict_decoder : ∀ (s n p p' : ℕ),
  0 < n →
    p ≤ p' →
      p' < 2 * p →
        n - 1 + 1 = n ∧
          s + (n - 1) + (p' - 1) < s + (n - 1) + 2 * p ∧
            ∀ (l r t : RhoFloor.Track102.Bit), l + t * (l + r) = if t = 0 then l else r
@RhoFloor.Track102.row_complement : ∀ {V W : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : AddCommGroup W]
  [inst_3 : _root_.Module RhoFloor.Track102.Bit W] (A : V →ₗ[RhoFloor.Track102.Bit] W)
  (b : Module.Dual RhoFloor.Track102.Bit V), (¬∃ a, a ∘ₗ A = b) → ∃ v, A v = 0 ∧ b v = 1
@RhoFloor.Track102.fixed_key_balance : ∀ {V W : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : AddCommGroup W]
  [inst_3 : _root_.Module RhoFloor.Track102.Bit W] [inst_4 : Fintype V] (A : V →ₗ[RhoFloor.Track102.Bit] W)
  (b : Module.Dual RhoFloor.Track102.Bit V),
  (¬∃ a, a ∘ₗ A = b) → ∀ (F : W → RhoFloor.Track102.Bit), ∑ x, RhoFloor.Track102.χ (F (A x) + b x) = 0
@RhoFloor.Track102.hash_collision : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [Fintype V] [inst_3 : Fintype (Module.Dual RhoFloor.Track102.Bit V)]
  (ℓ q : ℕ) (x : Fin q → V),
  Function.Injective x →
    (Finset.univ.expect fun a => if ∃ i j, i < j ∧ ∀ (t : Fin ℓ), (a t) (x i) = (a t) (x j) then 1 else 0) ≤
      ↑(q.choose 2) / 2 ^ ℓ
@RhoFloor.Track102.affine_four : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  (a : Module.Dual RhoFloor.Track102.Bit V) (b : RhoFloor.Track102.Bit) (x u v : V),
  a x + b + (a (x + u) + b) + (a (x + v) + b) + (a (x + u + v) + b) = 0 ∧
    {z | z.1 + z.2.1 + z.2.2.1 + z.2.2.2 = 0}.card = 8
RhoFloor.Track102.transcript_image : ∀ (n s Δ : ℕ)
  (A : RhoFloor.Track102.Cube (n + s) →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube (n + Δ)),
  Function.Surjective ⇑A →
    ∀ (ok : RhoFloor.Track102.Cube (n + s) → Prop) (y : RhoFloor.Track102.Cube (n + Δ)),
      Δ ≤ s ∧ Nat.card { x // A x = y } = 2 ^ (s - Δ) ∧ ∃ x₀, A x₀ = y ∧ ((∃ x, A x = y ∧ ok x) ↔ ∃ u, ok (x₀ + ↑u))
RhoFloor.Track102.image_fraction : ∀ (n Δ : ℕ) (G : RhoFloor.Track102.Cube n → RhoFloor.Track102.Cube (n + Δ)),
  (Finset.image G Finset.univ).card * 2 ^ Δ ≤ Fintype.card (RhoFloor.Track102.Cube (n + Δ))
RhoFloor.Track102.security_limit : ∀ (secure : ℕ → ℕ → Prop) (α : ℝ),
  (∀ᶠ (n : ℕ) in Filter.atTop, ∀ (s : ℕ), secure n s → α * ↑n ≤ ↑s) →
    (∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, ∃ s, secure n s ∧ ↑s ≤ (α + ε) * ↑n) →
      IsGLB (RhoFloor.Track102.rates secure) α
RhoFloor.Track102.prf_infimum : ∀ (secure : ℕ → ℕ → Prop) (core width : ℕ → ℕ),
  (∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, ↑(core (width n)) ≤ ε * ↑n) →
    (∀ᶠ (n : ℕ) in Filter.atTop, secure n (core (width n))) → IsGLB (RhoFloor.Track102.rates secure) 0
RhoFloor.Track102.prg_infimum : ∀ (secure : ℕ → ℕ → Prop) (α : ℝ) (ℓ Δ outputs : ℕ → ℕ),
  (∀ (n : ℕ), α * ↑n ≤ ↑(Δ n) ∧ ↑(Δ n) ≤ α * ↑n + 1) →
    (∀ᶠ (n : ℕ) in Filter.atTop, ∀ (s : ℕ), secure n s → Δ n ≤ s) →
      (∀ (ε : ℝ), 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, ↑(ℓ n) + 1 ≤ ε * ↑n) →
        (∀ᶠ (n : ℕ) in Filter.atTop, ℓ n ≤ n ∧ ℓ n + Δ n ≤ outputs (ℓ n)) →
          (∀ᶠ (n : ℕ) in Filter.atTop, ℓ n ≤ n → ℓ n + Δ n ≤ outputs (ℓ n) → ∃ s, secure n s ∧ s ≤ ℓ n + Δ n) →
            IsGLB (RhoFloor.Track102.rates secure) α
@RhoFloor.Track102.degree_base : ∀ {V : Type} [inst : AddCommGroup V] (f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree 0 f ↔ ∀ (x y : V), f x = f y
@RhoFloor.Track102.degree_step : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree (d + 1) f ↔ ∀ (v : V), RhoFloor.Track102.Degree d (RhoFloor.Track102.derivBit f v)
@RhoFloor.Track102.degree_sum : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f g : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree d f → RhoFloor.Track102.Degree d g → RhoFloor.Track102.Degree d fun x => f x + g x
@RhoFloor.Track102.degree_shift : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree d f → ∀ (w : V), RhoFloor.Track102.Degree d fun x => f (x + w)
@RhoFloor.Track102.degree_scale : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (c : RhoFloor.Track102.Bit)
  (f : V → RhoFloor.Track102.Bit), RhoFloor.Track102.Degree d f → RhoFloor.Track102.Degree d fun x => c * f x
@RhoFloor.Track102.degree_product : ∀ {V : Type} [inst : AddCommGroup V] (a b : ℕ) (f g : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree a f → RhoFloor.Track102.Degree b g → RhoFloor.Track102.Degree (a + b) fun x => f x * g x
@RhoFloor.Track102.quad_coordinate : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] {q : ℕ} (Q : V → RhoFloor.Track102.Cube q),
  RhoFloor.Track102.Quad Q →
    ∀ (i : Fin q) (a : RhoFloor.Track102.Bit), RhoFloor.Track102.Degree 2 fun x => 1 + (Q x i - a)
@RhoFloor.Track102.degree_const : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (c : RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree d fun x => c
@RhoFloor.Track102.system_degree : ∀ {V : Type} [inst : AddCommGroup V] {I : Type} (s : Finset I) (d : ℕ)
  (g : I → V → RhoFloor.Track102.Bit),
  (∀ i ∈ s, RhoFloor.Track102.Degree d (g i)) → RhoFloor.Track102.Degree (s.card * d) fun x => ∏ i ∈ s, g i x
@RhoFloor.Track102.cube_parity : ∀ {V : Type} [inst : AddCommGroup V] (n d : ℕ) (A : RhoFloor.Track102.Cube n → V),
  (∀ (x y : RhoFloor.Track102.Cube n), A (x + y) = A x + A y) →
    ∀ (f : V → RhoFloor.Track102.Bit), RhoFloor.Track102.Degree d f → d < n → ∑ x, f (A x) = 0
@RhoFloor.Track102.second_solution : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] {q : ℕ} (Q : V → RhoFloor.Track102.Cube q),
  RhoFloor.Track102.Quad Q →
    ∀ (x : V) (W : Submodule RhoFloor.Track102.Bit V) [FiniteDimensional RhoFloor.Track102.Bit V],
      2 * q < Module.finrank RhoFloor.Track102.Bit ↥W → ∃ u ∈ W, u ≠ 0 ∧ Q (x + u) = Q x
@RhoFloor.Track102.ordered_count : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] {k : ℕ}
  (Q : V → RhoFloor.Track102.Cube k) (w : V → ℕ),
  ∑ v, ∑ x, RhoFloor.Track102.hits Q v x * w x = ∑ y, (∑ x with Q x = y, w x) * (RhoFloor.Track102.fiberSize Q y - 1)
@RhoFloor.Track102.directional_count : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] {k r : ℕ}
  [FiniteDimensional RhoFloor.Track102.Bit V] (Q : V → RhoFloor.Track102.Cube k) (g f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Quad Q →
    RhoFloor.Track102.Quad g →
      RhoFloor.Track102.Star r f →
        k + r ≤ Module.finrank RhoFloor.Track102.Bit V →
          ∀ (T : RhoFloor.Track102.Cube k → RhoFloor.Track102.Bit) (v : V),
            have e := fun x => if f x = g x + T (Q x) then 0 else 1;
            ∑ x, RhoFloor.Track102.hits Q v x ≤ 2 ^ r * (2 * ∑ x, RhoFloor.Track102.hits Q v x * e x)
@RhoFloor.Track102.weighted_collisions : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] {k r : ℕ}
  [FiniteDimensional RhoFloor.Track102.Bit V] (Q : V → RhoFloor.Track102.Cube k) (g f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Quad Q →
    RhoFloor.Track102.Quad g →
      RhoFloor.Track102.Star r f →
        k + r ≤ Module.finrank RhoFloor.Track102.Bit V →
          ∀ (T : RhoFloor.Track102.Cube k → RhoFloor.Track102.Bit),
            have e := fun y => {x | Q x = y ∧ f x ≠ g x + T (Q x)}.card;
            ∑ y, RhoFloor.Track102.fiberSize Q y * (RhoFloor.Track102.fiberSize Q y - 1) ≤
              2 ^ r * (2 * ∑ y, e y * (RhoFloor.Track102.fiberSize Q y - 1))
RhoFloor.Track102.cubic_star : RhoFloor.Track102.Star 3 RhoFloor.Track102.cubic
RhoFloor.Track102.cubic_cost : RhoFloor.Track102.Costed 2 RhoFloor.Track102.cubic
RhoFloor.Track102.adaptive_model : RhoFloor.Track102.Star 3 RhoFloor.Track102.cubic ∧
  RhoFloor.Track102.Costed 2 RhoFloor.Track102.cubic ∧
    (∀ (x : RhoFloor.Track102.Triple), x.1 * x.2.1 = 0 → RhoFloor.Track102.cubic x = 0) ∧
      (∀ (x : RhoFloor.Track102.Triple), x.1 * x.2.1 = 1 → RhoFloor.Track102.cubic x = x.2.2) ∧
        {x | x.1 * x.2.1 = 0}.card = 6 ∧ 2 ^ 3 / 2 ^ (1 + (1 + 1) * 3) ≤ 2 ^ 0 + 2 ^ 1
RhoFloor.Track102.nonlinear_extension : have P := fun x x_1 => x.1.1 * x.1.2.1;
have v := (0, 1, 0, 0);
∃ U, v ∈ U ∧ Module.finrank RhoFloor.Track102.Bit ↥U = 3 ∧ ∀ u ∈ U, P u = 0
RhoFloor.Track102.noncoverage_model : ∃ᶠ (m : ℕ) in Filter.atTop,
  Even m ∧ ∀ (w : RhoFloor.Track102.Bit), w = 1 → 1 / 4 ≤ RhoFloor.Track102.bitVal w
RhoFloor.Track102.balance_model : ∑ x, RhoFloor.Track102.χ (x.1 + x.2) = 0
@RhoFloor.Track102.bucket_energy : ∀ {A B : Type} [inst : Fintype A] [Nonempty A] [inst_2 : Fintype B] [Nonempty B]
  (H : A → B),
  ∑ b, (RhoFloor.Track102.bucket H b - 1 / ↑(Fintype.card B)) ^ 2 =
    (Finset.univ.expect fun x => Finset.univ.expect fun y => if H x = H y then 1 else 0) - 1 / ↑(Fintype.card B)
@RhoFloor.Track102.hash_l2 : ∀ {A B I : Type} [inst : Fintype A] [Nonempty A] [inst_2 : Fintype B] [Nonempty B]
  [inst_4 : Fintype I] [Nonempty I] (H : I → A → B),
  (∀ (x y : A), x ≠ y → (Finset.univ.expect fun i => if H i x = H i y then 1 else 0) ≤ 1 / ↑(Fintype.card B)) →
    (Finset.univ.expect fun i => ∑ b, (RhoFloor.Track102.bucket (H i) b - 1 / ↑(Fintype.card B)) ^ 2) ≤
      1 / ↑(Fintype.card A)
@RhoFloor.Track102.hash_tv : ∀ {A B I : Type} [inst : Fintype A] [Nonempty A] [inst_2 : Fintype B] [Nonempty B]
  [inst_4 : Fintype I] [Nonempty I] (H : I → A → B),
  (∀ (x y : A), x ≠ y → (Finset.univ.expect fun i => if H i x = H i y then 1 else 0) ≤ 1 / ↑(Fintype.card B)) →
    (Finset.univ.expect fun i => RhoFloor.Track102.distance (H i)) ≤ √(↑(Fintype.card B) / ↑(Fintype.card A)) / 2
RhoFloor.Track102.aik_parameters : ∀ (m : ℕ),
  4 ∣ m →
    0 < m →
      m / 2 + 8 * m = 17 * m / 2 ∧
        m + 31 * m / 4 = 35 * m / 4 ∧ 7 * ↑m / (17 * ↑m / 2) = 14 / 17 ∧ 35 * m / 4 - 17 * m / 2 = m / 4
RhoFloor.Track102.typical_entropy : ∀ (m w : ℕ), 0 < m → 128 * w ≤ m → 2 ^ (79 * m) < (255 ^ (m - w)) ^ 10
@RhoFloor.Track102.noise_tail : ∀ {A : Type} [inst : Fintype A] [Nonempty A] (f : A → ℝ),
  (∀ (a : A), f a = 0 ∨ f a = 1) →
    (Finset.univ.expect fun a => f a) = 1 / 256 →
      ∀ (m : ℕ),
        (Finset.univ.expect fun z => if ↑m / 128 < ∑ i, f (z i) then 1 else 0) ≤ 2 * Real.exp (-↑m * (1 / 256) ^ 2 / 2)
@RhoFloor.Track102.aik_distance : ∀ {A B I : Type} [inst : Fintype A] [Nonempty A] [inst_2 : Fintype B] [Nonempty B]
  [inst_4 : Fintype I] [Nonempty I] (H : I → A → B) (m : ℕ),
  2 ^ (79 / 10 * ↑m) ≤ ↑(Fintype.card A) →
    ↑(Fintype.card B) = 2 ^ (31 / 4 * ↑m) →
      (∀ (x y : A), x ≠ y → (Finset.univ.expect fun i => if H i x = H i y then 1 else 0) ≤ 1 / ↑(Fintype.card B)) →
        (Finset.univ.expect fun i => RhoFloor.Track102.distance (H i)) ≤ 1 / 2 * 2 ^ ((31 / 4 - 79 / 10) * ↑m / 2)
@RhoFloor.Track102.fix_matrix : ∀ {A I : Type} [inst : Fintype A] [Nonempty A] [inst_2 : Fintype I] [Nonempty I]
  (loss : I → A → ℝ) (bad : A → Prop) (δ tail : ℝ),
  0 ≤ δ →
    (∀ (a : A), ¬bad a → (Finset.univ.expect fun i => loss i a) ≤ δ) →
      (Finset.univ.expect fun a => if bad a then 1 else 0) ≤ tail →
        (∀ (i : I) (a : A), loss i a ≤ 1) → ∃ i, (Finset.univ.expect fun a => loss i a) ≤ δ + tail
RhoFloor.Track102.five_bill : RhoFloor.Track102.TwoGates RhoFloor.Track102.fiveWord ∧
  ∃ p q r,
    RhoFloor.Track102.Degree 2 p ∧
      RhoFloor.Track102.Degree 2 q ∧
        RhoFloor.Track102.Degree 2 r ∧
          ∃ T, ∀ (z : RhoFloor.Track102.Five), RhoFloor.Track102.fiveWord z = T (p z) (q z) (r z)
RhoFloor.Track102.spanning_graph : ∀ (g : RhoFloor.Track102.Five → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree 1 g →
    ∀ (e d t : RhoFloor.Track102.Bit),
      (∀ (a b : RhoFloor.Track102.Bit), g (a, b, a * b + e, d, t) = 0) →
        ∀ (a b c : RhoFloor.Track102.Bit), g (a, b, c, d, t) = 0
RhoFloor.Track102.factor_one_plus_d : ∀ (g : RhoFloor.Track102.Five → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree 2 g →
    ∀ (e : RhoFloor.Track102.Bit),
      (∀ (z : RhoFloor.Track102.Five), RhoFloor.Track102.fiveWord z = e → g z = 0) →
        ∀ (a b c d t : RhoFloor.Track102.Bit), g (a, b, c, d, t) = (1 + d) * g (a, b, c, 0, t)
RhoFloor.Track102.square_colors : ∀ (T : RhoFloor.Track102.Bit → RhoFloor.Track102.Bit → RhoFloor.Track102.Bit),
  (∃ e a b, ∀ (x y : RhoFloor.Track102.Bit), T x y = e ↔ x = a ∧ y = b) ∨
    ∃ a b c, ∀ (x y : RhoFloor.Track102.Bit), T x y = a * x + b * y + c
RhoFloor.Track102.five_no_two : ∀ (p q : RhoFloor.Track102.Five → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Degree 2 p →
    RhoFloor.Track102.Degree 2 q →
      ∀ (T : RhoFloor.Track102.Bit → RhoFloor.Track102.Bit → RhoFloor.Track102.Bit),
        ¬∀ (z : RhoFloor.Track102.Five), RhoFloor.Track102.fiveWord z = T (p z) (q z)
RhoFloor.Track102.phase_add : ∀ (x y : ZMod 2),
  RhoFloor.Track102.phase (x + y) = RhoFloor.Track102.phase x * RhoFloor.Track102.phase y
@RhoFloor.Track102.linear_character : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [inst_2 : Fintype V] (L : Module.Dual (ZMod 2) V),
  ∑ v, RhoFloor.Track102.phase (L v) = if L = 0 then ↑(Fintype.card V) else 0
@RhoFloor.Track102.bilinear_bias : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [inst_2 : Fintype V] (B : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V),
  (∑ v, ∑ w, RhoFloor.Track102.phase ((B v) w)) * 2 ^ Module.finrank (ZMod 2) ↥B.range = ↑(Fintype.card V) ^ 2
@RhoFloor.Track102.fourier_indicator : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [Fintype V] [inst_3 : Fintype (Module.Dual (ZMod 2) V)] (x y : V),
  ∑ φ, RhoFloor.Track102.phase (φ x) * RhoFloor.Track102.phase (φ y) =
    if x = y then ↑(Fintype.card (Module.Dual (ZMod 2) V)) else 0
@RhoFloor.Track102.low_rank_count : ∀ {M : Type} [DecidableEq M] (h t : ℕ) (low : Finset M)
  (factor : (Fin h → Fin t → ZMod 2) × (Fin t → Fin h → ZMod 2) → M),
  (∀ m ∈ low, ∃ pair, factor pair = m) → low.card ≤ 2 ^ (2 * h * t)
@RhoFloor.Track102.fourier_split : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (low : Finset I)
  (a : I → ℝ) (p q e : ℝ),
  p ≤ (∑ i, a i) / ↑(Fintype.card I) →
    (∀ (i : I), a i ≤ 1) → (∀ i ∉ low, a i ≤ q) → 0 ≤ q → ↑low.card ≤ e * ↑(Fintype.card I) → p ≤ e + q
@RhoFloor.Track102.product_readout : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (h t s d : ℕ)
  (low : Finset I) (a : I → ℝ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      (∀ i ∉ low, a i ≤ 1 / 2 ^ (t * s)) →
        ↑low.card * 2 ^ d ≤ 2 ^ (2 * h * t) * ↑(Fintype.card I) → p ≤ 2 ^ (2 * h * t) / 2 ^ d + 1 / 2 ^ (t * s)
@RhoFloor.Track102.triple_readout : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (h t s d : ℕ)
  (low : Finset I) (a : I → ℝ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      (∀ i ∉ low, a i ≤ (2 / 2 ^ t) ^ s) →
        ↑low.card * 2 ^ d ≤ 2 ^ (t + 1) * 2 ^ (2 * h * (2 * t)) * ↑(Fintype.card I) →
          p ≤ 2 ^ (t + 1 + 2 * h * (2 * t)) / 2 ^ d + (2 / 2 ^ t) ^ s
RhoFloor.Track102.endpoint_selector : ∀ (x y : ZMod 2), x + y ≠ 0 → x * (1 + y) = 1 ∨ y * (1 + x) = 1
@RhoFloor.Track102.all_flats : ∀ {C A T : Type} [inst : DecidableEq C] [inst_1 : DecidableEq T]
  (pool seed grow : Finset C) (flats : Finset A) (targets : A → Finset T) (cost : C → ℕ) (output : C → A → T)
  (degree : T → ℕ) (n J L m : ℕ) (ε : ℝ),
  (∀ c ∈ pool, ↑(cost c) ≤ (1 + ε) * ↑n) →
    (∀ a ∈ flats, ∀ c ∈ pool, degree (output c a) ≤ 2 * J → output c a ∈ targets a) →
      (∀ a ∈ flats, (targets a).card ≤ L) →
        (∀ a ∈ flats, ∀ y ∈ targets a, {c ∈ pool \ (seed ∪ grow) | output c a = y}.card ≤ m) →
          seed.card + grow.card + flats.card * (L * m) < pool.card →
            ∃ c ∈ pool, ↑(cost c) ≤ (1 + ε) * ↑n ∧ ∀ a ∈ flats, 2 * J < degree (output c a)
RhoFloor.Track102.fourier_example : 1 / 16 ≤ 2 ^ (2 * 2 * 1) / 2 ^ 8 + 1 / 2 ^ (1 * 4) ∧
  1 / 16 ≤ 2 ^ (1 + 1 + 2 * 2 * (2 * 1)) / 2 ^ 16 + (2 / 2 ^ 1) ^ 4 ∧
    ∃ c ∈ {2, 3}, ↑c ≤ (1 + 1 / 3) * 3 ∧ ∀ a ∈ {0, 1}, 2 * 1 < c + a
RhoFloor.Track102.leading_union : ∀ (a b p q : Finset ℕ),
  a = p ∨ RhoFloor.Track102.lowerTerm a p →
    b = q ∨ RhoFloor.Track102.lowerTerm b q →
      Disjoint p q → (a, b) ≠ (p, q) → RhoFloor.Track102.lowerTerm (a ∪ b) (p ∪ q)
RhoFloor.Track102.leading_coefficient : ∀ (P Q : Finset (Finset ℕ)) (p q : Finset ℕ),
  p ∈ P →
    q ∈ Q →
      Disjoint p q →
        (∀ a ∈ P, a = p ∨ RhoFloor.Track102.lowerTerm a p) →
          (∀ b ∈ Q, b = q ∨ RhoFloor.Track102.lowerTerm b q) → (∑ ab ∈ P ×ˢ Q, if ab.1 ∪ ab.2 = p ∪ q then 1 else 0) = 1
@RhoFloor.Track102.deficiency_mono : ∀ {X : Type} [inst : DecidableEq X] (t : ℕ) (p : Finset X)
  (Q U U' : Finset (Finset X)), U ⊆ U' → RhoFloor.Track102.deficient t p Q U' → RhoFloor.Track102.deficient t p Q U
RhoFloor.Track102.overlapping_candidates : RhoFloor.Track102.deficient 1 {0, 1} {{2, 3}, {2, 4}} ∅ ∧
  ¬Disjoint {2, 3} {2, 4}
@RhoFloor.Track102.distinct_extensions : ∀ {X : Type} [inst : DecidableEq X] (p : Finset X) (Q U : Finset (Finset X)),
  (Finset.image (fun q => p ∪ q) (RhoFloor.Track102.missingPairs p Q U)).card =
    (RhoFloor.Track102.missingPairs p Q U).card
RhoFloor.Track102.deficient_failure : ∀ (t : ℕ) (f : ℕ → ℝ) (bad : Finset ℕ),
  bad.card ≤ 1 →
    (∀ i < 2 ^ (2 * t), f i ≤ 1) →
      (∀ i < 2 ^ (2 * t), i ∉ bad → f i ≤ 1 / 2 ^ t) →
        (∑ i ∈ Finset.range (2 ^ (2 * t)), f i) / 2 ^ (2 * t) ≤ 1 / 2 ^ (2 * t) + 1 / 2 ^ t
@RhoFloor.Track102.union_count : ∀ {X : Type} [inst : DecidableEq X] (P : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (U : Finset (Finset X)) (C : Finset X → Finset (Finset X)) (k m : ℕ),
  (∀ p ∈ P, k ≤ (Q p).card) →
    (∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q ∈ C (p ∪ q)) → (∀ u ∈ U, (C u).card ≤ m) → P.card * k ≤ m * U.card
@RhoFloor.Track102.pivot_growth : ∀ {X : Type} [inst : DecidableEq X] (P good U : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (j budget k : ℕ),
  P.card ≤ 2 * good.card →
    budget ≤ 2 * k →
      (∀ p ∈ good, k ≤ (Q p).card) →
        (∀ p ∈ good, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q.card = 2) →
          (∀ u ∈ U, u.card = 2 * j + 2) → P.card * budget ≤ 4 * (2 * j + 2).choose 2 * U.card
@RhoFloor.Track102.selector_span : ∀ {X : Type} [inst : DecidableEq X] (P U : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (J k dimension : ℕ),
  k ≤ P.card →
    (∀ p ∈ P, k ≤ (Q p).card) →
      (∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U) →
        (∀ u ∈ U, u.card = 4 * J) → U.card ≤ dimension → k ^ 2 ≤ 2 ^ (4 * J) * dimension
RhoFloor.Track102.growth_example : (∀ p ∈ {{0, 1}},
    ∀ q ∈ {{2, 3}}, Disjoint p q ∧ p ∪ q ∈ {{0, 1, 2, 3}} ∧ q.card = 2) ∧
  (∀ u ∈ {{0, 1, 2, 3}}, u.card = 4) ∧ 1 ^ 2 ≤ 2 ^ (4 * 1) * 1
@RhoFloor.Track102.tensor_mean : ∀ {A R : Type} [inst : Fintype A] [inst_1 : Field R] [CharZero R] (m : ℕ)
  (g : Fin m → A → R), (∑ z, ∏ i, g i (z i)) / ↑(Fintype.card (Fin m → A)) = ∏ i, (∑ x, g i x) / ↑(Fintype.card A)
@RhoFloor.Track102.convex_error : ∀ {I : Type} [inst : Fintype I] (w a b : I → ℝ),
  ∑ i, w i = 1 → (∀ (i : I), 0 ≤ w i) → ∀ (ε : ℝ), (∀ (i : I), |a i - b i| ≤ ε) → |∑ i, w i * a i - ∑ i, w i * b i| ≤ ε
@RhoFloor.Track102.averaged_error : ∀ {I : Type} [inst : Fintype I] [Nonempty I] (a b : I → ℝ) (ε : ℝ),
  (∀ (i : I), |a i - b i| ≤ ε) → |(Finset.univ.expect fun i => a i) - Finset.univ.expect fun i => b i| ≤ ε
@RhoFloor.Track102.pointwise_lifting : ∀ {I J V : Type} [inst : Fintype I] [Nonempty I] [inst_2 : Fintype J]
  [Nonempty J] [inst_4 : AddCommGroup V] [inst_5 : Fintype V] (X : I → V) (f : V → RhoFloor.Track102.Bit)
  (p : J → V → RhoFloor.Track102.Bit) (ε ξ : ℝ) (D : ℕ),
  (∀ (j : J), RhoFloor.Track102.Degree D (p j)) →
    (∀ (x : V), (Finset.univ.expect fun j => if p j x = f x then 0 else 1) ≤ ξ) →
      (∀ (q : V → RhoFloor.Track102.Bit),
          RhoFloor.Track102.Degree D q →
            |(Finset.univ.expect fun i => RhoFloor.Track102.bitVal (q (X i))) -
                  Finset.univ.expect fun x => RhoFloor.Track102.bitVal (q x)| ≤
              ε) →
        |(Finset.univ.expect fun i => RhoFloor.Track102.bitVal (f (X i))) -
              Finset.univ.expect fun x => RhoFloor.Track102.bitVal (f x)| ≤
          ε + 2 * ξ
@RhoFloor.Track102.fair_masks : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [Fintype V] [inst_3 : Fintype (Module.Dual RhoFloor.Track102.Bit V)] (v : V),
  v ≠ 0 → ∀ (j : ℕ), (Finset.univ.expect fun a => ∏ i, if (a i) v = 0 then 1 else 0) = (1 / 2) ^ j
@RhoFloor.Track102.zero_test_degree : ∀ {V : Type} [inst : AddCommGroup V] {E : Type} [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module RhoFloor.Track102.Bit E] (Q : V → E) (j d : ℕ),
  (∀ (a : Module.Dual RhoFloor.Track102.Bit E), RhoFloor.Track102.Degree d fun x => a (Q x)) →
    ∀ (a : Fin j → Module.Dual RhoFloor.Track102.Bit E),
      RhoFloor.Track102.Degree (j * d) fun x => ∏ i, (1 + (a i) (Q x))
@RhoFloor.Track102.xor_union : ∀ {I : Type} [inst : Fintype I] (S j : ℕ) (p : I → Fin S → RhoFloor.Track102.Bit)
  (b : Fin S → RhoFloor.Track102.Bit),
  (∀ (s : Fin S), (Finset.univ.expect fun i => if p i s = b s then 0 else 1) ≤ (1 / 2) ^ j) →
    (Finset.univ.expect fun i => if ∑ s, p i s = ∑ s, b s then 0 else 1) ≤ ↑S * (1 / 2) ^ j
RhoFloor.Track102.slice_cost : ∀ (N h overhead per : ℕ), per ≤ 2 ^ overhead → 2 ^ (N - h) * per ≤ 2 ^ (N - h + overhead)
@RhoFloor.Track102.quasipoly_transfer : ∀ {I V : Type} [inst : Fintype I] [Nonempty I] [inst_2 : AddCommGroup V]
  [inst_3 : Fintype V] (X : I → V) (f : V → RhoFloor.Track102.Bit) (D L a : ℕ) (ε : ℝ),
  (∀ (g : V → RhoFloor.Track102.Bit),
      RhoFloor.Track102.Degree D g →
        |(Finset.univ.expect fun i => RhoFloor.Track102.bitVal (g (X i))) -
              Finset.univ.expect fun x => RhoFloor.Track102.bitVal (g x)| ≤
          ε) →
    Fintype.card I ≤ 2 ^ L ^ a →
      RhoFloor.Track102.Degree D f →
        ∀ cost ≤ 2 ^ L ^ a,
          |(Finset.univ.expect fun i => RhoFloor.Track102.χ (f (X i))) -
                  Finset.univ.expect fun x => RhoFloor.Track102.χ (f x)| ≤
              2 * ε ∧
            Fintype.card I * cost ≤ 2 ^ (2 * L ^ a)
@RhoFloor.Track102.power_bias : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track102.Bit K]
  [inst_2 : Fintype K] (n ℓ : ℕ),
  Fintype.card K = 2 ^ ℓ →
    ∀ (L : Module.Dual RhoFloor.Track102.Bit K),
      L ≠ 0 → RhoFloor.Track102.Bias (fun z i => L (z.2 * z.1 ^ ↑i)) (↑n / 2 ^ ℓ)
@RhoFloor.Track102.xor_error : ∀ {K : Type} [inst : Field K] [inst_1 : Algebra RhoFloor.Track102.Bit K]
  [inst_2 : Fintype K] (n d ℓ : ℕ) [Fintype (Module.Dual RhoFloor.Track102.Bit (RhoFloor.Track102.Cube n))],
  Fintype.card K = 2 ^ ℓ →
    ∀ (L : Module.Dual RhoFloor.Track102.Bit K),
      L ≠ 0 →
        ∀ (τ : ℝ),
          0 ≤ τ →
            τ ≤ 4 →
              ↑n / 2 ^ ℓ ≤ (τ / 4) ^ 2 ^ d →
                RhoFloor.Track102.Fools (fun z => ∑ j, fun i => L ((z j).2 * (z j).1 ^ ↑i)) (d + 1) τ
RhoFloor.Track102.subexponential : ∀ (a C : ℝ),
  a < 1 → (fun n => C * (Real.log n ^ 2 * n ^ a)) =o[Filter.atTop] fun n => n
@RhoFloor.Track102.preserve_pair : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [FiniteDimensional RhoFloor.Track102.Bit V] (A B : V → RhoFloor.Track102.Bit) (x v : V)
  (U : Submodule RhoFloor.Track102.Bit V),
  v ∈ U →
    RhoFloor.Track102.OnFlat x U A →
      RhoFloor.Track102.OnFlat x U B →
        ∃ W ≤ U,
          v ∈ W ∧
            Module.finrank RhoFloor.Track102.Bit ↥U ≤ Module.finrank RhoFloor.Track102.Bit ↥W + 1 ∧
              RhoFloor.Track102.OnFlat x W fun z => A z * B z
@RhoFloor.Track102.pin_prefix : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [FiniteDimensional RhoFloor.Track102.Bit V] (m : ℕ) (wire : ℕ → V → RhoFloor.Track102.Bit),
  (∀ i < m,
      ∀ (x : V) (U : Submodule RhoFloor.Track102.Bit V),
        (∀ j < i, RhoFloor.Track102.OnFlat x U (wire j)) →
          ∃ A B, RhoFloor.Track102.OnFlat x U A ∧ RhoFloor.Track102.OnFlat x U B ∧ ∀ (z : V), wire i z = A z * B z) →
    ∀ (x v : V),
      ∃ U,
        v ∈ U ∧
          Module.finrank RhoFloor.Track102.Bit V ≤ Module.finrank RhoFloor.Track102.Bit ↥U + m ∧
            ∀ j < m, RhoFloor.Track102.OnFlat x U (wire j)
@RhoFloor.Track102.directional_lower : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [FiniteDimensional RhoFloor.Track102.Bit V] [Fintype V] {m b r : ℕ}
  (f : V → RhoFloor.Track102.Bit),
  RhoFloor.Track102.Cut m b f →
    r + m ≤ Module.finrank RhoFloor.Track102.Bit V →
      RhoFloor.Track102.Star r f → Module.finrank RhoFloor.Track102.Bit V ≤ 2 * b
RhoFloor.Track102.sharp_lower : ∀ (n r s : ℕ),
  r ≤ n →
    0 < n →
      ∀ (f : RhoFloor.Track102.Cube n → RhoFloor.Track102.Bit),
        RhoFloor.Track102.Costed s f → RhoFloor.Track102.Star r f → n - r + (n + 1) / 2 ≤ s
@RhoFloor.Track102.polar_range : ∀ {V W : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [inst_2 : AddCommGroup W] [inst_3 : _root_.Module RhoFloor.Track102.Bit W] {s : ℕ} (F : V → W)
  (g : V → RhoFloor.Track102.Cube s) (A : V →ₗ[RhoFloor.Track102.Bit] W)
  (B : RhoFloor.Track102.Cube s →ₗ[RhoFloor.Track102.Bit] W) (c : W),
  (∀ (x : V), F x = A x + B (g x) + c) → ∀ (u v : V), F (u + v) - F u - F v + F 0 ∈ B.range
@RhoFloor.Track102.pair_basis : ∀ {n d : ℕ} (l r : Fin d → Fin n),
  (∀ (i : Fin d), l i < r i) →
    (Function.Injective fun i => (l i, r i)) →
      ∀ (i : Fin d),
        have x := Pi.single (l i) 1;
        have y := Pi.single (r i) 1;
        RhoFloor.Track102.pairs l r (x + y) - RhoFloor.Track102.pairs l r x - RhoFloor.Track102.pairs l r y +
            RhoFloor.Track102.pairs l r 0 =
          Pi.single i 1
@RhoFloor.Track102.p5_exact : ∀ {n d : ℕ} (l r : Fin d → Fin n),
  (∀ (i : Fin d), l i < r i) →
    (Function.Injective fun i => (l i, r i)) →
      ∀ (L : RhoFloor.Track102.Cube n →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube d),
        have F := fun x => L x + RhoFloor.Track102.pairs l r x;
        (∀ (x : RhoFloor.Track102.Cube n) (i : Fin d), F x i = L x i + x (l i) * x (r i)) ∧
          ∀ (s : ℕ) (g : RhoFloor.Track102.Cube n → RhoFloor.Track102.Cube s)
            (A : RhoFloor.Track102.Cube n →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube d)
            (B : RhoFloor.Track102.Cube s →ₗ[RhoFloor.Track102.Bit] RhoFloor.Track102.Cube d)
            (c : RhoFloor.Track102.Cube d), (∀ (x : RhoFloor.Track102.Cube n), F x = A x + B (g x) + c) → d ≤ s
@RhoFloor.Track102.dense_mq : ∀ {V W : Type} [AddCommGroup V] [inst : AddCommGroup W]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit W] [inst_2 : Fintype V] {I : Type} [inst_3 : Fintype I] [Nonempty I]
  [inst_5 : DecidableEq W] (Q : V → W) (mask : I → Module.Dual RhoFloor.Track102.Bit W) (ε : ℝ),
  0 ≤ ε →
    (∀ (v : W), v ≠ 0 → |Finset.univ.expect fun i => RhoFloor.Track102.χ ((mask i) v)| ≤ ε) →
      |(Finset.univ.expect fun i => Finset.univ.expect fun x => RhoFloor.Track102.χ ((mask i) (Q x))) -
            Finset.univ.expect fun x => if Q x = 0 then 1 else 0| ≤
        ε
@RhoFloor.Track102.cube_permutation : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K] (n : ℕ),
  Fintype.card K = 2 ^ n → Odd n → Function.Surjective fun x => x ^ 3
@RhoFloor.Track102.mimc_layer : ∀ {K : Type} [inst : Field K] [inst_1 : Fintype K]
  [inst_2 : Algebra RhoFloor.Track102.Bit K] (n s : ℕ),
  Odd n →
    1 < n →
      Fintype.card K = 2 ^ n →
        ∀ (g : K → RhoFloor.Track102.Cube s) (A : K →ₗ[RhoFloor.Track102.Bit] K)
          (B : RhoFloor.Track102.Cube s →ₗ[RhoFloor.Track102.Bit] K) (c : K),
          (∀ (x : K), x ^ 3 = A x + B (g x) + c) → n ≤ s
RhoFloor.Track102.schedule_checks : ∀ (b r h : ℕ) (degree : ℕ → ℕ),
  degree 0 ≤ 1 →
    (∀ (i : ℕ), degree (i + 1) ≤ 2 * degree i) →
      r * (b * 3) = 3 * b * r ∧
        6 * h = 3 * (2 * h) ∧ degree 6 ≤ 2 ^ 6 ∧ 3 * 10 * 20 > 3 * 128 ∧ 3 * 10 * 30 > 3 * 192 ∧ 3 * 10 * 38 > 3 * 256
@RhoFloor.Track102.rank_subadditive : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  {E : Type} [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) V]
  [FiniteDimensional (ZMod 2) E] (A B : V →ₗ[ZMod 2] E),
  Module.finrank (ZMod 2) ↥(A - B).range ≤ Module.finrank (ZMod 2) ↥A.range + Module.finrank (ZMod 2) ↥B.range
@RhoFloor.Track102.low_rank_coset : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  {E F : Type} [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [inst_4 : AddCommGroup F]
  [inst_5 : _root_.Module (ZMod 2) F] [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) E] (t : ℕ)
  (L : F →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) F),
  (∀ z ∈ W, z ≠ 0 → 2 * t ≤ Module.finrank (ZMod 2) ↥(L z).range) →
    ∀ (x y : F), x - y ∈ W → Module.finrank (ZMod 2) ↥(L x).range < t → Module.finrank (ZMod 2) ↥(L y).range < t → x = y
@RhoFloor.Track102.triangular_inverse : ∀ {V E : Type} [inst : AddCommGroup E] (prev : V ≃ V) (mix : V → E),
  Function.Bijective fun x => (prev x.1, x.2 + mix (prev x.1))
@RhoFloor.Track102.designated_edge : ∀ {V : Type} (f : V → ZMod 2) (x : V), 1 * f x + 0 * f x = f x
@RhoFloor.Track102.pivot_rank : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {I : Type}
  [inst_2 : Fintype I] [FiniteDimensional (ZMod 2) V] (row : I → V) (coeff : I → Module.Dual (ZMod 2) V)
  (level : I → ℕ),
  (∀ (i : I), (coeff i) (row i) = 1) →
    (∀ (i j : I), i ≠ j → level j ≤ level i → (coeff i) (row j) = 0) → Fintype.card I ≤ Module.finrank (ZMod 2) V
@RhoFloor.Track102.restricted_products : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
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
@RhoFloor.Track102.light_masks : ∀ {M V E : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module (ZMod 2) M]
  [inst_2 : Fintype M] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [inst_6 : AddCommGroup E] [inst_7 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  (B : M →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) M) (t : ℕ),
  (∀ d ∈ W, d ≠ 0 → 2 * t ≤ Module.finrank (ZMod 2) ↥(B d).range) →
    {x | Module.finrank (ZMod 2) ↥(B x).range < t}.card * 2 ^ Module.finrank (ZMod 2) ↥W ≤ Fintype.card M
@RhoFloor.Track102.triple_collision : ∀ {M V E : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module (ZMod 2) M]
  [inst_2 : Fintype M] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [inst_6 : AddCommGroup E] [inst_7 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  (B : M →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) M) (t : ℕ),
  t + 1 ≤ Module.finrank (ZMod 2) ↥W →
    2 / 2 ^ t < (∑ x, 1 / 2 ^ Module.finrank (ZMod 2) ↥(B x).range) / ↑(Fintype.card M) →
      ∃ d ∈ W, d ≠ 0 ∧ Module.finrank (ZMod 2) ↥(B d).range < 2 * t
@RhoFloor.Track102.triple_union : ∀ {M I : Type} [DecidableEq I] [inst : Fintype I] [Nonempty I] [DecidableEq M]
  (low : M → Finset I) (W : Finset M) (a : I → ℝ) (h t s d : ℕ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      W.card ≤ 2 ^ (t + 1) →
        (∀ (i : I), (2 / 2 ^ t) ^ s < a i → ∃ L ∈ W, i ∈ low L) →
          (∀ L ∈ W, ↑(low L).card * 2 ^ d ≤ 2 ^ (2 * h * (2 * t)) * ↑(Fintype.card I)) →
            p ≤ 2 ^ (t + 1 + 2 * h * (2 * t)) / 2 ^ d + (2 / 2 ^ t) ^ s
RhoFloor.Track102.rank_collision_example : have B := 0;
∃ d ∈ ⊤, d ≠ 0 ∧ Module.finrank (ZMod 2) ↥(B d).range < 2 * 2
@RhoFloor.Track102.finite_mgf : ∀ {A : Type} [inst : Fintype A] [Nonempty A] (f : A → ℝ),
  (∀ (i j : A), |f i - f j| ≤ 1) →
    ∀ (t : ℝ),
      (Finset.univ.expect fun i => Real.exp (t * (f i - Finset.univ.expect fun j => f j))) ≤ Real.exp (t ^ 2 / 2)
@RhoFloor.Track102.repeated_mgf : ∀ {A : Type} [inst : Fintype A] [Nonempty A] (m : ℕ) (f : A → ℝ),
  (∀ (i j : A), |f i - f j| ≤ 1) →
    ∀ (t : ℝ),
      (Finset.univ.expect fun z => Real.exp (t * RhoFloor.Track102.sampleGap m f z)) ≤ Real.exp (↑m * (t ^ 2 / 2))
@RhoFloor.Track102.hoeffding : ∀ {A : Type} [inst : Fintype A] [Nonempty A] (m : ℕ) (f : A → ℝ),
  (∀ (i j : A), |f i - f j| ≤ 1) →
    ∀ (ε : ℝ), 0 ≤ ε → (Finset.univ.expect fun z => RhoFloor.Track102.miss f m ε z) ≤ 2 * Real.exp (-↑m * ε ^ 2 / 2)
@RhoFloor.Track102.simultaneous : ∀ {A S : Type} [inst : Fintype A] [Nonempty A] (m : ℕ) (tests : Finset S)
  (f : S → A → ℝ),
  (∀ (s : S) (i j : A), |f s i - f s j| ≤ 1) →
    ∀ (ε : ℝ),
      0 ≤ ε →
        ↑tests.card * (2 * Real.exp (-↑m * ε ^ 2 / 2)) < 1 →
          ∃ z, ∀ s ∈ tests, |RhoFloor.Track102.sampleGap m (f s) z| ≤ ε * ↑m
@RhoFloor.Track102.risk_step : ∀ {A S : Type} [inst : Fintype A] (m q : ℕ) (ε : ℝ) (f : S → A → ℝ) (next : S → ℝ → S)
  (s : S),
  RhoFloor.Track102.risk m ε f next (q + 1) s =
    Finset.univ.expect fun z =>
      if ε * ↑m < |RhoFloor.Track102.sampleGap m (f s) z| then 1
      else RhoFloor.Track102.risk m ε f next q (next s (Finset.univ.expect fun i => f s (z i)))
@RhoFloor.Track102.adaptive_simulation : ∀ {A S : Type} [inst : Fintype A] [Nonempty A] (m q : ℕ) (f : S → A → ℝ)
  (next : S → ℝ → S),
  (∀ (s : S) (i j : A), |f s i - f s j| ≤ 1) →
    ∀ (ε : ℝ), 0 ≤ ε → ∀ (s : S), RhoFloor.Track102.risk m ε f next q s ≤ ↑q * (2 * Real.exp (-↑m * ε ^ 2 / 2))
@RhoFloor.Track102.barrier : ∀ {A S : Type} [inst : Fintype A] [Nonempty A] (m q : ℕ) (f : S → A → ℝ)
  (next : S → ℝ → S),
  (∀ (s : S) (i j : A), |f s i - f s j| ≤ 1) →
    ∀ (ε gap : ℝ),
      0 < ε →
        0 < m →
          ↑q * (2 * Real.exp (-↑m * ε ^ 2 / 2)) < gap / 2 →
            ∀ (s : S),
              RhoFloor.Track102.risk m ε f next q s < gap / 2 ∧
                ∀ (z : Fin m → A),
                  |RhoFloor.Track102.sampleGap m (f s) z| ≤ ε * ↑m →
                    |(Finset.univ.expect fun i => f s (z i)) - Finset.univ.expect fun x => f s x| ≤ ε
RhoFloor.Track102.bent_cell : ∀ (a : RhoFloor.Track102.Pair),
  ∑ x, RhoFloor.Track102.bentSign x * RhoFloor.Track102.pairChar a x = 2 * RhoFloor.Track102.χ (a.1 * a.2)
RhoFloor.Track102.bent_spectrum : ∀ (m : ℕ) (a : Fin m → RhoFloor.Track102.Pair),
  |∑ x, (∏ i, RhoFloor.Track102.bentSign (x i)) * ∏ i, RhoFloor.Track102.pairChar (a i) (x i)| = 2 ^ m ∧
    ↑(Fintype.card (Fin m → RhoFloor.Track102.Pair)) = (2 ^ m) ^ 2
@RhoFloor.Track102.bent_conditioned : ∀ {A : Type} [inst : Fintype A] (s c : A → ℝ) (m : ℕ),
  (∀ (x : A), s x ^ 2 = 1) →
    ↑(Fintype.card A) = (2 ^ m) ^ 2 →
      ∑ x, s x = 2 ^ m →
        ∑ x, c x = 0 →
          |∑ x, s x * c x| = 2 ^ m →
            have w := fun x => (1 + s x) / 2;
            |(∑ x, w x * c x) / ∑ x, w x| = 1 / (2 ^ m + 1) ∧ (∑ x, w x * s x) / ∑ x, w x = 1
RhoFloor.Track102.third_difference : ∀ (x u v w : RhoFloor.Track102.Triple),
  RhoFloor.Track102.derivBit (RhoFloor.Track102.derivBit (RhoFloor.Track102.derivBit RhoFloor.Track102.cubic u) v) w x =
    RhoFloor.Track102.det3 u v w
RhoFloor.Track102.cubic_average : ∑ z, RhoFloor.Track102.phase (RhoFloor.Track102.det3 z.1 z.2.1 z.2.2) = 176
RhoFloor.Track102.gowers_eighth : ∀ (m : ℕ) (x : Fin m → RhoFloor.Track102.Triple),
  (Finset.univ.expect fun z =>
      ∏ i,
        RhoFloor.Track102.χ
          (RhoFloor.Track102.derivBit
            (RhoFloor.Track102.derivBit (RhoFloor.Track102.derivBit RhoFloor.Track102.cubic (z i).1) (z i).2.1)
            (z i).2.2 (x i))) =
    (11 / 32) ^ m
RhoFloor.Track102.modular_spectrum : ∀ (m : ℕ) (a : Fin m → RhoFloor.Track102.Bit),
  Complex.normSq ((∑ x, ∏ i, RhoFloor.Track102.modPhase (a i) (x i)) / ↑(Fintype.card (RhoFloor.Track102.Cube m))) =
    (1 / 2) ^ m
RhoFloor.Track102.sign_add : ∀ (a b : RhoFloor.Track102.Bit),
  RhoFloor.Track102.χ (a + b) = RhoFloor.Track102.χ a * RhoFloor.Track102.χ b
RhoFloor.Track102.sign_unit : ∀ (b : RhoFloor.Track102.Bit), |RhoFloor.Track102.χ b| = 1 ∧ RhoFloor.Track102.χ b ^ 2 = 1
RhoFloor.Track102.dual_card : ∀ (V : Type) [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [inst_2 : Fintype V] [inst_3 : Fintype (Module.Dual RhoFloor.Track102.Bit V)],
  Fintype.card (Module.Dual RhoFloor.Track102.Bit V) = Fintype.card V
@RhoFloor.Track102.transform_inverse : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V]
  [inst_3 : Fintype (Module.Dual RhoFloor.Track102.Bit V)] (g : V → ℝ) (x : V),
  ∑ a, RhoFloor.Track102.coeff g a * RhoFloor.Track102.χ (a x) = g x
@RhoFloor.Track102.parseval : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [inst_2 : Fintype V] [inst_3 : Fintype (Module.Dual RhoFloor.Track102.Bit V)] (g : V → ℝ),
  ∑ a, RhoFloor.Track102.coeff g a ^ 2 = Finset.univ.expect fun x => g x ^ 2
@RhoFloor.Track102.convolution : ∀ {V I : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track102.Bit V]
  [inst_2 : Fintype V] [inst_3 : Fintype I] (X : I → V) (g : V → ℝ) (a : Module.Dual RhoFloor.Track102.Bit V),
  RhoFloor.Track102.coeff (RhoFloor.Track102.smooth X g) a =
    RhoFloor.Track102.coeff g a * Finset.univ.expect fun i => RhoFloor.Track102.χ (a (X i))
@RhoFloor.Track102.smooth_square : ∀ {V I : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] [Fintype (Module.Dual RhoFloor.Track102.Bit V)]
  [inst_4 : Fintype I] [Nonempty I] (X : I → V) (β : ℝ),
  RhoFloor.Track102.Bias X β →
    ∀ (g : V → ℝ),
      (∀ (x : V), g x ^ 2 = 1) →
        (Finset.univ.expect fun y => RhoFloor.Track102.smooth X g y ^ 2) ≤ (Finset.univ.expect fun y => g y) ^ 2 + β ^ 2
@RhoFloor.Track102.support_bias : ∀ {V I : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] [Fintype (Module.Dual RhoFloor.Track102.Bit V)]
  [inst_4 : Fintype I] [Nonempty I] (samples : I → V) (β : ℝ),
  RhoFloor.Track102.Bias samples β → ↑(Fintype.card V) / ↑(Fintype.card I) ≤ 1 + (↑(Fintype.card V) - 1) * β ^ 2
@RhoFloor.Track102.pair_entry : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] (a b : V)
  (i j : Module.Dual (ZMod 2) V), j (((RhoFloor.Track102.exteriorRow a) b) i) = i a * j b - i b * j a
@RhoFloor.Track102.exceptional_cap : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) V →ₗ[ZMod 2] V)) (t : ℕ),
  Module.finrank (ZMod 2) ↥U + t.choose 2 < t * t →
    ∃ S,
      Module.finrank (ZMod 2) ↥S < t ∧
        ∀ a ∉ S, Module.finrank (ZMod 2) ↥(Submodule.comap (RhoFloor.Track102.exteriorRow a) U) ≤ t
@RhoFloor.Track102.wedge_seeding : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [inst_3 : Fintype V] (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) V →ₗ[ZMod 2] V))
  (t : ℕ),
  Module.finrank (ZMod 2) ↥U + t.choose 2 < t * t →
    ∑ a, Nat.card ↥(Submodule.comap (RhoFloor.Track102.exteriorRow a) U) ≤ 2 * 2 ^ t * Fintype.card V
RhoFloor.Track102.wedge_example : Module.finrank (ZMod 2) ↥⊥ + Nat.choose 2 2 < 2 * 2
@RhoFloor.Track102.pair_replace : ∀ {V J : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] [inst_2 : Fintype J]
  (Y : J → V) (d : ℕ) (e : ℝ),
  RhoFloor.Track102.Fools Y d e →
    ∀ (f : V → RhoFloor.Track102.Bit),
      RhoFloor.Track102.Degree (d + 1) f →
        ∀ (a b : V),
          |(Finset.univ.expect fun j => RhoFloor.Track102.χ (f (Y j + a)) * RhoFloor.Track102.χ (f (Y j + b))) -
                Finset.univ.expect fun y => RhoFloor.Track102.χ (f (y + a)) * RhoFloor.Track102.χ (f (y + b))| ≤
            e
@RhoFloor.Track102.pair_average : ∀ {V I J : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] [inst_2 : Fintype I]
  [Nonempty I] [inst_4 : Fintype J] (X : I → V) (Y : J → V) (d : ℕ) (e : ℝ),
  RhoFloor.Track102.Fools Y d e →
    ∀ (f : V → RhoFloor.Track102.Bit),
      RhoFloor.Track102.Degree (d + 1) f →
        ∀ {K : Type} [inst_5 : Fintype K] [Nonempty K] (Z : K → V),
          have g := fun x => RhoFloor.Track102.χ (f x);
          |(Finset.univ.expect fun j => RhoFloor.Track102.smooth X g (Y j) * RhoFloor.Track102.smooth Z g (Y j)) -
                Finset.univ.expect fun y => RhoFloor.Track102.smooth X g y * RhoFloor.Track102.smooth Z g y| ≤
            e
@RhoFloor.Track102.smooth_mean : ∀ {V I : Type} [inst : AddCommGroup V] [inst_1 : Fintype V] [inst_2 : Fintype I]
  [Nonempty I] (X : I → V) (g : V → ℝ),
  (Finset.univ.expect fun x => RhoFloor.Track102.smooth X g x) = Finset.univ.expect fun x => g x
@RhoFloor.Track102.jensen_step : ∀ {V I J : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] [inst_3 : Fintype I] [Nonempty I]
  [inst_5 : Fintype J] [Nonempty J] [Fintype (Module.Dual RhoFloor.Track102.Bit V)] (X : I → V) (Y : J → V) (β e : ℝ),
  RhoFloor.Track102.Bias X β →
    ∀ (d : ℕ),
      RhoFloor.Track102.Fools Y d e →
        ∀ (f : V → RhoFloor.Track102.Bit),
          RhoFloor.Track102.Degree (d + 1) f →
            ((Finset.univ.expect fun j => Finset.univ.expect fun i => RhoFloor.Track102.χ (f (Y j + X i))) -
                  Finset.univ.expect fun y => RhoFloor.Track102.χ (f y)) ^
                2 ≤
              β ^ 2 + 3 * e
@RhoFloor.Track102.linear_fooling : ∀ {V I : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] [inst_3 : Fintype I] [Nonempty I] (X : I → V)
  (β : ℝ), 0 ≤ β → RhoFloor.Track102.Bias X β → RhoFloor.Track102.Fools X 1 β
@RhoFloor.Track102.xor_recursion : ∀ {V I : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track102.Bit V] [inst_2 : Fintype V] [inst_3 : Fintype I] [Nonempty I]
  [Fintype (Module.Dual RhoFloor.Track102.Bit V)] (X : I → V) (d : ℕ) (t : ℝ),
  0 ≤ t → t ≤ 1 → RhoFloor.Track102.Bias X (t ^ 2 ^ d) → RhoFloor.Track102.Fools (fun z => ∑ i, X (z i)) (d + 1) (4 * t)
```
