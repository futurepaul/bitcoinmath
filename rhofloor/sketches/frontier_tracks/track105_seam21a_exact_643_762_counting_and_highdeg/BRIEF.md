# Track 105 · Seam 21A

The sole umbrella theorem is `RhoFloor.Track105.track105_master_capstone`.
Its 188 leaves are direct references to all public source theorems of the
22 supporting modules. The library imports Mathlib and its own modules.
Use [the proof guide](PROOF_DRAFT.md) for the interpretation of hypotheses
and [the verification record](TRACK105_LEAN_STATUS.md) for reproduction.

The statements below use Lean's ordinary pretty printer at width 120.
The audit also checks the explicit printer, constructor representation,
conjunction structure, proof identity, definition reachability and private
kernel inventory. The finite interfaces leave machine costs, sampler
asymptotics and the complexity class hypotheses in the paper.

### Verbatim stdout

```text
RhoFloor.Track105.cubic_star : RhoFloor.Track105.Star 3 RhoFloor.Track105.cubic
RhoFloor.Track105.adaptive_witness : RhoFloor.Track105.Star 3 RhoFloor.Track105.cubic ∧
  ∃ Z Q,
    RhoFloor.Track105.quadratic Z ∧
      (∀ (b : RhoFloor.Track105.Bit), RhoFloor.Track105.quadratic (Q b)) ∧
        ∀ (x : RhoFloor.Track105.Port), RhoFloor.Track105.cubic x = Q (Z x) x
@RhoFloor.Track105.adaptive_layout : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] {h : ℕ} (Z : V → RhoFloor.Track105.Cube h)
  (A : RhoFloor.Track105.Cube h → V → RhoFloor.Track105.Bit) (U W : RhoFloor.Track105.Cube h → RhoFloor.Track105.Bit),
  (∀ (z : RhoFloor.Track105.Cube h), RhoFloor.Track105.quadratic (A z)) →
    ∃ Q,
      (∀ (z : RhoFloor.Track105.Cube h), RhoFloor.Track105.quadratic (Q z)) ∧
        ∀ (x : V), A (Z x) x * U (Z x) * W (Z x) = Q (Z x) x
@RhoFloor.Track105.all_shifts : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track105.Bit V]
  {C A T : Type} [inst_2 : DecidableEq C] [inst_3 : DecidableEq T] (pool failed : Finset C) (tests : Finset A)
  (q : C → A → T) (target : A → T) (m : A → ℕ) (word : C → V → RhoFloor.Track105.Bit) (r : ℕ),
  (∀ a ∈ tests, {c ∈ pool \ failed | q c a = target a}.card ≤ m a) →
    failed.card + ∑ a ∈ tests, m a < pool.card →
      (∀ (v : V),
          v ≠ 0 →
            ∀ (x : V) (W : Submodule RhoFloor.Track105.Bit V),
              r ≤ Module.finrank RhoFloor.Track105.Bit ↥W →
                ∀ (L : Module.Dual RhoFloor.Track105.Bit V) (b : RhoFloor.Track105.Bit),
                  ∃ a ∈ tests,
                    ∀ c ∈ pool, (∀ u ∈ W, RhoFloor.Track105.derivBit (word c) v (x + u) = L u + b) → q c a = target a) →
        ∃ c ∈ pool, RhoFloor.Track105.Star r (word c)
RhoFloor.Track105.endpoint_isolation : ∀ (x y u v : RhoFloor.Track105.Bit), x * (1 + y) = 1 → x * u + y * v = u
@RhoFloor.Track105.residual_character : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] {E : Type} [inst_2 : AddCommGroup E]
  [inst_3 : _root_.Module RhoFloor.Track105.Bit E] (Z : V → E) (Q : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Quad Z →
    RhoFloor.Track105.quadratic Q →
      ∀ (φ : Module.Dual RhoFloor.Track105.Bit E), RhoFloor.Track105.quadratic fun x => Q x + φ (Z x)
@RhoFloor.Track105.lookup_count : ∀ {E : Type} [inst : AddCommGroup E] [inst_1 : _root_.Module RhoFloor.Track105.Bit E]
  {X : Type} [inst_2 : Fintype X] [inst_3 : Fintype E] [inst_4 : Fintype (Module.Dual RhoFloor.Track105.Bit E)]
  (Z : X → E) (Q : E → X → RhoFloor.Track105.Bit),
  ∑ z, ∑ φ, RhoFloor.Track105.signBit (φ z) * ∑ x, RhoFloor.Track105.signBit (Q z x + φ (Z x)) =
    ↑(Fintype.card (Module.Dual RhoFloor.Track105.Bit E)) * ∑ x, RhoFloor.Track105.signBit (Q (Z x) x)
@RhoFloor.Track105.paired_index : ∀ {X : Type} [inst : Fintype X] (h : ℕ) (Z W : X → RhoFloor.Track105.Cube h)
  (P Q : RhoFloor.Track105.Cube h → X → RhoFloor.Track105.Bit)
  [inst_1 : Fintype (Module.Dual RhoFloor.Track105.Bit (RhoFloor.Track105.Cube h × RhoFloor.Track105.Cube h))],
  ∑ z, ∑ φ, RhoFloor.Track105.signBit (φ z) * ∑ x, RhoFloor.Track105.signBit (P z.1 x + Q z.2 x + φ (Z x, W x)) =
    ↑(Fintype.card (Module.Dual RhoFloor.Track105.Bit (RhoFloor.Track105.Cube h × RhoFloor.Track105.Cube h))) *
      ∑ x, RhoFloor.Track105.signBit (P (Z x) x + Q (W x) x)
RhoFloor.Track105.lookup_cost : ∀ (h : ℕ),
  Fintype.card (RhoFloor.Track105.Cube h × RhoFloor.Track105.Cube h) = 2 ^ (2 * h) ∧
    Fintype.card
        ((RhoFloor.Track105.Cube h × RhoFloor.Track105.Cube h) × RhoFloor.Track105.Cube h × RhoFloor.Track105.Cube h) =
      2 ^ (4 * h)
RhoFloor.Track105.prefix_savings : ∀ (h n r A k : ℕ),
  h * r ≤ A * n + r → 8 * k * A ≤ r → 8 * k ≤ n → 0 < r → 4 * h * k ≤ n
@RhoFloor.Track105.eliminate_trace : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {s : ℕ}
  (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (u : RhoFloor.Track105.Cube s × RhoFloor.Track105.Cube s),
  (∃! l, (RhoFloor.Track105.rowSum A B L fun i => (l i, u.1 i, u.2 i)) = 0) ↔
    (RhoFloor.Track105.rawMap (fun i => A i ∘ₗ LinearMap.inl RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s))
          fun i => B i ∘ₗ LinearMap.inl RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s))
        u =
      -L ∘ₗ LinearMap.inl RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s)
@RhoFloor.Track105.dual_size : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} [FiniteDimensional RhoFloor.Track105.Bit X] (P Q : Fin s → Module.Dual RhoFloor.Track105.Bit X)
  (u : RhoFloor.Track105.Cube s × RhoFloor.Track105.Cube s),
  Nat.card { v // (RhoFloor.Track105.rawMap P Q) v = (RhoFloor.Track105.rawMap P Q) u } =
    2 ^ (2 * s - Module.finrank RhoFloor.Track105.Bit ↥(RhoFloor.Track105.rawMap P Q).range)
@RhoFloor.Track105.triangular_count : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {s : ℕ}
  (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s)) (a b : RhoFloor.Track105.Cube s)
  (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s)) (c : RhoFloor.Track105.Bit)
  [inst_2 : Fintype X],
  (∀ (x : X) (i : Fin s) (z w : RhoFloor.Track105.Cube s),
      (∀ j < i, z j = w j) →
        ((A i) (x, z) + a i) * ((B i) (x, z) + b i) = ((A i) (x, w) + a i) * ((B i) (x, w) + b i)) →
    ∃ run,
      (∀ (x : X) (i : Fin s), run x i = ((A i) (x, run x) + a i) * ((B i) (x, run x) + b i)) ∧
        (∑ x, RhoFloor.Track105.signBit (L (x, run x) + c)) * 2 ^ s =
          ↑(Fintype.card X) *
            ∑ t,
              if RhoFloor.Track105.rowSum A B L t = 0 then
                (∏ i, RhoFloor.Track105.weight (t i)) * RhoFloor.Track105.signBit (RhoFloor.Track105.phaseSum a b c t)
              else 0
RhoFloor.Track105.saving_clock : ∀ (s r m n : ℕ),
  r ≤ 2 * s →
    m ≤ s →
      ∀ ratio < 762 / 643,
        ↑s ≤ ratio * ↑n → ∃ ε, 0 < ε ∧ min (2 ^ r) (2 ^ RhoFloor.Track105.budget (2 * s - r) m) ≤ 2 ^ ((1 - ε) * ↑n)
RhoFloor.Track105.all_flat_witness : have G := fun x => x.1 * x.2;
∑ x, G x = 1 ∧
  ∀ (e : RhoFloor.Track105.Cube 2 ≃ RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
    ¬RhoFloor.Track105.Degree 1 fun x => G (e x)
RhoFloor.Track105.projection_transfer : ∀ (h k i : ℕ),
  h ≤ k + 2 → ∀ (D : ℕ → ℕ), (∀ r ≤ k, 2 * D r + 2 ≤ i) → ∀ (r : ℕ), r + 2 ≤ h → 2 * D r + 2 ≤ i
RhoFloor.Track105.code_volume : ∀ (b w : ℕ),
  {z | {i | z i ≠ 0}.card ≤ w}.card ≤ ∑ j ∈ Finset.range (w + 1), b.choose j * 3 ^ j
@RhoFloor.Track105.distance_union : ∀ {I : Type} [inst : Fintype I] (n h b w : ℕ)
  (rows : I → RhoFloor.Track105.Cube (n + h) → Fin b → Fin 4),
  (∀ (x : RhoFloor.Track105.Cube (n + h)),
      x ≠ 0 → ∀ (z : Fin b → Fin 4), {i | rows i x = z}.card * 2 ^ (2 * b) ≤ Fintype.card I) →
    {i | ∃ x, x ≠ 0 ∧ {j | rows i x j ≠ 0}.card ≤ w}.card * 2 ^ (2 * b) ≤
      (2 ^ (n + h) * ∑ j ∈ Finset.range (w + 1), b.choose j * 3 ^ j) * Fintype.card I
@RhoFloor.Track105.changed_anchor : ∀ {n h b w : ℕ} (Z : RhoFloor.Track105.Cube n → RhoFloor.Track105.Cube h)
  (code : RhoFloor.Track105.Cube n × RhoFloor.Track105.Cube h → Fin b → RhoFloor.Track105.Bit × RhoFloor.Track105.Bit),
  (∀ (z : RhoFloor.Track105.Cube n × RhoFloor.Track105.Cube h), z ≠ 0 → w ≤ {j | code z j ≠ 0}.card) →
    ∀ (x v : RhoFloor.Track105.Cube n), v ≠ 0 → w ≤ {j | code (v, Z (x + v) - Z x) j ≠ 0}.card
RhoFloor.Track105.active_variation : ∀ (L M l u z : RhoFloor.Track105.Bit),
  (L + l) * (M + z + u) - L * (M + z) - ((L + l) * (M + u) - L * M) = l * z
@RhoFloor.Track105.variation_rank : ∀ {V E : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] [FiniteDimensional RhoFloor.Track105.Bit V] [inst_3 : AddCommGroup E]
  [inst_4 : _root_.Module RhoFloor.Track105.Bit E] [FiniteDimensional RhoFloor.Track105.Bit E] (r : ℕ)
  (diff : V →ₗ[RhoFloor.Track105.Bit] RhoFloor.Track105.Cube (r + 1)) (mask : V →ₗ[RhoFloor.Track105.Bit] E),
  Module.finrank RhoFloor.Track105.Bit ↥mask.range ≤
    Module.finrank RhoFloor.Track105.Bit ↥(mask.domRestrict diff.ker).range + (r + 1)
RhoFloor.Track105.difference_failures : ∀ (b active T r : ℕ) (rank : ℕ → ℕ) (changed failed : Finset ℕ),
  changed ⊆ Finset.range b →
    active ≤ changed.card →
      rank b ≤ T * r →
        Monotone rank → (∀ i ∈ changed, i ∉ failed → rank i < rank (i + 1)) → active ≤ failed.card + T * r
RhoFloor.Track105.bank_bill : ∀ (p b g t J n : ℕ) (lam : ℝ),
  ↑p ≤ (1 + lam) * ↑n + 1 →
    ↑b ≤ (1 / 2 + 2 * lam) * ↑n + 1 →
      ↑g ≤ lam * ↑n →
        ↑t ≤ lam * ↑n →
          ∀ degree ≤ 3 * max 4 (2 * J), ↑p + ↑b + ↑g + 2 * ↑t ≤ (3 / 2 + 6 * lam) * ↑n + 2 ∧ degree ≤ 12 + 6 * J
@RhoFloor.Track105.specified_failures : ∀ {X : Type} [inst : DecidableEq X] (pool : Finset X) (fail : ℕ → Finset X)
  (p n : ℕ),
  (∀ i < n,
      ∀ S ⊆ Finset.range i,
        (RhoFloor.Track105.joint pool fail (insert i S)).card * 2 ^ p ≤ (RhoFloor.Track105.joint pool fail S).card) →
    ∀ S ⊆ Finset.range n, (RhoFloor.Track105.joint pool fail S).card * 2 ^ (p * S.card) ≤ pool.card
@RhoFloor.Track105.failure_union : ∀ {X : Type} [inst : DecidableEq X] (pool bad : Finset X) (fail : ℕ → Finset X)
  (p n k : ℕ),
  (∀ i < n,
      ∀ S ⊆ Finset.range i,
        (RhoFloor.Track105.joint pool fail (insert i S)).card * 2 ^ p ≤ (RhoFloor.Track105.joint pool fail S).card) →
    (∀ x ∈ bad, ∃ S ⊆ Finset.range n, S.card = k ∧ x ∈ RhoFloor.Track105.joint pool fail S) →
      bad.card * 2 ^ (p * k) ≤ 2 ^ n * pool.card
RhoFloor.Track105.batch_exponent : ∀ (w t : ℕ), 8 ≤ t → 4 * t ≤ w → 2 * w + t * w ≤ 2 * ((t - 1) * (w - t))
@RhoFloor.Track105.compressed_bank : ∀ {X : Type} [inst : DecidableEq X] (pool bad : Finset X) (fail : ℕ → Finset X)
  (t h : ℕ),
  (∀ i < h,
      ∀ S ⊆ Finset.range i,
        (RhoFloor.Track105.joint pool fail (insert i S)).card * 2 ^ t ≤ (RhoFloor.Track105.joint pool fail S).card) →
    (∀ x ∈ bad, x ∈ pool ∧ t + {i ∈ Finset.range h | x ∈ fail i}.card ≥ h) →
      bad.card * 2 ^ (t * (h - t)) ≤ 2 ^ h * pool.card
@RhoFloor.Track105.unconditioned_activity : ∀ {X : Type} (pool : Finset X) (active stalled : X → Prop)
  [inst : DecidablePred active] [inst_1 : DecidablePred stalled] (t : ℕ),
  {x ∈ pool | active x ∧ stalled x}.card * 2 ^ t ≤ {x ∈ pool | active x}.card →
    {x ∈ pool | active x ∧ stalled x}.card * 2 ^ t ≤ pool.card
@RhoFloor.Track105.frozen_source : ∀ {X : Type} [inst : DecidableEq X] (P Q : Finset (Finset X))
  (U : ℕ → Finset (Finset X)),
  Monotone U →
    ∀ (i j t : ℕ),
      i ≤ j →
        {p ∈ P | decide (2 * t ≤ (RhoFloor.Track105.missingPairs p Q (U j)).card) = true} ⊆
          {p ∈ P | decide (2 * t ≤ (RhoFloor.Track105.missingPairs p Q (U i)).card) = true}
RhoFloor.Track105.scales_bill : ∀ (L : ℕ) (η n seed : ℝ) (b : ℕ → ℝ),
  seed ≤ (1 + η / 4) * n + 1 →
    8 ≤ η * n →
      (∀ j < L, b j ≤ η * n / 32 * (1 / (↑j + 1) ^ 2 + 1 / (↑(L - 1 - j) + 1) ^ 2)) →
        seed + 3 * ∑ j ∈ Finset.range L, b j ≤ (1 + η) * n
@RhoFloor.Track105.compression_step : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] (P Z : Submodule (ZMod 2) V) (t : ℕ),
  2 * t ≤ Module.finrank (ZMod 2) ↥P → Module.finrank (ZMod 2) ↥Z ≤ t → Nat.card ↥(P ⊓ Z) * 2 ^ t ≤ Nat.card ↥P
@RhoFloor.Track105.missed_level : ∀ {X : Type} [inst : DecidableEq X] (pool bad : Finset X) (fail : ℕ → Finset X)
  (D t w : ℕ),
  (∀ i < 2 * D,
      ∀ S ⊆ Finset.range i,
        (RhoFloor.Track105.joint pool fail (insert i S)).card * 2 ^ (t * w / 2) ≤
          (RhoFloor.Track105.joint pool fail S).card) →
    (∀ x ∈ bad, x ∈ pool ∧ {i ∈ Finset.range (2 * D) | x ∉ fail i}.card < D) →
      bad.card * 2 ^ (t * w / 2 * D) ≤ 2 ^ (2 * D) * pool.card
@RhoFloor.Track105.active_failure_bound : ∀ {X : Type} [inst : DecidableEq X] (pool bad : Finset X)
  (active failed : ℕ → Finset X) (b t w T r : ℕ),
  (∀ x ∈ bad, x ∈ pool ∧ w ≤ {i ∈ Finset.range b | x ∈ active i}.card) →
    (∀ x ∈ bad, {i ∈ Finset.range b | x ∈ active i ∧ x ∉ failed i}.card ≤ T * r) →
      (∀ i < b,
          ∀ S ⊆ Finset.range i,
            (RhoFloor.Track105.joint pool (fun j => active j ∩ failed j) (insert i S)).card * 2 ^ t ≤
              (RhoFloor.Track105.joint pool (fun j => active j ∩ failed j) S).card) →
        bad.card * 2 ^ (t * (w - T * r)) ≤ 2 ^ b * pool.card
RhoFloor.Track105.support_split : ∀ (t : RhoFloor.Track105.Port),
  RhoFloor.Track105.weight t = (if t = (0, 0, 0) then 2 else 0) + if t.1 = 1 then 1 else 0
@RhoFloor.Track105.support_partition : ∀ {X : Type} (s : Finset X) (t : X → RhoFloor.Track105.Port) (f : X → ℤ),
  ∑ x ∈ s, RhoFloor.Track105.weight (t x) * f x = 2 * ∑ x ∈ s with t x = (0, 0, 0), f x + ∑ x ∈ s with (t x).1 = 1, f x
RhoFloor.Track105.automatic_line : ∀ (p q : RhoFloor.Track105.Port),
  p.1 ≠ q.1 →
    p.1 = 0 →
      RhoFloor.Track105.weight q = 1 ∧ (p = 0 ∧ RhoFloor.Track105.weight p = 2 ∨ p ≠ 0 ∧ RhoFloor.Track105.weight p = 0)
@RhoFloor.Track105.rank_losses : ∀ {V E : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track105.Bit V]
  [FiniteDimensional RhoFloor.Track105.Bit V] [inst_3 : AddCommGroup E] [inst_4 : _root_.Module RhoFloor.Track105.Bit E]
  (L : V →ₗ[RhoFloor.Track105.Bit] E) (r : ℕ),
  Module.finrank RhoFloor.Track105.Bit ↥L.range = r →
    Module.finrank RhoFloor.Track105.Bit ↥L.ker + r = Module.finrank RhoFloor.Track105.Bit V
RhoFloor.Track105.affine_inventory : Fintype.card RhoFloor.Track105.Port = 8 ∧ 8 + Nat.choose 8 2 + (8 - 1) * 2 + 1 = 51
@RhoFloor.Track105.branch_correct : ∀ {X : Type} (phase : X → ℤ) (ts : List (X → RhoFloor.Track105.Port)) (xs : List X),
  RhoFloor.Track105.branch phase ts xs =
    (List.map (fun x => (List.map (fun t => RhoFloor.Track105.weight (t x)) ts).prod * phase x) xs).sum
RhoFloor.Track105.branch_witness : have result :=
  RhoFloor.Track105.branch (fun z => RhoFloor.Track105.signBit (z.2.2.2 * z.2.1 + z.1 * z.2.1 + z.2.2.1 * z.2.2.2))
    [fun z => (z.1, z.2.2.2, z.2.1), fun z => (z.2.2.1, z.1, z.2.1), fun z => (1, z.2.2.1, z.2.2.2)]
    RhoFloor.Track105.paths;
result = 4 ∧ 4 * result = 2 ^ 3 * ∑ x, ∑ y, RhoFloor.Track105.signBit (x * y * y * x)
RhoFloor.Track105.masks_checked : (List.filter RhoFloor.Track105.affineMask (List.range 256)).length = 51
RhoFloor.Track105.tagged_identity : ∀ (g z : RhoFloor.Track105.Bit),
  1 + g + (1 + z) + (1 + (g + z)) = 1 ∧ g * z * (g + z) = 0
RhoFloor.Track105.multiplexer : ∀ (g z a b : RhoFloor.Track105.Bit),
  g + a * (g + z) + b * z = if a = 0 then if b = 0 then g else g + z else if b = 0 then z else 0
@RhoFloor.Track105.every_clause : ∀ {X J G : Type} (gate : X → G → RhoFloor.Track105.Bit)
  (u : X → J → Fin 3 → RhoFloor.Track105.Bit),
  (∀ (x : X) (g : G), gate x g = 0) →
    (∀ (j : J), ∃ used, ∀ (x : X), ∃ α β, ∑ g ∈ used, α g * gate x g + ∑ i, β i * (1 + u x j i) = 1) →
      ∀ (x : X) (j : J), ∃ i, u x j i = 0
RhoFloor.Track105.omitted_clause : (∀ (i : Fin 3), RhoFloor.Track105.repeatedClause true false i = true) ∧
  (∀ (i : Fin 3), RhoFloor.Track105.repeatedClause true true i = false) ∧
    ¬∃ p, ∀ (j : Bool), ∃ i, RhoFloor.Track105.repeatedClause p j i = true
@RhoFloor.Track105.aggregate_selector : ∀ {X J : Type} [inst : Fintype X] [inst_1 : Fintype J]
  (u : X → J → Fin 3 → RhoFloor.Track105.Bit) (mass : X → ℝ),
  (∀ (x : X), 0 ≤ mass x) →
    ∀ (choice : X → J → Fin 3), RhoFloor.Track105.penalty u mass ≤ RhoFloor.Track105.selectorError u mass choice
@RhoFloor.Track105.selector_sound : ∀ {X J : Type} [inst : Fintype X] [inst_1 : Fintype J]
  (u : X → J → Fin 3 → RhoFloor.Track105.Bit) (mass : X → ℝ),
  (∀ (x : X), 0 ≤ mass x) →
    ∀ (choice : X → J → Fin 3),
      RhoFloor.Track105.selectorError u mass choice < 1 / 4 →
        RhoFloor.Track105.penalty u mass < 1 / 4 ∧ ¬1 / 2 ≤ RhoFloor.Track105.penalty u mass
RhoFloor.Track105.per_clause_failure : ∀ (L : ℕ),
  4 < L →
    have u := fun x j x_1 => if x = j then 1 else 0;
    have mass := fun x => 1 / ↑L;
    (∀ (j : Fin L), (∑ x, if u x j 0 = 1 then mass x else 0) = 1 / ↑L) ∧
      1 / ↑L < 1 / 4 ∧
        (RhoFloor.Track105.selectorError u mass fun x x_1 => 0) = 1 ∧ RhoFloor.Track105.penalty u mass = 1
RhoFloor.Track105.first_crossing : ∀ (cost : ℕ → ℕ) (N b step : ℕ),
  cost 0 ≤ b →
    (∀ i < N, cost (i + 1) ≤ cost i + step) → b < cost N → ∃ j ≤ N, b < cost j ∧ cost j ≤ b + step ∧ ∀ i < j, cost i ≤ b
RhoFloor.Track105.amplification_boundary : ∀ (n : ℕ),
  1 ≤ n →
    ∀ (mc : ℕ → ℕ),
      mc 0 = 0 →
        (∀ i < 2 ^ n, mc (i + 1) ≤ mc i + (n - 1)) →
          3 * n < mc (2 ^ n) → ∃ j ≤ 2 ^ n, 3 * n < mc j ∧ mc j ≤ 4 * n - 1 ∧ ∀ i < j, mc i ≤ 3 * n
RhoFloor.Track105.scan_example : have cost := fun j => if j = 0 ∨ j = 4 then 0 else if j = 2 ∨ j = 6 then 1 else 2;
(∀ i < 8, cost (i + 1) ≤ cost i + 2) ∧ cost 1 > 1 ∧ cost 2 ≤ 1 ∧ cost 8 > 1
RhoFloor.Track105.direct_copies : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k → k * (4 * n - 1) + (k - 1) = 4 * (k * n) - 1
@RhoFloor.Track105.tagged_verified : ∀ {X : Type} [inst : Fintype X] (g z : X → RhoFloor.Track105.Bit) (mass : X → ℝ),
  have u := fun x _j i => if i = 0 then g x else if i = 1 then z x else g x + z x;
  (∀ (x : X), ∑ i, (1 + u x () i) = 1) ∧ RhoFloor.Track105.penalty u mass = 0
RhoFloor.Track105.total_scan : ∀ (n : ℕ),
  1 ≤ n →
    ∀ (mc : ℕ → ℕ),
      mc 0 = 0 →
        (∀ i < 2 ^ n, mc (i + 1) ≤ mc i + (n - 1)) →
          ∃ j ≤ 2 ^ n,
            mc j ≤ 4 * n - 1 ∧
              (3 * n < mc (2 ^ n) → 3 * n < mc j) ∧
                (∀ i < j, mc i ≤ 3 * n) ∧ ((j = 0 ∧ ∀ i ≤ 2 ^ n, mc i ≤ 3 * n) ∨ 3 * n < mc j)
@RhoFloor.Track105.degree_base : ∀ {V : Type} [inst : AddCommGroup V] (f : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree 0 f ↔ ∀ (x y : V), f x = f y
@RhoFloor.Track105.degree_step : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree (d + 1) f ↔ ∀ (v : V), RhoFloor.Track105.Degree d (RhoFloor.Track105.derivBit f v)
@RhoFloor.Track105.degree_sum : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f g : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree d f → RhoFloor.Track105.Degree d g → RhoFloor.Track105.Degree d fun x => f x + g x
@RhoFloor.Track105.degree_shift : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (f : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree d f → ∀ (w : V), RhoFloor.Track105.Degree d fun x => f (x + w)
@RhoFloor.Track105.degree_scale : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (c : RhoFloor.Track105.Bit)
  (f : V → RhoFloor.Track105.Bit), RhoFloor.Track105.Degree d f → RhoFloor.Track105.Degree d fun x => c * f x
@RhoFloor.Track105.degree_product : ∀ {V : Type} [inst : AddCommGroup V] (a b : ℕ) (f g : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree a f → RhoFloor.Track105.Degree b g → RhoFloor.Track105.Degree (a + b) fun x => f x * g x
@RhoFloor.Track105.quad_coordinate : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] {q : ℕ} (Q : V → RhoFloor.Track105.Cube q),
  RhoFloor.Track105.Quad Q →
    ∀ (i : Fin q) (a : RhoFloor.Track105.Bit), RhoFloor.Track105.Degree 2 fun x => 1 + (Q x i - a)
@RhoFloor.Track105.degree_const : ∀ {V : Type} [inst : AddCommGroup V] (d : ℕ) (c : RhoFloor.Track105.Bit),
  RhoFloor.Track105.Degree d fun x => c
@RhoFloor.Track105.system_degree : ∀ {V : Type} [inst : AddCommGroup V] {I : Type} (s : Finset I) (d : ℕ)
  (g : I → V → RhoFloor.Track105.Bit),
  (∀ i ∈ s, RhoFloor.Track105.Degree d (g i)) → RhoFloor.Track105.Degree (s.card * d) fun x => ∏ i ∈ s, g i x
@RhoFloor.Track105.cube_parity : ∀ {V : Type} [inst : AddCommGroup V] (n d : ℕ) (A : RhoFloor.Track105.Cube n → V),
  (∀ (x y : RhoFloor.Track105.Cube n), A (x + y) = A x + A y) →
    ∀ (f : V → RhoFloor.Track105.Bit), RhoFloor.Track105.Degree d f → d < n → ∑ x, f (A x) = 0
RhoFloor.Track105.sign_sum : ∀ (a b : RhoFloor.Track105.Bit),
  RhoFloor.Track105.signBit (a + b) = RhoFloor.Track105.signBit a * RhoFloor.Track105.signBit b
@RhoFloor.Track105.orthogonal : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  [inst_2 : Fintype X] (L : Module.Dual RhoFloor.Track105.Bit X),
  ∑ x, RhoFloor.Track105.signBit (L x) = if L = 0 then ↑(Fintype.card X) else 0
RhoFloor.Track105.local_walsh : ∀ (z a b : RhoFloor.Track105.Bit),
  ∑ t, RhoFloor.Track105.weight t * RhoFloor.Track105.signBit (RhoFloor.Track105.exponentBit t z a b) =
    if z = a * b then 4 else 0
@RhoFloor.Track105.phase_product : ∀ {I : Type} (s : Finset I) (f : I → RhoFloor.Track105.Bit),
  RhoFloor.Track105.signBit (∑ i ∈ s, f i) = ∏ i ∈ s, RhoFloor.Track105.signBit (f i)
@RhoFloor.Track105.trace_unique : ∀ {s : ℕ} (g : Fin s → RhoFloor.Track105.Cube s → RhoFloor.Track105.Bit),
  (∀ (i : Fin s) (z w : RhoFloor.Track105.Cube s), (∀ j < i, z j = w j) → g i z = g i w) →
    ∃! z, ∀ (i : Fin s), z i = g i z
@RhoFloor.Track105.affine_factor : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (a b : RhoFloor.Track105.Cube s) (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (c : RhoFloor.Track105.Bit) (t : Fin s → RhoFloor.Track105.Port) (y : X × RhoFloor.Track105.Cube s),
  RhoFloor.Track105.signBit (L y + c) *
      ∏ i,
        RhoFloor.Track105.weight (t i) *
          RhoFloor.Track105.signBit (RhoFloor.Track105.exponentBit (t i) (y.2 i) ((A i) y + a i) ((B i) y + b i)) =
    (∏ i, RhoFloor.Track105.weight (t i)) * RhoFloor.Track105.signBit (RhoFloor.Track105.phaseSum a b c t) *
      RhoFloor.Track105.signBit ((RhoFloor.Track105.rowSum A B L t) y)
@RhoFloor.Track105.walsh_trace : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (a b : RhoFloor.Track105.Cube s) (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (c : RhoFloor.Track105.Bit) (y : X × RhoFloor.Track105.Cube s),
  ∑ t,
      (∏ i, RhoFloor.Track105.weight (t i)) * RhoFloor.Track105.signBit (RhoFloor.Track105.phaseSum a b c t) *
        RhoFloor.Track105.signBit ((RhoFloor.Track105.rowSum A B L t) y) =
    if ∀ (i : Fin s), y.2 i = ((A i) y + a i) * ((B i) y + b i) then RhoFloor.Track105.signBit (L y + c) * 4 ^ s else 0
@RhoFloor.Track105.exact_count : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (a b : RhoFloor.Track105.Cube s) (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (c : RhoFloor.Track105.Bit) [inst_2 : Fintype X] (run : X → RhoFloor.Track105.Cube s),
  (∀ (x : X) (z : RhoFloor.Track105.Cube s),
      (∀ (i : Fin s), z i = ((A i) (x, z) + a i) * ((B i) (x, z) + b i)) ↔ z = run x) →
    (∑ x, RhoFloor.Track105.signBit (L (x, run x) + c)) * 2 ^ s =
      ↑(Fintype.card X) *
        ∑ t,
          if RhoFloor.Track105.rowSum A B L t = 0 then
            (∏ i, RhoFloor.Track105.weight (t i)) * RhoFloor.Track105.signBit (RhoFloor.Track105.phaseSum a b c t)
          else 0
@RhoFloor.Track105.dual_dimension : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {s : ℕ} [FiniteDimensional RhoFloor.Track105.Bit X]
  (P Q : Fin s → Module.Dual RhoFloor.Track105.Bit X),
  Module.finrank RhoFloor.Track105.Bit ↥(RhoFloor.Track105.rawMap P Q).ker =
    2 * s - Module.finrank RhoFloor.Track105.Bit ↥(RhoFloor.Track105.rawMap P Q).range
@RhoFloor.Track105.nonempty_fiber : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {E : Type} [inst_2 : AddCommGroup E]
  [inst_3 : _root_.Module RhoFloor.Track105.Bit E] (R : X →ₗ[RhoFloor.Track105.Bit] E) (u : X),
  Nonempty (↥R.ker ≃ { x // R x = R u })
@RhoFloor.Track105.trace_coordinates : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {s : ℕ}
  (U : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s)),
  (∃! l, ∀ (x : X) (z : RhoFloor.Track105.Cube s), U (x, z) + ∑ i, l i * z i = 0) ↔ ∀ (x : X), U (x, 0) = 0
@RhoFloor.Track105.raw_equation : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (u : RhoFloor.Track105.Cube s × RhoFloor.Track105.Cube s) (l : RhoFloor.Track105.Cube s) (x : X),
  (RhoFloor.Track105.rowSum A B L fun i => (l i, u.1 i, u.2 i)) (x, 0) =
    L (x, 0) +
      ((RhoFloor.Track105.rawMap (fun i => A i ∘ₗ LinearMap.inl RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s))
            fun i => B i ∘ₗ LinearMap.inl RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s))
          u)
        x
@RhoFloor.Track105.row_coordinates : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] {s : ℕ}
  (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (u : RhoFloor.Track105.Cube s × RhoFloor.Track105.Cube s) (l : RhoFloor.Track105.Cube s)
  (y : X × RhoFloor.Track105.Cube s),
  (RhoFloor.Track105.rowSum A B L fun i => (l i, u.1 i, u.2 i)) y =
    (RhoFloor.Track105.rowSum A B L fun i => (0, u.1 i, u.2 i)) y + ∑ i, l i * y.2 i
@RhoFloor.Track105.primal_coordinates : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] [FiniteDimensional RhoFloor.Track105.Bit X]
  (S : Submodule RhoFloor.Track105.Bit (Module.Dual RhoFloor.Track105.Bit X)),
  Module.finrank RhoFloor.Track105.Bit (Module.Dual RhoFloor.Track105.Bit ↥S) =
      Module.finrank RhoFloor.Track105.Bit ↥S ∧
    ∀ (x y : X), (∀ (f : ↥S), ↑f x = ↑f y) → ∀ f ∈ S, f x = f y
@RhoFloor.Track105.ones_recovery : ∀ {X : Type} [inst : Fintype X] (f : X → RhoFloor.Track105.Bit),
  ∑ x, RhoFloor.Track105.signBit (f x) + 2 * ↑{x | f x ≠ 0}.card = ↑(Fintype.card X)
@RhoFloor.Track105.recursive_count : ∀ {X : Type} [inst : AddCommGroup X]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit X] [inst_2 : Fintype X] {s : ℕ}
  (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s)) (a b : RhoFloor.Track105.Cube s)
  (L : Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s)) (c : RhoFloor.Track105.Bit),
  (∀ (x : X) (i : Fin s) (z w : RhoFloor.Track105.Cube s),
      (∀ j < i, z j = w j) →
        ((A i) (x, z) + a i) * ((B i) (x, z) + b i) = ((A i) (x, w) + a i) * ((B i) (x, w) + b i)) →
    ∃ run,
      (∀ (x : X) (i : Fin s), run x i = ((A i) (x, run x) + a i) * ((B i) (x, run x) + b i)) ∧
        (∑ x, RhoFloor.Track105.signBit (L (x, run x) + c)) * 2 ^ s =
          ↑(Fintype.card X) *
            RhoFloor.Track105.branch (fun t => RhoFloor.Track105.signBit (RhoFloor.Track105.phaseSum a b c t))
              (List.map (fun i t => t i) Finset.univ.toList) {t | RhoFloor.Track105.rowSum A B L t = 0}.toList
@RhoFloor.Track105.outside_span : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  [inst_2 : Fintype X] (S : Submodule RhoFloor.Track105.Bit (Module.Dual RhoFloor.Track105.Bit X))
  (L : Module.Dual RhoFloor.Track105.Bit X) (f : X → RhoFloor.Track105.Bit),
  L ∉ S → (∀ (x u : X), (∀ g ∈ S, g u = 0) → f (x + u) = f x) → ∑ x, RhoFloor.Track105.signBit (f x + L x) = 0
@RhoFloor.Track105.primal_sum : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  [inst_2 : Fintype X] (S : Submodule RhoFloor.Track105.Bit (Module.Dual RhoFloor.Track105.Bit X))
  (L : Module.Dual RhoFloor.Track105.Bit X) (f : X → RhoFloor.Track105.Bit),
  L ∈ S →
    (∀ (x u : X), (∀ g ∈ S, g u = 0) → f (x + u) = f x) →
      ∃ rep,
        ∑ x, RhoFloor.Track105.signBit (f x + L x) =
          ↑(Nat.card ↥S.dualCoannihilator) * ∑ i, RhoFloor.Track105.signBit (f (rep i) + L (rep i))
@RhoFloor.Track105.stable_trace : ∀ {X : Type} [inst : AddCommGroup X] [inst_1 : _root_.Module RhoFloor.Track105.Bit X]
  {s : ℕ} (A B : Fin s → Module.Dual RhoFloor.Track105.Bit (X × RhoFloor.Track105.Cube s))
  (a b : RhoFloor.Track105.Cube s) (run : X → RhoFloor.Track105.Cube s),
  (∀ (x : X) (z : RhoFloor.Track105.Cube s),
      (∀ (i : Fin s), z i = ((A i) (x, z) + a i) * ((B i) (x, z) + b i)) ↔ z = run x) →
    ∀ (x u : X),
      (∀
          g ∈
            (RhoFloor.Track105.rawMap (fun i => A i ∘ₗ LinearMap.inl RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s))
                fun i => B i ∘ₗ LinearMap.inl RhoFloor.Track105.Bit X (RhoFloor.Track105.Cube s)).range,
          g u = 0) →
        run (x + u) = run x
RhoFloor.Track105.four_terms : ∀ j ≤ 6, ∑ i, RhoFloor.Track105.summand j i = RhoFloor.Track105.blockValue j
@RhoFloor.Track105.weighted_expansion : ∀ {X : Type} [inst : Fintype X] (l : ℕ)
  (ports : X → Fin l → Fin 6 → RhoFloor.Track105.Bit) (phase : X → ℤ),
  (∑ x, phase x * ∏ i, if {j | ports x i j ≠ 0}.card % 2 = 0 then ∏ j, RhoFloor.Track105.w (ports x i j) else 0) =
    ∑ t, ∑ x, phase x * ∏ i, RhoFloor.Track105.summand {j | ports x i j ≠ 0}.card (t i)
RhoFloor.Track105.terminal_charge : ∀ (k m l : ℕ),
  0 < m → m + 1 ≤ 4 * l + 2 → l = 1 ∨ 4 * l ≤ m + 2 → min (2 ^ k) (2 * 4 ^ l) / 8 ≤ 2 ^ min (↑k) (↑m / 2)
RhoFloor.Track105.choose_counter : ∀ (s r m : ℕ),
  r ≤ 2 * s →
    m ≤ s →
      ∀ work ≤ 2 ^ RhoFloor.Track105.budget (2 * s - r) m,
        (if 762 * r ≤ 643 * s then 2 ^ r else work) ≤ 2 ^ (643 / 762 * ↑s)
@RhoFloor.Track105.bilinear_bias : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [inst_2 : Fintype V] (B : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V),
  (∑ v, ∑ w, RhoFloor.Track105.signBit ((B v) w)) * 2 ^ Module.finrank (ZMod 2) ↥B.range = ↑(Fintype.card V) ^ 2
@RhoFloor.Track105.fourier_indicator : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [Fintype V] [inst_3 : Fintype (Module.Dual (ZMod 2) V)] (x y : V),
  ∑ φ, RhoFloor.Track105.signBit (φ x) * RhoFloor.Track105.signBit (φ y) =
    if x = y then ↑(Fintype.card (Module.Dual (ZMod 2) V)) else 0
@RhoFloor.Track105.low_rank_count : ∀ {M : Type} [DecidableEq M] (h t : ℕ) (low : Finset M)
  (factor : (Fin h → Fin t → ZMod 2) × (Fin t → Fin h → ZMod 2) → M),
  (∀ m ∈ low, ∃ pair, factor pair = m) → low.card ≤ 2 ^ (2 * h * t)
@RhoFloor.Track105.fourier_split : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (low : Finset I)
  (a : I → ℝ) (p q e : ℝ),
  p ≤ (∑ i, a i) / ↑(Fintype.card I) →
    (∀ (i : I), a i ≤ 1) → (∀ i ∉ low, a i ≤ q) → 0 ≤ q → ↑low.card ≤ e * ↑(Fintype.card I) → p ≤ e + q
@RhoFloor.Track105.product_readout : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (h t s d : ℕ)
  (low : Finset I) (a : I → ℝ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      (∀ i ∉ low, a i ≤ 1 / 2 ^ (t * s)) →
        ↑low.card * 2 ^ d ≤ 2 ^ (2 * h * t) * ↑(Fintype.card I) → p ≤ 2 ^ (2 * h * t) / 2 ^ d + 1 / 2 ^ (t * s)
@RhoFloor.Track105.triple_readout : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (h t s d : ℕ)
  (low : Finset I) (a : I → ℝ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      (∀ i ∉ low, a i ≤ (2 / 2 ^ t) ^ s) →
        ↑low.card * 2 ^ d ≤ 2 ^ (t + 1) * 2 ^ (2 * h * (2 * t)) * ↑(Fintype.card I) →
          p ≤ 2 ^ (t + 1 + 2 * h * (2 * t)) / 2 ^ d + (2 / 2 ^ t) ^ s
RhoFloor.Track105.endpoint_selector : ∀ (x y : ZMod 2), x + y ≠ 0 → x * (1 + y) = 1 ∨ y * (1 + x) = 1
RhoFloor.Track105.leading_union : ∀ (a b p q : Finset ℕ),
  a = p ∨ RhoFloor.Track105.lowerTerm a p →
    b = q ∨ RhoFloor.Track105.lowerTerm b q →
      Disjoint p q → (a, b) ≠ (p, q) → RhoFloor.Track105.lowerTerm (a ∪ b) (p ∪ q)
RhoFloor.Track105.leading_coefficient : ∀ (P Q : Finset (Finset ℕ)) (p q : Finset ℕ),
  p ∈ P →
    q ∈ Q →
      Disjoint p q →
        (∀ a ∈ P, a = p ∨ RhoFloor.Track105.lowerTerm a p) →
          (∀ b ∈ Q, b = q ∨ RhoFloor.Track105.lowerTerm b q) → (∑ ab ∈ P ×ˢ Q, if ab.1 ∪ ab.2 = p ∪ q then 1 else 0) = 1
@RhoFloor.Track105.deficiency_mono : ∀ {X : Type} [inst : DecidableEq X] (t : ℕ) (p : Finset X)
  (Q U U' : Finset (Finset X)), U ⊆ U' → RhoFloor.Track105.deficient t p Q U' → RhoFloor.Track105.deficient t p Q U
RhoFloor.Track105.overlapping_candidates : RhoFloor.Track105.deficient 1 {0, 1} {{2, 3}, {2, 4}} ∅ ∧
  ¬Disjoint {2, 3} {2, 4}
@RhoFloor.Track105.distinct_extensions : ∀ {X : Type} [inst : DecidableEq X] (p : Finset X) (Q U : Finset (Finset X)),
  (Finset.image (fun q => p ∪ q) (RhoFloor.Track105.missingPairs p Q U)).card =
    (RhoFloor.Track105.missingPairs p Q U).card
RhoFloor.Track105.deficient_failure : ∀ (t : ℕ) (f : ℕ → ℝ) (bad : Finset ℕ),
  bad.card ≤ 1 →
    (∀ i < 2 ^ (2 * t), f i ≤ 1) →
      (∀ i < 2 ^ (2 * t), i ∉ bad → f i ≤ 1 / 2 ^ t) →
        (∑ i ∈ Finset.range (2 ^ (2 * t)), f i) / 2 ^ (2 * t) ≤ 1 / 2 ^ (2 * t) + 1 / 2 ^ t
@RhoFloor.Track105.union_count : ∀ {X : Type} [inst : DecidableEq X] (P : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (U : Finset (Finset X)) (C : Finset X → Finset (Finset X)) (k m : ℕ),
  (∀ p ∈ P, k ≤ (Q p).card) →
    (∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q ∈ C (p ∪ q)) → (∀ u ∈ U, (C u).card ≤ m) → P.card * k ≤ m * U.card
@RhoFloor.Track105.pivot_growth : ∀ {X : Type} [inst : DecidableEq X] (P good U : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (j budget k : ℕ),
  P.card ≤ 2 * good.card →
    budget ≤ 2 * k →
      (∀ p ∈ good, k ≤ (Q p).card) →
        (∀ p ∈ good, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U ∧ q.card = 2) →
          (∀ u ∈ U, u.card = 2 * j + 2) → P.card * budget ≤ 4 * (2 * j + 2).choose 2 * U.card
@RhoFloor.Track105.selector_span : ∀ {X : Type} [inst : DecidableEq X] (P U : Finset (Finset X))
  (Q : Finset X → Finset (Finset X)) (J k dimension : ℕ),
  k ≤ P.card →
    (∀ p ∈ P, k ≤ (Q p).card) →
      (∀ p ∈ P, ∀ q ∈ Q p, Disjoint p q ∧ p ∪ q ∈ U) →
        (∀ u ∈ U, u.card = 4 * J) → U.card ≤ dimension → k ^ 2 ≤ 2 ^ (4 * J) * dimension
RhoFloor.Track105.growth_example : (∀ p ∈ {{0, 1}},
    ∀ q ∈ {{2, 3}}, Disjoint p q ∧ p ∪ q ∈ {{0, 1, 2, 3}} ∧ q.card = 2) ∧
  (∀ u ∈ {{0, 1, 2, 3}}, u.card = 4) ∧ 1 ^ 2 ≤ 2 ^ (4 * 1) * 1
RhoFloor.Track105.integer_checks : 10000 ^ 500 < 5897 ^ 500 * 2 ^ 381 ∧
  10000 ^ 500 < 4101 ^ 500 * 2 ^ 643 ∧ 10000 ^ 500 < 2852 ^ 500 * 2 ^ 905
RhoFloor.Track105.rank_fractions : 2 ^ (-381 / 500) + 2 ^ (-643 / 500) < 1 ∧ 2 ^ (-381 / 500) + 2 ^ (-905 / 500) < 1
RhoFloor.Track105.terminal_bound : ∀ (k m : ℕ),
  131 / 250 + 2 * (119 / 500) = 1 ∧ min (↑k) (↑m / 2) ≤ RhoFloor.Track105.budget k m
RhoFloor.Track105.split_bound : ∀ (k m k₁ k₂ m₁ m₂ j : ℕ),
  j = 2 ∨ j = 3 →
    k₁ + 1 ≤ k →
      k₂ + j ≤ k →
        m₁ + 1 ≤ m →
          m₂ + 1 ≤ m →
            2 ^ RhoFloor.Track105.budget k₁ m₁ + 2 ^ RhoFloor.Track105.budget k₂ m₂ < 2 ^ RhoFloor.Track105.budget k m
RhoFloor.Track105.tree_bound : ∀ (cost : ℕ → ℕ → ℕ → ℝ),
  (∀ (k m : ℕ), cost 0 k m ≤ 2 ^ min (↑k) (↑m / 2)) →
    (∀ (d k m : ℕ),
        cost (d + 1) k m ≤ 2 ^ min (↑k) (↑m / 2) ∨
          (∃ u ≤ k, ∃ v ≤ m, cost (d + 1) k m ≤ cost d u v) ∨
            ∃ i j u v r,
              (r = 2 ∨ r = 3) ∧
                i + 1 ≤ k ∧ j + r ≤ k ∧ u + 1 ≤ m ∧ v + 1 ≤ m ∧ cost (d + 1) k m ≤ cost d i u + cost d j v) →
      ∀ (d k m : ℕ), cost d k m ≤ 2 ^ RhoFloor.Track105.budget k m
RhoFloor.Track105.primal_dual : ∀ (s r m : ℕ),
  r ≤ 2 * s → m ≤ s → min (↑r) (RhoFloor.Track105.budget (2 * s - r) m) ≤ 643 / 762 * ↑s
RhoFloor.Track105.ratio_window : 1.1850699 < 762 / 643 ∧
  762 / 643 < 1.1850700 ∧ ∀ c < 762 / 643, ∃ ε, 0 < ε ∧ ∀ (n s : ℕ), ↑s ≤ c * ↑n → 643 / 762 * ↑s ≤ (1 - ε) * ↑n
@RhoFloor.Track105.fixed_coins : ∀ {I X : Type} [inst : Fintype I] [Nonempty I] [inst_2 : Fintype X]
  [inst_3 : DecidableEq X] (good : I → Finset X) (p : ℝ),
  (∀ (x : X), ↑{i | x ∉ good i}.card ≤ p * ↑(Fintype.card I)) →
    ∃ i, ↑(Fintype.card X) - ↑(good i).card ≤ p * ↑(Fintype.card X)
@RhoFloor.Track105.query_union : ∀ {I : Type} [inst : Fintype I] (q : ℕ) (bad : Fin q → Finset I) (p : ℝ),
  (∀ (i : Fin q), ↑(bad i).card ≤ p * ↑(Fintype.card I)) → ↑(Finset.univ.biUnion bad).card ≤ ↑q * p * ↑(Fintype.card I)
@RhoFloor.Track105.randomized_rational : ∀ {I : Type} [inst : Fintype I] [Nonempty I] {K : Type} [inst_2 : Field K]
  (n a e : ℕ),
  n = 2 * a + 1 →
    ∀ (N c : ℝ),
      0 < N →
        Real.log 16 ≤ c * Real.log N →
          c * Real.log N ≤ ↑n →
            ∀ (z : K),
              z ≠ 0 →
                z ≠ 1 →
                  ∀ (good : I → Finset (Fin n → Bool)),
                    (∀ (x : Fin n → Bool), ↑{i | x ∉ good i}.card ≤ 1 / N ^ c * ↑(Fintype.card I)) →
                      (∀ (i : I),
                          have x := fun t => ↑t;
                          ∃ A B,
                            A ∈ RhoFloor.Track105.lowSpace x K e ∧
                              B ∈ RhoFloor.Track105.lowSpace x K e ∧
                                (∀ (t : ↥(good i)), B t ≠ 0) ∧ A = B * RhoFloor.Track105.character x z Finset.univ) →
                        √(c * ↑n * Real.log N) / 8 ≤ ↑e
RhoFloor.Track105.slice_exclusion : ∀ (n h d j e : ℕ) (N c : ℝ),
  h ≤ n + 4 → 8 ≤ h → 1 ≤ c * Real.log N → e ≤ 8 * (j * d) → √(c * ↑n * Real.log N) / 8 ≤ ↑e → √↑h ≤ 128 * ↑j * ↑d
RhoFloor.Track105.agreement_witness : have x := fun x x_1 => false;
∃ A B,
  A ∈ RhoFloor.Track105.lowSpace x (ZMod 3) 0 ∧
    B ∈ RhoFloor.Track105.lowSpace x (ZMod 3) 0 ∧
      (∀ (t : Unit), B t ≠ 0) ∧ A = B * RhoFloor.Track105.character x (-1) Finset.univ
@RhoFloor.Track105.rank_subadditive : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  {E : Type} [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) V]
  [FiniteDimensional (ZMod 2) E] (A B : V →ₗ[ZMod 2] E),
  Module.finrank (ZMod 2) ↥(A - B).range ≤ Module.finrank (ZMod 2) ↥A.range + Module.finrank (ZMod 2) ↥B.range
@RhoFloor.Track105.low_rank_coset : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  {E F : Type} [inst_2 : AddCommGroup E] [inst_3 : _root_.Module (ZMod 2) E] [inst_4 : AddCommGroup F]
  [inst_5 : _root_.Module (ZMod 2) F] [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) E] (t : ℕ)
  (L : F →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) F),
  (∀ z ∈ W, z ≠ 0 → 2 * t ≤ Module.finrank (ZMod 2) ↥(L z).range) →
    ∀ (x y : F), x - y ∈ W → Module.finrank (ZMod 2) ↥(L x).range < t → Module.finrank (ZMod 2) ↥(L y).range < t → x = y
@RhoFloor.Track105.pivot_rank : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] {I : Type}
  [inst_2 : Fintype I] [FiniteDimensional (ZMod 2) V] (row : I → V) (coeff : I → Module.Dual (ZMod 2) V)
  (level : I → ℕ),
  (∀ (i : I), (coeff i) (row i) = 1) →
    (∀ (i j : I), i ≠ j → level j ≤ level i → (coeff i) (row j) = 0) → Fintype.card I ≤ Module.finrank (ZMod 2) V
@RhoFloor.Track105.restricted_products : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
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
@RhoFloor.Track105.light_masks : ∀ {M V E : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module (ZMod 2) M]
  [inst_2 : Fintype M] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [inst_6 : AddCommGroup E] [inst_7 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  (B : M →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) M) (t : ℕ),
  (∀ d ∈ W, d ≠ 0 → 2 * t ≤ Module.finrank (ZMod 2) ↥(B d).range) →
    {x | Module.finrank (ZMod 2) ↥(B x).range < t}.card * 2 ^ Module.finrank (ZMod 2) ↥W ≤ Fintype.card M
@RhoFloor.Track105.triple_collision : ∀ {M V E : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module (ZMod 2) M]
  [inst_2 : Fintype M] [inst_3 : AddCommGroup V] [inst_4 : _root_.Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
  [inst_6 : AddCommGroup E] [inst_7 : _root_.Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
  (B : M →ₗ[ZMod 2] V →ₗ[ZMod 2] E) (W : Submodule (ZMod 2) M) (t : ℕ),
  t + 1 ≤ Module.finrank (ZMod 2) ↥W →
    2 / 2 ^ t < (∑ x, 1 / 2 ^ Module.finrank (ZMod 2) ↥(B x).range) / ↑(Fintype.card M) →
      ∃ d ∈ W, d ≠ 0 ∧ Module.finrank (ZMod 2) ↥(B d).range < 2 * t
@RhoFloor.Track105.triple_union : ∀ {M I : Type} [DecidableEq I] [inst : Fintype I] [Nonempty I] [DecidableEq M]
  (low : M → Finset I) (W : Finset M) (a : I → ℝ) (h t s d : ℕ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      W.card ≤ 2 ^ (t + 1) →
        (∀ (i : I), (2 / 2 ^ t) ^ s < a i → ∃ L ∈ W, i ∈ low L) →
          (∀ L ∈ W, ↑(low L).card * 2 ^ d ≤ 2 ^ (2 * h * (2 * t)) * ↑(Fintype.card I)) →
            p ≤ 2 ^ (t + 1 + 2 * h * (2 * t)) / 2 ^ d + (2 / 2 ^ t) ^ s
RhoFloor.Track105.rank_collision_example : have B := 0;
∃ d ∈ ⊤, d ≠ 0 ∧ Module.finrank (ZMod 2) ↥(B d).range < 2 * 2
@RhoFloor.Track105.combine_ratios : ∀ {n : ℕ} {T K : Type} [inst : Field K] (x : T → Fin n → Bool) {d e : ℕ}
  {f g : T → K},
  RhoFloor.Track105.rationalFit x d f →
    RhoFloor.Track105.rationalFit x e g →
      ∀ (a b c k : K), RhoFloor.Track105.rationalFit x (d + e) fun t => a + b * f t + c * g t + k * f t * g t
@RhoFloor.Track105.odd_character_fit : ∀ {n : ℕ} {T K : Type} [inst : Field K] (x : T → Fin n → Bool) (d : ℕ)
  (a b : T → Bool),
  (RhoFloor.Track105.rationalFit x d fun t => ↑(a t).toNat) →
    (RhoFloor.Track105.rationalFit x d fun t => ↑(b t).toNat) →
      RhoFloor.Track105.rationalFit x (2 * d) fun t => (-1) ^ (a t ^^ b t).toNat
@RhoFloor.Track105.binary_sum : ∀ {K : Type} [inst : Field K] [CharP K 2] (a b : RhoFloor.Track105.Bit),
  RhoFloor.Track105.liftBit K (a + b) = RhoFloor.Track105.liftBit K a + RhoFloor.Track105.liftBit K b
@RhoFloor.Track105.marker_fit : ∀ {n : ℕ} {T K : Type} [inst : Field K] (x : T → Fin n → Bool) [CharP K 2] (d : ℕ)
  (g p : T → RhoFloor.Track105.Bit) (r : T → ZMod 3),
  (∀ (t : RhoFloor.Track105.Bit),
      RhoFloor.Track105.rationalFit x d fun y =>
        RhoFloor.Track105.liftBit K (RhoFloor.Track105.combined (g y) (RhoFloor.Track105.residueBit (r y)) (p y) t 1)) →
    RhoFloor.Track105.rationalFit x (2 * d) fun y => if r y = 0 then 1 else 0
@RhoFloor.Track105.four_fit : ∀ {n : ℕ} {T K : Type} [inst : Field K] (x : T → Fin n → Bool) [CharP K 2] (d : ℕ)
  (g p : RhoFloor.Track105.Bit → T → RhoFloor.Track105.Bit) (r : T → ZMod 3) (z : K),
  (∀ (b t : RhoFloor.Track105.Bit),
      RhoFloor.Track105.rationalFit x d fun y =>
        RhoFloor.Track105.liftBit K
          (RhoFloor.Track105.combined (g b y) (RhoFloor.Track105.residueBit (r y + ↑(ZMod.val b))) (p b y) t 1)) →
    RhoFloor.Track105.rationalFit x (4 * d) fun y => z ^ (r y).val
@RhoFloor.Track105.complementary_fit : ∀ {n : ℕ} {T K : Type} [inst : Field K] (x : T → Fin n → Bool) (d : ℕ)
  (left right y : T → ZMod 3) (width : ZMod 3) (z : K),
  z ^ 3 = 1 →
    (∀ (t : T), 2 * (left t + right t - width) = y t) →
      (RhoFloor.Track105.rationalFit x (4 * d) fun t => z ^ (left t).val) →
        (RhoFloor.Track105.rationalFit x (4 * d) fun t => z ^ (right t).val) →
          RhoFloor.Track105.rationalFit x (16 * d) fun t => z ^ (y t).val
@RhoFloor.Track105.weight_character : ∀ {n : ℕ} {T K : Type} [inst : Field K] (x : T → Fin n → Bool) (z : K),
  z ^ 3 = 1 → ∀ (t : T), RhoFloor.Track105.character x z Finset.univ t = z ^ (↑{i | x t i = true}.card).val
@RhoFloor.Track105.common_direction_bound : ∀ {n : ℕ} {K : Type} [inst : Field K] [CharP K 2] {I : Type}
  [inst_2 : Fintype I] [Nonempty I] (a d : ℕ),
  n = 2 * a + 1 →
    ∀ (N c : ℝ),
      0 < N →
        Real.log 16 ≤ c * Real.log N →
          c * Real.log N ≤ ↑n →
            ∀ (z : K),
              z ^ 3 = 1 →
                z ≠ 0 →
                  z ≠ 1 →
                    ∀ (good : I → Finset (Fin n → Bool)) (width : ZMod 3),
                      (∀ (y : Fin n → Bool), ↑{i | y ∉ good i}.card ≤ 1 / N ^ c * ↑(Fintype.card I)) →
                        (∀ (i : I),
                            ∃ g p extra,
                              ∀ (side : Bool) (b t : RhoFloor.Track105.Bit),
                                RhoFloor.Track105.rationalFit (fun y => ↑y) d fun y =>
                                  RhoFloor.Track105.liftBit K
                                    (RhoFloor.Track105.combined (g side b y)
                                      (RhoFloor.Track105.residueBit
                                        ((↑{j | ↑y j = true}.card + if side = true then extra y else width - extra y) +
                                          ↑(ZMod.val b)))
                                      (p side b y) t 1)) →
                          √(c * ↑n * Real.log N) / 128 ≤ ↑d
@RhoFloor.Track105.parity_character : ∀ {n : ℕ} {T K : Type} [inst : Field K] (x : T → Fin n → Bool) (t : T),
  RhoFloor.Track105.character x (-1) Finset.univ t = (-1) ^ ({i | x t i = true}.card % 2)
@RhoFloor.Track105.parity_degree : ∀ {n : ℕ} {K : Type} [inst : Field K] {I : Type} [inst_1 : Fintype I] [Nonempty I]
  (a d : ℕ),
  n = 2 * a + 1 →
    ∀ (N c : ℝ),
      0 < N →
        Real.log 16 ≤ c * Real.log N →
          c * Real.log N ≤ ↑n →
            -1 ≠ 1 →
              ∀ (good : I → Finset (Fin n → Bool)),
                (∀ (y : Fin n → Bool), ↑{i | y ∉ good i}.card ≤ 1 / N ^ c * ↑(Fintype.card I)) →
                  (∀ (i : I),
                      ∃ u v,
                        (∀ (t : ↥(good i)), (u t ^^ v t).toNat = {j | ↑t j = true}.card % 2) ∧
                          (RhoFloor.Track105.rationalFit (fun y => ↑y) d fun t => ↑(u t).toNat) ∧
                            RhoFloor.Track105.rationalFit (fun y => ↑y) d fun t => ↑(v t).toNat) →
                    √(c * ↑n * Real.log N) / 16 ≤ ↑d
RhoFloor.Track105.toggles : ∀ (g m p : RhoFloor.Track105.Bit),
  RhoFloor.Track105.combined g m p 0 1 + RhoFloor.Track105.combined g m p 1 1 = m ∧
    RhoFloor.Track105.combined g m p 0 0 + RhoFloor.Track105.combined g m p 0 1 = p ∧
      ∑ t, ∑ u, RhoFloor.Track105.combined g m p t u = m
@RhoFloor.Track105.parity_recovery : ∀ {K : Type} [inst : Field K] (a b : Bool),
  1 - 2 * (↑a.toNat + ↑b.toNat - 2 * ↑a.toNat * ↑b.toNat) = (-1) ^ (a ^^ b).toNat
RhoFloor.Track105.carry : ∀ (a b c : Bool),
  ((a ^^ b ^^ c).toNat + (!(c ^^ (a ^^ c) && (b ^^ c))).toNat) % 3 = (a.toNat + b.toNat + c.toNat + 1) % 3
RhoFloor.Track105.trit_recovery : ∀ (g h p q : RhoFloor.Track105.Bit) (r : ZMod 3),
  RhoFloor.Track105.markerRead g h p q r = r
@RhoFloor.Track105.trit_phase : ∀ {K : Type} [inst : Field K] (z : K) (r : ZMod 3),
  ((if r = 0 then 1 else 0) + if r + 1 = 0 then z ^ 2 else 0) +
      z * ((1 - if r = 0 then 1 else 0) - if r + 1 = 0 then 1 else 0) =
    z ^ r.val
RhoFloor.Track105.eight_reads : ∀ (g h p q g' h' p' q' : RhoFloor.Track105.Bit) (y extra width : ZMod 3),
  2 *
      (RhoFloor.Track105.markerRead g h p q (y + extra) +
          RhoFloor.Track105.markerRead g' h' p' q' (y + (width - extra)) -
        width) =
    y
@RhoFloor.Track105.phase_square : ∀ {K : Type} [inst : Field K] (z : K),
  z ^ 3 = 1 → ∀ (a b c d : ZMod 3), 2 * (a + b - c) = d → (z ^ a.val * z ^ b.val * z ^ (2 * c.val)) ^ 2 = z ^ d.val
@RhoFloor.Track105.direction_loss : ∀ {V W : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] [inst_2 : AddCommGroup W]
  [inst_3 : _root_.Module RhoFloor.Track105.Bit W] [FiniteDimensional RhoFloor.Track105.Bit V]
  [FiniteDimensional RhoFloor.Track105.Bit W] (L : V →ₗ[RhoFloor.Track105.Bit] W),
  Module.finrank RhoFloor.Track105.Bit W ≤ 3 →
    4 ≤ Module.finrank RhoFloor.Track105.Bit V →
      ∃ d, Odd d ∧ d ≤ Module.finrank RhoFloor.Track105.Bit ↥L.ker ∧ Module.finrank RhoFloor.Track105.Bit V ≤ d + 4
@RhoFloor.Track105.odd_word : ∀ {X : Type} [inst : Fintype X] (g m p : X → RhoFloor.Track105.Bit),
  ∑ x, m x = 1 → ∑ x, ∑ t, ∑ u, RhoFloor.Track105.combined (g x) (m x) (p x) t u = 1
@RhoFloor.Track105.permutation_obstruction : ∀ {X I : Type} [inst : Fintype X] [Fintype I] (n d : ℕ),
  d < n →
    ∀ (f : X → RhoFloor.Track105.Bit),
      ∑ x, f x ≠ 0 →
        ∀ (slices : I × RhoFloor.Track105.Cube n ≃ X) (perm : I → Equiv.Perm (RhoFloor.Track105.Cube n)),
          ¬∀ (i : I), RhoFloor.Track105.Degree d fun y => f (slices (i, (perm i) y))
RhoFloor.Track105.combined_cost : ∀ (m g : ℕ) (η : ℝ), 0 ≤ η → ↑g ≤ (1 + η) * ↑m → ↑g + ↑m + 3 ≤ (2 + η) * (↑m + 2)
RhoFloor.Track105.combined_witness : have M := fun x => if x = (0, 0) then 1 else 0;
∑ x, M x = 1 ∧ ∑ x, ∑ t, ∑ u, RhoFloor.Track105.combined (x.1 * x.2) (M x) (x.1 + x.2) t u = 1
RhoFloor.Track105.trit_split : ∀ (m : ℕ) (b : ZMod 3),
  ∑ x, RhoFloor.Track105.residueBit (RhoFloor.Track105.tritWeight x - b) =
    ∑ x, RhoFloor.Track105.residueBit (RhoFloor.Track105.tritWeight x - b) +
      ∑ x, RhoFloor.Track105.residueBit (RhoFloor.Track105.tritWeight x - (b - 1))
RhoFloor.Track105.trit_odd : ∀ (m : ℕ),
  0 < m →
    ∀ (b : ZMod 3), ∑ x, RhoFloor.Track105.residueBit (RhoFloor.Track105.tritWeight x - b) = if b + ↑m = 0 then 0 else 1
RhoFloor.Track105.full_adversary : ∀ (m : ℕ),
  0 < m →
    ∀ (b : ZMod 3),
      b + ↑m ≠ 0 →
        ∀ (G P : RhoFloor.Track105.Cube m → RhoFloor.Track105.Bit),
          ∑ x,
              ∑ t,
                ∑ u,
                  RhoFloor.Track105.combined (G x) (RhoFloor.Track105.residueBit (RhoFloor.Track105.tritWeight x - b))
                    (P x) t u =
            1
@RhoFloor.Track105.column_count : ∀ {n : ℕ} (d : ℕ),
  (RhoFloor.Track105.columns d).card ≤ ∑ j ∈ Finset.range (d + 1), n.choose j
@RhoFloor.Track105.low_mono : ∀ {n : ℕ} {K T : Type} [inst : Field K] (x : T → Fin n → Bool) {d e : ℕ},
  d ≤ e → RhoFloor.Track105.lowSpace x K d ≤ RhoFloor.Track105.lowSpace x K e
@RhoFloor.Track105.mon_low : ∀ {n : ℕ} {K T : Type} [inst : Field K] (x : T → Fin n → Bool) (S : Finset (Fin n))
  (d : ℕ), S.card ≤ d → RhoFloor.Track105.mon x S ∈ RhoFloor.Track105.lowSpace x K d
@RhoFloor.Track105.multiply_low : ∀ {n : ℕ} {K T : Type} [inst : Field K] (x : T → Fin n → Bool) {d e : ℕ}
  {A B : T → K},
  A ∈ RhoFloor.Track105.lowSpace x K d →
    B ∈ RhoFloor.Track105.lowSpace x K e → A * B ∈ RhoFloor.Track105.lowSpace x K (d + e)
@RhoFloor.Track105.character_low : ∀ {n : ℕ} {K T : Type} [inst : Field K] (x : T → Fin n → Bool) (z : K)
  (s : Finset (Fin n)), RhoFloor.Track105.character x z s ∈ RhoFloor.Track105.lowSpace x K s.card
@RhoFloor.Track105.large_character : ∀ {n : ℕ} {K T : Type} [inst : Field K] (x : T → Fin n → Bool) (z : K),
  z ≠ 0 →
    ∀ (s : Finset (Fin n)),
      RhoFloor.Track105.character x z s =
        RhoFloor.Track105.character x z Finset.univ * RhoFloor.Track105.character x z⁻¹ (Finset.univ \ s)
@RhoFloor.Track105.character_spanning : ∀ {n : ℕ} {K T : Type} [inst : Field K] (x : T → Fin n → Bool) [Fintype T],
  Function.Injective x →
    ∀ (z : K),
      z ≠ 1 →
        ∀ (B : T → K),
          (∀ (t : T), B t ≠ 0) →
            ∀ (W : Submodule K (T → K)), (∀ (s : Finset (Fin n)), B * RhoFloor.Track105.character x z s ∈ W) → W = ⊤
@RhoFloor.Track105.rational_agreement : ∀ {n : ℕ} {K T : Type} [inst : Field K] (x : T → Fin n → Bool)
  [inst_1 : Fintype T],
  Function.Injective x →
    ∀ (a e : ℕ),
      n = 2 * a + 1 →
        ∀ (z : K),
          z ≠ 0 →
            z ≠ 1 →
              ∀ (A B : T → K),
                A ∈ RhoFloor.Track105.lowSpace x K e →
                  B ∈ RhoFloor.Track105.lowSpace x K e →
                    (∀ (t : T), B t ≠ 0) →
                      A = B * RhoFloor.Track105.character x z Finset.univ →
                        Fintype.card T ≤ ∑ j ∈ Finset.range (a + e + 1), n.choose j
@RhoFloor.Track105.tensor_mean : ∀ {A R : Type} [inst : Fintype A] [inst_1 : Field R] [CharZero R] (m : ℕ)
  (g : Fin m → A → R), (∑ z, ∏ i, g i (z i)) / ↑(Fintype.card (Fin m → A)) = ∏ i, (∑ x, g i x) / ↑(Fintype.card A)
@RhoFloor.Track105.fair_masks : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module RhoFloor.Track105.Bit V]
  [Fintype V] [inst_3 : Fintype (Module.Dual RhoFloor.Track105.Bit V)] (v : V),
  v ≠ 0 → ∀ (j : ℕ), (Finset.univ.expect fun a => ∏ i, if (a i) v = 0 then 1 else 0) = (1 / 2) ^ j
@RhoFloor.Track105.zero_test_degree : ∀ {V : Type} [inst : AddCommGroup V] {E : Type} [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module RhoFloor.Track105.Bit E] (Q : V → E) (j d : ℕ),
  (∀ (a : Module.Dual RhoFloor.Track105.Bit E), RhoFloor.Track105.Degree d fun x => a (Q x)) →
    ∀ (a : Fin j → Module.Dual RhoFloor.Track105.Bit E),
      RhoFloor.Track105.Degree (j * d) fun x => ∏ i, (1 + (a i) (Q x))
@RhoFloor.Track105.xor_union : ∀ {I : Type} [inst : Fintype I] (S j : ℕ) (p : I → Fin S → RhoFloor.Track105.Bit)
  (b : Fin S → RhoFloor.Track105.Bit),
  (∀ (s : Fin S), (Finset.univ.expect fun i => if p i s = b s then 0 else 1) ≤ (1 / 2) ^ j) →
    (Finset.univ.expect fun i => if ∑ s, p i s = ∑ s, b s then 0 else 1) ≤ ↑S * (1 / 2) ^ j
RhoFloor.Track105.half_cube : ∀ (n a : ℕ), n = 2 * a + 1 → 2 * ∑ j ∈ Finset.range (a + 1), n.choose j = 2 ^ n
RhoFloor.Track105.shift_one : ∀ (n a e k : ℕ),
  n = 2 * a + 1 → 8 * e ≤ n → k ≤ a + 2 * e → ↑(n.choose k) ≤ Real.exp (16 * ↑e / ↑n) * ↑(n.choose (k + 1))
RhoFloor.Track105.block_shift : ∀ (n a e : ℕ),
  n = 2 * a + 1 →
    8 * e ≤ n →
      ∑ j ∈ Finset.range e, ↑(n.choose (a + 1 + j)) ≤
        Real.exp (16 * ↑e ^ 2 / ↑n) * ∑ j ∈ Finset.range e, ↑(n.choose (a + 1 + e + j))
RhoFloor.Track105.binomial_tail : ∀ (n a e : ℕ),
  n = 2 * a + 1 →
    8 * e ≤ n → 2 ^ n ≤ 4 * Real.exp (16 * ↑e ^ 2 / ↑n) * (2 ^ n - ∑ j ∈ Finset.range (a + e + 1), ↑(n.choose j))
RhoFloor.Track105.polynomial_error : ∀ (n a e : ℕ),
  n = 2 * a + 1 →
    ∀ (N c : ℝ),
      0 < N →
        Real.log 16 ≤ c * Real.log N →
          c * Real.log N ≤ ↑n →
            2 ^ n - ∑ j ∈ Finset.range (a + e + 1), ↑(n.choose j) ≤ 2 ^ n / N ^ c → √(c * ↑n * Real.log N) / 8 ≤ ↑e
@RhoFloor.Track105.tensor_image : ∀ {I U : Type} [inst : Fintype I] [inst_1 : Fintype U] (k : ℕ),
  k ^ 24 ≤ Fintype.card I →
    ∀ (target : I → U) (order : I → Equiv.Perm (Fin 48)),
      (Function.Injective fun i => (target i, order i)) → k ^ 24 ≤ Fintype.card U * Nat.factorial 48
@RhoFloor.Track105.squared_bias : ∀ {I : Type} [inst : Fintype I] [Nonempty I] (b : I → ℝ),
  ((∑ i, b i) / ↑(Fintype.card I)) ^ 2 ≤ (∑ i, b i ^ 2) / ↑(Fintype.card I)
@RhoFloor.Track105.biased_slice : ∀ {I : Type} [inst : Fintype I] (b : I → ℝ) (q : ℝ),
  (∀ (i : I), b i ≤ 1) → 0 ≤ q → 2 * q * ↑(Fintype.card I) < ∑ i, b i → q * ↑(Fintype.card I) < ↑{i | q < b i}.card
RhoFloor.Track105.tensor_codes : ∀ (m : ℕ),
  0 < m →
    ∀ (count : ℕ → ℕ → ℕ),
      (∀ (v : ℕ), count 0 v ≤ 2 ^ (2 * v * m)) →
        (∀ (d v : ℕ), count (d + 1) v ≤ 2 ^ (m ^ 2 + (v + 1) * m ^ (d + 2)) * count d (v + 1) ^ m) →
          ∀ (d v : ℕ), count d v ≤ 2 ^ ((d + 2) * (v + d + 2) * m ^ (d + 1))
@RhoFloor.Track105.tensor_readout : ∀ {I : Type} [inst : Fintype I] [Nonempty I] [DecidableEq I] (m v D M t : ℕ)
  (low : Finset I) (a : I → ℝ),
  ∀ p ≤ (∑ i, a i) / ↑(Fintype.card I),
    (∀ (i : I), a i ≤ 1) →
      (∀ i ∉ low, a i ≤ 1 / 2 ^ (t * M)) →
        ↑low.card * 2 ^ D ≤ 2 ^ (v + 24 * (v + 24) * m ^ 23) * ↑(Fintype.card I) →
          p ≤ 2 ^ (v + 24 * (v + 24) * m ^ 23) / 2 ^ D + 1 / 2 ^ (t * M)
@RhoFloor.Track105.simultaneous_avoidance : ∀ {C A T : Type} [inst : DecidableEq C] [inst_1 : DecidableEq T]
  (pool failed : Finset C) (tests : Finset A) (q : C → A → T) (target : A → T) (m : A → ℕ),
  (∀ a ∈ tests, {c ∈ pool \ failed | q c a = target a}.card ≤ m a) →
    failed.card + ∑ a ∈ tests, m a < pool.card → ∃ c ∈ pool, c ∉ failed ∧ ∀ a ∈ tests, q c a ≠ target a
@RhoFloor.Track105.all_flat_degree : ∀ {C A T : Type} [inst : DecidableEq C] [inst_1 : DecidableEq T]
  (pool failed : Finset C) (tests : Finset A) (q : C → A → T) (target : A → T) (m D : A → ℕ) (cost : C → ℕ)
  (degree : C → A → ℕ) (η : ℝ) (n : ℕ),
  (∀ c ∈ pool, ↑(cost c) ≤ (1 + η) * ↑n) →
    (∀ c ∈ pool, ∀ a ∈ tests, degree c a < 2 * D a + 2 → q c a = target a) →
      (∀ a ∈ tests, {c ∈ pool \ failed | q c a = target a}.card ≤ m a) →
        failed.card + ∑ a ∈ tests, m a < pool.card →
          ∃ c ∈ pool, ↑(cost c) ≤ (1 + η) * ↑n ∧ ∀ a ∈ tests, 2 * D a + 2 ≤ degree c a
RhoFloor.Track105.matching_example : ∑ _i, 2 = 48 ∧
  ∀ (i j : Fin 24), i ≠ j → Disjoint {2 * ↑i, 2 * ↑i + 1} {2 * ↑j, 2 * ↑j + 1}
RhoFloor.Track105.block_values : [RhoFloor.Track105.blockValue 0, RhoFloor.Track105.blockValue 2,
    RhoFloor.Track105.blockValue 4, RhoFloor.Track105.blockValue 6] =
  [64, 16, 4, 1]
RhoFloor.Track105.six_port : ∀ j ≤ 6, RhoFloor.Track105.blockValue j = if j % 2 = 0 then 2 ^ (6 - j) else 0
RhoFloor.Track105.port_weights : ∀ (x : Fin 6 → RhoFloor.Track105.Bit),
  (if {i | ¬x i = 0}.card % 2 = 0 then ∏ i, RhoFloor.Track105.w (x i) else 0) =
    RhoFloor.Track105.blockValue {i | ¬x i = 0}.card
RhoFloor.Track105.complement : ∀ (v : RhoFloor.Track105.Bit), RhoFloor.Track105.w v * RhoFloor.Track105.w (1 - v) = 2
@RhoFloor.Track105.links_unique : ∀ {n : ℕ} (p : RhoFloor.Track105.Cube (n + 1)),
  ∃! z, ∀ (i : Fin (n + 1)), z i = p i + if h : 0 < ↑i then 1 - z ⟨↑i - 1, ⋯⟩ else 0
@RhoFloor.Track105.chain_normalization : ∀ {X : Type} [inst : Fintype X] (m n p : ℕ)
  (form : X → RhoFloor.Track105.Cube m) (link : X → RhoFloor.Track105.Cube n) (endpoint : X → RhoFloor.Track105.Bit)
  (phase : X → ℤ),
  ∑ b,
      (∑ x,
          if endpoint x = b then
            ((phase x * ∏ i, RhoFloor.Track105.w (form x i)) *
                  ∏ j, RhoFloor.Track105.w (link x j) * RhoFloor.Track105.w (1 - link x j)) *
                2 ^ p *
              RhoFloor.Track105.w b
          else 0) /
        (2 ^ (n + p) * RhoFloor.Track105.w b) =
    ∑ x, phase x * ∏ i, RhoFloor.Track105.w (form x i)
RhoFloor.Track105.expansion_size : ∀ (m l : ℕ),
  0 < m → m + 1 ≤ 4 * l + 2 → l = 1 ∨ 4 * l ≤ m + 2 → m ≤ 4 * l + 1 ∧ 4 * l + 1 - m ≤ 4 ∧ (4 ^ l) ^ 2 ≤ 16 * 2 ^ m
RhoFloor.Track105.cross_elimination : ∀ (u v c : RhoFloor.Track105.Bit),
  ∑ a, ∑ b, RhoFloor.Track105.signBit (a * b + a * u + b * v + c) = 2 * RhoFloor.Track105.signBit (c + u * v)
@RhoFloor.Track105.residual_quadratic : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] (q : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.quadratic q →
    ∀ (U W : Module.Dual RhoFloor.Track105.Bit V) (u v : RhoFloor.Track105.Bit),
      RhoFloor.Track105.quadratic fun x => q x + (U x + u) * (W x + v)
@RhoFloor.Track105.eliminate_pair : ∀ {V : Type} [inst : AddCommGroup V]
  [inst_1 : _root_.Module RhoFloor.Track105.Bit V] [inst_2 : Fintype V] (q : V → RhoFloor.Track105.Bit),
  RhoFloor.Track105.quadratic q →
    ∀ (U W : Module.Dual RhoFloor.Track105.Bit V) (u v : RhoFloor.Track105.Bit),
      have R := fun x => q x + (U x + u) * (W x + v);
      RhoFloor.Track105.quadratic R ∧
        ∑ x, ∑ a, ∑ b, RhoFloor.Track105.signBit (a * b + a * (U x + u) + b * (W x + v) + q x) =
            2 * ∑ x, RhoFloor.Track105.signBit (R x) ∧
          Fintype.card (V × RhoFloor.Track105.Bit × RhoFloor.Track105.Bit) = 4 * Fintype.card V
@RhoFloor.Track105.pair_entry : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V] (a b : V)
  (i j : Module.Dual (ZMod 2) V), j (((RhoFloor.Track105.exteriorRow a) b) i) = i a * j b - i b * j a
@RhoFloor.Track105.exceptional_cap : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) V →ₗ[ZMod 2] V)) (t : ℕ),
  Module.finrank (ZMod 2) ↥U + t.choose 2 < t * t →
    ∃ S,
      Module.finrank (ZMod 2) ↥S < t ∧
        ∀ a ∉ S, Module.finrank (ZMod 2) ↥(Submodule.comap (RhoFloor.Track105.exteriorRow a) U) ≤ t
@RhoFloor.Track105.wedge_seeding : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : _root_.Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V] [inst_3 : Fintype V] (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) V →ₗ[ZMod 2] V))
  (t : ℕ),
  Module.finrank (ZMod 2) ↥U + t.choose 2 < t * t →
    ∑ a, Nat.card ↥(Submodule.comap (RhoFloor.Track105.exteriorRow a) U) ≤ 2 * 2 ^ t * Fintype.card V
RhoFloor.Track105.wedge_example : Module.finrank (ZMod 2) ↥⊥ + Nat.choose 2 2 < 2 * 2
```
