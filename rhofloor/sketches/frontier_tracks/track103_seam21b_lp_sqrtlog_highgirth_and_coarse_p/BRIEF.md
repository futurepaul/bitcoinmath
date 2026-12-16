# Track 103 · Seam 21B

The entry point is [track103_master_capstone](../../../RhoFloor/Frontier/Track103.lean).
It is a conjunction of the public component types in filename and declaration order.
The [proof draft](PROOF_DRAFT.md) details the mathematical inputs and limitations.
See the [verification record](TRACK103_LEAN_STATUS.md) for the reproducible commands.

| Question | Main declarations |
| --- | --- |
| Exterior tensor prices | `transport`, `exterior_ceiling`, `universal_proxy`, `aggregate`, `fractional_bill` |
| All finite real orders | `no_ports_separation`, `expansion_exists`, `coarea`, `matching_power` |
| Repeatable layouts | `layout_minimax`, `proportional`, `two_groups`, `regular_inputs`, `obstruction`, `repeat_barrier`, `forest_floor` |
| Weak ports | `conditional_entropy`, `weak_equivalence`, `weak_from_entropy` |
| Coarse widths | `coarse_identity`, `checked_cells`, `public_clock`, `coarse_exposure`, `one_round`, `joined_lower` |
| Rectangular transfer | `sufficient_threshold`, `subsequence_criterion`, `growing_aspect`, `super_polylog`, `subpower` |

All costs, spectral realizability and paper dependencies enter through hypotheses.
The capitalized `CoarseInputs` includes the forward simulation costs. It does not
provide a compiler for the supplied network model. The exponent bound concerns
a particular charge for dense fibers. The implicit worst-case optimum remains open.

At each depth `repeat_barrier` needs one nonempty thin regular input
with suitable histories. The carrier can already include disjoint lanes.
The abstract schedule in `clock_example` uses 64 free lanes and preserves
all $R$ replicas. Its $k=3$, $\nu=1$ parameters lie outside the six-party
regime. The later marked loads illustrate the tail sum independently.

## Component types

The following is the ordinary 120-column printer output, including implicit
arguments selected by Lean. The audit separately seals the fully explicit
rendering and kernel constructor representation of each type.

### Verbatim stdout

```text
@RhoFloor.Track103.partition_count : ∀ {D V Z : Type} [inst : Fintype D] [inst_1 : Fintype V] [DecidableEq V]
  [Fintype Z] [inst_4 : DecidableEq Z] {σ : D → Equiv.Perm V} {K : ℕ},
  RhoFloor.Track103.Thin σ K →
    ∀ (layout : V → Z),
      (∀ (z : Z), {x | layout x = z}.card ≤ K) →
        (∑ a, if layout ((σ a.1) a.2) = layout a.2 then 1 else 0) ≤ ↑(Fintype.card V)
@RhoFloor.Track103.mean_separation : ∀ {D V H Z : Type} [inst : Fintype D] [inst_1 : Fintype V] [DecidableEq V]
  [inst_3 : Fintype H] [Fintype Z] [inst_5 : DecidableEq Z] {σ : D → Equiv.Perm V} {K : ℕ},
  RhoFloor.Track103.Thin σ K →
    ∀ {p : H → ℝ},
      p ∈ RhoFloor.Track103.laws H →
        ∀ (layout : H → V → Z),
          (∀ (h : H) (z : Z), {x | layout h x = z}.card ≤ K) →
            ↑(Fintype.card (D × V)) - ↑(Fintype.card V) ≤ ∑ a, RhoFloor.Track103.separation p layout ((σ a.1) a.2) a.2
@RhoFloor.Track103.column_bound : ∀ {V Z : Type} [inst : Fintype V] [inst_1 : DecidableEq Z] {K : ℕ} (layout : V → Z),
  (∀ (z : Z), {x | layout x = z}.card ≤ K) →
    ∀ (s t : Z),
      RhoFloor.Track103.vectorGap (RhoFloor.Track103.column layout s) (RhoFloor.Track103.column layout t) ≤ 2 * ↑K
@RhoFloor.Track103.two_coordinates : ∀ {H V Z : Type} [inst : Fintype H] [inst_1 : Fintype V] [DecidableEq V]
  [inst_3 : DecidableEq Z] (p : H → ℝ) (layout : H → V → Z) (x y : V),
  have F := RhoFloor.Track103.pull p layout fun h => RhoFloor.Track103.column (layout h);
  2 * RhoFloor.Track103.separation p layout x y ^ 2 ≤ RhoFloor.Track103.vectorGap (F x) (F y)
@RhoFloor.Track103.obstruction : ∀ {D V H Z : Type} [inst : Fintype D] [Nonempty D] [inst_2 : Fintype V] [Nonempty V]
  [DecidableEq V] [inst_5 : Fintype H] [Fintype Z] [inst_7 : DecidableEq Z] {σ : D → Equiv.Perm V} {K : ℕ},
  RhoFloor.Track103.Thin σ K →
    ∀ {p : H → ℝ},
      p ∈ RhoFloor.Track103.laws H →
        ∀ (layout : H → V → Z),
          (∀ (h : H) (z : Z), {x | layout h x = z}.card ≤ K) →
            ∀ {θ : ℝ}, RhoFloor.Track103.Back σ p layout θ → (1 - 1 / ↑(Fintype.card D)) ^ 2 ≤ θ * ↑K
@RhoFloor.Track103.repeat_barrier : ∀ {D : Type} [inst : Fintype D] [Nonempty D],
  2 ≤ Fintype.card D →
    ∀ {κ : ℕ} {θ : ℝ},
      0 < κ →
        0 ≤ θ →
          (∀ (l : ℕ),
              ∃ V x,
                ∃ (_ : Nonempty V),
                  ∃ x_2 σ,
                    RhoFloor.Track103.Thin σ (κ ^ l) ∧
                      ∃ H Z x_3 x_4 x_5,
                        ∃ p ∈ RhoFloor.Track103.laws H,
                          ∃ layout,
                            (∀ (h : H) (z : Z), {x | layout h x = z}.card ≤ κ ^ l) ∧
                              RhoFloor.Track103.Back σ p layout (θ ^ l)) →
            1 / ↑κ ≤ θ
@RhoFloor.Track103.exponent_barrier : ∀ {k ν : ℝ}, 0 < ν → 1 / 2 ^ k ≤ 2 ^ (-2 * ν) → 1 ≤ k / (2 * ν)
@RhoFloor.Track103.from_quadratic : ∀ {D V H Z A : Type} [inst : Fintype D] [inst_1 : Fintype V] [inst_2 : Fintype H]
  [inst_3 : Fintype A] (σ : D → Equiv.Perm V) (p : H → ℝ) (map : H → V → Z),
  p ∈ RhoFloor.Track103.laws H →
    ∀ (w : H → A → ℝ),
      (∀ (h : H), w h ∈ RhoFloor.Track103.laws A) →
        ∀ (x y : H → A → Z) {θ : ℝ},
          0 ≤ θ →
            (∀ (f : H → Z → V → ℝ),
                ∑ a,
                    RhoFloor.Track103.vectorGap (RhoFloor.Track103.pull p map f ((σ a.1) a.2))
                      (RhoFloor.Track103.pull p map f a.2) ≤
                  ↑(Fintype.card (D × V)) * θ *
                    ∑ h, p h * ∑ i, w h i * RhoFloor.Track103.vectorGap (f h (x h i)) (f h (y h i))) →
              RhoFloor.Track103.Back σ p map θ
@RhoFloor.Track103.compose_energy : ∀ {H : Type} [inst : Fintype H] (p x y : H → ℝ) {a b z : ℝ},
  (∀ (i : H), 0 ≤ p i) → 0 ≤ a → z ≤ a * ∑ i, p i * x i → (∀ (i : H), x i ≤ b * y i) → z ≤ a * b * ∑ i, p i * y i
@RhoFloor.Track103.identity_history : ∀ {D V : Type} [inst : Fintype D] [inst_1 : Fintype V] (σ : D → Equiv.Perm V),
  RhoFloor.Track103.Back σ (fun x => 1) (fun x => id) 1
@RhoFloor.Track103.universal_proxy : ∀ {I T Z G F : Type} [inst : Fintype I] [Nonempty I] [inst_2 : DecidableEq I]
  (σ : I → Equiv.Perm I) (x y : F → I → Z) (d : Z → Z → ℝ),
  (∀ (a b : Z), 0 ≤ d a b) →
    ∀ (cost : G → F → ℝ) (volume : G → ℝ) (n C τ : ℝ),
      (∃ g,
          volume g ≤ C * n * (1 + Real.logb 2 n) ^ (1 / 2 + τ) ∧
            ∀ (f : F) (a : I), ∑ i, d (x f i) (y f ((σ i) a)) ≤ cost g f) →
        ∃ g,
          volume g ≤ C * n * (1 + Real.logb 2 n) ^ (1 / 2 + τ) ∧
            ∀ (f : F),
              ∃ j,
                ∀ (s : Finset I) (price : T → (I → Z) → ℝ) (t : T),
                  (price t fun x => y f j) ≤ 0 →
                    (∀ (u : I → Z) (i : I), price t (Function.update u i (x f i)) ≤ price t u + d (x f i) (u i)) →
                      (price t fun i => if i ∈ s then x f i else y f j) ≤ cost g f
@RhoFloor.Track103.layout_energy : ∀ {E L : Type} [inst : Fintype E] [inst_1 : Fintype L] (q : E → ℝ) (r x : L → E → ℝ)
  (p child : L → ℝ),
  (∀ (i : E), 0 ≤ q i) →
    (∀ (i : L) (e : E), 0 ≤ r i e) →
      p ∈ RhoFloor.Track103.laws L →
        (∀ (i : L) (e : E), r i e = 0 → x i e = 0) →
          ∀ {b H old : ℝ},
            0 ≤ b →
              0 ≤ H →
                (∀ (e : E), ∑ i, p i * (q e / r i e) ≤ b) →
                  old ≤ H * ∑ e, q e * (∑ i, p i * x i e) ^ 2 →
                    (∀ (i : L), ∑ e, r i e * x i e ^ 2 ≤ child i) → old ≤ H * b * ∑ i, p i * child i
@RhoFloor.Track103.weak_from_entropy : ∀ {G : Type} (valid : ℕ → G → Prop) (regular : G → Prop) (order : G → ℕ)
  (tests : G → Set RhoFloor.Track103.Stats),
  (∀ (g : G), ∀ s ∈ tests g, s.1 ≤ s.2.1 ∧ s.2.2.1 ≤ s.2.2.2) →
    (¬RhoFloor.Track103.fullPorts valid regular order tests →
        ∀ (d : ℕ),
          ∃ C, 0 < C ∧ ∀ (g : G), valid d g → 1 < order g → RhoFloor.Track103.pairInput (order g) (tests g) C) →
      (RhoFloor.Track103.weakPorts valid order tests ↔ RhoFloor.Track103.fullPorts valid regular order tests)
RhoFloor.Track103.growing_aspect : ∀ (α M : ℝ),
  0 < α →
    ∀ᶠ (q : ℕ) in Filter.atTop, 16 ≤ q ∧ ∀ (k : ℝ), 0 < k → 2 ^ (Real.logb 2 ↑q / (4 * k)) < Real.logb 2 ↑q ^ α → M < k
RhoFloor.Track103.two_group_masses : have q := fun x => 1;
have r := fun i e => if i = e then if i = true then 1 else 1 / 2 else 0;
have mix := fun i => if i = true then 2 / 3 else 1 / 3;
mix ∈ RhoFloor.Track103.laws Bool ∧
  (∀ (e : Bool), ∑ i, mix i * (q e / r i e) = 2 / 3) ∧
    (∀ u ∈ RhoFloor.Track103.laws Bool, ∃ i, ∑ e, u e * (q e / r i e) ≤ 2 / 3) ∧
      ∑ i, 1 / 2 * (q false / r i false) = 1 ∧ ¬∀ (e : Bool), ∑ i, 1 / 2 * (q e / r i e) ≤ 2 / 3
RhoFloor.Track103.repeat_instance : ∀ (D : Type) (l : ℕ) (V : Type) [inst : Fintype D] [inst_1 : Fintype V]
  [inst_2 : DecidableEq V] (σ : D → Equiv.Perm V),
  have p := fun x => 1;
  have map := fun x => id;
  p ∈ RhoFloor.Track103.laws Unit ∧
    (∀ (h : Unit) (z : V), {x | map h x = z}.card ≤ 1 ^ l) ∧ RhoFloor.Track103.Back σ p map (1 ^ l)
@RhoFloor.Track103.ball_bill : ∀ {V : Type} [inst : Fintype V] (d : V → ℝ) (radius : ℝ),
  (∀ (v : V), 0 ≤ d v) → 2 * {v | d v < radius}.card ≤ Fintype.card V → radius * ↑(Fintype.card V) / 2 ≤ ∑ v, d v
RhoFloor.Track103.retention_cost : 135 / 71 < 193 / 100 ∧
  193 / 100 / (2 * (1 - RhoFloor.Track103.roundingLoss)) = 193 / 198 ∧ 193 / 198 < 1
@RhoFloor.Track103.public_clock : ∀ {w k ν : ℝ},
  1 ≤ w →
    0 < ν →
      2 * ν < k →
        have l := ⌊Real.logb 2 w / k⌋₊;
        have q := (2 ^ ν) ^ l;
        (2 ^ k) ^ l ≤ w ∧
          1 ≤ q ∧
            q ≤ w ^ (ν / k) ∧
              w ^ (ν / k) ≤ 2 ^ ν * q ∧
                (2 ^ (-2 * ν)) ^ l = 1 / q ^ 2 ∧ 1 < 2 ^ k * 2 ^ (-2 * ν) ∧ q ≤ ↑⌈q⌉₊ ∧ ↑⌈q⌉₊ ≤ 2 * q
@RhoFloor.Track103.unit_decay : ∀ {r κ C P B : ℝ},
  0 < r →
    1 < r * κ ^ 2 →
      0 ≤ C →
        ∀ (L : ℕ → ℝ),
          L 0 ≤ C * P ^ 2 * B ^ 2 →
            (∀ (i : ℕ), L (i + 1) ≤ r * L i + C * B ^ 2 * (P / κ ^ i) ^ 2) →
              ∀ (l : ℕ), L l ≤ (C + C * κ ^ 2 / (r * κ ^ 2 - 1)) * P ^ 2 * B ^ 2 * r ^ l
RhoFloor.Track103.metadata : ∀ (P : ℕ → ℝ),
  (∀ (i : ℕ), 2 * P (i + 1) ≤ P i) →
    (∀ (i : ℕ), 0 ≤ P i) → ∀ (l : ℕ), ∑ i ∈ Finset.range (l + 1), (↑i + 1) * P i ≤ 4 * P 0
@RhoFloor.Track103.coarse_exposure : ∀ {I : Type} [inst : Fintype I] (f : ℕ → I → ℝ) {P B q w κ r C : ℝ} (l : ℕ),
  0 ≤ P →
    0 ≤ B →
      0 < q →
        0 < w →
          0 < κ →
            0 ≤ C →
              1 < κ * r →
                r ^ l ≤ 1 / q ^ 2 →
                  κ ^ l ≤ w →
                    B ≤ 2 * q →
                      (∀ i ≤ l, ∑ v, f i v ^ 2 ≤ C * P * B ^ 2 * (κ * r) ^ i) →
                        ∑ i ∈ Finset.range (l + 1), ∑ v with w < f i v, f i v ≤ 4 * (C * (κ * r / (κ * r - 1))) * P
@RhoFloor.Track103.replica_amortization : ∀ {P R w C fixed links words : ℝ},
  0 ≤ P → 0 < R → 0 ≤ w → C + w ≤ R → fixed ≤ P / R * C → links ≤ P / R → words ≤ w * links → fixed + words ≤ P
@RhoFloor.Track103.transport_cost : ∀ {C q d M e P B records heavy rigid roots sort : ℝ},
  1 ≤ C →
    0 < q →
      0 ≤ P →
        0 ≤ d →
          0 ≤ e →
            P * B = d * M →
              q ≤ B →
                records ≤ 4 * C * P →
                  heavy ≤ C * P →
                    rigid ≤ P →
                      roots ≤ C * P * B / q →
                        sort ≤ C * (d * (M / q + e)) →
                          records + heavy + rigid + roots + d * e + sort ≤ 8 * C * (d * (M / q + e))
RhoFloor.Track103.clock_example : have n := 2 ^ 64;
have R := 64 ^ 4;
have L := 64;
have B := 2 ^ 2;
have P := n * L * R;
have d := B * L * R;
have load := fun i v => if i = 0 then 3 * ↑B else if ↑v = 0 then 68 else 12;
2 ^ 64 ≤ 2 * n ∧
  8 ^ 2 ≤ 64 ∧
    64 < 8 ^ 3 ∧
      8 ^ 2 ∣ L ∧
        B * P = d * n ∧
          8 ^ 2 ∣ P ∧
            P / 8 ^ 2 = n * R ∧
              2 ≤ P / 8 ^ 2 ∧
                R * L * 64 < n / 2 ∧
                  ∑ i ∈ Finset.range 3, (↑i + 1) * (↑P / 8 ^ i) ≤ 4 * ↑P ∧
                    ∑ i ∈ Finset.range 3, ∑ v with 64 < load i v, load i v = 136
@RhoFloor.Track103.coarea : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {σ : Fin 16 → Equiv.Perm V},
  RhoFloor.Track103.Expands σ →
    ∀ (s : Finset V),
      2 * s.card ≤ Fintype.card V →
        ∀ (g : V → ℝ), (∀ (v : V), 0 ≤ g v) → (∀ v ∉ s, g v = 0) → ∑ v, g v ≤ ∑ i, ∑ v, max (g v - g ((σ i) v)) 0
@RhoFloor.Track103.scalar_energy : ∀ {x y p : ℝ},
  0 ≤ x → 0 ≤ y → 1 ≤ p → max (x ^ p - y ^ p) 0 ≤ x ^ p / 32 + (32 * p) ^ p * |x - y| ^ p
@RhoFloor.Track103.all_p_tail : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {σ : Fin 16 → Equiv.Perm V},
  RhoFloor.Track103.Expands σ →
    ∀ (s : Finset V),
      2 * s.card ≤ Fintype.card V →
        ∀ (g : V → ℝ),
          (∀ (v : V), 0 ≤ g v) →
            (∀ v ∉ s, g v = 0) → ∀ (p : ℝ), 1 ≤ p → ∑ v, g v ^ p ≤ 2 * (32 * p) ^ p * ∑ i, ∑ v, |g v - g ((σ i) v)| ^ p
@RhoFloor.Track103.median_estimate : ∀ {V : Type} [inst : Fintype V] [DecidableEq V] (a : V → ℝ),
  (∀ (v : V), 0 ≤ a v) → ∀ (b : ℝ), Fintype.card V ≤ 2 * {v | b ≤ a v}.card → ↑(Fintype.card V) * b ≤ 2 * ∑ v, a v
@RhoFloor.Track103.upper_moment : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] {σ : Fin 16 → Equiv.Perm V},
  RhoFloor.Track103.Expands σ →
    ∀ (a : V → ℝ) (d : V → V → ℝ) (b : ℝ),
      0 ≤ b →
        2 * {v | b < a v}.card ≤ Fintype.card V →
          (∀ (v w : V), |a v - a w| ≤ d v w) →
            (∀ (v w : V), d v w ≤ a v + a w) →
              ∀ (p : ℝ),
                1 ≤ p →
                  ∑ v, ∑ w, d v w ^ p ≤
                    ↑(Fintype.card V) ^ 2 * (4 * b) ^ p +
                      4 * ↑(Fintype.card V) * 4 ^ p * (32 * p) ^ p * ∑ i, ∑ v, d v ((σ i) v) ^ p
@RhoFloor.Track103.one_round : ∀ {C q d M e P B records heavy rigid roots sort W H V N x : ℝ},
  1 ≤ C →
    0 < q →
      0 ≤ P →
        0 < d →
          0 < e →
            P * B = d * M →
              q ≤ B →
                M = e * x →
                  records ≤ 4 * C * P →
                    heavy ≤ C * P →
                      rigid ≤ P →
                        roots ≤ C * P * B / q →
                          sort ≤ C * (d * (M / q + e)) →
                            0 ≤ W →
                              0 ≤ H →
                                W + H ≤ records + heavy + rigid + roots + d * e + sort →
                                  ∀ {y : ℝ},
                                    (∀ (k : ℕ), H ≤ ↑k * N → d * e * y ≤ W + ↑k * V) →
                                      RhoFloor.Track101.Raw (8 * C) q V N (d * e) x y
@RhoFloor.Track103.gain_top : ∀ {e : ℝ}, 0 < e → Filter.Tendsto (RhoFloor.Track103.fullRate e) Filter.atTop Filter.atTop
@RhoFloor.Track103.gain_ceiling : ∀ {e : ℝ},
  e ≤ 1 / 2 → ∀ᶠ (n : ℕ) in Filter.atTop, RhoFloor.Track103.fullRate e n ≤ √(Real.logb 2 ↑n)
@RhoFloor.Track103.hard_gap : ∀ {e b δhard : ℝ},
  0 < δhard →
    e < b * δhard →
      ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (a : ℝ), Real.logb 2 ↑n ^ b ≤ a → 3 * RhoFloor.Track103.fullRate e n < a ^ δhard
@RhoFloor.Track103.descent : ∀ {S : ℕ → ℕ → ℝ} {e A B : ℝ},
  0 < e →
    0 < B →
      RhoFloor.Track103.CoarseInputs S e A B →
        ∃ c,
          0 < c ∧
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀ (t : ℕ), 1 ≤ t → ↑t ≤ ↑n ^ A → c * (↑t * ↑n) * RhoFloor.Track103.fullRate e n ≤ S n t
RhoFloor.Track103.joined_lower : ∀ (cost : ((n : ℕ) → (Fin n → Bool) → Bool) → ℕ → ℕ → ℝ) {B k ν : ℝ},
  0 < B →
    0 < ν →
      2 * ν < k →
        (∀ (A : ℝ), 0 ≤ A → RhoFloor.Track103.CoarseInputs (cost RhoFloor.Track101.joined) (ν / k) A B) ∨
            RhoFloor.Track101.Uniform (cost RhoFloor.Track101.joined) B →
          (∀ (n : ℕ) (x : Fin n → Bool),
              have data := List.drop 2 (List.ofFn x);
              have m := data.length;
              have M := 9 ^ Nat.log 9 (m / 4);
              (RhoFloor.Track101.work n (List.take (m / 2) data) (List.drop (m / 2) data) +
                  if m < 4 then 0 else M * M + M) ≤
                RhoFloor.Track101.polyBudget n) ∧
            RhoFloor.Track103.PolyLower (cost RhoFloor.Track101.joined) (ν / k)
@RhoFloor.Track103.replica_window : ∀ {U D : ℝ},
  0 ≤ U →
    0 ≤ D →
      ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (d : ℝ), 1 ≤ d → d ≤ Real.logb 2 ↑n ^ D → d ^ RhoFloor.Track101.rounds U n ≤ ↑n ^ 2
RhoFloor.Track103.descent_model : ∀ (A : ℝ),
  have a := fun n => ↑⌈Real.logb 2 ↑n ^ 2⌉₊;
  RhoFloor.Track103.CoarseInputs (fun n t => 2 * a n * (↑t * ↑n)) (1 / 3) A 1
@RhoFloor.Track103.atom_cap : ∀ {I : Type} [inst : Fintype I] {p : I → ℝ},
  p ∈ RhoFloor.Track103.laws I → ∀ {a : ℝ}, (∀ (i : I), p i ≤ a) → -Real.log a ≤ RhoFloor.Track103.entropy p
@RhoFloor.Track103.entropy_max : ∀ {I : Type} [inst : Fintype I] [Nonempty I] {p : I → ℝ},
  p ∈ RhoFloor.Track103.laws I → RhoFloor.Track103.entropy p ≤ Real.log ↑(Fintype.card I)
@RhoFloor.Track103.conditional_entropy : ∀ {I J : Type} [inst : Fintype I] [Nonempty I] [inst_2 : Fintype J] {q : ℝ},
  0 < q →
    ∀ {p : I × J → ℝ},
      p ∈ RhoFloor.Track103.laws (I × J) →
        (∀ (a : I × J), p a ≤ 2 / (↑(Fintype.card I) * q)) →
          Real.logb 2 (q / 2) ≤
            (RhoFloor.Track103.entropy p - RhoFloor.Track103.entropy (RhoFloor.Track103.marginal p)) / Real.log 2
@RhoFloor.Track103.capped_space : ∀ {I : Type} [inst : Fintype I] [Nonempty I] {μ : I → ℝ},
  μ ∈ RhoFloor.Track103.laws I →
    (RhoFloor.Track103.capped μ).Nonempty ∧
      Convex ℝ (RhoFloor.Track103.capped μ) ∧ IsCompact (RhoFloor.Track103.capped μ)
@RhoFloor.Track103.table_game : ∀ {E D : Type} [inst : Fintype E] [Nonempty E] [inst_2 : Fintype D] [Nonempty D]
  {μ : D → ℝ},
  μ ∈ RhoFloor.Track103.laws D →
    ∀ (b : ℝ) {K : Set ((E → ℝ) × (D → ℝ))},
      K.Nonempty ∧ Convex ℝ K ∧ IsCompact K →
        (∀ α ∈ RhoFloor.Track103.laws E,
            ∀ η ∈ RhoFloor.Track103.capped μ, ∃ t ∈ K, 0 < RhoFloor.Track103.payoff b (α, η) t) →
          ∃ t ∈ K, ∀ η ∈ RhoFloor.Track103.capped μ, ∀ (e : E), b * t.1 e < ∑ a, η a * t.2 a
@RhoFloor.Track103.cheap_half : ∀ {D : Type} [inst : Fintype D] {μ : D → ℝ},
  μ ∈ RhoFloor.Track103.laws D →
    ∀ (x : D → ℝ) {c : ℝ}, (∀ η ∈ RhoFloor.Track103.capped μ, c < ∑ i, η i * x i) → 1 / 2 ≤ ∑ i with c ≤ x i, μ i
@RhoFloor.Track103.simultaneous_moments : ∀ {D : Type} [inst : Fintype D] {μ : D → ℝ},
  μ ∈ RhoFloor.Track103.laws D →
    ∀ (x : D → ℝ),
      (∀ (i : D), 0 ≤ x i) →
        ∀ {b : ℝ}, 0 ≤ b → 1 / 2 ≤ ∑ i with b ≤ x i, μ i → ∀ (p : ℝ), 1 ≤ p → b ^ p / 2 ≤ ∑ i, μ i * x i ^ p
@RhoFloor.Track103.next_hit : ∀ {V : Type} [inst : Fintype V] [inst_1 : DecidableEq V] (s : Finset V)
  (r : Finset (Fin 16 × V)) (i : Fin 16) (v : V),
  (i, v) ∉ r →
    (RhoFloor.Track103.hits s (insert (i, v) r)).card * Fintype.card V ≤ (RhoFloor.Track103.hits s r).card * s.card
@RhoFloor.Track103.hit_count : ∀ {V : Type} [inst : Fintype V] [Nonempty V] [inst_2 : DecidableEq V] (s : Finset V)
  (r : Finset (Fin 16 × V)),
  ↑(RhoFloor.Track103.hits s r).card ≤
    ↑(Fintype.card (RhoFloor.Track103.Draw V)) * (↑s.card / ↑(Fintype.card V)) ^ r.card
RhoFloor.Track103.choose_estimate : ∀ (n k : ℕ), 0 < k → ↑(n.choose k) ≤ (3 * ↑n / ↑k) ^ k
RhoFloor.Track103.union_estimate : ∀ (n k : ℕ),
  0 < k → 2 * k ≤ n → ↑(n.choose k) * ↑((16 * k).choose k) * (↑k / ↑n) ^ (15 * k) ≤ (1 / 4) ^ k
@RhoFloor.Track103.exceptions_count : ∀ {V : Type} [inst : Fintype V] [Nonempty V] [inst_2 : DecidableEq V]
  (s : Finset V),
  ↑(RhoFloor.Track103.exceptions s).card ≤
    ↑((16 * s.card).choose s.card) *
      (↑(Fintype.card (RhoFloor.Track103.Draw V)) * (↑s.card / ↑(Fintype.card V)) ^ (15 * s.card))
RhoFloor.Track103.expansion_exists : ∀ (V : Type) [inst : Fintype V] [Nonempty V] [inst_2 : DecidableEq V],
  ∃ σ, RhoFloor.Track103.Expands σ
@RhoFloor.Track103.transport : ∀ {I Z T : Type} [inst : DecidableEq I] (price : T → (I → Z) → ℝ) (d : Z → Z → ℝ) (t : T)
  (z : Z) (x : I → Z),
  (price t fun x => z) ≤ 0 →
    (∀ (y : I → Z) (i : I), price t (Function.update y i (x i)) ≤ price t y + d (x i) (y i)) →
      ∀ (s : Finset I), (price t fun i => if i ∈ s then x i else z) ≤ ∑ i ∈ s, d (x i) z
@RhoFloor.Track103.translation_total : ∀ {I : Type} [inst : Fintype I] (σ : I → Equiv.Perm I) (cost : I → I → ℝ),
  ∑ a, ∑ i, cost i ((σ i) a) = ∑ j, ∑ i, cost i j
@RhoFloor.Track103.common_center : ∀ {I : Type} [inst : Fintype I] [Nonempty I] (σ : I → Equiv.Perm I)
  (cost : I → I → ℝ) {C : ℝ}, (∀ (a : I), ∑ i, cost i ((σ i) a) ≤ C) → ∃ j, ∑ i, cost i j ≤ C
@RhoFloor.Track103.exterior_ceiling : ∀ {I Z T : Type} [inst : Fintype I] [Nonempty I] [inst_2 : DecidableEq I]
  (σ : I → Equiv.Perm I) (x y : I → Z) (d : Z → Z → ℝ),
  (∀ (a b : Z), 0 ≤ d a b) →
    ∀ {C : ℝ},
      (∀ (a : I), ∑ i, d (x i) (y ((σ i) a)) ≤ C) →
        ∃ j,
          ∀ (s : Finset I) (price : T → (I → Z) → ℝ) (t : T),
            (price t fun x => y j) ≤ 0 →
              (∀ (f : I → Z) (i : I), price t (Function.update f i (x i)) ≤ price t f + d (x i) (f i)) →
                (price t fun i => if i ∈ s then x i else y j) ≤ C
@RhoFloor.Track103.aggregate : ∀ {I E : Type} [inst : Fintype I] [inst_1 : Fintype E] (w p : I → ℝ) (cost : I → E → ℝ)
  (cap : E → ℝ),
  (∀ (i : I), 0 ≤ w i) →
    (∀ (i : I), p i ≤ ∑ e, cost i e) → (∀ (e : E), ∑ i, w i * cost i e ≤ cap e) → ∑ i, w i * p i ≤ ∑ e, cap e
@RhoFloor.Track103.fractional_bill : ∀ {I P : Type} [inst : Fintype I] [inst_1 : Fintype P] (σ : I → Equiv.Perm I)
  (w len : I → I → P → ℝ) (dist : I → I → ℝ) {radius congestion edges : ℝ},
  (∀ (i j : I) (p : P), 0 ≤ w i j p) →
    (∀ (i j : I), ∑ p, w i j p = 1) →
      (∀ (i j : I) (p : P), dist i j ≤ len i j p) →
        (∀ (i : I), radius * ↑(Fintype.card I) / 2 ≤ ∑ j, dist i j) →
          (∀ (a : I), ∑ i, ∑ p, w i ((σ i) a) p * len i ((σ i) a) p ≤ congestion * edges) →
            ∀ [Nonempty I], radius * ↑(Fintype.card I) / 2 ≤ congestion * edges
RhoFloor.Track103.cut_tensor : have table := fun a b => decide (a = b);
have price := fun f => if f true = f false then 0 else 1;
have d := fun a b => if a = b then 0 else 1;
(table true true = true ∧ ¬table true false = true) ∧
  price id = 1 ∧
    (∀ (z : Bool), (price fun x => z) = 0) ∧
      (∀ (f : Bool → Bool) (i z : Bool), price (Function.update f i z) ≤ price f + d z (f i)) ∧
        ∀ (a : Bool), ∑ i, d i (i ^^ a) ≤ 2
RhoFloor.Track103.log_two_interval : 0.6931471805599 < Real.log 2 ∧ Real.log 2 < 0.6931471805600
RhoFloor.Track103.contact_interval : 505631300403e-13 < Real.log (2 / (1 + √13 / 4)) ∧
  Real.log (2 / (1 + √13 / 4)) < 505631300404e-13
RhoFloor.Track103.forest_floor : 82.251298130 < 3 / RhoFloor.Track103.twoSaving ∧
  3 / RhoFloor.Track103.twoSaving < 82.251298131
@RhoFloor.Track103.two_group_floor : ∀ {s k ν : ℝ},
  0 < ν → 6 * s ≤ k → ν ≤ s * RhoFloor.Track103.twoSaving → 82.251298130 < k / (2 * ν)
@RhoFloor.Track103.point_law : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (i : I),
  (fun j => if j = i then 1 else 0) ∈ RhoFloor.Track103.laws I
RhoFloor.Track103.law_space : ∀ (I : Type) [inst : Fintype I] [Nonempty I],
  (RhoFloor.Track103.laws I).Nonempty ∧ Convex ℝ (RhoFloor.Track103.laws I) ∧ IsCompact (RhoFloor.Track103.laws I)
@RhoFloor.Track103.game : ∀ {E F : Type} [inst : TopologicalSpace E] [inst_1 : AddCommGroup E]
  [inst_2 : _root_.Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [inst_5 : TopologicalSpace F]
  [inst_6 : AddCommGroup F] [inst_7 : _root_.Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {X : Set E}
  {Y : Set F} (f : E → F → ℝ),
  X.Nonempty ∧ Convex ℝ X ∧ IsCompact X →
    Y.Nonempty ∧ Convex ℝ Y ∧ IsCompact Y →
      Continuous (Function.uncurry f) →
        (∀ (a b : ℝ) (x y : E) (z : F), f (a • x + b • y) z = a * f x z + b * f y z) →
          (∀ (a b : ℝ) (x : E) (y z : F), f x (a • y + b • z) = a * f x y + b * f x z) →
            ∃ x ∈ X, ∃ y ∈ Y, ∀ u ∈ X, ∀ v ∈ Y, f x v ≤ f u y
@RhoFloor.Track103.layout_minimax : ∀ {E L : Type} [inst : Fintype E] [inst_1 : Fintype L] [Nonempty E] [Nonempty L]
  (q : E → ℝ) (r : L → E → ℝ) (b : ℝ),
  (∀ u ∈ RhoFloor.Track103.laws E, ∃ l, ∑ e, u e * (q e / r l e) ≤ b) ↔
    ∃ p ∈ RhoFloor.Track103.laws L, ∀ (e : E), ∑ l, p l * (q e / r l e) ≤ b
@RhoFloor.Track103.proportional : ∀ {L : Type} [inst : Fintype L] [Nonempty L] [DecidableEq L] (keep : L) {q δ : ℝ},
  0 < q →
    δ < 1 →
      ∀ (r : L → ℝ),
        (∀ (l : L), l ≠ keep → r l = 0) →
          (1 - δ) * q ≤ r keep → ∑ l, (↑(Fintype.card L))⁻¹ * (q / r l) ≤ 1 / (↑(Fintype.card L) * (1 - δ))
RhoFloor.Track103.two_groups : (∀ (u : ℝ), 0 ≤ u → u ≤ 1 → min u (2 * (1 - u)) ≤ 2 / 3) ∧
  (∀ (p : ℝ), max p (2 * (1 - p)) ≥ 2 / 3) ∧
    max (2 / 3) (2 * (1 - 2 / 3)) = 2 / 3 ∧ max (1 / 2) (2 * (1 - 1 / 2)) = 1 ∧ 2 / 3 < 1
@RhoFloor.Track103.weighted_pullback : ∀ {L : Type} [inst : Fintype L] (p r x : L → ℝ),
  (∀ (i : L), 0 ≤ p i) →
    (∀ (i : L), 0 ≤ r i) →
      (∀ (i : L), r i = 0 → x i = 0) →
        ∀ {q b : ℝ}, 0 ≤ q → ∑ i, p i * (q / r i) ≤ b → q * (∑ i, p i * x i) ^ 2 ≤ b * ∑ i, p i * r i * x i ^ 2
@RhoFloor.Track103.cancel_letter : ∀ {D : Type} {K : ℕ} {i : D} {w : List D},
  RhoFloor.Track103.room K i w → RhoFloor.Track103.flipWord K i (i :: w) = w
@RhoFloor.Track103.word_swap : ∀ {D : Type} (K : ℕ) (i : D) (w : List D),
  RhoFloor.Track103.flipWord K i (RhoFloor.Track103.flipWord K i w) = w ∧
    (w.length ≤ K → (RhoFloor.Track103.flipWord K i w).length ≤ K)
RhoFloor.Track103.free_ball : ∀ (D : Type) [Nonempty D] (K : ℕ),
  RhoFloor.Track103.Thin (RhoFloor.Track103.stepPerm (RhoFloor.Track103.wordPerm K)) K
RhoFloor.Track103.regular_inputs : ∀ (D : Type) [Fintype D] [Nonempty D] (K : ℕ),
  ∃ V, Nonempty V ∧ Finite V ∧ ∃ σ, RhoFloor.Track103.Thin σ K
@RhoFloor.Track103.forest_count : ∀ {D V : Type} [inst : Fintype D] [inst_1 : DecidableEq V] {σ : D → Equiv.Perm V}
  {K : ℕ},
  RhoFloor.Track103.Thin σ K → ∀ (s : Finset V), s.card ≤ K → (∑ i, ∑ v ∈ s, if (σ i) v ∈ s then 1 else 0) ≤ ↑s.card
@RhoFloor.Track103.upper_half : ∀ {V : Type} [inst : Fintype V] (a : V → ℝ),
  (∀ (v : V), 0 ≤ a v) →
    ∀ {b : ℝ}, 0 ≤ b → ∑ v, a v ≤ ↑(Fintype.card V) * b → 2 * {v | 2 * b < a v}.card ≤ Fintype.card V
RhoFloor.Track103.matching_power : ∀ (V : Type) [inst : Fintype V] [Nonempty V] [inst_2 : DecidableEq V],
  ∃ σ,
    RhoFloor.Track103.Expands σ ∧
      ∀ (a : V → ℝ) (d : V → V → ℝ) (p E C τ : ℝ),
        have n := ↑(Fintype.card V);
        have L := (1 + Real.logb 2 n) ^ (1 / 2 + τ);
        1 ≤ p →
          0 ≤ E →
            0 ≤ C →
              0 < τ →
                (∀ (v : V), 0 ≤ a v) →
                  (∀ (v w : V), |a v - a w| ≤ d v w) →
                    (∀ (v w : V), d v w ≤ a v + a w) →
                      ∑ v, a v ≤ n * (C * L * E) →
                        ∑ i, ∑ v, d v ((σ i) v) ^ p ≤ n * C * E ^ p →
                          (∑ v, ∑ w, d v w ^ p) / n ^ 2 ≤ ((8 * C) ^ p + 4 * 4 ^ p * (32 * p) ^ p * C) * (L * E) ^ p
@RhoFloor.Track103.path_radius : ∀ {V I : Type} [inst : Fintype V] [inst_1 : Fintype I] [inst_2 : DecidableEq I]
  (home : V → I) (r : I → ℝ) (a cost : V → ℝ) {L : ℝ},
  (∀ (i : I), 0 ≤ r i) →
    (∀ (v : V), a v ≤ r (home v) + cost v) →
      (∀ (i : I), ↑{v | home v = i}.card ≤ L) → ∑ v, a v ≤ L * ∑ i, r i + ∑ v, cost v
RhoFloor.Track103.four_site_game : have μ := fun x => 1 / 16;
have D := fun a => if a.1 = a.2 then 0 else 1;
μ ∈ RhoFloor.Track103.laws (Fin 4 × Fin 4) ∧
  (∀ η ∈ RhoFloor.Track103.capped μ,
      ∀ α ∈ RhoFloor.Track103.laws (Fin 4), 0 < RhoFloor.Track103.payoff (1 / 4) (α, η) (fun x => 1, D)) ∧
    ∀ (p : ℝ), 1 ≤ p → ∑ a, μ a * D a ^ p = 3 / 4
@RhoFloor.Track103.normalize_table : ∀ {E D : Type} [Fintype E] [Nonempty E] [inst : Fintype D] {μ : D → ℝ},
  μ ∈ RhoFloor.Track103.laws D →
    ∀ (u : E → ℝ) (v : D → ℝ),
      (∀ (i : E), 0 ≤ u i) →
        ((∀ (i : E), u i = 0) → ∀ (j : D), v j = 0) →
          ∀ {b : ℝ},
            0 ≤ b →
              (∀ η ∈ RhoFloor.Track103.capped μ, ∀ (i : E), b * u i < ∑ j, η j * v j) →
                ∃ m, 0 < m ∧ (∀ (i : E), √(u i / m) ≤ 1) ∧ 1 / 2 ≤ ∑ j with √b ≤ √(v j / m), μ j
@RhoFloor.Track103.no_ports_separation : ∀ {E I J : Type} [inst : Fintype E] [Nonempty E] [inst_2 : Fintype I]
  [Nonempty I] [inst_4 : Fintype J] [Nonempty J] {μ : I × J → ℝ},
  μ ∈ RhoFloor.Track103.laws (I × J) →
    ∀ {q b C : ℝ},
      0 < q →
        0 ≤ b →
          C * (1 + b) < Real.logb 2 (q / 2) →
            (∀ (a : I × J), μ a ≤ 1 / (↑(Fintype.card I) * q)) →
              ∀ {K : Set ((E → ℝ) × (I × J → ℝ))},
                K.Nonempty ∧ Convex ℝ K ∧ IsCompact K →
                  (∀ t ∈ K, ∀ (i : E), 0 ≤ t.1 i) →
                    (∀ t ∈ K, (∀ (i : E), t.1 i = 0) → ∀ (j : I × J), t.2 j = 0) →
                      (∀ α ∈ RhoFloor.Track103.laws E,
                          ∀ η ∈ RhoFloor.Track103.capped μ,
                            (∀ t ∈ K, RhoFloor.Track103.payoff b (α, η) t ≤ 0) →
                              (RhoFloor.Track103.entropy η - RhoFloor.Track103.entropy (RhoFloor.Track103.marginal η)) /
                                  Real.log 2 ≤
                                C * (1 + b)) →
                        ∃ t ∈ K,
                          ∃ m,
                            0 < m ∧
                              (∀ (i : E), √(t.1 i / m) ≤ 1) ∧
                                ∀ (p : ℝ), 1 ≤ p → √b ^ p / 2 ≤ ∑ j, μ j * √(t.2 j / m) ^ p
@RhoFloor.Track103.separation_scale : ∀ {C W : ℝ}, 0 < C → 2 * C + 2 < W → C * (1 + W / (2 * C)) < W - 1
@RhoFloor.Track103.weak_equivalence : ∀ {G : Type} (valid : ℕ → G → Prop) (regular : G → Prop) (order : G → ℕ)
  (tests : G → Set RhoFloor.Track103.Stats),
  (∀ (g : G), ∀ s ∈ tests g, s.1 ≤ s.2.1 ∧ s.2.2.1 ≤ s.2.2.2) →
    (¬RhoFloor.Track103.fullPorts valid regular order tests →
        ∀ (d : ℕ),
          ∃ c,
            0 < c ∧
              ∀ᶠ (n : ℕ) in Filter.atTop,
                ∀ (g : G), valid d g → order g = n → ∃ s ∈ tests g, s.2.2.2 ≤ 1 ∧ c * √(Real.logb 2 ↑n) ≤ s.1) →
      (RhoFloor.Track103.fullPorts valid regular order tests ↔ RhoFloor.Track103.weakPorts valid order tests)
RhoFloor.Track103.atom_example : have p := fun x => 1 / 4;
p ∈ RhoFloor.Track103.laws (Bool × Bool) ∧
  RhoFloor.Track103.entropy p - RhoFloor.Track103.entropy (RhoFloor.Track103.marginal p) = Real.log 2
@RhoFloor.Track103.fixed_shape : ∀ {k : ℝ},
  1 ≤ k → ¬k + 1 ≤ k ∧ (2 * k + 1) ^ 2 / (4 * k) = RhoFloor.Track103.shape k ∧ k + 1 < RhoFloor.Track103.shape k
@RhoFloor.Track103.dense_fiber : ∀ {a r : ℕ},
  a ≤ r → ∀ (j : ℕ), ∑ i ∈ Finset.range j, a * r * a ^ (j - i - 1) * r ^ i ≤ j * a * r ^ j
@RhoFloor.Track103.copies_absolute : ∀ {g uses copies pins sources unused vertices wires : ℕ},
  uses ≤ 2 * g →
    copies ≤ uses →
      sources ≤ uses →
        pins ≤ g →
          unused ≤ 2 * g →
            vertices ≤ g + copies + pins + sources + unused → wires ≤ 3 * vertices → vertices + wires ≤ 100 * g
@RhoFloor.Track103.padding_range : ∀ {q b : ℕ}, 16 ≤ q → 2 ≤ b → q ≤ b ^ Nat.clog b q ∧ b ^ Nat.clog b q < b * q
@RhoFloor.Track103.fixed_budget : ∀ {q b k r : ℕ} {ε : ℝ},
  16 ≤ q →
    2 ≤ b →
      1 ≤ k →
        0 < ε →
          ↑r ≤ ↑b ^ (RhoFloor.Track103.shape ↑k + ε) →
            RhoFloor.Track103.denseBill q b k r ≤
              (3 * ↑(Nat.clog b q) * ↑b ^ (k + 1) + 2) * ↑b ^ (RhoFloor.Track103.shape ↑k + ε) * ↑q ^ (1 / (4 * ↑k) + ε)
@RhoFloor.Track103.aspect_threshold : ∀ {q : ℕ} {k α : ℝ},
  16 ≤ q →
    0 < k →
      0 < α →
        have W := Real.logb 2 ↑q;
        2 ^ (W / (4 * k)) < W ^ α ↔ W / (4 * α * Real.logb 2 W) < k
@RhoFloor.Track103.am_gm_bill : ∀ {k W : ℝ}, 0 < k → 0 ≤ W → 1 + √W ≤ k + 1 + W / (4 * k)
@RhoFloor.Track103.dense_obstruction : ∀ {q b k r : ℕ},
  16 ≤ q →
    2 ≤ b →
      1 ≤ k →
        ↑b ^ RhoFloor.Track103.shape ↑k ≤ ↑r → 1 + √(Real.logb 2 ↑q) ≤ Real.logb 2 (RhoFloor.Track103.denseBill q b k r)
RhoFloor.Track103.rectangular_example : Nat.clog 2 16 = 4 ∧
  2 ^ 2 ≤ 8 ∧ RhoFloor.Track103.denseBill 16 2 1 8 = 800 ∧ 8 ^ 4 ≥ 2 ^ 9
@RhoFloor.Track103.unpack_label : ∀ {E : Type} (B : ℕ) (v : E → ℕ),
  RhoFloor.Track103.recover B (RhoFloor.Track103.packLabel B v).1 (RhoFloor.Track103.packLabel B v).2 = v
@RhoFloor.Track103.binary_field : ∀ {B : ℕ}, 0 < B → ∀ (v : ℕ), v % B < B ∧ B ≤ 2 ^ B
@RhoFloor.Track103.unique_residue : ∀ {E : Type} (B : ℕ) (z r : E → ℕ),
  (∀ (i : E), r i < B) → RhoFloor.Track103.packLabel B (RhoFloor.Track103.recover B z r) = (z, r)
@RhoFloor.Track103.connected_tags : ∀ {E R : Type} (touch : E → E → Prop) (root : E),
  (∀ (e : E), Relation.ReflTransGen touch root e) →
    ∀ (tag : E → R), (∀ (i j : E), touch i j → tag i = tag j) → ∃! r, ∀ (i : E), tag i = r
@RhoFloor.Track103.coarse_identity : ∀ {E X : Type} [inst : Fintype E] [inst_1 : DecidableEq E] {B : ℕ},
  0 < B →
    ∀ (fine cells : Finset (E → ℕ)),
      (∀ v ∈ fine, (RhoFloor.Track103.packLabel B v).1 ∈ cells) →
        ∀ (value : (E → ℕ) → X → ZMod 2) (x : X),
          (∑ z ∈ cells,
              ∑ r,
                if (RhoFloor.Track103.recover B z fun i => ↑(r i)) ∈ fine then
                  value (RhoFloor.Track103.recover B z fun i => ↑(r i)) x
                else 0) =
            ∑ v ∈ fine, value v x
@RhoFloor.Track103.padded_width : ∀ {B : ℕ},
  0 < B →
    ∀ (a v s : ℕ),
      B ∣ RhoFloor.Track103.padded B a v s ∧
        v + s + a * B ≤ RhoFloor.Track103.padded B a v s ∧ RhoFloor.Track103.padded B a v s ≤ v + s + (a + 2) * B
@RhoFloor.Track103.cell_energy : ∀ {E : Type} [inst : Fintype E] (w c q : E → ℝ) {ε A B H₁ H₂ D : ℝ},
  0 < ε →
    0 ≤ D →
      (∀ (i : E), 0 < q i) →
        (∀ (i : E), 0 ≤ w i) →
          (∀ (i : E), w i ≤ c i + A * B) →
            ∑ i, c i ^ 2 / q i ≤ H₁ * D →
              (1 + ε) * H₁ ≤ H₂ → ∑ i, w i ^ 2 / q i ≤ H₂ * D + (1 + 1 / ε) * A ^ 2 * B ^ 2 * ∑ i, 1 / q i
@RhoFloor.Track103.unit_split : ∀ {h r : ℝ},
  0 < h → ∀ (a B : ℝ), (h - r) * (B * a) ^ 2 + r * (B * (a + 1)) ^ 2 ≤ (B * (h * a + r)) ^ 2 / h + B ^ 2 * h / 4
@RhoFloor.Track103.rounding_layer : ∀ {I : Type} [inst : Fintype I] (err : I → ℝ) {C P B : ℝ},
  0 ≤ C → 0 ≤ P → ↑(Fintype.card I) ≤ C * P → (∀ (i : I), err i ≤ C * P * B ^ 2) → ∑ i, err i ≤ C ^ 2 * B ^ 2 * P ^ 2
@RhoFloor.Track103.checked_cells : ∀ {E I H X Code : Type} [inst : Fintype E] [inst_1 : DecidableEq E]
  [inst_2 : Fintype I] [DecidableEq I] [inst_4 : Fintype H] [inst_5 : Fintype X] [inst_6 : Fintype Code] {P : I → Type}
  [inst_7 : (i : I) → Fintype (P i)] {B : ℕ},
  0 < B →
    ∀ (fine cells : Finset (E → ℕ)),
      (∀ v ∈ fine, (RhoFloor.Track103.packLabel B v).1 ∈ cells) →
        ∀ (split : X ≃ H × ((i : I) → P i)) (heavy : (E → ℕ) → H → ZMod 2)
          (light : (E → ℕ) → (i : I) → H → P i → ZMod 2) (limit : ℕ) (charges rows : H → List ℕ)
          (stream : H → List (List Bool)) (decode : Code → RhoFloor.Track101.Record),
          Function.Injective decode →
            (∀ (h : H) (c : RhoFloor.Track101.Record),
                RhoFloor.Track101.Valid limit (charges h) (stream h) (rows h) c → c ∈ Set.range decode) →
              ∀
                [inst_8 :
                  (h : H) →
                    DecidablePred fun a => RhoFloor.Track101.Valid limit (charges h) (stream h) (rows h) (decode a)],
                have eval := fun v x =>
                  ∑ h,
                    ∑ a,
                      if RhoFloor.Track101.Valid limit (charges h) (stream h) (rows h) (decode a) then
                        heavy v h * ∏ i, ∑ p, light v i h p
                      else 0;
                (∑ z ∈ cells,
                    ∑ r,
                      if (RhoFloor.Track103.recover B z fun i => ↑(r i)) ∈ fine then
                        eval (RhoFloor.Track103.recover B z fun i => ↑(r i)) ()
                      else 0) =
                  ∑ v ∈ fine, ∑ x, heavy v (split x).1 * ∏ i, light v i (split x).1 ((split x).2 i)
RhoFloor.Track103.coarse_model : have fine := {fun x => 2, fun b => if b = true then 3 else 2};
have cells := {fun x => 1, fun x => 2};
have value := fun v b => ↑(v b);
(∀ v ∈ fine, (RhoFloor.Track103.packLabel 2 v).1 ∈ cells) ∧
  (∑ z ∈ cells,
      ∑ r,
        if (RhoFloor.Track103.recover 2 z fun i => ↑(r i)) ∈ fine then
          value (RhoFloor.Track103.recover 2 z fun i => ↑(r i)) true
        else 0) =
    1
@RhoFloor.Track103.maximizing : ∀ {v : RhoFloor.Track103.MatrixCost} {q T : ℕ},
  1 ≤ T → ∃ B, ∀ t ∈ Finset.Icc 1 T, RhoFloor.Track103.worst v q T ≤ v q B t / (↑t * ↑q)
@RhoFloor.Track103.common_batch : ∀ {v : RhoFloor.Track103.MatrixCost} {q T : ℕ},
  1 ≤ T →
    ∀ (B : Fin q → Fin q → Bool),
      (∀ t ∈ Finset.Icc 1 T, v q B T / (↑T * ↑q) ≤ 2 * (v q B t / (↑t * ↑q))) →
        v q B T / (↑T * ↑q) ≤ 2 * RhoFloor.Track103.worst v q T
@RhoFloor.Track103.search_nonempty : ∀ {q : ℕ}, 16 ≤ q → (RhoFloor.Track103.searchBox q).Nonempty
@RhoFloor.Track103.sufficient_threshold : ∀ {v : RhoFloor.Track103.MatrixCost} {q : ℕ},
  16 ≤ q →
    ∀ (R : ℕ → ℕ → ℕ),
      (∀ k ∈ Finset.Icc 1 (RhoFloor.Track103.aspectLimit q),
          ∀ b ∈ Finset.Icc 2 q,
            ∀ (B : Fin q → Fin q → Bool),
              v q B (q ^ k) / (↑(q ^ k) * ↑q) ≤
                100 * RhoFloor.Track103.denseBill q b k (RhoFloor.Track103.rankBill R b k)) →
        RhoFloor.Track103.worst v q (q ^ RhoFloor.Track103.aspectLimit q) ≤ RhoFloor.Track103.Psi R q
RhoFloor.Track103.book_floor : ∀ (R : ℕ → ℕ → ℕ) {q : ℕ},
  16 ≤ q → 2 ^ (1 + √(Real.logb 2 ↑q)) ≤ RhoFloor.Track103.Psi R q
RhoFloor.Track103.super_polylog : ∀ (R : ℕ → ℕ → ℕ) (α : ℝ),
  0 < α → ∀ᶠ (q : ℕ) in Filter.atTop, 16 ≤ q ∧ 1 < Real.logb 2 ↑q ^ α ∧ Real.logb 2 ↑q ^ α < RhoFloor.Track103.Psi R q
@RhoFloor.Track103.clog_bound : ∀ {q b : ℕ}, 16 ≤ q → 2 ≤ b → ↑(Nat.clog b q) ≤ 1 + Real.logb 2 ↑q
RhoFloor.Track103.subpower : ∀ (R : ℕ → ℕ → ℕ),
  (∀ (k : ℕ),
      1 ≤ k →
        ∀ (η : ℝ), 0 < η → ∃ b, 2 ≤ b ∧ ↑(RhoFloor.Track103.rankBill R b k) ≤ ↑b ^ (RhoFloor.Track103.shape ↑k + η)) →
    ∀ (ε : ℝ), 0 < ε → ∀ᶠ (q : ℕ) in Filter.atTop, RhoFloor.Track103.Psi R q ≤ ↑q ^ ε
RhoFloor.Track103.direct_sum_size : ∀ (n l : ℕ), 2 * ∑ i ∈ Finset.range l, RhoFloor.Track103.side n i ≤ n
RhoFloor.Track103.tiling_ratio : ∀ (n i : ℕ),
  2 ^ (i + 2) ≤ n → 1 ≤ RhoFloor.Track103.side n i ∧ n ≤ 2 ^ (i + 3) * RhoFloor.Track103.side n i
@RhoFloor.Track103.subsequence_criterion : ∀ {X : ℕ → Type} (mc : (n : ℕ) → X n → ℝ) (u : (n : ℕ) → X n → ℕ → ℝ)
  (v : RhoFloor.Track103.MatrixCost) (f : ℕ → ℝ),
  (∀ᶠ (n : ℕ) in Filter.atTop, 1 ≤ f n) →
    (∀ (C : ℝ) (i : ℕ),
        1 ≤ i →
          ∃ K,
            0 < K ∧
              ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (x : X n), mc n x ≤ C → u n x i ≤ K * RhoFloor.Track103.worst v n (n ^ i)) →
      (∀ (i : ℕ),
          1 ≤ i →
            ∃ D,
              0 < D ∧
                ∀ᶠ (n : ℕ) in Filter.atTop,
                  RhoFloor.Track103.worst v n (n ^ i) ≤
                    D * RhoFloor.Track103.worst v (RhoFloor.Track103.side n i) (n ^ i)) →
        (∃ x C,
            (∀ᶠ (n : ℕ) in Filter.atTop, mc n (x n) ≤ C) ∧
              ∀ (i : ℕ),
                1 ≤ i →
                  ∃ L,
                    0 < L ∧
                      ∀ᶠ (n : ℕ) in Filter.atTop,
                        1 ≤ RhoFloor.Track103.side n i →
                          RhoFloor.Track103.worst v (RhoFloor.Track103.side n i) (n ^ i) ≤ L * u n (x n) i) →
          (∃ y, RhoFloor.Track103.all_windows u f y) →
            ((∀ (x : (n : ℕ) → X n),
                RhoFloor.Track103.all_windows u f x → Filter.Tendsto (fun n => mc n (x n)) Filter.atTop Filter.atTop) ↔
              ¬RhoFloor.Track103.obstructionSet v f)
@RhoFloor.Track103.triangular_feedback : ∀ {m : ℕ} (gate : Fin m → (Fin m → Bool) → Bool),
  (∀ (i : Fin m) (x y : Fin m → Bool), (∀ j < i, x j = y j) → gate i x = gate i y) → ∃! x, ∀ (i : Fin m), x i = gate i x
@RhoFloor.Track103.constant_matrix_model : ∀ {q T : ℕ},
  16 ≤ q → 1 ≤ T → RhoFloor.Track103.worst (fun n x t => 2 * (↑t * ↑n)) q T = 2
```
