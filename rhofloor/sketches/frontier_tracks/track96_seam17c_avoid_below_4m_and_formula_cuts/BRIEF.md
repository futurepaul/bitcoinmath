# Track 96 · Affine signing, formula cuts and the clean matrix chart

Stage 2 for Seam 17C. The frozen argument and executable examples are in
[the report](../../blueprints/seam_17c_avoid_chasm/SEAM_REPORT.md) and
[the probe](../../blueprints/seam_17c_avoid_chasm/probe_seam17c.py).
The development starts from commit `b025296ec0a1fe9bc452ff04de3998bbd1e2c366`.

## Result and scope

For a signed two-tail AND XOR pin, including constants and repeated wires, the
signing pass uses the coefficient **951301/256909**. Its mixed corollary uses
**1208210/256909**. These are sufficient output counts per input. The ratio
**18/5** is a lower bound on the scalar charging method with both leverage
prices. It does not give a complexity lower bound for avoidance.

For supplied formulas the parameter is public **occurrences**. Fixing the
private data determines a common setting of every shared table. The two
restriction arguments give missing words on a subcube. They require no
enumeration of descriptions.

The mixed matching example accepts arbitrary target signs in the real
wire system through degree three. Binary elimination and projections are
separate operations. The clean rank construction has a permutation decoder
and ratio two. A single entry error already breaks coverage for that decoder.

| Topic | Entry points in the kernel record below |
|---|---|
| Affine minimum and two signs | `update_pos`, `positive_det`, `inverse_block`, `update_inverse`, `inverse_matrix`, `minimum_change`, `gain`, `choose_sign` |
| Rational parameters and terminal certificate | `prices`, `threshold`, `sweep_law`, `certificate`, `signed_avoid`, `mixed_avoid`, `affine_dependency`, `four_sos`, `scalar_floor` |
| Formulas | `parity_necessary`, `parity_path`, `weighted_centroid`, `centroid_hole`, `logarithmic_cut`, `addressed`, `four_local_mc` |
| Matchings | `independent`, `pivot_kernel`, `effective_matching`, `all_targets`, `product_vanishing`, `xor_vanishing`, `signed_parity`, `signed_marginal`, `rectangle_lift`, `independent_projection`, `pivot_surjective`, `signed_gram`, `affine_fibers` |
| Linear checks | `tree_rank`, `effective_edges`, `elimination`, `triangle_sum`, `finite_counts`, `triangular_quotient` |
| Matrix decoder | `chart_perm`, `low_rank_chart`, `chart_count`, `decoder`, `error_escape` |

## Conventions

* The library namespace is `RhoFloor.Track96`. The
  [capstone](../../../RhoFloor/Frontier/Track96.lean) conjoins all public
  component types in module and source order. Use the targeted build in
  [the verification log](TRACK96_LEAN_STATUS.md).
* `Bit` is the field of two elements. `Bool` carries gates and sign choices.
  Matrix and affine calculations in the pass are rational. The proof of
  the scalar limit and the real sum-of-squares expansion use real arithmetic.
* `Avoid G` means there is one word unequal to every value of G. The strict
  contradiction needs at least one output. At zero inputs and zero outputs
  the unique empty output is attained.
* Theorems are finite statements. The [proof guide](PROOF_DRAFT.md) explains
  the size estimates, the relationship between local statements, and which
  implementation and running-time arguments are outside the kernel.
  The [verifier](verify_track96.py) independently checks the rectangle,
  price minima, small marginal laws, chart and finite budgets.
* The [audit](Audit.lean) compares the full component type strings with the
  following record. It separately checks that the proofs are direct constants,
  discovers the public theorem inventory, and follows definition dependencies.
  The block is produced by the Lean expression printer at width 120 with the
  same imports and options as the audit.

## Public kernel signatures


### Verbatim stdout

```text
@RhoFloor.Track96.coordinate_injective : ∀ {I : Type} [DecidableEq I] [inst : AddCommGroup I] {k : ℕ}
  (e : I ≃ ↥(RhoFloor.Track96.labels k)),
  Function.Injective (RhoFloor.Track96.coordinate e) ∧
    ∀ (w : RhoFloor.Track96.Wire I), RhoFloor.Track96.coordinate e w ≠ 0
@RhoFloor.Track96.effective_matching : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  [inst_2 : AddCommGroup I] {k : ℕ} (e : I ≃ ↥(RhoFloor.Track96.labels k)),
  (Finset.image (RhoFloor.Track96.coordinate e) Finset.univ).card = Fintype.card I ^ 2 + 2 * Fintype.card I
@RhoFloor.Track96.all_targets : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} (e : I ≃ ↥(RhoFloor.Track96.labels k)) (σ : RhoFloor.Track96.Pin I → ℝ) (τ : RhoFloor.Track96.Signs I),
  (∀ (p : RhoFloor.Track96.Pin I), σ p ^ 2 = 1) →
    (∀ (s : Finset (RhoFloor.Track96.Pin I)), τ s ^ 2 = 1) →
      have Y := RhoFloor.Track96.normalize σ τ;
      have M := RhoFloor.Track96.moment (RhoFloor.Track96.codes e) Y;
      (∀ (a b c : RhoFloor.Track96.Pin I),
          RhoFloor.Track96.Line (RhoFloor.Track96.codes e) a b c →
            ∀ (w : RhoFloor.Track96.Wire I),
              M (Sum.inr a) (Sum.inr b) w = Y {a, b, c} * RhoFloor.Track96.pair (Sum.inr c) w) ∧
        (∀ (p : RhoFloor.Track96.Pin I) (u v w : RhoFloor.Track96.Wire I),
            RhoFloor.Track96.onGate p u → RhoFloor.Track96.onGate p v → M u v w = RhoFloor.Track96.base u v w) ∧
          (∀ (u v w : RhoFloor.Track96.Wire I) (x y z : ℝ),
              x ^ 2 = 1 → y ^ 2 = 1 → z ^ 2 = 1 → 0 ≤ RhoFloor.Track96.fourier u v w x y z (M u v w) / 8) ∧
            (∀ (u v w : RhoFloor.Track96.Wire I), M u v w = M v w u ∧ M u v w = M v u w) ∧
              (∀ (u w : RhoFloor.Track96.Wire I), M u u w = RhoFloor.Track96.mean w) ∧
                ∀ (c : ℝ) (a b : I → ℝ) (v : RhoFloor.Track96.Pin I → ℝ),
                  c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ v ≠ 0 →
                    0 < RhoFloor.Track96.avg fun x => RhoFloor.Track96.affineWire c a b v x ^ 2
RhoFloor.Track96.balanced_residue : ∀ (ℓ k : ℕ) (j : Fin (k + 2)),
  ℓ / (k + 2) ≤ {i | RhoFloor.Track96.residue ℓ k i = j}.card
@RhoFloor.Track96.four_local_mc : ∀ {ℓ k : ℕ},
  k ≤ 2 →
    ∀ (M : Finset (Finset (Fin ℓ))),
      (∀ m ∈ M, m.card ≤ k + 1) →
        k + 2 ≤ 4 ∧
          ∃ T,
            (∀ (j : Fin (k + 2)), ∀ m ∈ T j, ∀ i ∈ m, RhoFloor.Track96.residue ℓ k i ≠ j) ∧
              (∀ (f : Finset (Fin ℓ) → RhoFloor.Track96.Bit), ∑ j, ∑ m ∈ T j, f m = ∑ m ∈ M, f m) ∧
                ∑ j, 2 ^ {i | RhoFloor.Track96.residue ℓ k i ≠ j}.card ≤ (k + 2) * 2 ^ (ℓ - ℓ / (k + 2))
@RhoFloor.Track96.reverse_degree : ∀ {I : Type} [inst : DecidableEq I] (k : ℕ) (P : ℕ → Finset I),
  (P 0).card ≤ 1 →
    (∀ i < k, P (i + 1) ⊆ P i ∨ ∃ j ∈ P i, ∃ s, s.card ≤ 2 ∧ P (i + 1) ⊆ (P i).erase j ∪ s) → (P k).card ≤ k + 1
@RhoFloor.Track96.heavy_descent : ∀ {I D : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F →
    ∀ (b : ℕ), 1 ≤ b → RhoFloor.Track96.Reads w F ∧ (b < ∑ i, w i → RhoFloor.Track96.SplitAt b w F)
@RhoFloor.Track96.weighted_centroid : ∀ {I D : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F →
    1 < ∑ i, w i →
      have b := (∑ i, w i) / 2;
      ∃ u v e U V q slope g,
        w = u + v + e ∧
          ∑ i, u i ≤ b ∧
            ∑ i, v i ≤ b ∧
              ∑ i, e i ≤ b ∧
                RhoFloor.Track96.Reads u U ∧
                  RhoFloor.Track96.Reads v V ∧
                    RhoFloor.Track96.Reads e q ∧
                      RhoFloor.Track96.Reads e slope ∧
                        ∀ (d : D) (x : I → Bool), F d x = (q d x ^^ slope d x && g (U d x) (V d x))
@RhoFloor.Track96.table_size : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (w : I → ℕ),
  Fintype.card (↥(RhoFloor.Track96.supportOf w) → Bool) ≤ 2 ^ ∑ i, w i
@RhoFloor.Track96.tabulate : ∀ {I D : Type} [inst : Fintype I] [DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Reads w F → ∀ (d : D), ∃ T, ∀ (x : I → Bool), F d x = T fun i => x ↑i
RhoFloor.Track96.four_tables : ∀ (p u v e : ℕ),
  u ≤ p / 2 → v ≤ p / 2 → e ≤ p / 2 → 2 ^ u + 2 ^ v + 2 * 2 ^ e ≤ 4 * 2 ^ (p / 2)
@RhoFloor.Track96.rotate_row : ∀ {n : ℕ} (y : RhoFloor.Track96.Row n) (i j : Fin n) (hi : y i = 1),
  (RhoFloor.Track96.rotate y i j hi) y = Pi.single j 1
@RhoFloor.Track96.rotate_fixed : ∀ {n : ℕ} (y x : RhoFloor.Track96.Row n) (i j : Fin n) (hi : y i = 1),
  x i = 0 → x j = 0 → (RhoFloor.Track96.rotate y i j hi) x = x
@RhoFloor.Track96.chart_succ : ∀ {m n : ℕ} (s : RhoFloor.Track96.Frame n) (x : Fin (m + 1) → RhoFloor.Track96.Row n),
  RhoFloor.Track96.chart (m + 1) s x =
    Fin.cons (s.2 (x 0)) (RhoFloor.Track96.chart m (RhoFloor.Track96.advance s (s.2 (x 0))) fun i => x i.succ)
@RhoFloor.Track96.chart_perm : ∀ {m n : ℕ} (s : RhoFloor.Track96.Frame n),
  Function.Bijective (RhoFloor.Track96.chart m s)
@RhoFloor.Track96.no_tail : ∀ {n r : ℕ} {y : RhoFloor.Track96.Row n},
  ¬(RhoFloor.Track96.pivots r y).Nonempty → RhoFloor.Track96.narrow r y
@RhoFloor.Track96.chart_bound : ∀ {m n d : ℕ} (s : RhoFloor.Track96.Frame n)
  (P W : Submodule RhoFloor.Track96.Bit (RhoFloor.Track96.Row n)),
  P ≤ W →
    Module.finrank RhoFloor.Track96.Bit ↥W ≤ d →
      s.1 ≤ Module.finrank RhoFloor.Track96.Bit ↥P →
        (∀ z ∈ P, RhoFloor.Track96.narrow s.1 (s.2 z)) →
          ∀ (x : Fin m → RhoFloor.Track96.Row n),
            (∀ (i : Fin m), x i ∈ W) → RhoFloor.Track96.weight d (RhoFloor.Track96.chart m s x) + s.1 ≤ d
@RhoFloor.Track96.low_rank_chart : ∀ {n d : ℕ} (x : Fin n → RhoFloor.Track96.Row n),
  Module.finrank RhoFloor.Track96.Bit ↥(Submodule.span RhoFloor.Track96.Bit (Set.range x)) ≤ d →
    RhoFloor.Track96.weight d (RhoFloor.Track96.chart n (RhoFloor.Track96.standard n) x) ≤ d
RhoFloor.Track96.threshold : ∀ (m N : ℕ),
  (951301 * m ≤ 256909 * N ↔ ⌈951301 * ↑m / 256909⌉₊ ≤ N) ∧
    (1208210 * m ≤ 256909 * N ↔ m + ⌈951301 * ↑m / 256909⌉₊ ≤ N) ∧ 951301 / 256909 < 4
@RhoFloor.Track96.genuine_sos : ∀ {I : Type} [inst : Fintype I] (F : RhoFloor.Track96.Form I)
  (z : RhoFloor.Track73.Vec I), RhoFloor.Track96.realQ F (⇑(Rat.castHom ℝ) ∘ z) = ↑(RhoFloor.Track96.valQ F z)
@RhoFloor.Track96.linear_cut : ∀ {I D : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F →
    1 < ∑ i, w i →
      ∀ (η : ℚ), 24 ≤ η * ↑(Fintype.card I) → ∑ i, ↑(w i) ≤ (2 - η) * ↑(Fintype.card I) → RhoFloor.Track73.Avoid F
RhoFloor.Track96.triangle_sum : ∀ (n d : ℕ),
  d ≤ n → 2 * (n * ∑ i ∈ Finset.range n, min (i + 1) d) + n * d * (d - 1) = 2 * d * n ^ 2
RhoFloor.Track96.fast_margins : RhoFloor.Track96.margins (804 / 1000) 1 1 (17 / 100) (17 / 100) 58165 108334 ∧
  RhoFloor.Track96.margins (804 / 1000) (735 / 1000) 1 (3968889291929 / 10550189706000) (2573896629929 / 10550189706000)
    10485 87
RhoFloor.Track96.slow_margins : RhoFloor.Track96.margins (68 / 100) 1 (265 / 1000) (24 / 100) (17 / 100) 16348 296837 ∧
  RhoFloor.Track96.margins (545 / 1000) 1 (265 / 1000) (11042598688493 / 34059267060000) (24 / 100) 24 4478
@RhoFloor.Track96.rank_checks : ∀ {a r : ℕ}
  (H : RhoFloor.Track96.Row a →ₗ[RhoFloor.Track96.Bit] RhoFloor.Track96.Row r),
  Module.finrank RhoFloor.Track96.Bit ↥(RhoFloor.Track96.checks H).range = r ∧
    Module.finrank RhoFloor.Track96.Bit ↥(RhoFloor.Track96.checks H).ker = a
RhoFloor.Track96.elimination : ∀ (n d B h C T : ℕ),
  n ^ 2 ≤ T →
    ∀ (H : RhoFloor.Track96.Row (2 * n * d + B + h + T) →ₗ[RhoFloor.Track96.Bit] RhoFloor.Track96.Row (T - n ^ 2 + C)),
      have P := 2 * T - n ^ 2;
      have m := 2 * n * d + B + h + C + P;
      Module.finrank RhoFloor.Track96.Bit ↥(RhoFloor.Track96.checks H).range = T - n ^ 2 + C ∧
        Module.finrank RhoFloor.Track96.Bit ↥(RhoFloor.Track96.checks H).ker = 2 * n * d + B + h + T ∧
          m = 2 * n * d + B + h + T + (T - n ^ 2 + C) ∧ m + n ^ 2 = T + n ^ 2 + (T - n ^ 2 + C) + 2 * n * d + B + h
@RhoFloor.Track96.effective_count : ∀ {I : Type} [inst : DecidableEq I] (units pads extra : Finset I),
  Disjoint units pads →
    Disjoint (units ∪ pads) extra →
      ∀ (n d B h P Z : ℕ),
        units.card = 2 * n * d + B + h →
          pads.card = P → extra.card = Z → (units ∪ pads ∪ extra).card = 2 * n * d + B + h + P + Z
RhoFloor.Track96.finite_counts : have n := 4096;
have d := 1024;
have T := d * n ^ 2 - n * d * (d - 1) / 2;
have P := 2 * T - n ^ 2;
have C := n * 64 * 63;
have base := 2 * n * d + 2 * (n * 64);
base + C + P = 30077616128 ∧
  T + n ^ 2 = 15051259904 ∧ T - n ^ 2 + C = 15034220544 ∧ base + T = 15043395584 ∧ base + P + n * 63 = 30061359104
@RhoFloor.Track96.product_rank : ∀ {n d : ℕ} (y : RhoFloor.Track96.Square n),
  Module.finrank RhoFloor.Track96.Bit ↥(Submodule.span RhoFloor.Track96.Bit (Set.range y)) ≤ d ↔
    ∃ k ≤ d, ∃ A B, RhoFloor.Track96.productRows A B = y
@RhoFloor.Track96.quotient_image : ∀ {n d a : ℕ} {J : Type}
  (H : RhoFloor.Track96.Row a →ₗ[RhoFloor.Track96.Bit] RhoFloor.Track96.Square n) (δ : RhoFloor.Track96.Square n)
  (P : J → RhoFloor.Track96.Square n →ₗ[RhoFloor.Track96.Bit] RhoFloor.Track96.Square n)
  (y : RhoFloor.Track96.Square n),
  (∃ k ≤ d, ∃ A B j x, y = RhoFloor.Track96.productRows A B + (P j) (δ + H x)) ↔
    ∃ z,
      Module.finrank RhoFloor.Track96.Bit ↥(Submodule.span RhoFloor.Track96.Bit (Set.range z)) ≤ d ∧
        ∃ j, ∃ w ∈ (P j ∘ₗ H).range, y = z + ((P j) δ + w)
@RhoFloor.Track96.spike_weight : ∀ {n d m r k : ℕ} (s : RhoFloor.Track96.Frame n),
  s.1 = r →
    k ≤ m →
      d + r + k ≤ n →
        (∀ (j : Fin n), d + r ≤ ↑j → s.2 (Pi.single j 1) = Pi.single j 1) →
          RhoFloor.Track96.weight d (RhoFloor.Track96.chart m s (RhoFloor.Track96.spikes m n d r k)) = k
RhoFloor.Track96.clean_spikes : ∀ (n d : ℕ),
  Module.finrank RhoFloor.Track96.Bit
      ↥(Submodule.span RhoFloor.Track96.Bit (Set.range (RhoFloor.Track96.spikes n n d 0 d))) ≤
    d
@RhoFloor.Track96.error_escape : ∀ {n d : ℕ},
  n = 4 * d →
    4 ≤ d →
      have x := RhoFloor.Track96.spikes n n d 0 d;
      have y := RhoFloor.Track96.spikes n n d 0 (d + 1);
      (∀ (i j : Fin n), x i j ≠ y i j ↔ ↑i = d ∧ ↑j = 2 * d) ∧
        ∃ D,
          (∀ (z : Fin n → RhoFloor.Track96.Row n),
              Module.finrank RhoFloor.Track96.Bit ↥(Submodule.span RhoFloor.Track96.Bit (Set.range z)) ≤ d →
                ∃ w, D (RhoFloor.Track96.padWord n d w) = z) ∧
            (∃ w, D (RhoFloor.Track96.padWord n d w) = x) ∧
              ∀ (w : Fin n → RhoFloor.Track96.Row (2 * d)), D (RhoFloor.Track96.padWord n d w) ≠ y
RhoFloor.Track96.xor_kernel : ∀ (p : Fin 8 → ℝ) (s : ℝ),
  s ^ 2 = 1 →
    (∀ (x y : ℝ), x ^ 2 = 1 → y ^ 2 = 1 → RhoFloor.Track96.cube p x y (s * x * y) = 0) →
      ∀ (o x y z : ℝ), RhoFloor.Track96.tests p o x y z (s * z) (s * x) (s * y) (s * o) = 0
@RhoFloor.Track96.xor_vanishing : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit} {a b c : RhoFloor.Track96.Pin I},
  Function.Injective L →
    ∀ (τ : RhoFloor.Track96.Signs I),
      (∀ (s : Finset (RhoFloor.Track96.Pin I)), τ s ^ 2 = 1) →
        RhoFloor.Track96.Line L a b c →
          ∀ (p : Fin 8 → ℝ),
            (∀ (x y : ℝ), x ^ 2 = 1 → y ^ 2 = 1 → RhoFloor.Track96.cube p x y (τ {a, b, c} * x * y) = 0) →
              ∀ (w : RhoFloor.Track96.Wire I),
                have A := Sum.inr a;
                have B := Sum.inr b;
                have C := Sum.inr c;
                have M := RhoFloor.Track96.moment L τ;
                RhoFloor.Track96.tests p 1 (RhoFloor.Track96.mean A) (RhoFloor.Track96.mean B) (RhoFloor.Track96.mean C)
                      (RhoFloor.Track96.pair A B) (RhoFloor.Track96.pair B C) (RhoFloor.Track96.pair C A) (M A B C) =
                    0 ∧
                  (p 7 = 0 →
                    RhoFloor.Track96.tests p (RhoFloor.Track96.mean w) (RhoFloor.Track96.pair A w)
                        (RhoFloor.Track96.pair B w) (RhoFloor.Track96.pair C w) (M A B w) (M B C w) (M C A w) 0 =
                      0)
@RhoFloor.Track96.product_vanishing : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} (L : I → Fin k → RhoFloor.Track96.Bit) (τ : RhoFloor.Track96.Signs I) (a : RhoFloor.Track96.Pin I)
  (p : Fin 8 → ℝ),
  (∀ (x y : ℝ), x ^ 2 = 1 → y ^ 2 = 1 → RhoFloor.Track96.cube p x y ((1 + x + y - x * y) / 2) = 0) →
    ∀ (w : RhoFloor.Track96.Wire I),
      have A := Sum.inl (Sum.inl a.1);
      have B := Sum.inl (Sum.inr a.2);
      have C := Sum.inr a;
      have M := RhoFloor.Track96.moment L τ;
      RhoFloor.Track96.tests p 1 (RhoFloor.Track96.mean A) (RhoFloor.Track96.mean B) (RhoFloor.Track96.mean C)
            (RhoFloor.Track96.pair A B) (RhoFloor.Track96.pair B C) (RhoFloor.Track96.pair C A) (M A B C) =
          0 ∧
        (p 7 = 0 →
          RhoFloor.Track96.tests p (RhoFloor.Track96.mean w) (RhoFloor.Track96.pair A w) (RhoFloor.Track96.pair B w)
              (RhoFloor.Track96.pair C w) (M A B w) (M B C w) (M C A w) 0 =
            0)
@RhoFloor.Track96.fourier_mass : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  (u v w : RhoFloor.Track96.Wire I) (t x y : ℝ),
  RhoFloor.Track96.fourier u v w x y 1 t / 8 + RhoFloor.Track96.fourier u v w x y (-1) t / 8 =
    (1 + x * RhoFloor.Track96.mean u + y * RhoFloor.Track96.mean v + x * y * RhoFloor.Track96.pair u v) / 4
@RhoFloor.Track96.pin_extreme : ∀ {p u L h : ℝ},
  RhoFloor.Track96.ScalarBudget p u L h → ∀ {q : ℝ}, 0 < q → h + 1 + p * (2 + u) ^ 2 ≤ L * q + 1 / q
@RhoFloor.Track96.tail_extreme : ∀ {p u L h : ℝ},
  RhoFloor.Track96.ScalarBudget p u L h → 0 < p → ∀ {q : ℝ}, 0 < q → h + 1 + p * (1 + (u - 1) ^ 2) ≤ L * q + p / q
@RhoFloor.Track96.weighted_floor : ∀ {p u L h : ℝ},
  RhoFloor.Track96.ScalarBudget p u L h → 0 < p → 0 < L → h ≤ 2 * √L * (1 + 2 * √p) / 3 - 1 - 8 * p / 3
@RhoFloor.Track96.scalar_floor : ∀ {p u L h : ℝ},
  RhoFloor.Track96.ScalarBudget p u L h →
    0 < p →
      0 < L → 0 < h → 18 / 5 ≤ 9 * (1 + 8 * p / 3) / (1 + 2 * √p) ^ 2 ∧ 9 * (1 + 8 * p / 3) / (1 + 2 * √p) ^ 2 ≤ L / h
@RhoFloor.Track96.old_law : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (u v w : RhoFloor.Track96.Wire I)
  (x y z : ℝ),
  x ^ 2 = 1 → y ^ 2 = 1 → z ^ 2 = 1 → 0 ≤ RhoFloor.Track96.fourier u v w x y z (RhoFloor.Track96.base u v w)
@RhoFloor.Track96.matching_capacity : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit} {a b c : RhoFloor.Track96.Pin I},
  RhoFloor.Track96.Line L a b c →
    ∀ (p : RhoFloor.Track96.Pin I),
      |RhoFloor.Track96.pair (Sum.inr a) (Sum.inr p)| + |RhoFloor.Track96.pair (Sum.inr b) (Sum.inr p)| +
          |RhoFloor.Track96.pair (Sum.inr c) (Sum.inr p)| ≤
        1
@RhoFloor.Track96.triple_law : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit},
  Function.Injective L →
    ∀ (τ : RhoFloor.Track96.Signs I),
      (∀ (s : Finset (RhoFloor.Track96.Pin I)), τ s ^ 2 = 1) →
        ∀ (u v w : RhoFloor.Track96.Wire I) (x y z : ℝ),
          x ^ 2 = 1 →
            y ^ 2 = 1 → z ^ 2 = 1 → 0 ≤ RhoFloor.Track96.fourier u v w x y z (RhoFloor.Track96.moment L τ u v w) / 8
@RhoFloor.Track96.spin_sq : ∀ {I : Type} (w : RhoFloor.Track96.Wire I) (x : RhoFloor.Track96.Sample I),
  RhoFloor.Track96.spin w x ^ 2 = 1
@RhoFloor.Track96.density_pos : ∀ {I : Type} [inst : Fintype I] (x : RhoFloor.Track96.Sample I),
  0 < RhoFloor.Track96.density x
@RhoFloor.Track96.total_mass : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I],
  ∑ x, RhoFloor.Track96.density x = 1
@RhoFloor.Track96.factor : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (i : RhoFloor.Track96.Source I)
  (f : RhoFloor.Track96.Sample I → ℝ),
  (∀ (x : RhoFloor.Track96.Sample I), f (RhoFloor.Track96.toggle i x) = f x) →
    (RhoFloor.Track96.avg fun x => RhoFloor.Track96.bit i x * f x) = RhoFloor.Track96.prob i * RhoFloor.Track96.avg f
@RhoFloor.Track96.bit_avg : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (i : RhoFloor.Track96.Source I),
  RhoFloor.Track96.avg (RhoFloor.Track96.bit i) = RhoFloor.Track96.prob i
@RhoFloor.Track96.pin_fair : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (p : RhoFloor.Track96.Pin I),
  RhoFloor.Track96.mean (Sum.inr p) = 0
@RhoFloor.Track96.fair_factor : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (p : RhoFloor.Track96.Pin I)
  (f : RhoFloor.Track96.Sample I → ℝ),
  (∀ (x : RhoFloor.Track96.Sample I), f (RhoFloor.Track96.toggle (Sum.inl p.1) x) = f x) →
    (∀ (x : RhoFloor.Track96.Sample I), f (RhoFloor.Track96.toggle (Sum.inr p.2) x) = f x) →
      (RhoFloor.Track96.avg fun x => RhoFloor.Track96.spin (Sum.inr p) x * f x) = 0
@RhoFloor.Track96.disjoint_pair : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (p : RhoFloor.Track96.Pin I)
  (w : RhoFloor.Track96.Wire I), RhoFloor.Track96.Far p w → RhoFloor.Track96.pair (Sum.inr p) w = 0
@RhoFloor.Track96.disjoint_triple : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  (p : RhoFloor.Track96.Pin I) (v w : RhoFloor.Track96.Wire I),
  RhoFloor.Track96.Far p v → RhoFloor.Track96.Far p w → RhoFloor.Track96.base (Sum.inr p) v w = 0
@RhoFloor.Track96.pair_flip : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (u v : RhoFloor.Track96.Wire I),
  RhoFloor.Track96.pair u v = RhoFloor.Track96.pair v u
@RhoFloor.Track96.pair_self : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (u : RhoFloor.Track96.Wire I),
  RhoFloor.Track96.pair u u = 1
@RhoFloor.Track96.shared_left : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (p q : RhoFloor.Track96.Pin I),
  p.1 = q.1 → p.2 ≠ q.2 → RhoFloor.Track96.pair (Sum.inr p) (Sum.inr q) = 1 / 2
@RhoFloor.Track96.shared_right : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  (p q : RhoFloor.Track96.Pin I), p.2 = q.2 → p.1 ≠ q.1 → RhoFloor.Track96.pair (Sum.inr p) (Sum.inr q) = 1 / 3
@RhoFloor.Track96.apart_far : ∀ {I : Type} {a b : RhoFloor.Track96.Pin I} {w : RhoFloor.Track96.Wire I},
  RhoFloor.Track96.Apart a b → RhoFloor.Track96.onGate a w → RhoFloor.Track96.Far b w
@RhoFloor.Track96.product_multiple : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} (L : I → Fin k → RhoFloor.Track96.Bit) (τ : RhoFloor.Track96.Signs I) (p : RhoFloor.Track96.Pin I)
  (u v w : RhoFloor.Track96.Wire I),
  RhoFloor.Track96.onGate p u →
    RhoFloor.Track96.onGate p v → RhoFloor.Track96.moment L τ u v w = RhoFloor.Track96.base u v w
@RhoFloor.Track96.boolean_multiple : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} (L : I → Fin k → RhoFloor.Track96.Bit) (τ : RhoFloor.Track96.Signs I) (u w : RhoFloor.Track96.Wire I),
  RhoFloor.Track96.moment L τ u u w = RhoFloor.Track96.mean w
@RhoFloor.Track96.xor_equations : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit},
  Function.Injective L →
    ∀ (τ : RhoFloor.Track96.Signs I) {a b c : RhoFloor.Track96.Pin I},
      RhoFloor.Track96.Line L a b c →
        ∀ (w : RhoFloor.Track96.Wire I),
          RhoFloor.Track96.pair (Sum.inr a) (Sum.inr b) = τ {a, b, c} * RhoFloor.Track96.mean (Sum.inr c) ∧
            RhoFloor.Track96.moment L τ (Sum.inr a) (Sum.inr b) w = τ {a, b, c} * RhoFloor.Track96.pair (Sum.inr c) w ∧
              RhoFloor.Track96.moment L τ (Sum.inr a) (Sum.inr b) (Sum.inr c) = τ {a, b, c}
@RhoFloor.Track96.positive_gram : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (c : ℝ) (a b : I → ℝ)
  (v : RhoFloor.Track96.Pin I → ℝ),
  c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ v ≠ 0 → 0 < RhoFloor.Track96.avg fun x => RhoFloor.Track96.affineWire c a b v x ^ 2
@RhoFloor.Track96.match_labels : ∀ {I : Type} [inst : Fintype I] {k : ℕ},
  Fintype.card I = 2 ^ k - 1 → Nonempty (I ≃ ↥(RhoFloor.Track96.labels k))
@RhoFloor.Track96.code_injective : ∀ {I : Type} {k : ℕ} (e : I ≃ ↥(RhoFloor.Track96.labels k)),
  Function.Injective (RhoFloor.Track96.codes e)
@RhoFloor.Track96.make_line : ∀ {I : Type} [inst : AddCommGroup I] {k : ℕ} (t : I)
  (L : I → Fin k → RhoFloor.Track96.Bit) (i j l : I),
  i ≠ j →
    j ≠ l →
      l ≠ i →
        L i + L j + L l = 0 →
          RhoFloor.Track96.Line L (RhoFloor.Track96.leaf t i) (RhoFloor.Track96.leaf t j) (RhoFloor.Track96.leaf t l)
@RhoFloor.Track96.independent_line : ∀ {I : Type} [inst : AddCommGroup I] {k : ℕ} (e : I ≃ ↥(RhoFloor.Track96.labels k))
  (t i : I) (hi : 1 < (↑(e i)).card),
  ∃ j l,
    RhoFloor.Track96.Line (RhoFloor.Track96.codes e) (RhoFloor.Track96.leaf t i) (RhoFloor.Track96.leaf t j)
        (RhoFloor.Track96.leaf t l) ∧
      ↑(e j) = (↑(e i)).erase ((↑(e i)).min' ⋯) ∧ (↑(e l)).card = 1
RhoFloor.Track96.line_capacity : ∀ (k : ℕ),
  have P := Finset.univ.erase 0;
  have T := Finset.image (fun p => {p.1, p.2, p.1 + p.2}) P.offDiag;
  P.card = 2 ^ k - 1 ∧ P.card * (P.card - 1) ≤ 6 * T.card ∧ ∀ t ∈ T, t.card = 3 ∧ t ⊆ P ∧ ∑ v ∈ t, v = 0
RhoFloor.Track96.rectangle_hole : RhoFloor.Track73.Avoid RhoFloor.Track96.rectangle
@RhoFloor.Track96.project_rectangle : ∀ {X J : Type} (G : X → J → Bool) (read : (J → Bool) → Fin 5 × Fin 4 → Bool)
  (set : (Fin 5 × Fin 4 → Bool) → J → Bool),
  (∀ (y : Fin 5 × Fin 4 → Bool), read (set y) = y) →
    (∀ (x : X) (y : Fin 5 × Fin 4 → Bool), G x = set y → ∃ w, read (G x) = RhoFloor.Track96.rectangle w) →
      RhoFloor.Track73.Avoid G
@RhoFloor.Track96.step_eval : ∀ {ι : Type} [inst : Fintype ι] (F : RhoFloor.Track96.Form ι)
  (u v z : RhoFloor.Track73.Vec ι) (p t a b c : ℚ),
  have x := u ⬝ᵥ z + p;
  have y := v ⬝ᵥ z + t;
  RhoFloor.Track96.valQ (RhoFloor.Track96.stepQ F u v p t a b c) z =
    RhoFloor.Track96.valQ F z + a * x ^ 2 + b * y ^ 2 - 2 * c * x * y
@RhoFloor.Track96.square_completion : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {F : RhoFloor.Track96.Form ι},
  Matrix.PosDef F.1 →
    ∀ (z : RhoFloor.Track73.Vec ι),
      RhoFloor.Track96.valQ F z - RhoFloor.Track96.minimumQ F =
        (z - RhoFloor.Track96.center F) ⬝ᵥ Matrix.mulVec F.1 (z - RhoFloor.Track96.center F)
@RhoFloor.Track96.attained : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {F : RhoFloor.Track96.Form ι},
  Matrix.PosDef F.1 →
    RhoFloor.Track96.valQ F (RhoFloor.Track96.center F) = RhoFloor.Track96.minimumQ F ∧
      ∀ (z : RhoFloor.Track73.Vec ι), RhoFloor.Track96.minimumQ F ≤ RhoFloor.Track96.valQ F z
@RhoFloor.Track96.minimum_change : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  {F : RhoFloor.Track96.Form ι} {u v : RhoFloor.Track73.Vec ι} {a b c : ℚ},
  Matrix.PosDef F.1 →
    ∀ (p t : ℚ),
      Matrix.PosDef (RhoFloor.Track96.updateForm F.1 u v a b c) →
        have g := u ⬝ᵥ F.1⁻¹.mulVec u;
        have f := v ⬝ᵥ F.1⁻¹.mulVec v;
        have j := u ⬝ᵥ F.1⁻¹.mulVec v;
        have x := u ⬝ᵥ RhoFloor.Track96.center F + p;
        have y := v ⬝ᵥ RhoFloor.Track96.center F + t;
        RhoFloor.Track96.denom g j f a b c *
            (RhoFloor.Track96.minimumQ (RhoFloor.Track96.stepQ F u v p t a b c) - RhoFloor.Track96.minimumQ F) =
          (a - (c ^ 2 - a * b) * f) * x ^ 2 + (b - (c ^ 2 - a * b) * g) * y ^ 2 + 2 * ((c ^ 2 - a * b) * j - c) * x * y
@RhoFloor.Track96.gain : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {F : RhoFloor.Track96.Form ι}
  {D : RhoFloor.Track73.Mat ι} {u v : RhoFloor.Track73.Vec ι} {a b c : ℚ},
  Matrix.PosDef F.1 →
    Matrix.PosSemidef D →
      ∀ (p t : ℚ),
        Matrix.PosDef (RhoFloor.Track96.updateForm F.1 u v a b c) →
          have g := u ⬝ᵥ F.1⁻¹.mulVec u;
          have f := v ⬝ᵥ F.1⁻¹.mulVec v;
          have j := u ⬝ᵥ F.1⁻¹.mulVec v;
          have δ := c ^ 2 - a * b;
          RhoFloor.Track96.denom g j f a b c *
              (RhoFloor.Track96.potential D F - RhoFloor.Track96.potential D (RhoFloor.Track96.stepQ F u v p t a b c)) =
            (a - δ * f) * RhoFloor.Track96.bracket D F u u p p + (b - δ * g) * RhoFloor.Track96.bracket D F v v t t +
              2 * (δ * j - c) * RhoFloor.Track96.bracket D F u v p t
@RhoFloor.Track96.choose_sign : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {F : RhoFloor.Track96.Form ι}
  {D : RhoFloor.Track73.Mat ι} {u v : RhoFloor.Track73.Vec ι} {a b : ℚ},
  Matrix.PosDef F.1 →
    Matrix.PosSemidef D →
      ∀ (p t : ℚ) {r : ℚ},
        0 < b →
          0 < r →
            0 ≤ a →
              (r ^ 2 - a * b) * u ⬝ᵥ F.1⁻¹.mulVec u ≤ b →
                (r ^ 2 - a * b) * v ⬝ᵥ F.1⁻¹.mulVec v ≤ a →
                  have T := fun i => RhoFloor.Track96.stepQ F u v p t a b (RhoFloor.Track73.sign i * r);
                  (∀ (i : Bool), Matrix.PosDef (T i).1) ∧
                    ∃ i, RhoFloor.Track96.potential D (T i) ≤ RhoFloor.Track96.potential D F
@RhoFloor.Track96.matching : ∀ {I : Type} [inst : AddCommGroup I] (t : I),
  (Function.Bijective fun i => i + t) ∧ ∀ (p : RhoFloor.Track96.Pin I), RhoFloor.Track96.shift p = t ↔ p.2 = p.1 + t
@RhoFloor.Track96.cycle_line : ∀ {I : Type} [inst : AddCommGroup I] {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit}
  {a b c : RhoFloor.Track96.Pin I}, RhoFloor.Track96.Line L a b c → RhoFloor.Track96.Line L b c a
@RhoFloor.Track96.swap_line : ∀ {I : Type} [inst : AddCommGroup I] {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit}
  {a b c : RhoFloor.Track96.Pin I}, RhoFloor.Track96.Line L a b c → RhoFloor.Track96.Line L b a c
@RhoFloor.Track96.unique_third : ∀ {I : Type} [inst : AddCommGroup I] {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit}
  {a b c : RhoFloor.Track96.Pin I},
  Function.Injective L →
    RhoFloor.Track96.Line L a b c → ∀ {d : RhoFloor.Track96.Pin I}, RhoFloor.Track96.Line L a b d → c = d
@RhoFloor.Track96.within_matching : ∀ {I : Type} [inst : AddCommGroup I] [inst_1 : DecidableEq I] [inst_2 : Fintype I]
  {p q : RhoFloor.Track96.Pin I},
  RhoFloor.Track96.shift p = RhoFloor.Track96.shift q →
    RhoFloor.Track96.pair (Sum.inr p) (Sum.inr q) = if p = q then 1 else 0
@RhoFloor.Track96.compatible : ∀ {I : Type} [inst : AddCommGroup I] [inst_1 : DecidableEq I] {k : ℕ}
  {L : I → Fin k → RhoFloor.Track96.Bit} [inst_2 : Fintype I] {τ : RhoFloor.Track96.Signs I}
  {u v w : RhoFloor.Track96.Wire I} {x y : ℝ},
  Function.Injective L → RhoFloor.Track96.Forced L τ u v w x → RhoFloor.Track96.Forced L τ u v w y → x = y
@RhoFloor.Track96.moment_spec : ∀ {I : Type} [inst : AddCommGroup I] [inst_1 : DecidableEq I] {k : ℕ}
  [inst_2 : Fintype I] (L : I → Fin k → RhoFloor.Track96.Bit) (τ : RhoFloor.Track96.Signs I)
  (u v w : RhoFloor.Track96.Wire I),
  RhoFloor.Track96.Forced L τ u v w (RhoFloor.Track96.moment L τ u v w) ∨
    RhoFloor.Track96.moment L τ u v w = RhoFloor.Track96.base u v w ∧ ¬∃ z, RhoFloor.Track96.Forced L τ u v w z
@RhoFloor.Track96.force_value : ∀ {I : Type} [inst : AddCommGroup I] [inst_1 : DecidableEq I] {k : ℕ}
  {L : I → Fin k → RhoFloor.Track96.Bit} [inst_2 : Fintype I] {τ : RhoFloor.Track96.Signs I}
  {u v w : RhoFloor.Track96.Wire I} {x : ℝ},
  Function.Injective L → RhoFloor.Track96.Forced L τ u v w x → RhoFloor.Track96.moment L τ u v w = x
@RhoFloor.Track96.xor_multiple : ∀ {I : Type} [inst : AddCommGroup I] [inst_1 : DecidableEq I] {k : ℕ}
  {L : I → Fin k → RhoFloor.Track96.Bit} {a b c : RhoFloor.Track96.Pin I} [inst_2 : Fintype I],
  Function.Injective L →
    RhoFloor.Track96.Line L a b c →
      ∀ (τ : RhoFloor.Track96.Signs I) (w : RhoFloor.Track96.Wire I),
        RhoFloor.Track96.moment L τ (Sum.inr a) (Sum.inr b) w = τ {a, b, c} * RhoFloor.Track96.pair (Sum.inr c) w
@RhoFloor.Track96.symmetric_moment : ∀ {I : Type} [inst : AddCommGroup I] [inst_1 : DecidableEq I] {k : ℕ}
  {L : I → Fin k → RhoFloor.Track96.Bit} [inst_2 : Fintype I],
  Function.Injective L →
    ∀ (τ : RhoFloor.Track96.Signs I) (u v w : RhoFloor.Track96.Wire I),
      RhoFloor.Track96.moment L τ u v w = RhoFloor.Track96.moment L τ v w u ∧
        RhoFloor.Track96.moment L τ u v w = RhoFloor.Track96.moment L τ v u w
@RhoFloor.Track96.chart_count : ∀ {n d : ℕ}, d ≤ n → (RhoFloor.Track96.good n d).card ≤ 2 ^ (n * d + n + d * (n - d))
@RhoFloor.Track96.chart_budget : ∀ {n d : ℕ},
  n = 4 * d → 4 ≤ d → (RhoFloor.Track96.good n d).card ≤ 2 ^ (2 * n * d) ∧ n * n = 2 * (2 * n * d)
@RhoFloor.Track96.leading_zeros : ∀ {n d : ℕ},
  2 * d ≤ n →
    Function.Injective (RhoFloor.Track96.padWord n d) ∧
      (Finset.image (RhoFloor.Track96.padWord n d) Finset.univ).card = 2 ^ (2 * n * d)
@RhoFloor.Track96.tail_room : ∀ {n d : ℕ}, n = 4 * d → 4 ≤ d → 2 ^ (2 * n * d) < (RhoFloor.Track96.allActive n d).card
@RhoFloor.Track96.decoder : ∀ {n d : ℕ},
  n = 4 * d →
    4 ≤ d →
      ∃ D,
        (∀ (x : Fin n → RhoFloor.Track96.Row n),
            Module.finrank RhoFloor.Track96.Bit ↥(Submodule.span RhoFloor.Track96.Bit (Set.range x)) ≤ d →
              ∃ w, D (RhoFloor.Track96.padWord n d w) = x) ∧
          ∀ (x : Fin n → RhoFloor.Track96.Row n),
            d < RhoFloor.Track96.weight d (RhoFloor.Track96.chart n (RhoFloor.Track96.standard n) x) →
              RhoFloor.Track96.weight d (RhoFloor.Track96.chart n (RhoFloor.Track96.standard n) x) < n →
                ∀ (w : Fin n → RhoFloor.Track96.Row (2 * d)), D (RhoFloor.Track96.padWord n d w) ≠ x
RhoFloor.Track96.exact_ratio : ∀ (L s A P : ℚ), 0 < L → (L + P) / (s + A + P) = (1 + P / L) / ((s + A) / L + P / L)
RhoFloor.Track96.pad_floor : ∀ (k R : ℕ), (k - 3) / 2 ≤ R ↔ k ≤ 4 + 2 * R
@RhoFloor.Track96.parity_necessary : ∀ {I J P : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : Fintype P]
  [DecidableEq I] [DecidableEq P] (A : Option J → Finset I) (B : Option J → Finset P)
  (G : (I → RhoFloor.Track96.Bit) → (P → RhoFloor.Track96.Bit) → Option J → RhoFloor.Track96.Bit),
  (∀ (j : Option J), (A j).card + (B j).card ≤ 4) →
    (∀ (j : Option J) (x y : I → RhoFloor.Track96.Bit) (p q : P → RhoFloor.Track96.Bit),
        (∀ i ∈ A j, x i = y i) → (∀ i ∈ B j, p i = q i) → G x p j = G y q j) →
      (∀ (i : P), ∃ x p q j, (∀ (k : P), k ≠ i → p k = q k) ∧ G x p j ≠ G x q j) →
        (Function.Surjective fun p j => G 0 p (some j)) →
          ∀ (c : RhoFloor.Track96.Bit),
            (∀ (x : I → RhoFloor.Track96.Bit) (p : P → RhoFloor.Track96.Bit), ∑ j, G x p j = ∑ i, x i + c) →
              (Fintype.card I - 3) / 2 ≤ Fintype.card P
RhoFloor.Track96.parity_path : ∀ (R : ℕ) (x y : ℕ → RhoFloor.Track96.Bit),
  ∃ p,
    p 0 = 0 ∧
      p (R + 1) = 0 ∧
        (∀ i < R, RhoFloor.Track96.pathRow x p i = y i) ∧
          ∑ i ∈ Finset.range (R + 1), RhoFloor.Track96.pathRow x p i = ∑ i ∈ Finset.range (R + 1), x i
RhoFloor.Track96.path_slots : ∀ (R : ℕ),
  ∑ i ∈ Finset.range (R + 1), ((4 - if i = 0 then 0 else 1) - if i = R then 0 else 1) = 4 + 2 * R
@RhoFloor.Track96.missed_block : ∀ {I : Type} [Fintype I] {k : ℕ} (color : I → Fin (k + 2)) (m : Finset I),
  m.card ≤ k + 1 → ∃ j, ∀ i ∈ m, color i ≠ j
@RhoFloor.Track96.monomial_tables : ∀ {I : Type} [inst : Fintype I] {k : ℕ} [DecidableEq I] (color : I → Fin (k + 2)),
  (∀ (j : Fin (k + 2)), Fintype.card I / (k + 2) ≤ {i | color i = j}.card) →
    ∀ (M : Finset (Finset I)),
      (∀ m ∈ M, m.card ≤ k + 1) →
        ∃ T,
          (∀ (j : Fin (k + 2)), ∀ m ∈ T j, ∀ i ∈ m, color i ≠ j) ∧
            (∀ (f : Finset I → RhoFloor.Track96.Bit), ∑ j, ∑ m ∈ T j, f m = ∑ m ∈ M, f m) ∧
              ∑ j, 2 ^ {i | color i ≠ j}.card ≤ (k + 2) * 2 ^ (Fintype.card I - Fintype.card I / (k + 2))
@RhoFloor.Track96.local_bound : ∀ {ι : Type} [inst : Fintype ι] (G : RhoFloor.Track96.Gate ι)
  (z : RhoFloor.Track73.Vec ι) (w : Bool × ℚ × ℚ),
  0 ≤ w.2.1 →
    0 ≤ w.2.2 →
      RhoFloor.Track96.Hit G z w.1 →
        RhoFloor.Track96.localCost G z w <
          RhoFloor.Track96.rate * (w.2.1 + RhoFloor.Track96.p₀ * w.2.2) - RhoFloor.Track96.fee + RhoFloor.Track96.eps
@RhoFloor.Track96.cost_identity : ∀ {ι : Type} [inst : Fintype ι] (F : RhoFloor.Track96.Form ι)
  (G : RhoFloor.Track96.Gate ι) (z : RhoFloor.Track73.Vec ι) (g f : ℚ) (i : Bool),
  RhoFloor.Track96.valQ (RhoFloor.Track96.priceStep F G g f i) z + RhoFloor.Track96.valQ (RhoFloor.Track96.baseQ G) z =
    RhoFloor.Track96.valQ F z + RhoFloor.Track96.localCost G z (i, g, f)
@RhoFloor.Track96.drop_step : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] (F : RhoFloor.Track96.Form ι),
  Matrix.PosDef F.1 →
    ∀ (D : RhoFloor.Track73.Mat ι),
      Matrix.PosSemidef D →
        ∀ (A : RhoFloor.Track96.Gate ι),
          have w := RhoFloor.Track96.leverage F A;
          have T := RhoFloor.Track96.priceStep F A w.1 w.2;
          have i := RhoFloor.Track96.pickBit D T;
          Matrix.PosDef (T i).1 ∧
            RhoFloor.Track96.potential D (T i) ≤
              RhoFloor.Track96.potential (RhoFloor.Track96.gateD A + D) F -
                RhoFloor.Track96.rate * (w.1 + RhoFloor.Track96.p₀ * w.2)
@RhoFloor.Track96.start : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {J : Type}
  (G : J → RhoFloor.Track96.Gate ι) (l : List J),
  Matrix.PosDef (RhoFloor.Track96.init G l).1 ∧
    RhoFloor.Track96.potential (List.map (RhoFloor.Track96.gateD ∘ G) l).sum (RhoFloor.Track96.init G l) ≤
      RhoFloor.Track96.rate * ↑(Fintype.card ι)
@RhoFloor.Track96.sweep_law : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {J : Type}
  (G : J → RhoFloor.Track96.Gate ι) [inst_2 : DecidableEq J] (l : List J),
  l.Nodup →
    ∀ (F : RhoFloor.Track96.Form ι),
      Matrix.PosDef F.1 →
        have y := RhoFloor.Track96.sweep G l F;
        Matrix.PosDef y.2.1 ∧
          (∀ j ∈ l, 0 ≤ (y.1 j).2.1 ∧ 0 ≤ (y.1 j).2.2) ∧
            ∑ j ∈ l.toFinset, RhoFloor.Track96.credit (y.1 j) - RhoFloor.Track96.minimumQ y.2 ≤
                RhoFloor.Track96.potential (List.map (RhoFloor.Track96.gateD ∘ G) l).sum F ∧
              ∀ (z : RhoFloor.Track73.Vec ι),
                RhoFloor.Track96.valQ y.2 z =
                  RhoFloor.Track96.valQ F z - RhoFloor.Track96.valQ (List.map (RhoFloor.Track96.baseQ ∘ G) l).sum z +
                    ∑ j ∈ l.toFinset, RhoFloor.Track96.localCost (G j) z (y.1 j)
@RhoFloor.Track96.certificate : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {J : Type}
  (G : J → RhoFloor.Track96.Gate ι) [inst_2 : DecidableEq J] [inst_3 : Fintype J] (l : List J),
  l.Nodup →
    l.toFinset = Finset.univ →
      951301 * Fintype.card ι ≤ 256909 * Fintype.card J →
        have y := RhoFloor.Track96.sweep G l (RhoFloor.Track96.init G l);
        Matrix.PosDef y.2.1 ∧
          (∀ (z : RhoFloor.Track73.Vec ι),
              RhoFloor.Track96.valQ y.2 z =
                RhoFloor.Track96.eps * z ⬝ᵥ z + ∑ j, RhoFloor.Track96.localCost (G j) z (y.1 j)) ∧
            RhoFloor.Track96.eps * ↑(Fintype.card ι) +
                  ∑ j, (RhoFloor.Track96.credit (y.1 j) - RhoFloor.Track96.fee + RhoFloor.Track96.eps) ≤
                RhoFloor.Track96.minimumQ y.2 ∧
              ∀ (j : J) (z : RhoFloor.Track73.Vec ι),
                RhoFloor.Track96.Hit (G j) z (y.1 j).1 →
                  RhoFloor.Track96.localCost (G j) z (y.1 j) <
                    RhoFloor.Track96.credit (y.1 j) - RhoFloor.Track96.fee + RhoFloor.Track96.eps
@RhoFloor.Track96.pure_avoid : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {J : Type}
  (G : J → RhoFloor.Track96.Gate ι) [inst_2 : DecidableEq J] [inst_3 : Fintype J] [Nonempty J] (l : List J),
  l.Nodup →
    l.toFinset = Finset.univ →
      951301 * Fintype.card ι ≤ 256909 * Fintype.card J →
        ∀ (z : RhoFloor.Track73.Vec ι),
          z ⬝ᵥ z = ↑(Fintype.card ι) →
            ¬∀ (j : J), RhoFloor.Track96.Hit (G j) z ((RhoFloor.Track96.sweep G l (RhoFloor.Track96.init G l)).1 j).1
RhoFloor.Track96.label_count : ∀ (k : ℕ),
  (RhoFloor.Track96.labels k).card = 2 ^ k - 1 ∧ (RhoFloor.Track96.composite k).card = 2 ^ k - 1 - k
@RhoFloor.Track96.independent : ∀ {k : ℕ} (y : Finset (Fin k) → RhoFloor.Track96.Bit)
  (x : Fin k → RhoFloor.Track96.Bit),
  (∀ s ∈ RhoFloor.Track96.composite k, RhoFloor.Track96.pivotCheck (RhoFloor.Track96.solvePins y x) s = y s) ∧
    ∀ (i : Fin k), RhoFloor.Track96.solvePins y x {i} = x i
@RhoFloor.Track96.pivot_kernel : ∀ {k : ℕ} (p : Finset (Fin k) → RhoFloor.Track96.Bit),
  p ∅ = 0 →
    ((∀ s ∈ RhoFloor.Track96.composite k, RhoFloor.Track96.pivotCheck p s = 0) ↔
      ∀ (s : Finset (Fin k)), p s = RhoFloor.Track96.mask s fun i => p {i})
@RhoFloor.Track96.label_injection : ∀ {k : ℕ}, Function.Injective RhoFloor.Track96.labelVec
@RhoFloor.Track96.pivot_line : ∀ {k : ℕ} (s : Finset (Fin k)),
  ∀ i ∈ s, RhoFloor.Track96.labelVec s + RhoFloor.Track96.labelVec (s.erase i) + RhoFloor.Track96.labelVec {i} = 0
RhoFloor.Track96.mixed_counts : ∀ (n k : ℕ),
  k ≤ n →
    0 < n →
      have m := n * n + 2 * n;
      have N := n * n + n * (n - k);
      N = 2 * n ^ 2 - n * k ∧ ↑N / ↑m = 2 - (↑k + 4) / (↑n + 2)
RhoFloor.Track96.densities : have n := 31;
have m := n ^ 2 + 2 * n;
have extra := n * (n * (n - 1) / 6);
m = 1023 ∧ n ^ 2 + n * (n - 5) = 1767 ∧ ∀ (c : ℕ), 2 ≤ c → c ≤ 4 → ∃ z ≤ extra, n * (n - 5) ≤ z ∧ n ^ 2 + z = c * m
RhoFloor.Track96.region_one : ∀ (q : ℚ), 0 ≤ q → q ≤ 17 / 100 → RhoFloor.Track96.Region q (804 / 1000) 1 1
RhoFloor.Track96.region_two : ∀ (q : ℚ), 0 ≤ q → RhoFloor.Track96.Region q (804 / 1000) (735 / 1000) 1
RhoFloor.Track96.region_three : ∀ (q : ℚ),
  17 / 100 ≤ q → q ≤ 24 / 100 → RhoFloor.Track96.Region q (68 / 100) 1 (265 / 1000)
RhoFloor.Track96.region_four : ∀ (q : ℚ), 24 / 100 ≤ q → RhoFloor.Track96.Region q (545 / 1000) 1 (265 / 1000)
@RhoFloor.Track96.covered : ∀ {g f : ℚ},
  0 ≤ g →
    0 ≤ f →
      have q := g + RhoFloor.Track96.p₀ * f;
      ∃ X Y, g ≤ X * q ∧ RhoFloor.Track96.p₀ * f ≤ Y * q ∧ RhoFloor.Track96.Region q (RhoFloor.Track96.offset g q) X Y
@RhoFloor.Track96.prices : ∀ {g f : ℚ},
  0 ≤ g →
    0 ≤ f →
      have q := g + RhoFloor.Track96.p₀ * f;
      have t := RhoFloor.Track96.offset g q;
      have b := RhoFloor.Track96.tail t;
      have r := RhoFloor.Track96.cross t;
      have a := RhoFloor.Track96.pin g f b r;
      0 < b ∧
        0 < r ∧
          0 ≤ a ∧
            (r ^ 2 - a * b) * g ≤ b ∧
              (r ^ 2 - a * b) * f ≤ a ∧
                RhoFloor.Track96.loss t + a < RhoFloor.Track96.rate * q - RhoFloor.Track96.fee + RhoFloor.Track96.eps
RhoFloor.Track96.equal_loss : ∀ (g q w σ : ℚ),
  w = -2 ∧ σ = -1 ∨ w = 0 ∧ σ = 1 ∨ w = 2 ∧ σ = 1 →
    have t := RhoFloor.Track96.offset g q;
    1 + RhoFloor.Track96.p₀ * (w + RhoFloor.Track96.t₀) ^ 2 + RhoFloor.Track96.tail t * (w + t) ^ 2 -
        2 * RhoFloor.Track96.cross t * σ * (w + t) =
      RhoFloor.Track96.loss t
RhoFloor.Track96.selected_pivots : ∀ (j : Fin 4),
  have p := RhoFloor.Track96.fours j;
  have s := RhoFloor.Track96.smallLabels p.2.2;
  s ∈ RhoFloor.Track96.composite 3 ∧
    ∃ i ∈ s, (∀ j ∈ s, i ≤ j) ∧ RhoFloor.Track96.smallLabels p.1 = {i} ∧ RhoFloor.Track96.smallLabels p.2.1 = s.erase i
@RhoFloor.Track96.rectangle_lift : ∀ {I J : Type}
  (rows : J → RhoFloor.Track96.Pin I × RhoFloor.Track96.Pin I × RhoFloor.Track96.Pin I) (l : Fin 7 → I) (r : Fin 11 → I)
  (sel : Fin 5 × Fin 4 ↪ J),
  (∀ (j : Fin 5 × Fin 4),
      have p := RhoFloor.Track96.fours j.2;
      have z := RhoFloor.Track96.window l r j.1;
      rows (sel j) = (z p.1, z p.2.1, z p.2.2)) →
    RhoFloor.Track73.Avoid (RhoFloor.Track96.mixedGate rows)
@RhoFloor.Track96.cyclic_window : ∀ {I : Type} [inst : AddCommGroup I] (l : I) (i : Fin 7) (j : Fin 5),
  RhoFloor.Track96.window (fun a => l + ↑a • l) (fun a => l + ↑a • l) j i = RhoFloor.Track96.leaf (↑j • l) (l + ↑i • l)
@RhoFloor.Track96.vertex_label : ∀ {I : Type} {k : ℕ} [inst : AddCommGroup I] (e : I ≃ ↥(RhoFloor.Track96.labels k)),
  ∀ s ∈ RhoFloor.Track96.labels k, ↑(e (RhoFloor.Track96.vertex e s)) = s
@RhoFloor.Track96.pivot_description : ∀ {I : Type} {k : ℕ} [inst : AddCommGroup I]
  (e : I ≃ ↥(RhoFloor.Track96.labels k)) (j : I × ↥(RhoFloor.Track96.composite k)),
  have s := ↑j.2;
  have p := RhoFloor.Track96.pivotRows e j;
  ∃ i ∈ s,
    ↑(e p.1.1) = {i} ∧
      ↑(e p.2.1.1) = s.erase i ∧
        ↑(e p.2.2.1) = s ∧ (∀ l ∈ s, i ≤ l) ∧ RhoFloor.Track96.Line (RhoFloor.Track96.codes e) p.1 p.2.1 p.2.2
@RhoFloor.Track96.pivot_surjective : ∀ {I : Type} {k : ℕ} [inst : AddCommGroup I]
  (e : I ≃ ↥(RhoFloor.Track96.labels k)),
  Function.Surjective fun x j =>
    have p := RhoFloor.Track96.pivotRows e j;
    x p.2.2 - x p.2.1 - x p.1
@RhoFloor.Track96.consecutive_labels : ∀ {I : Type} {k : ℕ} [inst : Fintype I] (hk : 3 ≤ k),
  Fintype.card I = 2 ^ k - 1 →
    ∀ (l : Fin 7 → I),
      Function.Injective l →
        ∃ e, ∀ (i : Fin 7), ↑(e (l i)) = Finset.map (Fin.castLEEmb hk) (RhoFloor.Track96.smallLabels i)
@RhoFloor.Track96.selected_mem : ∀ {k : ℕ} (hk : 3 ≤ k) (j : Fin 4),
  Finset.map (Fin.castLEEmb hk) (RhoFloor.Track96.smallLabels (RhoFloor.Track96.fours j).2.2) ∈
    RhoFloor.Track96.composite k
@RhoFloor.Track96.consecutive_row : ∀ {I : Type} {k : ℕ} [inst : AddCommGroup I] (hk : 3 ≤ k)
  (e : I ≃ ↥(RhoFloor.Track96.labels k)) (l : Fin 7 → I),
  (∀ (i : Fin 7), ↑(e (l i)) = Finset.map (Fin.castLEEmb hk) (RhoFloor.Track96.smallLabels i)) →
    ∀ (t : I) (j : Fin 4),
      have u := RhoFloor.Track96.fours j;
      RhoFloor.Track96.pivotRows e
          (t, ⟨Finset.map (Fin.castLEEmb hk) (RhoFloor.Track96.smallLabels (RhoFloor.Track96.fours j).2.2), ⋯⟩) =
        (RhoFloor.Track96.leaf t (l u.1), RhoFloor.Track96.leaf t (l u.2.1), RhoFloor.Track96.leaf t (l u.2.2))
@RhoFloor.Track96.independent_projection : ∀ {k : ℕ},
  3 ≤ k →
    ∀ (n : ℕ) [NeZero n],
      n = 2 ^ k - 1 → ∃ e, RhoFloor.Track73.Avoid (RhoFloor.Track96.mixedGate (RhoFloor.Track96.pivotRows e))
@RhoFloor.Track96.least_frequent : ∀ {I : Type} [inst : Fintype I] [DecidableEq I] (w : I → ℕ),
  ∀ r ≤ Fintype.card I, ∃ s, s.card = r ∧ (∑ i ∈ s, w i) * Fintype.card I ≤ (∑ i, w i) * r
@RhoFloor.Track96.contracted : ∀ {I D X : Type} [inst : DecidableEq I] {w : I → ℕ} {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F →
    ∀ (s : Finset I) (ρ : D → X → I → Bool),
      (∀ i ∈ s, ∃ f, ∀ (d : D) (x : X), ρ d x i = f x) →
        (∀ i ∉ s, ∀ (d : D), ∃ b, ∀ (x : X), ρ d x i = b) →
          RhoFloor.Track96.Family (∑ i ∈ s, w i) fun d x => F d (ρ d x)
@RhoFloor.Track96.restriction_words : ∀ {I D X : Type} [inst : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F →
    ∀ (s : Finset I) (ρ : D → X → I → Bool),
      (∀ i ∈ s, ∃ f, ∀ (d : D) (x : X), ρ d x i = f x) →
        (∀ i ∉ s, ∀ (d : D), ∃ b, ∀ (x : X), ρ d x i = b) →
          ∃ S, S.card ≤ 2 ^ (4 * ∑ i ∈ s, w i + 1) ∧ ∀ (d : D), (fun x => F d (ρ d x)) ∈ S
@RhoFloor.Track96.small_hole : ∀ {D X : Type} [inst : Fintype X] (A : D → X → Bool) (S : Finset (X → Bool)),
  S.card < 2 ^ Fintype.card X → (∀ (d : D), A d ∈ S) → RhoFloor.Track73.Avoid A
@RhoFloor.Track96.direct_restriction : ∀ {I D : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F →
    ∀ [Nonempty I],
      ∀ r ≤ Fintype.card I, (4 * ∑ i, w i) * r + Fintype.card I < 2 ^ r * Fintype.card I → RhoFloor.Track73.Avoid F
@RhoFloor.Track96.logarithmic_cut : ∀ {I D : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F →
    ∀ [Nonempty I] (c C : ℕ),
      8 * c + 2 < 2 ^ C →
        C ≤ Nat.clog 2 (Fintype.card I) →
          Nat.clog 2 (Fintype.card I) + C ≤ Fintype.card I →
            (∑ i, w i) * Nat.clog 2 (Fintype.card I) ≤ c * Fintype.card I ^ 2 → RhoFloor.Track73.Avoid F
@RhoFloor.Track96.subfunction_floor : ∀ {I D X : Type} [inst : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D} [inst_1 : Fintype X],
  RhoFloor.Track96.Formula w F →
    ∀ (s : Finset I) (ρ : D → X → I → Bool),
      (∀ i ∈ s, ∃ f, ∀ (d : D) (x : X), ρ d x i = f x) →
        (∀ i ∉ s, ∀ (d : D), ∃ b, ∀ (x : X), ρ d x i = b) →
          (∀ (y : X → Bool), ∃ d, ∀ (x : X), F d (ρ d x) = y x) → Fintype.card X ≤ 4 * ∑ i ∈ s, w i + 1
@RhoFloor.Track96.block_floor : ∀ {I D X : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D} {B : Type} [inst_2 : Fintype B] [inst_3 : Fintype X],
  RhoFloor.Track96.Formula w F →
    ∀ (s : B → Finset I),
      Set.univ.PairwiseDisjoint s →
        ∀ (ρ : B → D → X → I → Bool),
          (∀ (j : B), ∀ i ∈ s j, ∃ f, ∀ (d : D) (x : X), ρ j d x i = f x) →
            (∀ (j : B), ∀ i ∉ s j, ∀ (d : D), ∃ b, ∀ (x : X), ρ j d x i = b) →
              (∀ (j : B) (y : X → Bool), ∃ d, ∀ (x : X), F d (ρ j d x) = y x) →
                Fintype.card B * (Fintype.card X - 1) ≤ 4 * ∑ i, w i
@RhoFloor.Track96.addressed : ∀ {B A : Type} [inst : Fintype B] [inst_1 : Fintype A] [inst_2 : DecidableEq B]
  [inst_3 : DecidableEq A] (w : RhoFloor.Track96.Address B A → ℕ),
  (RhoFloor.Track96.Formula w fun x => RhoFloor.Track96.lookup) →
    Fintype.card B * (2 ^ Fintype.card A - 1) ≤ 4 * ∑ i, w i
@RhoFloor.Track96.update_eval : ∀ {ι : Type} [inst : Fintype ι] (S : RhoFloor.Track73.Mat ι)
  (u v x y : RhoFloor.Track73.Vec ι) (a b c : ℚ),
  x ⬝ᵥ Matrix.mulVec (RhoFloor.Track96.updateForm S u v a b c) y =
    x ⬝ᵥ Matrix.mulVec S y + u ⬝ᵥ x * (a * u ⬝ᵥ y - c * v ⬝ᵥ y) + v ⬝ᵥ x * (b * v ⬝ᵥ y - c * u ⬝ᵥ y)
@RhoFloor.Track96.update_pos : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S : RhoFloor.Track73.Mat ι}
  {u v : RhoFloor.Track73.Vec ι},
  Matrix.PosDef S →
    ∀ {a b c : ℚ},
      0 < b →
        (c ^ 2 - a * b) * u ⬝ᵥ S⁻¹.mulVec u ≤ b →
          (c ^ 2 - a * b) * v ⬝ᵥ S⁻¹.mulVec v ≤ a → Matrix.PosDef (RhoFloor.Track96.updateForm S u v a b c)
RhoFloor.Track96.scalar_elim : ∀ (g j f a b c x y X Y : ℚ),
  x = X + g * (a * X - c * Y) + j * (b * Y - c * X) →
    y = Y + j * (a * X - c * Y) + f * (b * Y - c * X) →
      RhoFloor.Track96.denom g j f a b c * (x * (a * X - c * Y) + y * (b * Y - c * X)) =
        (a - (c ^ 2 - a * b) * f) * x ^ 2 + (b - (c ^ 2 - a * b) * g) * y ^ 2 + 2 * ((c ^ 2 - a * b) * j - c) * x * y
@RhoFloor.Track96.update_inverse : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S : RhoFloor.Track73.Mat ι}
  {u v : RhoFloor.Track73.Vec ι},
  Matrix.PosDef S →
    ∀ {a b c : ℚ},
      Matrix.PosDef (RhoFloor.Track96.updateForm S u v a b c) →
        ∀ (z : RhoFloor.Track73.Vec ι),
          have g := u ⬝ᵥ S⁻¹.mulVec u;
          have f := v ⬝ᵥ S⁻¹.mulVec v;
          have j := u ⬝ᵥ S⁻¹.mulVec v;
          have x := u ⬝ᵥ S⁻¹.mulVec z;
          have y := v ⬝ᵥ S⁻¹.mulVec z;
          RhoFloor.Track96.denom g j f a b c *
              (z ⬝ᵥ S⁻¹.mulVec z - z ⬝ᵥ (RhoFloor.Track96.updateForm S u v a b c)⁻¹.mulVec z) =
            (a - (c ^ 2 - a * b) * f) * x ^ 2 + (b - (c ^ 2 - a * b) * g) * y ^ 2 +
              2 * ((c ^ 2 - a * b) * j - c) * x * y
@RhoFloor.Track96.positive_det : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {S : RhoFloor.Track73.Mat ι}
  {u v : RhoFloor.Track73.Vec ι},
  Matrix.PosDef S →
    ∀ {a b c : ℚ},
      0 < b →
        (c ^ 2 - a * b) * u ⬝ᵥ S⁻¹.mulVec u ≤ b →
          Matrix.PosDef (RhoFloor.Track96.updateForm S u v a b c) →
            0 < RhoFloor.Track96.denom (u ⬝ᵥ S⁻¹.mulVec u) (u ⬝ᵥ S⁻¹.mulVec v) (v ⬝ᵥ S⁻¹.mulVec v) a b c
RhoFloor.Track96.inverse_block : ∀ (g j f a b c : ℚ),
  have δ := c ^ 2 - a * b;
  have d := RhoFloor.Track96.denom g j f a b c;
  have x := a - δ * f;
  have y := δ * j - c;
  have z := b - δ * g;
  (1 + a * g - c * j) * x + (a * j - c * f) * y = d * a ∧
    (1 + a * g - c * j) * y + (a * j - c * f) * z = -d * c ∧
      (b * j - c * g) * x + (1 + b * f - c * j) * y = -d * c ∧ (b * j - c * g) * y + (1 + b * f - c * j) * z = d * b
@RhoFloor.Track96.spin_norm : ∀ {ι : Type} [inst : Fintype ι] (x : ι → Bool),
  RhoFloor.Track96.spins x ⬝ᵥ RhoFloor.Track96.spins x = ↑(Fintype.card ι)
@RhoFloor.Track96.signed_hit : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι]
  (a b c : RhoFloor.Track96.Literal ι) (x : ι → Bool),
  RhoFloor.Track96.Hit (RhoFloor.Track96.block a b c) (RhoFloor.Track96.spins x) (RhoFloor.Track96.signedQ a b c x)
@RhoFloor.Track96.signed_avoid : ∀ {ι : Type} [inst : Fintype ι] [DecidableEq ι] {J : Type} [inst_2 : Fintype J]
  (a b c : J → RhoFloor.Track96.Literal ι) [Nonempty J],
  951301 * Fintype.card ι ≤ 256909 * Fintype.card J →
    RhoFloor.Track73.Avoid fun x i => RhoFloor.Track96.signedQ (a i) (b i) (c i) x
@RhoFloor.Track96.mixed_avoid : ∀ {ι : Type} [inst : Fintype ι] [DecidableEq ι] {J K : Type} [inst_2 : Fintype J]
  (a b c : J → RhoFloor.Track96.Literal ι) [inst_3 : Fintype K] [Nonempty (J ⊕ K)] (L : (ι → Bool) → K → Bool),
  1208210 * Fintype.card ι ≤ 256909 * (Fintype.card J + Fintype.card K) →
    RhoFloor.Track73.Avoid fun x => Sum.elim (fun i => RhoFloor.Track96.signedQ (a i) (b i) (c i) x) (L x)
@RhoFloor.Track96.gram_squares : ∀ {ι : Type} [inst : Fintype ι] [DecidableEq ι] {D : RhoFloor.Track73.Mat ι},
  Matrix.PosSemidef D →
    ∃ L, ∀ (x : ι → ℝ), x ⬝ᵥ (Matrix.map D ⇑(Rat.castHom ℝ)).mulVec x = (List.map (fun v => (v ⬝ᵥ x) ^ 2) L).sum
@RhoFloor.Track96.real_squares : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {F : RhoFloor.Track96.Form ι},
  Matrix.PosDef F.1 →
    ∃ L,
      ∀ (z : ι → ℝ),
        RhoFloor.Track96.realQ F z - ↑(RhoFloor.Track96.minimumQ F) =
          (List.map (fun v => (v ⬝ᵥ (z - ⇑(Rat.castHom ℝ) ∘ RhoFloor.Track96.center F)) ^ 2) L).sum
@RhoFloor.Track96.real_minimum : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {F : RhoFloor.Track96.Form ι},
  Matrix.PosDef F.1 → IsLeast (Set.range (RhoFloor.Track96.realQ F)) ↑(RhoFloor.Track96.minimumQ F)
@RhoFloor.Track96.four_sos : ∀ {ι : Type} [inst : Fintype ι] [inst_1 : DecidableEq ι] {J : Type} [inst_2 : Fintype J]
  [Nonempty J] (a b c : J → RhoFloor.Track96.Literal ι),
  Fintype.card J = 4 * Fintype.card ι →
    have G := fun j => RhoFloor.Track96.block (a j) (b j) (c j);
    ∃ w F L,
      (∀ (z : ι → ℝ),
          RhoFloor.Track96.realQ F z - ↑(RhoFloor.Track96.minimumQ F) =
            (List.map (fun v => (v ⬝ᵥ (z - ⇑(Rat.castHom ℝ) ∘ RhoFloor.Track96.center F)) ^ 2) L).sum) ∧
        (∀ (z : RhoFloor.Track73.Vec ι),
            RhoFloor.Track96.valQ F z = RhoFloor.Track96.eps * z ⬝ᵥ z + ∑ j, RhoFloor.Track96.localCost (G j) z (w j)) ∧
          RhoFloor.Track96.eps * ↑(Fintype.card ι) +
                ∑ j, (RhoFloor.Track96.credit (w j) - RhoFloor.Track96.fee + RhoFloor.Track96.eps) ≤
              RhoFloor.Track96.minimumQ F ∧
            (∀ (j : J) (z : RhoFloor.Track73.Vec ι),
                RhoFloor.Track96.Hit (G j) z (w j).1 →
                  RhoFloor.Track96.localCost (G j) z (w j) <
                    RhoFloor.Track96.credit (w j) - RhoFloor.Track96.fee + RhoFloor.Track96.eps) ∧
              ∀ (x : ι → Bool), (fun j => RhoFloor.Track96.signedQ (a j) (b j) (c j) x) ≠ fun j => (w j).1
@RhoFloor.Track96.affine_dependency : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] [inst_2 : DecidableEq J]
  (A : J → I → RhoFloor.Track96.Bit) (b : J → RhoFloor.Track96.Bit),
  Fintype.card I < Fintype.card J →
    ∃ u j,
      u j ≠ 0 ∧
        (∀ (i : I), ∑ k, u k * A k i = 0) ∧
          ∀ (x : I → RhoFloor.Track96.Bit), (fun k => ∑ i, A k i * x i + b k) ≠ fun k => Pi.single j 1 k + b k
@RhoFloor.Track96.signed_fiber : ∀ {I : Type} (σ : RhoFloor.Track96.Pin I → ℝ),
  (∀ (p : RhoFloor.Track96.Pin I), σ p ^ 2 = 1) →
    ∀ (p : RhoFloor.Track96.Pin I) (x : RhoFloor.Track96.Sample I),
      σ p * (RhoFloor.Track96.flipPin σ (Sum.inr p) * RhoFloor.Track96.spin (Sum.inr p) x) =
        1 - 2 * RhoFloor.Track96.bit (Sum.inl p.1) x * RhoFloor.Track96.bit (Sum.inr p.2) x
@RhoFloor.Track96.signed_parity : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit} {a b c : RhoFloor.Track96.Pin I},
  Function.Injective L →
    RhoFloor.Track96.Line L a b c →
      ∀ (σ : RhoFloor.Track96.Pin I → ℝ),
        (∀ (p : RhoFloor.Track96.Pin I), σ p ^ 2 = 1) →
          ∀ (τ : RhoFloor.Track96.Signs I) (w : RhoFloor.Track96.Wire I),
            RhoFloor.Track96.signedMoment L σ τ (Sum.inr a) (Sum.inr b) w =
                τ {a, b, c} * (σ c * RhoFloor.Track96.flipPin σ w * RhoFloor.Track96.pair (Sum.inr c) w) ∧
              RhoFloor.Track96.signedMoment L σ τ (Sum.inr a) (Sum.inr b) (Sum.inr c) = τ {a, b, c}
@RhoFloor.Track96.signed_marginal : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : AddCommGroup I]
  {k : ℕ} {L : I → Fin k → RhoFloor.Track96.Bit},
  Function.Injective L →
    ∀ (σ : RhoFloor.Track96.Pin I → ℝ),
      (∀ (p : RhoFloor.Track96.Pin I), σ p ^ 2 = 1) →
        ∀ (τ : RhoFloor.Track96.Signs I),
          (∀ (s : Finset (RhoFloor.Track96.Pin I)), τ s ^ 2 = 1) →
            ∀ (u v w : RhoFloor.Track96.Wire I) (x y z : ℝ),
              x ^ 2 = 1 →
                y ^ 2 = 1 →
                  z ^ 2 = 1 →
                    have X := x * RhoFloor.Track96.flipPin σ u;
                    have Y := y * RhoFloor.Track96.flipPin σ v;
                    have Z := z * RhoFloor.Track96.flipPin σ w;
                    0 ≤
                      (1 + X * RhoFloor.Track96.mean u + Y * RhoFloor.Track96.mean v + Z * RhoFloor.Track96.mean w +
                                X * Y * RhoFloor.Track96.pair u v +
                              X * Z * RhoFloor.Track96.pair u w +
                            Y * Z * RhoFloor.Track96.pair v w +
                          x * y * z * RhoFloor.Track96.signedMoment L σ τ u v w) /
                        8
RhoFloor.Track96.affine_fibers : ∀ (a b c d s : ℝ),
  s ^ 2 = 1 →
    ∀ (prod : Bool),
      (∀ (x y : ℝ),
          x ^ 2 = 1 →
            y ^ 2 = 1 → (a + b * x + c * y + d * s * if prod = true then (1 + x + y - x * y) / 2 else x * y) = 0) →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
@RhoFloor.Track96.signed_gram : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I]
  (σ : RhoFloor.Track96.Pin I → ℝ),
  (∀ (p : RhoFloor.Track96.Pin I), σ p ^ 2 = 1) →
    ∀ (c : ℝ) (a b : I → ℝ) (v : RhoFloor.Track96.Pin I → ℝ),
      c ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0 ∨ v ≠ 0 →
        0 <
          RhoFloor.Track96.avg fun x =>
            (c + ∑ i, a i * RhoFloor.Track96.spin (Sum.inl (Sum.inl i)) x +
                  ∑ j, b j * RhoFloor.Track96.spin (Sum.inl (Sum.inr j)) x +
                ∑ i, ∑ j, v (i, j) * σ (i, j) * RhoFloor.Track96.spin (Sum.inr (i, j)) x) ^
              2
@RhoFloor.Track96.inverse_matrix : ∀ {ι : Type} [inst : DecidableEq ι] [inst_1 : Fintype ι] {S : RhoFloor.Track73.Mat ι}
  {u v : RhoFloor.Track73.Vec ι} {a b c : ℚ},
  Matrix.PosDef S →
    Matrix.PosDef (RhoFloor.Track96.updateForm S u v a b c) →
      have U := S⁻¹.mulVec u;
      have V := S⁻¹.mulVec v;
      have g := u ⬝ᵥ U;
      have f := v ⬝ᵥ V;
      have j := u ⬝ᵥ V;
      have δ := c ^ 2 - a * b;
      RhoFloor.Track96.denom g j f a b c • (S⁻¹ - (RhoFloor.Track96.updateForm S u v a b c)⁻¹) =
        (a - δ * f) • Matrix.vecMulVec U U + (b - δ * g) • Matrix.vecMulVec V V +
          (δ * j - c) • (Matrix.vecMulVec U V + Matrix.vecMulVec V U)
@RhoFloor.Track96.cut_count : ∀ {I : Type} [inst : DecidableEq I] {s : Finset I} {E : Finset (Finset I)},
  RhoFloor.Track96.Cuts s E →
    s.Nonempty ∧ s ∈ E ∧ E.card + 1 = 2 * s.card ∧ (∀ t ∈ E, t.Nonempty ∧ t ⊆ s) ∧ ∀ i ∈ s, {i} ∈ E
@RhoFloor.Track96.mask_injective : ∀ {I : Type} [DecidableEq I], Function.Injective RhoFloor.Track96.mask
@RhoFloor.Track96.effective_edges : ∀ {I : Type} [inst : DecidableEq I] {s : Finset I} {E : Finset (Finset I)},
  RhoFloor.Track96.Cuts s E →
    (Finset.image RhoFloor.Track96.mask E).card = 2 * (s.card + 1) - 3 ∧ 0 ∉ Finset.image RhoFloor.Track96.mask E
@RhoFloor.Track96.tree_lift : ∀ {I : Type} [inst : DecidableEq I] {s : Finset I} {E : Finset (Finset I)},
  RhoFloor.Track96.Cuts s E →
    ∀ (p : Finset I → RhoFloor.Track96.Bit),
      RhoFloor.Track96.Consistent E p ↔ ∀ t ∈ E, p t = RhoFloor.Track96.mask t fun i => p {i}
@RhoFloor.Track96.quotient_cell : ∀ {I : Type} (s : Finset I) (v y : I → RhoFloor.Track96.Bit)
  (z target : RhoFloor.Track96.Bit),
  (∃ x, (∀ i ∈ s, y i = v i + x i) ∧ target = z - RhoFloor.Track96.mask s x) ↔
    target + RhoFloor.Track96.mask s y = z + RhoFloor.Track96.mask s v
@RhoFloor.Track96.branches : ∀ {I : Type} [inst : DecidableEq I] {s : Finset I} {E : Finset (Finset I)},
  RhoFloor.Track96.Cuts s E → ∀ t ∈ E, 1 < t.card → ∃ a ∈ E, ∃ b ∈ E, Disjoint a b ∧ a ∪ b = t
@RhoFloor.Track96.internal_count : ∀ {I : Type} [inst : DecidableEq I] {s : Finset I} {E : Finset (Finset I)},
  RhoFloor.Track96.Cuts s E → (RhoFloor.Track96.interior E).card + 1 = s.card
@RhoFloor.Track96.tree_rank : ∀ {I : Type} [inst : DecidableEq I] {s : Finset I} {E : Finset (Finset I)},
  RhoFloor.Track96.Cuts s E →
    ∃ a b,
      (∀ (t : ↥(RhoFloor.Track96.interior E)), Disjoint ↑(a t) ↑(b t) ∧ ↑(a t) ∪ ↑(b t) = ↑t) ∧
        Module.finrank RhoFloor.Track96.Bit ↥(RhoFloor.Track96.treeRows a b).range = s.card - 1 ∧
          Module.finrank RhoFloor.Track96.Bit ↥(RhoFloor.Track96.treeRows a b).ker = s.card
@RhoFloor.Track96.triangular_rank : ∀ {n d : ℕ} (x : RhoFloor.Track96.Square n),
  RhoFloor.Track96.triangular d x ↔
    Module.finrank RhoFloor.Track96.Bit ↥(Submodule.span RhoFloor.Track96.Bit (Set.range x)) ≤ d
@RhoFloor.Track96.triangular_quotient : ∀ {n d : ℕ} {J : Type} {a : ℕ}
  (H : RhoFloor.Track96.Row a →ₗ[RhoFloor.Track96.Bit] RhoFloor.Track96.Square n) (δ : RhoFloor.Track96.Square n)
  (P : J → RhoFloor.Track96.Square n →ₗ[RhoFloor.Track96.Bit] RhoFloor.Track96.Square n)
  (y : RhoFloor.Track96.Square n),
  (∃ z, RhoFloor.Track96.triangular d z ∧ ∃ j x, y = z + (P j) (δ + H x)) ↔
    ∃ z,
      Module.finrank RhoFloor.Track96.Bit ↥(Submodule.span RhoFloor.Track96.Bit (Set.range z)) ≤ d ∧
        ∃ j, ∃ w ∈ (P j ∘ₗ H).range, y = z + ((P j) δ + w)
@RhoFloor.Track96.omitted_triples : ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (L : List (Finset I)),
  (∀ t ∈ L, t.card + 3 * L.length ≤ Fintype.card I) → ∃ s, s.card = 3 * L.length ∧ ∀ t ∈ L, (s \ t).card ≥ 3
@RhoFloor.Track96.centroid_hole : ∀ {I D : Type} [inst : Fintype I] [inst_1 : DecidableEq I] {w : I → ℕ}
  {F : RhoFloor.Track96.Eval I D},
  RhoFloor.Track96.Formula w F → 1 < ∑ i, w i → (∑ i, w i) / 2 + 12 ≤ Fintype.card I → RhoFloor.Track73.Avoid F
```
