# Track 107 · Short lists and charged screening

The entry point is `RhoFloor.Track107.track107_master_capstone` in
[Track107.lean](../../../RhoFloor/Frontier/Track107.lean). It conjoins
all 162 public component theorems, once each, in module and source order.
The supporting arguments are in [PROOF_DRAFT.md](PROOF_DRAFT.md). The
[verification record](TRACK107_LEAN_STATUS.md) describes the trust boundary.

## What is checked

| Part | Principal statements | Meaning |
| --- | --- | --- |
| 1 | `exact_scale`, `description_count`, `elementary_lookup`, `actual_payload`, `test_one`, `screening_transfer` | Dense description, shared Boolean gate synthesis, image growth and restriction |
| 2 | `sentinel`, `four_way`, `lower_half_certificate`, `transcript_order`, `reverse_korten` | One all-branches replay clock, prefix certificates, binary answers and tree inversion |
| 3 | `sparse_synthesis`, `linear_syndrome`, `private_fraction`, `checkpoint_replay` | Tensor dictionary construction, explicit rank fraction at the linear price, candidate resource bounds |
| 4 | `raw_capacity`, `parse_unique`, `reuse_escape`, `limited_ratio`, `mux_width`, `formula_failure` | Framed accepting paths, multiplicities, asymptotic width cost and formula enumeration |
| 5 | `fractional_general`, `cycle_extract`, `two_hash_obstruction`, `boundary_exists`, `bottom_counterexample` | Simultaneous polynomial hashing in the presence of arbitrary rectangular path ambiguity |
| 6 | `force_adaptive`, `algebraic_stage`, `power_room`, `store_and_hide`, `seal_limit` | Stable oracle transcripts, simultaneous changes preserving field evaluations, hidden witnesses |

The formulations use deterministic uniform replay as a parameter, explicit
finite gate and path semantics and a boundary rectangle for each accepting
skeleton. Graph construction from specialized gates, clock implementations,
and the enumeration of infinitely many machines are explained in the draft.
Neither unrestricted short-table problem is claimed solved.

## Reading the signatures

`Bit` is the binary field from Track 104. `Tape n` is an indexed Boolean
word. A leading `@` exposes implicit arguments. In the finite ordered-cover
statements the label bound is per graph. Each seed must be accepted in
some order. There is no independence assumption between chunks.
`negligible Q M` uses all fixed integer multiples, with positive lengths in
the applications. Both asymptotic width statements require that premise.

The block below is the ordinary Lean printer output at width 120. For every
entry [Audit.lean](Audit.lean) separately compares the printer with all implicit
arguments enabled and the constructor representation of the kernel type.

### Verbatim stdout

```text
@RhoFloor.Track107.recorded_mass : ∀ {F K : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K]
  [inst_3 : Fintype K] {l : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (t : ℕ) (event : Finset (RhoFloor.Track107.Twin F l)),
      RhoFloor.Track107.recorded π t event → Fintype.card K ^ t * event.card ≤ Fintype.card (RhoFloor.Track107.Twin F l)
@RhoFloor.Track107.closed_lists : ∀ {F K : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K]
  [inst_3 : Fintype K] {l q : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (shape : RhoFloor.Track107.Shape l)
      (family : RhoFloor.Track107.Starts shape q → Finset (RhoFloor.Track107.Twin F l)),
      (∀ (a : RhoFloor.Track107.Starts shape q), RhoFloor.Track107.recorded π (∑ i, (↑(shape i) + 2)) (family a)) →
        (∏ i, Fintype.card K ^ (↑(shape i) + 2)) * (Finset.univ.biUnion family).card ≤
          (∏ i, 2 * q ^ (↑(shape i) + 2)) * Fintype.card (RhoFloor.Track107.Twin F l)
@RhoFloor.Track107.chunk_events : ∀ {F K : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K]
  [inst_3 : Fintype K] {l H T q : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (trail : Bool × (Fin l → Fin q) → Finset (RhoFloor.Track107.Twin F l))
      (closed : (s : RhoFloor.Track107.Shape l) → RhoFloor.Track107.Starts s q → Finset (RhoFloor.Track107.Twin F l)),
      (∀ (a : Bool × (Fin l → Fin q)), RhoFloor.Track107.recorded π (l - 1) (trail a)) →
        (∀ (s : RhoFloor.Track107.Shape l) (a : RhoFloor.Track107.Starts s q),
            RhoFloor.Track107.recorded π (∑ i, (↑(s i) + 2)) (closed s a)) →
          0 < l →
            4 * q ≤ Fintype.card K →
              8 * Fintype.card K * (H * T) ≤ 2 ^ l →
                H * T *
                    ((Finset.univ.biUnion trail).card +
                      (Finset.univ.biUnion fun s => Finset.univ.biUnion (closed s)).card) <
                  Fintype.card (RhoFloor.Track107.Twin F l)
@RhoFloor.Track107.finite_additive : ∀ {F K : Type} [inst : Field F] [Fintype F] [inst_2 : AddCommGroup K]
  [inst_3 : Fintype K] {l H T W q : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (edge : Fin H × Fin T → Fin q ↪ F)
      (trail : Fin H × Fin T → Bool × (Fin l → Fin q) → Finset (RhoFloor.Track107.Twin F l))
      (closed :
        Fin H × Fin T →
          (s : RhoFloor.Track107.Shape l) → RhoFloor.Track107.Starts s q → Finset (RhoFloor.Track107.Twin F l)),
      (∀ (j : Fin H × Fin T) (a : Bool × (Fin l → Fin q)), RhoFloor.Track107.recorded π (l - 1) (trail j a)) →
        (∀ (j : Fin H × Fin T) (s : RhoFloor.Track107.Shape l) (a : RhoFloor.Track107.Starts s q),
            RhoFloor.Track107.recorded π (∑ i, (↑(s i) + 2)) (closed j s a)) →
          ∀ (cycles : RhoFloor.Track107.Twin F l → Fin H × Fin T → Finset (Finset (Fin q))),
            (∀ (j : Fin H × Fin T), ∀ z ∉ Finset.univ.biUnion (trail j), ∀ C ∈ cycles z j, C.Nonempty ∧ C.card < l) →
              (∀ (j : Fin H × Fin T) (z : RhoFloor.Track107.Twin F l),
                  (∀ C ∈ cycles z j, C.card < l) →
                    (z ∉ Finset.univ.biUnion fun s => Finset.univ.biUnion (closed j s)) →
                      ∀ (P : Finset (Finset (Fin q))), RhoFloor.Track107.packing (cycles z j) P → P.card < l) →
                0 < l →
                  l ^ 2 ≤ q →
                    4 * q ≤ Fintype.card K →
                      8 * Fintype.card K * (H * T) ≤ 2 ^ l →
                        ∀ Δ ≤ q * T,
                          ∀
                            (labels :
                              Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset (Fin q → RhoFloor.Track104.Bit)),
                            have h := fun z j i b => RhoFloor.Track107.hashed π (z b) ((edge j) i);
                            (∀ (j : Fin H × Fin T) (z : RhoFloor.Track107.Twin F l),
                                ∀ S ⊆ Finset.univ, ¬RhoFloor.Track107.forest (h z j) S → ∃ C ∈ cycles z j, C ⊆ S) →
                              (∀ (z : RhoFloor.Track107.Twin F l),
                                  RhoFloor.Track107.Covers (fun i j => RhoFloor.Track107.edgeXor (h z (i, j))) labels
                                    (2 ^ (q * T - Δ))) →
                                Δ ≤ T * (2 * W + l ^ 2 + Nat.clog 2 (H * T))
@RhoFloor.Track107.avoid_rare : ∀ {Z J : Type} [inst : Fintype Z] [Nonempty Z] [inst_2 : Fintype J]
  (event : J → Finset Z), (∀ (j : J), Fintype.card J * (event j).card < Fintype.card Z) → ∃ z, ∀ (j : J), z ∉ event j
@RhoFloor.Track107.label_mass : ∀ {Z Y : Type} [inst : Fintype Z] (f : Z → Y) (A : Finset Y) (R : ℕ),
  (∀ (y : Y), R * {z | f z = y}.card ≤ Fintype.card Z) → R * {z | f z ∈ A}.card ≤ A.card * Fintype.card Z
@RhoFloor.Track107.rectangle_bound : ∀ {Y : Type} {T : ℕ} (lang : Finset (Fin T → Y)) (S : Fin T → Finset Y),
  (∀ (y : Fin T → Y), (∀ (j : Fin T), y j ∈ S j) → y ∈ lang) → ∏ j, (S j).card ≤ lang.card
@RhoFloor.Track107.boundary_union : ∀ {Z Y : Type} [inst : Fintype Z] [Nonempty Z] {H T W R : ℕ}
  (read : Fin H → Fin T → Z → Y) (labels : Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset Y) (B : ℕ),
  RhoFloor.Track107.Covers read labels B →
    (∀ (i : Fin H) (j : Fin T) (y : Y), R * {z | read i j z = y}.card ≤ Fintype.card Z) →
      R ^ T ≤ (H * T * 2 ^ (2 * W)) ^ T * B
@RhoFloor.Track107.fractional_escape : ∀ {Z Y : Type} [inst : Fintype Z] [Nonempty Z] {H T W q loss : ℕ},
  0 < T →
    2 * loss ≤ q →
      ∀ (read : Fin H → Fin T → Z → Y) (labels : Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset Y),
        (∀ (i : Fin H) (j : Fin T) (y : Y), 2 ^ (q - loss) * {z | read i j z = y}.card ≤ Fintype.card Z) →
          H * T * 2 ^ (2 * W) < 2 ^ loss → ¬RhoFloor.Track107.Covers read labels (2 ^ ((q - 2 * loss) * T))
@RhoFloor.Track107.additive_bound : ∀ {Z Y : Type} [inst : Fintype Z] [Nonempty Z] {H T W q l Δ : ℕ},
  l ^ 2 ≤ q →
    Δ ≤ q * T →
      ∀ (read : Fin H → Fin T → Z → Y) (labels : Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset Y),
        (∀ (i : Fin H) (j : Fin T) (y : Y), 2 ^ (q - l ^ 2) * {z | read i j z = y}.card ≤ Fintype.card Z) →
          RhoFloor.Track107.Covers read labels (2 ^ (q * T - Δ)) → Δ ≤ T * (2 * W + l ^ 2 + Nat.clog 2 (H * T))
@RhoFloor.Track107.one_block : ∀ {Y D : Type} [inst : Fintype D] [inst_1 : DecidableEq Y] (U : D → Y) (B : ℕ),
  (Finset.image U Finset.univ).card ≤ B →
    ∃ S, S.card ≤ B ∧ (∀ (c : D), U c ∈ S) ∧ RhoFloor.Track107.Covers (fun x x_1 z => ↑z) (fun x x_1 x_2 => S) B
RhoFloor.Track107.bottom_counterexample : RhoFloor.Track107.addr 256 4 = 9 ∧
  RhoFloor.Track104.descBits 256 4 = 97 ∧
    RhoFloor.Track107.width 256 4 = 8 ∧
      2 ^ RhoFloor.Track107.width 256 4 = 256 ∧
        Fintype.card (RhoFloor.Track107.Endpoint 0) = 1 ∧
          ∃ S,
            S.card ≤ 2 ^ (256 - 128) ∧
              (∀ (c : RhoFloor.Track107.Code (RhoFloor.Track107.addr 256 4) 4), RhoFloor.Track107.evaluateCode c ∈ S) ∧
                RhoFloor.Track107.Covers (fun x x_1 z => ↑z) (fun x x_1 x_2 => S) (2 ^ (256 - 128))
RhoFloor.Track107.ag_subspace : ∀ (N k d : ℕ),
  k * d ^ 3 ≤ N →
    1 ≤ d → d * RhoFloor.Track107.fieldBill k d ≤ 4 * N + d ^ 2 ∧ k * (d * d + d + 1) ≤ RhoFloor.Track107.fieldBill k d
RhoFloor.Track107.rm_terms : ∀ (d r : ℕ),
  ∑ j ∈ Finset.range (r + 1), (Finset.powersetCard j Finset.univ).card = ∑ j ∈ Finset.range (r + 1), d.choose j
@RhoFloor.Track107.nw_banks : ∀ {A : Type} (d q : ℕ) (select : A → Fin d → Fin q)
  (seed : Fin d → Fin q → RhoFloor.Track104.Bit) (predicate : RhoFloor.Track104.Bits d → RhoFloor.Track104.Bit),
  ∃ bank,
    (∀ (i : Fin d) (x : A), bank i x = seed i (select x i)) ∧
      ∀ (x : A), (predicate fun i => bank i x) = predicate fun i => seed i (select x i)
RhoFloor.Track107.nw_price : ∀ (d q r L control logic s : ℕ),
  2 * d * RhoFloor.Track107.lookupPrice q L r ≤ s →
    2 * (control + logic) ≤ s → d * RhoFloor.Track107.lookupPrice q L r + control + logic ≤ s
@RhoFloor.Track107.bias_multiplier : ∀ {F : Type} [inst : CommMonoid F] (v : F) (d : ℕ) (bits : Fin d → Bool),
  (v ^ ∑ i, if bits i = true then 2 ^ ↑i else 0) = ∏ i, if bits i = true then v ^ 2 ^ ↑i else 1
RhoFloor.Track107.bias_kill : ∀ (d r : ℕ),
  d * r ^ 2 + 3 * d * r + r = RhoFloor.Track107.biasBill d r ∧ RhoFloor.Track107.biasBill 34 68 = 164220
RhoFloor.Track107.shear_inverse : ∀ (L : ℕ) (z : ZMod (2 ^ L) × ZMod (2 ^ L)) (s n t : Bool),
  RhoFloor.Track107.shear L (RhoFloor.Track107.shear L z s n t) s (!n) t = z
@RhoFloor.Track107.checkpoint_replay : ∀ {A D : Type} (step : A → D → A) (v : ℕ → A) (dir : ℕ → D),
  (∀ (i : ℕ), v (i + 1) = step (v i) (dir i)) →
    ∀ (k block offset : ℕ),
      List.foldl (fun x j => step x (dir (block * k + j))) (v (block * k)) (List.range offset) = v (block * k + offset)
RhoFloor.Track107.walk_storage : ∀ (M N k L R : ℕ), 0 < k → M = R * L * k → R * k ≤ N → (L + 3 * k) * R ≤ M / k + 3 * N
RhoFloor.Track107.walk_limit : ∀ (R L k r s : ℕ → ℕ),
  (∀ (C : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, C * ((L n + 3 * k n) * R n) ≤ s n * r n) →
    (∀ᶠ (n : ℕ) in Filter.atTop, 0 < r n) →
      (∀ (C : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, C * (k n * (L n + Nat.log 2 (k n)) + L n) ≤ s n) →
        ∀ (C : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, C * RhoFloor.Track107.walkBill (R n) (L n) (k n) (r n) ≤ s n
RhoFloor.Track107.walk_example : RhoFloor.Track107.shear 3 (1, 2) false false true = (6, 2) ∧
  RhoFloor.Track107.walkBill 256 16 8 8 = 1448
@RhoFloor.Track107.design_intersection : ∀ {F : Type} [inst : Field F] (p q : Polynomial F),
  p ≠ q → ∀ (S : Finset F), {x ∈ S | Polynomial.eval x p = Polynomial.eval x q}.card ≤ max p.natDegree q.natDegree
@RhoFloor.Track107.open_record : ∀ {F K : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K]
  {l q : ℕ} (π : F →+ K) (edge : Fin q ↪ F),
  0 < l → ∀ (a : Bool × (Fin l → Fin q)), RhoFloor.Track107.recorded π (l - 1) (RhoFloor.Track107.openEvent π edge a)
@RhoFloor.Track107.short_cycles : ∀ {F K : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K]
  {l q : ℕ} (π : F →+ K) (edge : Fin q ↪ F),
  ∀ z ∉ Finset.univ.biUnion (RhoFloor.Track107.openEvent π edge),
    ∀ C ∈ RhoFloor.Track107.cycleFamily π edge z, C.Nonempty ∧ C.card < l
@RhoFloor.Track107.loop_port_inj : ∀ {l q : ℕ} (s : RhoFloor.Track107.Shape l) (a : RhoFloor.Track107.Starts s q),
  (∀ (i : Fin l), (↑(s i) + 2) % 2 = 0) → Function.Injective (RhoFloor.Track107.loopPort s a)
@RhoFloor.Track107.loop_record : ∀ {F K : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K]
  {l q : ℕ} (π : F →+ K) (edge : Fin q ↪ F) (s : RhoFloor.Track107.Shape l) (a : RhoFloor.Track107.Starts s q),
  RhoFloor.Track107.recorded π (∑ i, (↑(s i) + 2)) (RhoFloor.Track107.loopEvent π edge s a)
@RhoFloor.Track107.few_cycles : ∀ {F K : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K] {l q : ℕ}
  (π : F →+ K) (edge : Fin q ↪ F) (z : RhoFloor.Track107.Twin F l),
  (∀ C ∈ RhoFloor.Track107.cycleFamily π edge z, C.card < l) →
    (z ∉ Finset.univ.biUnion fun s => Finset.univ.biUnion (RhoFloor.Track107.loopEvent π edge s)) →
      ∀ (P : Finset (Finset (Fin q))), RhoFloor.Track107.packing (RhoFloor.Track107.cycleFamily π edge z) P → P.card < l
@RhoFloor.Track107.two_hash_obstruction : ∀ {F K : Type} [inst : Field F] [Fintype F] [inst_2 : AddCommGroup K]
  {l q : ℕ} (π : F →+ K) [inst_3 : Fintype K] {H T W Δ : ℕ},
  Function.Surjective ⇑π →
    ∀ (chunks : Fin H × Fin T → Fin q ↪ F),
      0 < l →
        l ^ 2 ≤ q →
          4 * q ≤ Fintype.card K →
            8 * Fintype.card K * (H * T) ≤ 2 ^ l →
              Δ ≤ q * T →
                ∀ (labels : Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset (Fin q → RhoFloor.Track104.Bit)),
                  (∀ (z : RhoFloor.Track107.Twin F l),
                      RhoFloor.Track107.Covers
                        (fun i j => RhoFloor.Track107.edgeXor (RhoFloor.Track107.graphHash π (chunks (i, j)) z)) labels
                        (2 ^ (q * T - Δ))) →
                    Δ ≤ T * (2 * W + l ^ 2 + Nat.clog 2 (H * T))
@RhoFloor.Track107.port_injective : ∀ {m k : ℕ} (b : Bool) (fit : m ≤ k),
  (m = k → k % 2 = 0) → Function.Injective (RhoFloor.Track107.port b fit)
@RhoFloor.Track107.cycle_extract : ∀ {X V : Type} [inst : DecidableEq X] (h : X → Bool → V) (S : Finset X),
  ¬RhoFloor.Track107.forest h S → ∃ C ⊆ S, RhoFloor.Track107.cycleSet h C
RhoFloor.Track107.weighted_masks : ∀ (L h : ℕ),
  h ≤ L → ∀ (A : ℝ), 1 ≤ A → ↑(RhoFloor.Track107.masks L h) ≤ ↑h * A ^ h * (A⁻¹ + 1) ^ L
RhoFloor.Track107.mask_bound : ∀ (L d : ℕ),
  128 ≤ d → 1024 * d ≤ L → L ≤ 2048 * d → RhoFloor.Track107.masks L (d / 128) ≤ d * 2 ^ (d / 2)
@RhoFloor.Track107.half_margin : ∀ {d : ℕ}, 128 ≤ d → 4194304 * d ^ 2 ≤ 2 ^ (d / 2)
RhoFloor.Track107.joint_fraction : ∀ (P d L t : ℕ),
  128 ≤ d →
    1024 * d ≤ L →
      L ≤ 2048 * d →
        1048576 * t ≤ P * 2 ^ d →
          64 * d * (P * RhoFloor.Track107.sparseBill d (2 ^ d) 0 L (d / 128) + 2 * (t / (d / 128)) + 3 * P) ≤ P * 2 ^ d
RhoFloor.Track107.sparse_fraction : ∀ (d L t : ℕ),
  128 ≤ d →
    1024 * d ≤ L →
      L ≤ 2048 * d → 1048576 * t ≤ 2 ^ d → 64 * d * (RhoFloor.Track107.sparseBill d (2 ^ d) t L (d / 128) + 3) ≤ 2 ^ d
RhoFloor.Track107.rank_at_linear : ∀ (N d : ℕ),
  d = RhoFloor.Track107.width N (5 * N) →
    128 ≤ d →
      0 < N →
        ∃ L h,
          (∃ a, L = 2 ^ a) ∧
            L ∣ 2 ^ d ∧ 1 ≤ h ∧ h ≤ L ∧ ∀ t ≤ 2 ^ d / 1048576, RhoFloor.Track107.sparseBill d (2 ^ d) t L h ≤ 5 * N
RhoFloor.Track107.private_fraction : ∀ (P d L t s : ℕ),
  128 ≤ d →
    1024 * d ≤ L →
      L ≤ 2048 * d →
        1048576 * t ≤ P * 2 ^ d →
          P * 2 ^ d ≤ 64 * d * s →
            P * RhoFloor.Track107.sparseBill d (2 ^ d) 0 L (d / 128) + 2 * (t / (d / 128)) + 3 * (P - 1) ≤ s
RhoFloor.Track107.linear_syndrome : ∀ (N d : ℕ),
  d = RhoFloor.Track107.width N (5 * N) →
    128 ≤ d →
      0 < N →
        ∀ r ≤ 2 ^ d / 1048576,
          ∀ (A : RhoFloor.Track104.Bits (2 ^ d) →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits r),
            Function.Surjective ⇑A →
              ∀ (b : RhoFloor.Track104.Bits r),
                ∃ x L h,
                  A x = b ∧
                    {i | x i ≠ 0}.card ≤ r ∧
                      1 ≤ h ∧ h ≤ L ∧ L ∣ 2 ^ d ∧ RhoFloor.Track107.sparseBill d (2 ^ d) {i | x i ≠ 0}.card L h ≤ 5 * N
@RhoFloor.Track107.exceptional_cells : ∀ {F X J : Type} [inst : Field F] [Fintype F] [Fintype X] [inst_3 : Fintype J]
  (eval : (X → F) →ₗ[F] J → F), ∃ S, S.card ≤ Fintype.card J ∧ ∀ i ∉ S, ∃ v, eval v = 0 ∧ v i = 1
@RhoFloor.Track107.delta_cube : ∀ {F : Type} [inst : Field F] {m : ℕ} (i j : RhoFloor.Track107.Tape m),
  RhoFloor.Track107.indicatorPoly i (RhoFloor.Track107.boolPoint j) = if i = j then 1 else 0
@RhoFloor.Track107.multi_cube : ∀ {F : Type} [inst : Field F] {m : ℕ} (v : RhoFloor.Track107.Tape m → F)
  (x : RhoFloor.Track107.Tape m), RhoFloor.Track107.multi v (RhoFloor.Track107.boolPoint x) = v x
@RhoFloor.Track107.simultaneous_toggle : ∀ {F J : Type} [inst : Field F] [Fintype F] [inst_2 : Fintype J] {m : ℕ}
  (points : J → Fin m → F),
  ∃ S,
    S.card ≤ Fintype.card J ∧
      ∀ (change : RhoFloor.Track107.Tape m → F),
        (∀ i ∈ S, change i = 0) →
          ∃ v,
            have correction := fun p =>
              ∑ i, change i * RhoFloor.Track107.multi (v i) p * RhoFloor.Track107.indicatorPoly i p;
            (∀ (j : J), correction (points j) = 0) ∧
              ∀ (i : RhoFloor.Track107.Tape m), correction (RhoFloor.Track107.boolPoint i) = change i
@RhoFloor.Track107.union_exceptions : ∀ {X I : Type} [inst : Fintype I] (S : I → Finset X) (R : I → ℕ),
  (∀ (i : I), (S i).card ≤ R i) → (Finset.univ.biUnion S).card ≤ ∑ i, R i
@RhoFloor.Track107.seal_limit : ∀ {A : ℕ → Type} (stage : ℕ → (m : ℕ) → A m),
  (∀ (n k : ℕ), n ≤ k → ∀ m ≤ n, stage k m = stage n m) → ∃ oracle, ∀ (n m : ℕ), m ≤ n → oracle m = stage n m
RhoFloor.Track107.extension_example : have v := fun i => if i 0 = true then 1 else 0;
RhoFloor.Track107.multi v (RhoFloor.Track107.boolPoint fun x => true) = 1 ∧
  RhoFloor.Track107.multi v (RhoFloor.Track107.boolPoint fun x => false) = 0
@RhoFloor.Track107.forest_onto : ∀ {X K : Type} (h : X → Bool → K) (E : Finset X),
  RhoFloor.Track107.forest h E →
    ∀ (target : X → RhoFloor.Track104.Bit), ∃ z, ∀ i ∈ E, RhoFloor.Track107.edgeXor h z i = target i
@RhoFloor.Track107.forest_flat : ∀ {X K : Type} [inst : Fintype K] (h : X → Bool → K) (E : Finset X),
  RhoFloor.Track107.forest h E →
    ∀ (y : X → RhoFloor.Track104.Bit),
      2 ^ E.card * {z | RhoFloor.Track107.edgeXor h z = y}.card ≤ Fintype.card (Bool × K → RhoFloor.Track104.Bit)
@RhoFloor.Track107.delete_cycles : ∀ {X K : Type} (h : X → Bool → K) (E : Finset X) (l : ℕ)
  (cycles : Finset (Finset X)),
  (∀ C ∈ cycles, C.Nonempty ∧ C.card < l) →
    (∀ S ⊆ E, ¬RhoFloor.Track107.forest h S → ∃ C ∈ cycles, C ⊆ S) →
      (∀ (P : Finset (Finset X)), RhoFloor.Track107.packing cycles P → P.card < l) →
        ∃ S ⊆ E, RhoFloor.Track107.forest h S ∧ E.card - l ^ 2 ≤ S.card
RhoFloor.Track107.xor_example : have h := fun i b =>
  if b = true then if i = 0 then 0 else 1 else if i = 2 then 1 else 0;
∀ (y : Fin 3 → RhoFloor.Track104.Bit), ∃ z, RhoFloor.Track107.edgeXor h z = y
@RhoFloor.Track107.many_pairs : ∀ {X Y : Type} [inst : Fintype X] (f : X → Y) (u l : ℕ),
  l ≤ u →
    (Finset.image f Finset.univ).card + 4 * u ≤ Fintype.card X →
      (2 * (u + 1)) ^ l ≤ {a | RhoFloor.Track107.collisions f a}.card
@RhoFloor.Track107.moments : ∀ {X Z : Type} [inst : Fintype X] [inst_1 : Fintype Z] (bad : Finset Z)
  (hit : Z → X → Prop) (a K : ℕ),
  (∀ z ∈ bad, a ≤ {x | hit z x}.card) →
    (∀ (x : X), K * {z | hit z x}.card ≤ Fintype.card Z) → K * a * bad.card ≤ Fintype.card X * Fintype.card Z
@RhoFloor.Track107.good_hash : ∀ {X : Type} [inst : Fintype X] {F K : Type} [inst_1 : Field F] [Fintype F]
  [inst_3 : AddCommGroup K] [inst_4 : Fintype K] {J : Type} [inst_5 : Fintype J] (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (chunk : J → X ↪ F) (u l : ℕ),
      l ≤ u →
        Fintype.card J * (Fintype.card X ^ 2) ^ l < (2 * (u + 1) * Fintype.card K) ^ l →
          ∃ p,
            ∀ (j : J),
              Fintype.card X <
                (Finset.image (fun x => RhoFloor.Track107.hashed π p ((chunk j) x)) Finset.univ).card + 4 * u
@RhoFloor.Track107.lookup_flat : ∀ {X : Type} [inst : Fintype X] {A : Type} [inst_1 : Fintype A] (f : X → A)
  (y : X → RhoFloor.Track104.Bit),
  2 ^ (Finset.image f Finset.univ).card * {z | (fun i => z (f i)) = y}.card ≤ Fintype.card (A → RhoFloor.Track104.Bit)
@RhoFloor.Track107.fractional_cover : ∀ {F K : Type} [inst : Field F] [Fintype F] [inst_2 : AddCommGroup K]
  [inst_3 : Fintype K] {H T W u l q : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (chunk : Fin H × Fin T → Fin q ↪ F)
      (labels : Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset (Fin q → RhoFloor.Track104.Bit)),
      0 < T →
        8 * u ≤ q →
          l ≤ u →
            H * T * (q ^ 2) ^ l < (2 * u * Fintype.card K) ^ l →
              H * T * 2 ^ (2 * W) < 2 ^ (4 * u) →
                ∃ p,
                  ¬RhoFloor.Track107.Covers (fun i j z x => z (RhoFloor.Track107.hashed π p ((chunk (i, j)) x))) labels
                      (2 ^ ((q - 8 * u) * T))
@RhoFloor.Track107.real_fraction_gap : ∀ {q T u N B : ℕ} (η : ℝ),
  0 < T → 4 * ↑u ≤ η * ↑q / 2 → ↑N < 2 ^ (η * ↑q / 2) → ↑B ≤ 2 ^ ((1 - η) * ↑q * ↑T) → N ^ T * B < (2 ^ (q - 4 * u)) ^ T
@RhoFloor.Track107.fractional_general : ∀ {F K : Type} [inst : Field F] [Fintype F] [inst_2 : AddCommGroup K]
  [inst_3 : Fintype K] {H T W l q B : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (chunk : Fin H × Fin T → Fin q ↪ F)
      (labels : Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset (Fin q → RhoFloor.Track104.Bit)) (η : ℝ),
      0 < η →
        0 < T →
          ↑l ≤ η * ↑q / 8 →
            ↑H * ↑T * (↑q ^ 2) ^ l < (2 * (η * ↑q / 8) * ↑(Fintype.card K)) ^ l →
              ↑H * ↑T * 2 ^ (2 * W) < 2 ^ (η * ↑q / 2) →
                ↑B ≤ 2 ^ ((1 - η) * ↑q * ↑T) →
                  ∃ p,
                    ¬RhoFloor.Track107.Covers (fun i j z x => z (RhoFloor.Track107.hashed π p ((chunk (i, j)) x)))
                        labels B
@RhoFloor.Track107.interpolation : ∀ {F K I : Type} [inst : Field F] [inst_1 : AddCommGroup K] [inst_2 : Fintype I]
  {n : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (x : I → F),
      Function.Injective x → Fintype.card I ≤ n → Function.Surjective fun p i => RhoFloor.Track107.hashed π p (x i)
@RhoFloor.Track107.polynomial_hash : ∀ {F K I : Type} [inst : Field F] [inst_1 : AddCommGroup K] [inst_2 : Fintype I]
  {n : ℕ} [inst_3 : Fintype F] [inst_4 : Fintype K] (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (x : I → F),
      Function.Injective x →
        Fintype.card I ≤ n →
          ∀ (y : I → K),
            Fintype.card K ^ Fintype.card I * {p | (fun i => RhoFloor.Track107.hashed π p (x i)) = y}.card =
              Fintype.card F ^ n
@RhoFloor.Track107.collision_probability : ∀ {F K I : Type} [inst : Field F] [inst_1 : AddCommGroup K]
  [inst_2 : Fintype I] {n : ℕ} [inst_3 : Fintype F] [inst_4 : Fintype K] (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (x : I × Bool → F),
      Function.Injective x →
        2 * Fintype.card I ≤ n →
          Fintype.card K ^ Fintype.card I *
              {p |
                  ∀ (i : I),
                    RhoFloor.Track107.hashed π p (x (i, false)) = RhoFloor.Track107.hashed π p (x (i, true))}.card =
            Fintype.card (Fin n → F)
@RhoFloor.Track107.pack_pairs : ∀ {X Y : Type} (f : X → Y) (S : Finset X) (k : ℕ),
  (Finset.image f S).card + 2 * k ≤ S.card →
    ∃ J x p,
      Fintype.card J = k ∧
        Function.Injective p ∧ (∀ (i : J × Bool), p i ∈ S) ∧ ∀ (j : J), f (p (j, false)) = f (p (j, true))
RhoFloor.Track107.ordered_choices : ∀ (u l : ℕ), l ≤ u → (u + 1) ^ l ≤ Fintype.card (Fin l ↪ Fin (2 * u))
RhoFloor.Track107.horner : ∀ (d : ℕ),
  1 ≤ d →
    d ^ 2 + (d ^ 2 - (2 * d - 1)) + d * (2 * d - 2) + d = 4 * d ^ 2 - 3 * d + 1 ∧ 4 * d ^ 2 - 3 * d + 1 ≤ 4 * d ^ 2
@RhoFloor.Track107.invert_tree : ∀ {X : Type} (G : X → Bool → X) (d : ℕ) (leaves : List Bool → X),
  Function.Surjective G → ∃ x, ∀ (p : List Bool), p.length = d → RhoFloor.Track107.walk G x p = leaves p
@RhoFloor.Track107.invert_chain : ∀ {X : Type} (F : X → X × Bool),
  Function.Surjective F → ∀ (y : X) (p : List Bool), ∃ x, RhoFloor.Track107.chainOut F p.length x = (y, p)
RhoFloor.Track107.reverse_korten : ∀ (d u g s : ℕ) (F : RhoFloor.Track107.Tape u → RhoFloor.Track107.Tape u × Bool)
  (leaves : List Bool → RhoFloor.Track107.Tape u),
  d * u * (g + 3) ≤ s →
    (∀ (x : RhoFloor.Track107.Tape u),
        d * (u * g + 3 * u) ≤ s →
          ¬∀ (p : List Bool), p.length = d → RhoFloor.Track107.walk (RhoFloor.Track107.doubling F) x p = leaves p) →
      (∃ z, ¬∃ x, F x = z) ∧ (2 ^ d - 1) * (u + 1) + u * (u + 1) = (2 ^ d - 1 + u) * (u + 1)
RhoFloor.Track107.transcript_clock : ∀ (N c t q T M : ℕ),
  q ≤ c * N → T + M + q ≤ 2 ^ (t * N) → Fintype.card (RhoFloor.Track107.Tape q) * (T + M + q) ≤ 2 ^ ((c + t) * N)
@RhoFloor.Track107.append_build : ∀ {X : Type} {S T U : Set (RhoFloor.Track107.Wire X)} {a b : ℕ},
  RhoFloor.Track107.build S a T → RhoFloor.Track107.build T b U → RhoFloor.Track107.build S (a + b) U
@RhoFloor.Track107.batch : ∀ {X I : Type} {S : Set (RhoFloor.Track107.Wire X)} (A : Finset I)
  (f : I → RhoFloor.Track107.Wire X),
  (∀ i ∈ A, RhoFloor.Track107.gateFrom S (f i)) → ∃ T, RhoFloor.Track107.build S A.card T ∧ S ⊆ T ∧ ∀ i ∈ A, f i ∈ T
@RhoFloor.Track107.minterms : ∀ {X : Type} {r : ℕ} (x : X → RhoFloor.Track107.Tape r)
  (S : Set (RhoFloor.Track107.Wire X)),
  (fun x => true) ∈ S →
    (∀ (i : Fin r), (fun p => x p i) ∈ S) →
      ∃ n T,
        n + 2 ≤ 2 * 2 ^ r ∧
          RhoFloor.Track107.build S n T ∧ S ⊆ T ∧ ∀ (a : RhoFloor.Track107.Tape r), (fun p => decide (x p = a)) ∈ T
@RhoFloor.Track107.mask_bank : ∀ {X I : Type} [inst : DecidableEq I] [inst_1 : Fintype I] (x : X → I)
  (S : Set (RhoFloor.Track107.Wire X)),
  (fun x => false) ∈ S →
    (∀ (i : I), (fun p => decide (x p = i)) ∈ S) →
      ∃ T,
        RhoFloor.Track107.build S {A | 2 ≤ A.card}.card T ∧ S ⊆ T ∧ ∀ (A : Finset I), RhoFloor.Track107.lowMask x A ∈ T
@RhoFloor.Track107.row_select : ∀ {X I : Type} [inst : DecidableEq I] (S : Set (RhoFloor.Track107.Wire X)) (row : X → I)
  (y : X → Bool),
  (fun x => false) ∈ S →
    (∀ (i : I), (fun x => decide (row x = i)) ∈ S) →
      ∀ (pattern : I → RhoFloor.Track107.Wire X),
        (∀ (i : I), pattern i ∈ S) →
          (∀ (x : X), pattern (row x) x = y x) →
            ∀ (A : Finset I),
              ∃ T,
                RhoFloor.Track107.build S (2 * A.card) T ∧
                  S ⊆ T ∧ (fun x => RhoFloor.Track107.lowMask row A x && y x) ∈ T
@RhoFloor.Track107.elementary_lookup : ∀ {X : Type} {r t : ℕ} (row : X → RhoFloor.Track107.Tape r)
  (col : X → RhoFloor.Track107.Tape t) (table : RhoFloor.Track107.Tape r → RhoFloor.Track107.Tape t → Bool)
  (S : Set (RhoFloor.Track107.Wire X)),
  (∀ (b : Bool), (fun x => b) ∈ S) →
    (∀ (i : Fin r), (fun x => row x i) ∈ S) →
      (∀ (i : Fin t), (fun x => col x i) ∈ S) →
        ∃ n T,
          RhoFloor.Track107.build S n T ∧
            (fun x => table (row x) (col x)) ∈ T ∧
              n ≤ 2 * (2 ^ r + 2 ^ t) + (r + t) + (2 ^ 2 ^ t - 2 ^ t - 1) + 2 * 2 ^ r ∧
                n ≤ RhoFloor.Track107.lookupPrice (2 ^ (r + t)) (2 ^ t) (r + t)
@RhoFloor.Track107.exponential_margin : ∀ {r : ℕ}, 8 ≤ r → 32 * r ≤ 2 ^ r
RhoFloor.Track107.payload_scale : ∀ (s : ℕ),
  32 ≤ Nat.log 2 s →
    ∃ r t, s * Nat.log 2 s ≤ 128 * 2 ^ (r + t) ∧ RhoFloor.Track107.lookupPrice (2 ^ (r + t)) (2 ^ t) (r + t) ≤ s
RhoFloor.Track107.actual_payload : ∀ (s : ℕ),
  32 ≤ Nat.log 2 s →
    ∃ r t, s * Nat.log 2 s ≤ 128 * 2 ^ (r + t) ∧ (RhoFloor.Track107.easyTables r t s).card = 2 ^ 2 ^ (r + t)
RhoFloor.Track107.mux_value : ∀ (b x y : Bool), RhoFloor.Track107.mux b x y = if b = true then y else x
RhoFloor.Track107.mux_cost : ∀ (m : ℕ), Nat.rec 0 (fun x t => t + t + 3) m = 3 * (2 ^ m - 1)
RhoFloor.Track107.mux_width : ∀ (m c : ℕ) (live : Finset (Fin m × ℕ × Fin 3)),
  (∀ a ∈ live, a.2.1 * 2 ^ ↑a.1 ≤ c ∧ c < (a.2.1 + 1) * 2 ^ ↑a.1) → live.card ≤ 3 * m
RhoFloor.Track107.private_tables : ∀ (P R : ℕ), Fintype.card (Fin P → RhoFloor.Track107.Tape R) = 2 ^ (P * R)
RhoFloor.Track107.formula_enumeration : ∀ (s d t N C : ℕ),
  d + 2 ≤ 2 ^ t → s + 6 * s + t * (s + 1) ≤ C * N → (s + 1) * 4 ^ s * 16 ^ s * (d + 2) ^ (s + 1) ≤ 2 ^ (C * N)
RhoFloor.Track107.formula_distinct : ∀ (R t : ℕ), (Finset.image RhoFloor.Track107.variableMux Finset.univ).card = t ^ R
RhoFloor.Track107.formula_failure : ∀ (C : ℕ),
  ∀ᶠ (n : ℕ) in Filter.atTop,
    have r := RhoFloor.Track107.logLeaves n;
    3 * (2 ^ r - 1) ≤ 5 * n ∧ 2 ^ (C * n) < (RhoFloor.Track107.width n (5 * n) - r) ^ 2 ^ r
@RhoFloor.Track107.mixed_encoding : ∀ {a : ℕ} (x : Fin (2 ^ a)) (xs : List (Fin (2 ^ a))),
  (RhoFloor.Track107.oracleRows x xs).length = xs.length + 1 ∧
    List.map Prod.fst (RhoFloor.Track107.oracleRows x xs) = x :: xs ∧
      (∀ (y : Fin (2 ^ a)) (b : Bool), RhoFloor.Track107.continuation y b ≠ RhoFloor.Track107.marker y) ∧
        ∀ (t : Bool), (RhoFloor.Track107.marker x).2.2 t t = false
@RhoFloor.Track107.force_one : ∀ {A I V : Type} (eval : A → I → V) (S : Finset I) (a : A) (Q : A → Prop) (t : ℕ),
  (∀ (b : A), Q b → ∃ C, C.card ≤ t ∧ ∀ (c : A), RhoFloor.Track107.agrees eval C b c → Q c) →
    ∃ b T,
      RhoFloor.Track107.agrees eval S a b ∧
        S ⊆ T ∧ T.card ≤ S.card + t ∧ ∀ (c : A), RhoFloor.Track107.agrees eval T b c → (Q c ↔ Q b)
@RhoFloor.Track107.force_adaptive : ∀ {A I V : Type} (eval : A → I → V) (S : Finset I) (a : A)
  (ask : List Bool → A → Prop) (t : ℕ),
  (∀ (p : List Bool) (b : A), ask p b → ∃ C, C.card ≤ t ∧ ∀ (c : A), RhoFloor.Track107.agrees eval C b c → ask p c) →
    ∀ (q : ℕ) (p : List Bool),
      have run :=
        Nat.rec (motive := fun x => List Bool → A → List Bool) (fun l x => l) fun x prev l b =>
          prev (decide (ask l b) :: l) b;
      ∃ b T,
        RhoFloor.Track107.agrees eval S a b ∧
          S ⊆ T ∧ T.card ≤ S.card + q * t ∧ ∀ (c : A), RhoFloor.Track107.agrees eval T b c → run q p c = run q p b
@RhoFloor.Track107.fresh_keys : ∀ {J P X : Type} [inst : Fintype P] [inst_1 : Fintype J] (bad : Finset (P × X)),
  bad.card + Fintype.card J < Fintype.card P → ∃ key, ∀ (j : J) (x : X), (key j, x) ∉ bad
@RhoFloor.Track107.storage_stage : ∀ {J X : Type} [inst : Fintype J] (r p R : ℕ) (bad : Finset (Fin (2 ^ (r - p)) × X)),
  bad.card ≤ R →
    R + Fintype.card J < 2 ^ (r - p) →
      ∀ (old : Fin (2 ^ (r - p)) → X → Bool) (out : J → X → Bool),
        ∃ key new,
          (∀ (i : Fin (2 ^ (r - p))) (x : X), (i, x) ∈ bad → new i x = old i x) ∧ ∀ (j : J), new (key j) = out j
@RhoFloor.Track107.hidden_message : ∀ {A X : Type} [inst : Fintype A] (frozen : Finset A),
  frozen.card < Fintype.card A →
    ∀ (y : X → Bool), ∃ msg, (∀ (x : X), ∀ a ∈ frozen, msg x a = false) ∧ ∀ (x : X), (∃ a, msg x a = true) ↔ y x = true
@RhoFloor.Track107.parallel_separation : ∀ {b M s : ℕ},
  b < M →
    ∀ (U : RhoFloor.Track107.Tape b → RhoFloor.Track107.Tape M) (printed : Finset (RhoFloor.Track107.Tape M)),
      (∀ z ∈ printed, ∃ c, U c = z) →
        ∀ (frozen : Finset (RhoFloor.Track107.Tape (2 * s))),
          frozen.card < 2 ^ (2 * s) →
            ∃ msg,
              (∀ (i : Fin M), ∀ z ∈ frozen, msg i z = false) ∧
                ∃ y ∉ printed, (¬∃ c, U c = y) ∧ ∀ (i : Fin M), (∃ z, msg i z = true) ↔ y i = true
RhoFloor.Track107.fixed_constant : (∀ (j : ℕ), ∃ C, 2 + 2 * j < C) ∧
  (¬∀ (j : ℕ), 1 + 2 * j < 5) ∧ ∀ j < 5, ∀ (n : ℕ), 0 < n → j * n < 5 * n
@RhoFloor.Track107.path_split : ∀ {A : Type} [inst : Fintype A] (M : ℕ) (label : A → List Bool),
  (∀ (x : A), (label x).length = M) →
    ∀ (p : List Bool),
      p.length < M →
        (RhoFloor.Track107.survivors label (false :: p)).card + (RhoFloor.Track107.survivors label (true :: p)).card =
          (RhoFloor.Track107.survivors label p).card
@RhoFloor.Track107.path_escape : ∀ {A : Type} [inst : Fintype A] (M : ℕ) (label : A → List Bool),
  (∀ (x : A), (label x).length = M) → Fintype.card A < 2 ^ M → ∃ y, y.length = M ∧ ∀ (x : A), label x ≠ y
@RhoFloor.Track107.reuse_escape : ∀ {A : Type} [Fintype A] {σ : Type} (a s w P H M : ℕ) (order : A → Fin H)
  (frames : A → List (List Bool)),
  (∀ (x y : A), order x = order y → frames x = frames y → x = y) →
    ∀ (init : Fin H → σ) (size : σ → List Bool → ℕ) (nextState : σ → List Bool → σ),
      (∀ (x : A), RhoFloor.Track107.framed (2 * a + 1) size nextState (frames x) (init (order x))) →
        (∀ (x : A), (frames x).length = P) →
          ∀ (birth live : A → Fin P → ℕ),
            (∀ (x : A), ∑ i, birth x i ≤ s) →
              (∀ (x : A), ∑ i, live x i ≤ w * (P - 1)) →
                (∀ (x : A), (frames x).flatten.length ≤ ∑ i, (2 * a + 1 + (3 * a + 10) * birth x i + 6 * live x i)) →
                  ∀ (label : A → List Bool),
                    (∀ (x : A), (label x).length = M) →
                      RhoFloor.Track107.bill a s w P H < M → ∃ y, y.length = M ∧ ∀ (x : A), label x ≠ y
RhoFloor.Track107.memory_example : ∃ y, y.length = 2 ∧ ∀ (i : Fin 3), [decide (i = 1), decide (i = 2)] ≠ y
@RhoFloor.Track107.prefix_np : ∀ {D Y : Type} (U : D → Y) (f : ℕ → Y) (L k : ℕ),
  RhoFloor.Track107.prefixOK U f L k ↔ k ≤ L ∧ ∃ w, ∀ (i : Fin k), U (w i) = f ↑i
@RhoFloor.Track107.prefix_mono : ∀ {D Y : Type} (U : D → Y) (f : ℕ → Y) (L : ℕ),
  Antitone (RhoFloor.Track107.prefixOK U f L)
RhoFloor.Track107.bisect_spec : ∀ (ask : ℕ → Prop) (q lo hi : ℕ),
  ask lo →
    ¬ask hi →
      hi ≤ lo + 2 ^ q →
        lo < hi →
          have j := RhoFloor.Track107.bisect ask q lo hi;
          lo ≤ j ∧ j < hi ∧ ask j ∧ ¬ask (j + 1)
@RhoFloor.Track107.sentinel : ∀ {D Y : Type} (U : D → Y) (f : ℕ → Y) (L : ℕ),
  have j := RhoFloor.Track107.bisect (RhoFloor.Track107.prefixOK U f L) (Nat.clog 2 (L + 1)) 0 (L + 1);
  (∀ i < j, ∃ d, U d = f i) ∧ (j = L ∨ j < L ∧ ¬∃ d, U d = f j)
RhoFloor.Track107.tape_count : ∀ (q : ℕ), Fintype.card (RhoFloor.Track107.Tape q) = 2 ^ q
@RhoFloor.Track107.enumerate_answers : ∀ {Y : Type} {q : ℕ} (out : RhoFloor.Track107.Tape q → Y)
  (a : RhoFloor.Track107.Tape q), out a ∈ Finset.image out Finset.univ ∧ (Finset.image out Finset.univ).card ≤ 2 ^ q
@RhoFloor.Track107.transcript_order : ∀ {q : ℕ} (ask : Fin q → RhoFloor.Track107.Tape q → Prop)
  (a b : RhoFloor.Track107.Tape q),
  RhoFloor.Track107.consistent ask a →
    (∀ (i : Fin q), b i = true → ask i fun j => if j < i then b j else false) →
      a ≠ b → ∃ i, (∀ j < i, a j = b j) ∧ a i = true ∧ b i = false
@RhoFloor.Track107.first_hole : ∀ {q : ℕ} {D Y : Type} (U : D → Y) (f : RhoFloor.Track107.Tape q → Y),
  (∃ p, ¬∃ d, U d = f p) → ∃ a, RhoFloor.Track107.consistent (RhoFloor.Track107.lowerHalf U f) a ∧ ¬∃ d, U d = f a
@RhoFloor.Track107.four_way : ∀ {Y D : ℕ → Type} (U : (n : ℕ) → D n → Y n)
  (clock : (c : ℕ) → RhoFloor.Track107.Replay Y c → Prop)
  (questions : (c : ℕ) → ((n : ℕ) → Fin (c * n) → RhoFloor.Track107.Tape (c * n) → Prop) → Prop),
  (∀ (c : ℕ) (f : RhoFloor.Track107.Replay Y c),
      clock c f → questions c fun n => RhoFloor.Track107.lowerHalf (U n) (f n)) →
    have hard := fun n y => ¬∃ d, U n d = y;
    have lists := ∃ c f, clock c f ∧ RhoFloor.Track107.often fun n => ∃ y ∈ Finset.image (f n) Finset.univ, hard n y;
    have adaptive :=
      ∃ c f,
        clock c f ∧
          ∃ ask,
            questions c ask ∧
              RhoFloor.Track107.often fun n => ∃ a, RhoFloor.Track107.consistent (ask n) a ∧ hard n (f n a);
    have programs := ∃ c f, clock c f ∧ RhoFloor.Track107.often fun n => ∃ p, hard n (f n p);
    have hsg :=
      ∃ c f,
        clock c f ∧ RhoFloor.Track107.often fun n => ¬∀ (seed : RhoFloor.Track107.Tape (c * n)), ¬hard n (f n seed);
    (lists ↔ adaptive) ∧ (adaptive ↔ programs) ∧ (programs ↔ hsg)
RhoFloor.Track107.prefix_obstruction : have image := {0, 1, 2};
(∃ x ∈ image, x / 2 = 0) ∧
  (∃ x ∈ image, x / 2 = 1) ∧
    (∀ (x : Fin 8), ↑x / 2 = 0 → ↑x ∈ image) ∧ 3 ∉ image ∧ 3 / 2 = 1 ∧ ∀ x ∈ {0, 1, 4}, x / 2 ≠ 1
@RhoFloor.Track107.lower_half_certificate : ∀ {q : ℕ} {D Y : Type} [Nonempty D] (U : D → Y)
  (f : RhoFloor.Track107.Tape q → Y) (i : Fin q) (a : RhoFloor.Track107.Tape q),
  RhoFloor.Track107.lowerHalf U f i a ↔
    ∃ w, ∀ (b : RhoFloor.Track107.Tape q), (∀ j < i, b j = a j) → b i = false → U (w b) = f b
RhoFloor.Track107.four_way_witness : have U := fun x x_1 => false;
have f := fun n a => decide (∀ (i : Fin (1 * n)), a i = true);
RhoFloor.Track107.often fun n =>
  ∃ a, RhoFloor.Track107.consistent (RhoFloor.Track107.lowerHalf (U n) (f n)) a ∧ ¬∃ d, U n d = f n a
RhoFloor.Track107.address_grows : ∀ (s : ℕ → ℕ) (k : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, k ≤ RhoFloor.Track107.addr n (s n)
RhoFloor.Track107.scale_separation : ∀ (s Q : ℕ → ℕ) (c C : ℕ),
  (∀ᶠ (n : ℕ) in Filter.atTop, n ≤ c * s n) →
    (∀ᶠ (n : ℕ) in Filter.atTop, Q n ≤ C * n) →
      RhoFloor.Track107.negligible Q fun n => 2 ^ RhoFloor.Track107.width n (s n)
@RhoFloor.Track107.boundary_exists : ∀ {Q M q : ℕ → ℕ},
  RhoFloor.Track107.negligible Q M →
    ∀ (C : ℕ),
      (∀ᶠ (n : ℕ) in Filter.atTop, M n ≤ C * q n) →
        (∀ (n : ℕ), ∃ a b, Q n = 2 ^ a ∧ q n = 2 ^ b) → ∀ᶠ (n : ℕ) in Filter.atTop, Q n ∣ q n
@RhoFloor.Track107.fractional_width : ∀ {Q M q W logs : ℕ → ℕ},
  RhoFloor.Track107.negligible Q M →
    ∀ (C : ℕ),
      (∀ᶠ (n : ℕ) in Filter.atTop, M n ≤ C * q n) →
        (∀ (n : ℕ), ∃ a b, Q n = 2 ^ a ∧ q n = 2 ^ b) →
          RhoFloor.Track107.negligible logs q →
            (∀ᶠ (n : ℕ) in Filter.atTop, Q n ∣ q n → q n ≤ 2 * W n + logs n) →
              ∀ᶠ (n : ℕ) in Filter.atTop, M n ≤ 4 * C * W n
@RhoFloor.Track107.additive_saving : ∀ {Q M q W poly T Δ : ℕ → ℕ},
  RhoFloor.Track107.negligible Q M →
    ∀ (C : ℕ),
      (∀ᶠ (n : ℕ) in Filter.atTop, M n ≤ C * q n) →
        (∀ (n : ℕ), ∃ a b, Q n = 2 ^ a ∧ q n = 2 ^ b) →
          (∀ᶠ (n : ℕ) in Filter.atTop, T n ≤ C) →
            (∀ᶠ (n : ℕ) in Filter.atTop, Q n ∣ q n → Δ n ≤ T n * (2 * W n + poly n)) →
              ∀ᶠ (n : ℕ) in Filter.atTop, Δ n ≤ 2 * C * (W n + poly n)
RhoFloor.Track107.ratio_bound : ∀ (a s Q w P H M k : ℕ),
  4 * a * s ≤ M →
    Q * P = M →
      40 * k ≤ a →
        96 * k * w ≤ Q →
          16 * k * (2 * a + 1) ≤ Q →
            16 * k * Nat.clog 2 H ≤ M → 4 * k * RhoFloor.Track107.bill a s w P H ≤ (3 * k + 1) * M
RhoFloor.Track107.limited_ratio : ∀ (s Q w P H : ℕ → ℕ) (C : ℕ),
  (∀ᶠ (n : ℕ) in Filter.atTop, 0 < s n) →
    (∀ᶠ (n : ℕ) in Filter.atTop, Q n * P n = 2 ^ RhoFloor.Track107.width n (s n)) →
      (∀ᶠ (n : ℕ) in Filter.atTop, RhoFloor.Track107.addr n (s n) * w n ≤ C * Q n) →
        RhoFloor.Track107.negligible (fun n => 2 * RhoFloor.Track107.addr n (s n) + 1) Q →
          (RhoFloor.Track107.negligible (fun n => Nat.clog 2 (H n)) fun n => 2 ^ RhoFloor.Track107.width n (s n)) →
            ∀ (k : ℕ),
              ∀ᶠ (n : ℕ) in Filter.atTop,
                4 * k * RhoFloor.Track107.bill (RhoFloor.Track107.addr n (s n)) (s n) (w n) (P n) (H n) ≤
                  (3 * k + 1) * 2 ^ RhoFloor.Track107.width n (s n)
RhoFloor.Track107.ladder : ∀ (n : ℕ), n ≤ 5 * n ∧ n ≤ RhoFloor.Track104.budget n ∧ n ≤ n ^ 4
RhoFloor.Track107.power_room : ∀ (j : ℕ),
  ∀ᶠ (n : ℕ) in Filter.atTop, 2 ^ (n + 2 * j * n) + n < 2 ^ (RhoFloor.Track104.budget n - n)
RhoFloor.Track107.raw_capacity : ∀ (a Q g r v w : ℕ),
  r ≤ w →
    w + (Q + (3 * a + 10) - 1) / (3 * a + 10) < g →
      have c := 3 * a + 10;
      c * (g - r) + 6 * r + 5 * v - Q ≥ c ∧ (3 * a + 4) * r + v + Q ≤ c * g + 6 * v
RhoFloor.Track107.raw_field : ∀ (N s g r : ℕ), r ≤ g → g ≤ s → r ≤ g ∧ g ≤ s ∧ s < 2 ^ RhoFloor.Track107.addr N s
RhoFloor.Track107.payload_total : ∀ (a s w P H : ℕ) (birth incoming : Fin P → ℕ),
  ∑ i, birth i ≤ s →
    ∑ i, incoming i ≤ w * (P - 1) →
      ∑ i, (2 * a + 1 + (3 * a + 10) * birth i + 6 * incoming i) + Nat.clog 2 H ≤ RhoFloor.Track107.bill a s w P H
RhoFloor.Track107.retained_gate : ∀ (op : Bool → Bool → Bool) (x y sx sy : Bool) (u v : Option Bool),
  (match u with
    | some b => b = x
    | none => sx = x) →
    (match v with
      | some b => b = y
      | none => sy = y) →
      op (RhoFloor.Track107.override sx u) (RhoFloor.Track107.override sy v) = op x y
RhoFloor.Track107.raw_witness : RhoFloor.Track107.bill 5 14 4 4 1 = 466 ∧
  RhoFloor.Track107.bill 7 80 1 64 1 = 3818 ∧
    RhoFloor.Track107.bill 8 98 1 32 1 = 4062 ∧
      RhoFloor.Track107.override true (some false) = false ∧ (3 * 5 + 4) * 2 + 3 + 128 ≤ (3 * 5 + 10) * 10 + 6 * 3
@RhoFloor.Track107.parse_unique : ∀ {σ : Type} (h : ℕ) (widthOf : σ → List Bool → ℕ) (nextState : σ → List Bool → σ)
  (a b : List (List Bool)) (state : σ) (u v : List Bool),
  RhoFloor.Track107.framed h widthOf nextState a state →
    RhoFloor.Track107.framed h widthOf nextState b state → a.length = b.length → a.flatten ++ u = b.flatten ++ v → a = b
RhoFloor.Track107.fixed_pad : ∀ (x : List Bool) (D : ℕ),
  x.length ≤ D → ∃ t, List.ofFn t = x ++ List.replicate (D - x.length) false
@RhoFloor.Track107.path_count : ∀ {σ A : Type} [inst : Fintype A] (h P H D : ℕ) (order : A → Fin H)
  (frames : A → List (List Bool)),
  (∀ (x y : A), order x = order y → frames x = frames y → x = y) →
    ∀ (init : Fin H → σ) (size : σ → List Bool → ℕ) (nextState : σ → List Bool → σ),
      (∀ (x : A), RhoFloor.Track107.framed h size nextState (frames x) (init (order x))) →
        (∀ (x : A), (frames x).length = P) →
          (∀ (x : A), (frames x).flatten.length ≤ D) → Fintype.card A ≤ 2 ^ (D + Nat.clog 2 H)
@RhoFloor.Track107.dp_split : ∀ {σ : Type} (a b : σ → ℕ) (layers : List (σ → List σ)) (s : σ),
  RhoFloor.Track107.paths (fun x => a x + b x) layers s =
    RhoFloor.Track107.paths a layers s + RhoFloor.Track107.paths b layers s
RhoFloor.Track107.smaller_child : ∀ (count : List Bool → ℕ),
  (∀ (p : List Bool), count (false :: p) + count (true :: p) = count p) →
    ∀ (M : ℕ) (p : List Bool), count p < 2 ^ M → ∃ y, y.length = M + p.length ∧ count y = 0
RhoFloor.Track107.limited_singleton : ∀ (a s w P H M : ℕ) (count : List Bool → ℕ),
  count [] ≤ 2 ^ RhoFloor.Track107.bill a s w P H →
    (∀ (p : List Bool), count (false :: p) + count (true :: p) = count p) →
      RhoFloor.Track107.bill a s w P H < M →
        ∀ (qualifies : List Bool → Prop),
          (∀ (y : List Bool), y.length = M → qualifies y → 0 < count y) → ∃ y, y.length = M ∧ ¬qualifies y
RhoFloor.Track107.dp_example : RhoFloor.Track107.paths (fun b => if b = true then 1 else 0)
    [fun x => [true, false, true]] false =
  2
RhoFloor.Track107.exact_scale : ∀ (N s : ℕ),
  0 < s →
    s + N + 2 ≤ 2 ^ RhoFloor.Track107.addr N s ∧
      2 * RhoFloor.Track104.descBits N s ≤ 2 ^ RhoFloor.Track107.width N s ∧
        2 ^ RhoFloor.Track107.width N s < 4 * RhoFloor.Track104.descBits N s ∧
          4 * RhoFloor.Track107.addr N s * s < 2 ^ RhoFloor.Track107.width N s
RhoFloor.Track107.description_count : ∀ (N s : ℕ),
  Fintype.card (RhoFloor.Track107.Code (RhoFloor.Track107.addr N s) s) = 2 ^ RhoFloor.Track104.descBits N s
RhoFloor.Track107.one_xor : have c := (fun x => (0, 1, xor), 4);
∀ (x : Fin 2 → Bool), RhoFloor.Track107.evaluateCode c x = (x 0 ^^ x 1)
RhoFloor.Track107.dense_bound : ∀ (N s d : ℕ),
  (Finset.image RhoFloor.Track107.evaluateCode Finset.univ).card ≤ 2 ^ RhoFloor.Track104.descBits N s
RhoFloor.Track107.subset_ors : ∀ (A : Type) [inst : Fintype A] [DecidableEq A],
  {p | 2 ≤ p.card}.card = 2 ^ Fintype.card A - Fintype.card A - 1
@RhoFloor.Track107.lookup_select : ∀ {A B : Type} [inst : Fintype A] (y : A → B → Bool) (x : A) (j : B),
  (Finset.univ.toList.any fun i => decide (x = i) && (fun b => y i b) j) = y x j
RhoFloor.Track107.lookup_ledger : ∀ (r R L : ℕ),
  0 < L → 2 * (R / L + L) + r + {p | 2 ≤ p.card}.card + 2 * (R / L) ≤ RhoFloor.Track107.lookupPrice R L r
@RhoFloor.Track107.payload_card : ∀ {A X Y : Type} [inst : Fintype A] [inst_1 : Fintype X] (U : A → Y)
  (read : Y → X → Bool),
  (∀ (y : X → Bool), ∃ c, read (U c) = y) → 2 ^ Fintype.card X ≤ (Finset.image U Finset.univ).card
RhoFloor.Track107.test_one : ∀ (b s R N : ℕ → ℕ) (C : ℕ),
  (∀ᶠ (i : ℕ) in Filter.atTop, b i ≤ C * (s i * Nat.log 2 (s i))) →
    (∀ᶠ (i : ℕ) in Filter.atTop, s i * Nat.log 2 (s i) ≤ C * R i) →
      (∀ (k : ℕ), ∀ᶠ (i : ℕ) in Filter.atTop, k * N i < b i) →
        ∀ (k : ℕ), ∀ᶠ (i : ℕ) in Filter.atTop, 2 ^ (k * N i) < 2 ^ R i
RhoFloor.Track107.screening_transfer : ∀ (s b d : ℕ → ℕ) (fit : ∀ (n : ℕ), d n ≤ n)
  (U : (n : ℕ) → RhoFloor.Track104.Bits (b n) → RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit)
  (L : (n : ℕ) → List (RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit))
  (cost : (n : ℕ) → (RhoFloor.Track104.Bits n → RhoFloor.Track104.Bit) → ℕ),
  (∀ (n : ℕ) (y : RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit),
      cost (d n) y ≤ cost n (RhoFloor.Track104.padded ⋯ y)) →
    (∀ (n : ℕ) (y : RhoFloor.Track104.Bits (d n) → RhoFloor.Track104.Bit), cost (d n) y ≤ s n → ∃ z, U n z = y) →
      ∃ lang,
        ∀ (n : ℕ),
          lang n = RhoFloor.Track104.padded ⋯ (RhoFloor.Track104.screen (U n) (L n)) ∧
            ((∃ y ∈ L n, ¬∃ z, ∀ (i : RhoFloor.Track104.Bits (d n)), U n z i = y i) → s n < cost n (lang n))
RhoFloor.Track107.exponential_screen : ∀ (N c t trials print verify : ℕ),
  trials ≤ 2 ^ (c * N) → print ≤ 2 ^ (t * N) → verify ≤ 2 ^ (t * N) → trials * (print + verify) ≤ 2 ^ ((c + t) * N + 1)
RhoFloor.Track107.mask_library : ∀ (L h : ℕ),
  ∑ j ∈ Finset.Icc 1 h, ∑ x ∈ Finset.powersetCard j Finset.univ, (j - 1) = RhoFloor.Track107.masks L h
@RhoFloor.Track107.split_groups : ∀ {L : ℕ} (h : ℕ),
  0 < h →
    ∀ (S : Finset (Fin L)),
      ∃ groups,
        groups.length ≤ 1 + S.card / h ∧
          (∀ g ∈ groups, 1 ≤ g.card ∧ g.card ≤ h) ∧
            ∀ (f : Fin L → RhoFloor.Track104.Bit), (List.map (fun g => ∑ j ∈ g, f j) groups).sum = ∑ j ∈ S, f j
RhoFloor.Track107.floors : ∀ (t : ℕ) {I : Type} [inst : Fintype I] (sizes : I → ℕ) (h : ℕ),
  0 < h → ∑ i, sizes i ≤ t → ∑ i, sizes i / h ≤ t / h
@RhoFloor.Track107.ceil_groups : ∀ {I : Type} [inst : Fintype I] (sizes : I → ℕ) (h : ℕ),
  0 < h → ∑ i, (sizes i + h - 1) / h ≤ Fintype.card I + (∑ i, sizes i) / h
@RhoFloor.Track107.sparse_synthesis : ∀ {L h t d M : ℕ},
  0 < h →
    ∀ (S : Fin (M / L) → Finset (Fin L)),
      ∑ i, (S i).card ≤ t →
        ∃ G,
          (∀ (i : Fin (M / L)), ∀ g ∈ G i, 1 ≤ g.card ∧ g.card ≤ h) ∧
            (∀ (row : Fin (M / L) → RhoFloor.Track104.Bit) (col : Fin L → RhoFloor.Track104.Bit),
                ∑ i, row i * (List.map (fun g => ∑ j ∈ g, col j) (G i)).sum = ∑ i, ∑ j ∈ S i, row i * col j) ∧
              2 * (M / L + L) + d + RhoFloor.Track107.masks L h + 2 * ∑ i, (G i).length ≤
                RhoFloor.Track107.sparseBill d M t L h
@RhoFloor.Track107.pivot_support : ∀ {I : Type} [inst : Fintype I] {r : ℕ}
  (A : (I → RhoFloor.Track104.Bit) →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits r),
  Function.Surjective ⇑A → ∀ (b : RhoFloor.Track104.Bits r), ∃ x, A x = b ∧ {i | x i ≠ 0}.card ≤ r
@RhoFloor.Track107.rank_test : ∀ {M r k s : ℕ}
  (A : RhoFloor.Track104.Bits M →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits r),
  Function.Surjective ⇑A →
    ∀ (cost : RhoFloor.Track104.Bits M → ℕ),
      (∀ (x : RhoFloor.Track104.Bits M), {i | x i ≠ 0}.card ≤ M / k → cost x ≤ s) →
        r ≤ M / k → ∀ (b : RhoFloor.Track104.Bits r), ∃ x, cost x ≤ s ∧ A x = b
@RhoFloor.Track107.missing_syndrome : ∀ {b M : ℕ} (U : RhoFloor.Track104.Bits b → RhoFloor.Track104.Bits M)
  (A : RhoFloor.Track104.Bits M →ₗ[RhoFloor.Track104.Bit] RhoFloor.Track104.Bits (b + 1)), ∃ y, ¬∃ x, A (U x) = y
@RhoFloor.Track107.block_price : ∀ {P Q d L h t : ℕ} (w : Fin P → ℕ),
  0 < h →
    ∑ i, w i ≤ t →
      ∑ i, RhoFloor.Track107.sparseBill d Q (w i) L h + 3 * (P - 1) ≤
        P * RhoFloor.Track107.sparseBill d Q 0 L h + 2 * (t / h) + 3 * (P - 1)
@RhoFloor.Track107.algebraic_stage : ∀ {J I : Type} [inst : Fintype J] [inst_1 : Fintype I] {p r : ℕ} {F : Type}
  [inst_2 : Field F] [Fintype F] (partition : Fin (2 ^ (r - p)) × RhoFloor.Track107.Tape p ≃ RhoFloor.Track107.Tape r)
  (points : I → Fin r → F) (old : RhoFloor.Track107.Tape r → Bool) (bits : J → RhoFloor.Track107.Tape p → Bool),
  Fintype.card I + Fintype.card J < 2 ^ (r - p) →
    ∃ key new w v,
      (∀ (i : I), RhoFloor.Track107.quad w v (points i) = 0) ∧
        (∀ (i : RhoFloor.Track107.Tape r),
            (if old i = true then 1 else 0) + RhoFloor.Track107.quad w v (RhoFloor.Track107.boolPoint i) =
              if new i = true then 1 else 0) ∧
          ∀ (j : J) (x : RhoFloor.Track107.Tape p), new (partition (key j, x)) = bits j x
@RhoFloor.Track107.store_and_hide : ∀ {b M s d : ℕ},
  b < M →
    ∀ (old : Fin (2 ^ (s - (d + 1))) → RhoFloor.Track107.Tape M)
      (U : (Fin (2 ^ (s - (d + 1))) → RhoFloor.Track107.Tape M) → RhoFloor.Track107.Tape b → RhoFloor.Track107.Tape M),
      (∀ (A : Fin (2 ^ (s - (d + 1))) → RhoFloor.Track107.Tape M) (i : Fin (2 ^ (s - (d + 1)))), ∃ c, U A c = A i) →
        ∀ (printed : Finset (RhoFloor.Track107.Tape M)) (bad : Finset (Fin (2 ^ (s - (d + 1))) × Fin M)),
          bad.card + printed.card < 2 ^ (s - (d + 1)) →
            ∀ (frozen : Finset (RhoFloor.Track107.Tape (2 * s))),
              frozen.card < 2 ^ (2 * s) →
                ∃ A msg y,
                  (∀ (i : Fin (2 ^ (s - (d + 1)))) (x : Fin M), (i, x) ∈ bad → A i x = old i x) ∧
                    (∀ z ∈ printed, ∃ c, U A c = z) ∧
                      y ∉ printed ∧
                        (¬∃ c, U A c = y) ∧
                          (∀ (i : Fin M), ∀ z ∈ frozen, msg i z = false) ∧
                            ∀ (i : Fin M), (∃ z, msg i z = true) ↔ y i = true
RhoFloor.Track107.hidden_example : ∃ msg,
  (∀ (i : Fin 2), (msg i fun x => false) = false) ∧ ∀ (i : Fin 2), (∃ z, msg i z = true) ↔ i = 1
RhoFloor.Track107.forcing_example : ∃ b T,
  RhoFloor.Track107.agrees (fun a => a) ∅ (fun x => false) b ∧
    T.card ≤ 1 ∧
      ∀ (c : Bool → Bool), RhoFloor.Track107.agrees (fun a => a) T b c → ((∃ i, c i = true) ↔ ∃ i, b i = true)
@RhoFloor.Track107.endpoint_matches : ∀ {F K I J : Type} [inst : Field F] [inst_1 : Fintype F] [inst_2 : AddCommGroup K]
  [inst_3 : Fintype K] [inst_4 : Fintype I] [inst_5 : Fintype J] {n : ℕ} (π : F →+ K),
  Function.Surjective ⇑π →
    ∀ (x : I ↪ F),
      Fintype.card I ≤ n →
        ∀ (pairs : J × Bool ↪ I × Bool),
          have value := fun p a => RhoFloor.Track107.hashed π (p a.2) (x a.1);
          Fintype.card K ^ Fintype.card J *
              {p | ∀ (j : J), value p (pairs (j, false)) = value p (pairs (j, true))}.card =
            Fintype.card (Bool → Fin n → F)
@RhoFloor.Track107.trail_union : ∀ {Z : Type} [inst : Fintype Z] [inst_1 : DecidableEq Z] (l q k : ℕ),
  0 < l →
    ∀ (hit : Bool × (Fin l → Fin q) → Finset Z),
      (∀ (a : Bool × (Fin l → Fin q)), k ^ (l - 1) * (hit a).card ≤ Fintype.card Z) →
        k ^ l * (Finset.univ.biUnion hit).card ≤ 2 * k * q ^ l * Fintype.card Z
RhoFloor.Track107.cycle_geometric : HasSum (fun i => 2 * (1 / 4) ^ (i + 2)) (1 / 6)
@RhoFloor.Track107.cycle_product : ∀ {I : Type} [inst : Fintype I] (l : ℕ) (weight : I → ℝ),
  (∀ (i : I), 0 ≤ weight i) → ∑ i, weight i ≤ 1 / 6 → ∑ shape, ∏ i, weight (shape i) ≤ (1 / 6) ^ l
RhoFloor.Track107.trail_and_cycles : ∀ (k l m : ℕ),
  1 ≤ k → 8 * k * m ≤ 2 ^ l → ↑m * (2 * ↑k * (1 / 4) ^ l + (1 / 6) ^ l) < 1
@RhoFloor.Track107.common_forest : ∀ {J : Type} [inst : Fintype J] {Z : Type} [inst_1 : Fintype Z] [Nonempty Z]
  {X V : Type} (l : ℕ) (h : Z → J → X → Bool → V) (E : Finset X) (trails packed : J → Finset Z),
  (∀ (j : J), Fintype.card J * ((trails j).card + (packed j).card) < Fintype.card Z) →
    ∀ (cycles : Z → J → Finset (Finset X)),
      (∀ (j : J), ∀ z ∉ trails j, ∀ C ∈ cycles z j, C.Nonempty ∧ C.card < l) →
        (∀ (j : J) (z : Z), ∀ S ⊆ E, ¬RhoFloor.Track107.forest (h z j) S → ∃ C ∈ cycles z j, C ⊆ S) →
          (∀ (j : J) (z : Z),
              (∀ C ∈ cycles z j, C.card < l) →
                z ∉ packed j → ∀ (P : Finset (Finset X)), RhoFloor.Track107.packing (cycles z j) P → P.card < l) →
            ∃ z, ∀ (j : J), ∃ S ⊆ E, RhoFloor.Track107.forest (h z j) S ∧ E.card - l ^ 2 ≤ S.card
@RhoFloor.Track107.additive_cover : ∀ {V : Type} [Fintype V] {q l H T W Δ : ℕ},
  l ^ 2 ≤ q →
    Δ ≤ q * T →
      ∀ (h : Fin H → Fin T → Fin q → Bool → V)
        (labels : Fin H → Fin T → RhoFloor.Track107.Endpoint W → Finset (Fin q → RhoFloor.Track104.Bit)),
        (∀ (i : Fin H) (j : Fin T), ∃ S, RhoFloor.Track107.forest (h i j) S ∧ q - l ^ 2 ≤ S.card) →
          RhoFloor.Track107.Covers (fun i j => RhoFloor.Track107.edgeXor (h i j)) labels (2 ^ (q * T - Δ)) →
            Δ ≤ T * (2 * W + l ^ 2 + Nat.clog 2 (H * T))
@RhoFloor.Track107.packing_union : ∀ {Z : Type} [inst : Fintype Z] [inst_1 : DecidableEq Z] (l q k : ℕ),
  1 ≤ k →
    4 * q ≤ k →
      ∀ (hit : (Fin l → Fin (l - 2)) → Finset Z),
        (∀ (s : Fin l → Fin (l - 2)),
            (∏ i, k ^ (↑(s i) + 2)) * (hit s).card ≤ (∏ i, 2 * q ^ (↑(s i) + 2)) * Fintype.card Z) →
          ↑(Finset.univ.biUnion hit).card ≤ (1 / 6) ^ l * ↑(Fintype.card Z)
@RhoFloor.Track107.additive_probability : ∀ {Z : Type} [inst : Fintype Z] [Nonempty Z] (k l m q : ℕ),
  1 ≤ k →
    4 * q ≤ k →
      8 * k * m ≤ 2 ^ l →
        ∀ (trails packed : Finset Z),
          k ^ l * trails.card ≤ 2 * k * q ^ l * Fintype.card Z →
            ↑packed.card ≤ (1 / 6) ^ l * ↑(Fintype.card Z) → m * (trails.card + packed.card) < Fintype.card Z
```
