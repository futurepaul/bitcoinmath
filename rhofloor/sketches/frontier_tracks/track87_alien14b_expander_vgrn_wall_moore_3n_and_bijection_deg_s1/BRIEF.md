# Track 87 results and theorem types

Import `RhoFloor.Frontier.Track87`. The theorem `RhoFloor.Track87.track87_master_capstone` pairs 133 full theorem types with their named proofs. The reproduction record is in [TRACK87_LEAN_STATUS.md](TRACK87_LEAN_STATUS.md). See [PROOF_DRAFT.md](PROOF_DRAFT.md) for the arguments and scope.

## Network inequalities

* For finite loopless indexed edges and demands, every lower bound c on the cut ratio gives c times the number of forced pairs at most the number of touched edges. With positive edge count, positive excess and mean multiplicity k above one, the cover ratio is at least c(k−1)/(k−η), where η = c|I|/|E| ≤ 1. The half-cut conclusion uses c ≥ 0 and k ≥ 2, including all center-containing ball families.
* The half-cut claim for unrestricted edge covers is false. The four-edge star in `star_cut` and `star_example` has minimum cut ratio one, k = 5/4 and cover ratio 1/3. The protocol upper bound `vertex_rate` requires a vertex cover by the clusters and positive excess. For partitions of positive excess the floor is φc/(2d), given d > 0 bounding degrees, c ≥ 0 and edge expansion at least φ ≥ 0 on sets of at most half the vertices.
* The Heawood graph has 21 edges, 28 distance-three demands and minimum cut ratio 1/3. For nonnegative B, `heawood_rate` proves B ≤ 9/32 for every chronological `Protocol` with `Information P B`. Sources here are independent equal-rate messages from the listed left to right endpoints. Packets can travel either way. The Shannon laws, deterministic dependence and edge budgets are hypotheses on a real set function. There is no probability-space construction or arbitrary directional rate split in this statement.
* The literal 6,074-row orbit LP has maximum 9/32. A feasible point attains total 63/8, singleton 33/16, edge 25/8 and two-edge star 67/16. Feasibility does not establish an achievable code. The independent replay checks the orbit reduction and every encoded row.

## Clean reversible complexity

* The exact binomial test in `phase_lower` is sufficient for separation. The cylinder and table ceilings are necessary. The balanced test gives (n,j,k) = (9,14,0) and (16,239,0), hence 23 and 255 gates. For n ≥ 10 the best j over permutations and k is within constant factors of 2^⌊n/2⌋. At k = n−3 and n ≥ 3 the separation certificate is at most 3n−6.
* Cubic detection gives existential lower bounds of 65 at (28,14) and 360 at (128,109). Stage 1 Table 2C uses 109. The requested replay at (128,118) fails the sufficient Fourier test and would correspond to 369. It is included as a negative control. For every n ≥ 32 the proved lower bound is 3n−2⌈log₂ n⌉−11 for some permutation.
* For every n ≥ 262144, `tenPlan` instantiates the Track 82 family with r = 3⌊n/512⌋ and k = 13⌊n/512⌋. Its permutation is even, its backward map is its inverse, and every clean implementation costs at least 2n+10⌊n/512⌋−2. At the threshold this gives 529406 versus 528894. The uniform specification inherits noncomputable choices. No running-time bound or priority claim is asserted.

## Inversion

Every permutation with Track 67 MC at most s has inverse degree at most s+1. The chain on 2s+1 coordinates attains equality for every s ≥ 0. For s ≥ 1 and 2 ≤ d ≤ s+1 the inverse output rank is at most s and the Boyar–Find expression is at most 2s−1. The same upper bound holds for the Track 61 expression on every nonzero inverse affine-output subspace satisfying `Gap d A` with A ≥ 1. Its relaxed arithmetic bound of 2s requires A+d ≤ 3s+1 and A ≤ 2s at d = 2. These cap the methods' certificates. They place no such upper bound on the cost of inversion itself.

## Complete component types

The following is the output of Lean's `#check @` for each component, in capstone order, with binder types and proof terms enabled.

```lean
@RhoFloor.Track87.sym_invariant : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  [inst : Fintype V] [inst_1 : Fintype I] {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ}
  (H : RhoFloor.Track87.Information P B) {g : Equiv.Perm V},
  g ∈ RhoFloor.Track87.autos G D → ∀ (S : Set V), RhoFloor.Track87.sym H (⇑g '' S) = RhoFloor.Track87.sym H S
@RhoFloor.Track87.sym_total : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  [inst : Fintype V] [inst_1 : Fintype I] {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ}
  (H : RhoFloor.Track87.Information P B), RhoFloor.Track87.sym H Set.univ = ↑(Fintype.card I) * B
@RhoFloor.Track87.sym_sub : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  [inst : Fintype V] [inst_1 : Fintype I] {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ}
  (H : RhoFloor.Track87.Information P B) (S U : Set V),
  RhoFloor.Track87.sym H (S ∪ U) + RhoFloor.Track87.sym H (S ∩ U) ≤ RhoFloor.Track87.sym H S + RhoFloor.Track87.sym H U
@RhoFloor.Track87.sym_common : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  [inst : Fintype V] [inst_1 : Fintype I] {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ}
  (H : RhoFloor.Track87.Information P B) (S U : Set V),
  RhoFloor.Track87.sym H (S ∪ U) +
      RhoFloor.Track87.mass (RhoFloor.Track87.demands G D S ∩ RhoFloor.Track87.demands G D U) * B ≤
    RhoFloor.Track87.sym H S + RhoFloor.Track87.sym H U
@RhoFloor.Track87.sym_partition : ∀ {V E I J M Y : Type} {G : RhoFloor.Track87.Pairs V E}
  {D : RhoFloor.Track87.Pairs V I} [inst : Fintype V] [inst_1 : Fintype I] {T : ℕ}
  {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ} (H : RhoFloor.Track87.Information P B) [inst_2 : Fintype E]
  [inst_3 : Fintype J] (p : V → J),
  ∑ j : J, RhoFloor.Track87.sym H {v : V | p v = j} ≤ RhoFloor.Track87.sym H Set.univ + RhoFloor.Track87.crossing G p
@RhoFloor.Track87.alternating_floor : ∀ {n d : ℕ} {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)}
  {K : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube n)},
  2 ≤ d →
    f ∈ RhoFloor.Track58.RM (RhoFloor.Track67.Cube n) d →
      RhoFloor.Track87.Flat K f →
        (1 / 2) ^ (n + 2 - Module.finrank RhoFloor.Track67.B ↥K - d) ≤ RhoFloor.Track58.bias d f
RhoFloor.Track87.inputs_rm : ∀ (n : ℕ), RhoFloor.Track67.inputs n ≤ RhoFloor.Track58.RM (RhoFloor.Track67.Cube n) 1
@RhoFloor.Track87.boyar_find : ∀ {n d s : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  1 ≤ s →
    RhoFloor.Track67.MC ⇑F ≤ s →
      2 ≤ d →
        d ≤ s + 1 →
          have W := RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑(Equiv.symm F));
          RhoFloor.Track61.capacity W d ≤ s ∧ RhoFloor.Track61.capacity W d + d - 2 ≤ 2 * s - 1
@RhoFloor.Track87.middle_arithmetic : ∀ {d s A r : ℕ},
  1 ≤ s →
    2 ≤ d →
      d ≤ s + 1 →
        r ≤ s →
          (A + d ≤ 2 * s + 2 → r + d - 3 + (A + d - 1) / d ≤ 2 * s - 1) ∧
            (A + d ≤ 3 * s + 1 → (d = 2 → A ≤ 2 * s) → r + d - 3 + (A + d - 1) / d ≤ 2 * s)
@RhoFloor.Track87.inverse_middle : ∀ {n d s A : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track67.MC ⇑F ≤ s →
    ∀ O ≤ RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(Equiv.symm F)),
      RhoFloor.Track58.Gap d A O →
        1 ≤ s →
          1 ≤ RhoFloor.Track67.dim O →
            1 ≤ A →
              2 ≤ d →
                d ≤ s + 1 →
                  RhoFloor.Track67.dim O ≤ s ∧
                    A + d ≤ 2 * s + 2 ∧
                      RhoFloor.Track67.dim O + d - 3 + (A + d - 1) / d ≤ 2 * s - 1 ∧
                        ∀ (C : RhoFloor.Track58.Circuit (RhoFloor.Track67.Cube n)),
                          O ≤ RhoFloor.Track58.wires C.gates →
                            RhoFloor.Track67.dim O + d - 3 + (A + d - 1) / d ≤ C.mcSize
@RhoFloor.Track87.piece_degree : ∀ {n s : ℕ} {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  RhoFloor.Track87.Piece n s f → f ∈ RhoFloor.Track67.inputs n ^ (s + 1)
@RhoFloor.Track87.root_blade : ∀ {n s : ℕ} {a f g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  a ∈ RhoFloor.Track67.inputs n →
    RhoFloor.Track87.Piece n s f →
      RhoFloor.Track87.Piece n s g →
        RhoFloor.Track87.mux a f g ∈ RhoFloor.Track67.inputs n ^ (s + 2) ∧
          a * RhoFloor.Track87.mux a f g ∈ RhoFloor.Track67.inputs n ^ (s + 2)
RhoFloor.Track87.no_closed_hyperplane : (∀ (i : Fin 16),
    List.count (↑i) (List.flatMap (fun (p : ℕ × ℕ) => [p.1, p.2]) RhoFloor.Track87.matching) = 1) ∧
  (RhoFloor.Track87.matching.all fun (p : ℕ × ℕ) => [1, 2, 4, 8].contains (p.1 ^^^ p.2)) = true ∧
    ∀ (mask : Fin 16),
      ↑mask ≠ 0 → (RhoFloor.Track87.matching.any fun (p : ℕ × ℕ) => (p.1 ^^^ p.2) &&& ↑mask != 0) = true
@RhoFloor.Track87.rectangle : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  {T : ℕ} (P : RhoFloor.Track87.Protocol G D M Y T) (S : Set V) (x y : I → M),
  (∀ t ∈ RhoFloor.Track87.packets P S T, P.send t x = P.send t y) → ∀ i ∈ RhoFloor.Track87.demands G D S, x i = y i
@RhoFloor.Track87.info_mono : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} [inst : Fintype I] {B : ℝ} (H : RhoFloor.Track87.Information P B)
  {A C : Set I} {U W : Set ℕ}, A ⊆ C → U ⊆ W → H.H A U ≤ H.H C W
@RhoFloor.Track87.determined : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} [inst : Fintype I] {B : ℝ} (H : RhoFloor.Track87.Information P B)
  (S : Set V),
  ∀ A ⊆ RhoFloor.Track87.demands G D S, H.H A (RhoFloor.Track87.packets P S T) ≤ RhoFloor.Track87.entropy H S
@RhoFloor.Track87.forced_entropy : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E}
  {D : RhoFloor.Track87.Pairs V I} {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} [inst : Fintype I] {B : ℝ}
  (H : RhoFloor.Track87.Information P B) (S : Set V), RhoFloor.Track87.forced G D S * B ≤ RhoFloor.Track87.entropy H S
@RhoFloor.Track87.total_entropy : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} [inst : Fintype I] {B : ℝ} (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.entropy H Set.univ = ↑(Fintype.card I) * B
@RhoFloor.Track87.entropy_shannon : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E}
  {D : RhoFloor.Track87.Pairs V I} {T : ℕ} {P : RhoFloor.Track87.Protocol G D M Y T} [inst : Fintype I] {B : ℝ}
  (H : RhoFloor.Track87.Information P B) (S U : Set V),
  RhoFloor.Track87.entropy H (S ∪ U) + RhoFloor.Track87.entropy H (S ∩ U) ≤
      RhoFloor.Track87.entropy H S + RhoFloor.Track87.entropy H U ∧
    RhoFloor.Track87.entropy H (S ∪ U) +
        RhoFloor.Track87.mass (RhoFloor.Track87.demands G D S ∩ RhoFloor.Track87.demands G D U) * B ≤
      RhoFloor.Track87.entropy H S + RhoFloor.Track87.entropy H U
@RhoFloor.Track87.cover_wall : ∀ {V E I J : Type} [inst : Fintype E] [inst_1 : Fintype I] [inst_2 : Fintype J]
  (G : RhoFloor.Track87.Pairs V E) (D : RhoFloor.Track87.Pairs V I) {c : ℝ} [Fintype V] (C : J → Set V),
  RhoFloor.Track87.CutBound G D c →
    0 < Fintype.card E →
      1 < RhoFloor.Track87.multiplicity G C →
        0 < RhoFloor.Track87.excess G D C →
          RhoFloor.Track87.eta c ≤ 1 ∧
            c *
                ((RhoFloor.Track87.multiplicity G C - 1) /
                  (RhoFloor.Track87.multiplicity G C - RhoFloor.Track87.eta c)) ≤
              RhoFloor.Track87.ratio G D C
@RhoFloor.Track87.half_wall : ∀ {V E I J : Type} [inst : Fintype E] [inst_1 : Fintype I] [inst_2 : Fintype J]
  (G : RhoFloor.Track87.Pairs V E) (D : RhoFloor.Track87.Pairs V I) {c : ℝ} [Fintype V] (C : J → Set V),
  RhoFloor.Track87.CutBound G D c →
    0 ≤ c →
      0 < Fintype.card E →
        2 ≤ RhoFloor.Track87.multiplicity G C → 0 < RhoFloor.Track87.excess G D C → c / 2 ≤ RhoFloor.Track87.ratio G D C
@RhoFloor.Track87.centered_wall : ∀ {V E I : Type} [inst : Fintype E] [inst_1 : Fintype I]
  (G : RhoFloor.Track87.Pairs V E) (D : RhoFloor.Track87.Pairs V I) {c : ℝ} [inst_2 : Fintype V] (C : V → Set V),
  RhoFloor.Track87.CutBound G D c →
    0 ≤ c →
      0 < Fintype.card E →
        (∀ (v : V), v ∈ C v) →
          0 < RhoFloor.Track87.excess G D C →
            2 ≤ RhoFloor.Track87.multiplicity G C ∧ c / 2 ≤ RhoFloor.Track87.ratio G D C
@RhoFloor.Track87.degree_bound : ∀ {V E : Type} [inst : Fintype E] (G : RhoFloor.Track87.Pairs V E) [inst_1 : Fintype V]
  {d : ℝ},
  (∀ (v : V), RhoFloor.Track87.touch G {v} ≤ d) →
    ∀ (S : Set V), RhoFloor.Track87.touch G S ≤ d * RhoFloor.Track87.size S
@RhoFloor.Track87.expander_wall : ∀ {V E I J : Type} [inst : Fintype E] [inst_1 : Fintype I] [inst_2 : Fintype J]
  (G : RhoFloor.Track87.Pairs V E) (D : RhoFloor.Track87.Pairs V I) {c : ℝ} [inst_3 : Fintype V] (p : V → J) {d φ : ℝ},
  0 < d →
    (∀ (v : V), RhoFloor.Track87.touch G {v} ≤ d) →
      0 ≤ φ →
        (∀ (S : Set V),
            2 * RhoFloor.Track87.size S ≤ ↑(Fintype.card V) →
              φ * RhoFloor.Track87.size S ≤ RhoFloor.Track87.edgeCut G S) →
          RhoFloor.Track87.CutBound G D c →
            0 ≤ c →
              (0 < RhoFloor.Track87.excess G D fun (j : J) => {v : V | p v = j}) →
                φ / (2 * d) * c ≤ RhoFloor.Track87.ratio G D fun (j : J) => {v : V | p v = j}
@RhoFloor.Track87.separated_cut : ∀ {V E : Type} (G : RhoFloor.Track87.Pairs V E) (S : Set V) (u v : V),
  RhoFloor.Track87.profile G S u ≠ RhoFloor.Track87.profile G S v ↔
    ∃ (T : Set V), u ∈ T ∧ v ∉ T ∧ ∀ (e : E), G.l e ∉ S → G.r e ∉ S → (G.l e ∈ T ↔ G.r e ∈ T)
@RhoFloor.Track87.ends_forced : ∀ {V E : Type} (G : RhoFloor.Track87.Pairs V E) (S : Set V) {u v : V},
  u ≠ v → u ∈ S ∨ v ∈ S → RhoFloor.Track87.profile G S u ≠ RhoFloor.Track87.profile G S v
@RhoFloor.Track87.touch_exact : ∀ {V E : Type} [inst : Fintype E] (G : RhoFloor.Track87.Pairs V E) (S : Set V),
  RhoFloor.Track87.crossing G (RhoFloor.Track87.profile G S) = RhoFloor.Track87.touch G S
@RhoFloor.Track87.partition_cuts : ∀ {V E J : Type} [inst : Fintype E] [inst_1 : Fintype J]
  (G : RhoFloor.Track87.Pairs V E) (p : V → J),
  ∑ j : J, RhoFloor.Track87.edgeCut G {v : V | p v = j} = 2 * RhoFloor.Track87.crossing G p
@RhoFloor.Track87.partition_touch : ∀ {V E J : Type} [inst : Fintype E] [inst_1 : Fintype J]
  (G : RhoFloor.Track87.Pairs V E) (p : V → J),
  ∑ j : J, RhoFloor.Track87.touch G {v : V | p v = j} = ↑(Fintype.card E) + RhoFloor.Track87.crossing G p
@RhoFloor.Track87.partition_bound : ∀ {V E I J : Type} [inst : Fintype E] [inst_1 : Fintype I] [Fintype J]
  (G : RhoFloor.Track87.Pairs V E) (D : RhoFloor.Track87.Pairs V I) {c : ℝ},
  RhoFloor.Track87.CutBound G D c → ∀ (p : V → J), c * RhoFloor.Track87.crossing D p ≤ RhoFloor.Track87.crossing G p
@RhoFloor.Track87.subset_bound : ∀ {V E I : Type} [inst : Fintype E] [inst_1 : Fintype I]
  (G : RhoFloor.Track87.Pairs V E) (D : RhoFloor.Track87.Pairs V I) [Fintype V] {c : ℝ},
  RhoFloor.Track87.CutBound G D c → ∀ (S : Set V), c * RhoFloor.Track87.forced G D S ≤ RhoFloor.Track87.touch G S
@RhoFloor.Track87.normalization : ∀ {V E I : Type} [inst : Fintype E] [inst_1 : Fintype I]
  (G : RhoFloor.Track87.Pairs V E) (D : RhoFloor.Track87.Pairs V I) [Fintype V] {c : ℝ},
  RhoFloor.Track87.CutBound G D c → c * ↑(Fintype.card I) ≤ ↑(Fintype.card E)
@RhoFloor.Track87.detects_three : ∀ {n k : ℕ},
  k + 5 ≤ n →
    RhoFloor.Track72.bits n 1 k + 2 ≤ n.choose 3 →
      3 * (RhoFloor.Track72.bits n 1 k + n + 3) ≤ 4 * 2 ^ (n - k - 4) →
        ∃ (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
          RhoFloor.Track67.Layout.Detects F 3 k ∧ 2 * n + k - 5 ≤ RhoFloor.Track67.Tclean F
RhoFloor.Track87.detection_endpoints : (∃ (F : Equiv.Perm (RhoFloor.Track67.Cube 28)),
    RhoFloor.Track67.Layout.Detects F 3 14 ∧ 65 ≤ RhoFloor.Track67.Tclean F) ∧
  ∃ (F : Equiv.Perm (RhoFloor.Track67.Cube 128)),
    RhoFloor.Track67.Layout.Detects F 3 109 ∧ 360 ≤ RhoFloor.Track67.Tclean F
@RhoFloor.Track87.near_three : ∀ {n : ℕ},
  32 ≤ n →
    ∃ (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
      RhoFloor.Track67.Layout.Detects F 3 (n - (2 * Nat.clog 2 n + 6)) ∧
        3 * n - (2 * Nat.clog 2 n + 11) ≤ RhoFloor.Track67.Tclean F
@RhoFloor.Track87.rows : ∀ {n q : ℕ},
  512 * q ≤ n → 10 * Nat.clog 2 n + 119 ≤ q → 2 ^ (2 * (13 * q)) * RhoFloor.Track67.width n ≤ n.choose (3 * q)
@RhoFloor.Track87.tags : ∀ {n q : ℕ},
  n ≤ 512 * (q + 1) → (RhoFloor.Track67.ball n (13 * q + 1)).card ≤ 2 ^ (1749 * q / 20 + 26)
@RhoFloor.Track87.room : ∀ {q m b L w : ℕ},
  28 ≤ m →
    6 * m + 43 ≤ q →
      2269 * q / 20 + m + 18 < m * b →
        m * b ≤ 2269 * q / 20 + 2 * m + 18 →
          L = (35 * b + 18) / 19 →
            w = (11 * m + 4) / 5 → 2 * (13 * q + 1) < (L - b) * (w / 8 + 1) ∧ L * w + 45 * q + 5 ≤ 512 * q
@RhoFloor.Track87.ten_family : ∀ {n : ℕ} (hn : 262144 ≤ n),
  have L := RhoFloor.Track87.tenPlan hn;
  L.backward = L.family⁻¹ ∧
    Equiv.Perm.sign L.family = 1 ∧
      2 * n + 10 * (n / 512) - 2 ≤ RhoFloor.Track67.Tclean L.family ∧
        ∀ (C : RhoFloor.Track67.CleanToffoliCircuit n), C.computes ⇑L.family → 2 * n + 10 * (n / 512) - 2 ≤ C.toffolis
RhoFloor.Track87.endpoints : 2 * 262144 + 10 * (262144 / 512) - 2 = 529406 ∧
  2 * 262144 + 9 * (262144 / 512) - 2 = 528894
RhoFloor.Track87.chain_injective : ∀ (s : ℕ), Function.Injective (RhoFloor.Track87.chainMap s)
RhoFloor.Track87.chain_cost : ∀ (s : ℕ), RhoFloor.Track67.MC ⇑(RhoFloor.Track87.FeistelChain s) ≤ s
RhoFloor.Track87.chain_sharp : ∀ (s : ℕ),
  RhoFloor.Track67.MC ⇑(RhoFloor.Track87.FeistelChain s) = s ∧
    RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(Equiv.symm (RhoFloor.Track87.FeistelChain s))) ≤
        RhoFloor.Track67.inputs (2 * s + 1) ^ (s + 1) ∧
      RhoFloor.Track67.coords ⇑(Equiv.symm (RhoFloor.Track87.FeistelChain s))
          ⟨2 * s, RhoFloor.Track87.chain_sharp._proof_2 s⟩ ∉
        RhoFloor.Track67.inputs (2 * s + 1) ^ s
@RhoFloor.Track87.cubic_weight : ∀ {n : ℕ},
  3 ≤ n →
    ∀ {a : RhoFloor.Track87.Coeffs n},
      a ≠ 0 →
        2 ^ (n - 3) ≤ (RhoFloor.Track87.ones (RhoFloor.Track87.cubicWord a)).card ∧
          2 ^ (n - 3) + (RhoFloor.Track87.ones (RhoFloor.Track87.cubicWord a)).card ≤ 2 ^ n
@RhoFloor.Track87.fourier_count : ∀ {n w b : ℕ},
  3 ≤ n →
    8 * b ≤ w →
      8 * b + w ≤ 2 ^ n →
        0 < b →
          ↑{f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n) |
                    RhoFloor.Track87.blind f ∧ (RhoFloor.Track87.ones f).card = w}.card *
              2 ^ n.choose 3 ≤
            ↑((2 ^ n).choose w) + 2 ^ n.choose 3 * ((2 ^ n + 1) * ↑((2 ^ n).choose w) * Real.exp (-↑b))
RhoFloor.Track87.primal_feasible : RhoFloor.Track87.feasible RhoFloor.Track87.primal
RhoFloor.Track87.heawood_dual : ∀ (x : ℕ → ℝ),
  x 21 + x 86 ≤ x 46 + x 48 →
    4 * x 0 + x 48 ≤ 2 * x 15 →
      x 86 + x 126 ≤ x 109 + x 125 →
        4 * x 0 + x 27 ≤ x 1 + x 6 →
          x 6 + x 46 ≤ 2 * x 21 →
            28 * x 0 ≤ x 27 →
              x 46 + x 125 ≤ 2 * x 86 →
                x 145 ≤ 28 * x 0 →
                  x 11 + 4 * x 15 ≤ x 145 + 12 →
                    28 * x 0 ≤ x 131 →
                      x 109 + x 131 ≤ 2 * x 126 →
                        x 48 + x 109 ≤ 2 * x 86 → x 1 + x 15 ≤ 2 * x 11 → 14 * x 1 ≤ x 145 + 21 → x 0 ≤ 9 / 32
RhoFloor.Track87.lp_ceiling : ∀ (x : ℕ → ℝ), RhoFloor.Track87.feasible x → x 0 ≤ 9 / 32
RhoFloor.Track87.heawood_optimum : IsGreatest {b : ℝ | ∃ (x : ℕ → ℝ), RhoFloor.Track87.feasible x ∧ x 0 = b} (9 / 32) ∧
  RhoFloor.Track87.primal 0 = 9 / 32 ∧
    RhoFloor.Track87.primal 145 = 63 / 8 ∧
      RhoFloor.Track87.primal 1 = 33 / 16 ∧
        RhoFloor.Track87.primal 11 = 25 / 8 ∧
          RhoFloor.Track87.primal 15 = 67 / 16 ∧ 1 / 48 * 12 + 1 / 672 * 21 = 9 / 32 ∧ 9 / 32 < 1 / 3
RhoFloor.Track87.heawood_graph : (RhoFloor.Track87.heawoodPairs true).length = 21 ∧
  (RhoFloor.Track87.heawoodPairs false).length = 28 ∧
    ((RhoFloor.Track87.heawoodPairs false).all fun (ij : ℕ × ℕ) =>
          (List.range 7).any fun (j : ℕ) =>
            (List.range 7).any fun (i : ℕ) =>
              RhoFloor.Track87.incidence ij.1 j && RhoFloor.Track87.incidence i j &&
                RhoFloor.Track87.incidence i ij.2) =
        true ∧
      RhoFloor.Track87.heawoodCut true 1419 = 6 ∧ RhoFloor.Track87.heawoodCut false 1419 = 18
RhoFloor.Track87.incidence_tables : List.map
      (fun (i : Fin 21) => (↑(RhoFloor.Track87.cage.l i), ↑(RhoFloor.Track87.cage.r i) - 7)) (List.finRange 21) =
    RhoFloor.Track87.heawoodPairs true ∧
  List.map (fun (i : Fin 28) => (↑(RhoFloor.Track87.farPairs.l i), ↑(RhoFloor.Track87.farPairs.r i) - 7))
        (List.finRange 28) =
      RhoFloor.Track87.heawoodPairs false ∧
    (∀ (i : Fin 21), ↑(RhoFloor.Track87.cage.r i) ≥ 7) ∧ ∀ (i : Fin 28), ↑(RhoFloor.Track87.farPairs.r i) ≥ 7
@RhoFloor.Track87.relabel_sym : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B) (m u a b e f d c : ℕ),
  (∀ (i : Fin (13 + 1)), RhoFloor.Track87.entry 13 b (RhoFloor.Track87.entry 13 a i) = i) →
    (∀ (i : Fin (20 + 1)), RhoFloor.Track87.entry 20 f (RhoFloor.Track87.entry 20 e i) = i) →
      (∀ (i : Fin (27 + 1)), RhoFloor.Track87.entry 27 c (RhoFloor.Track87.entry 27 d i) = i) →
        (∀ (i : Fin (20 + 1)), RhoFloor.Track87.aligned RhoFloor.Track87.cage a e i) →
          (∀ (i : Fin (27 + 1)), RhoFloor.Track87.aligned RhoFloor.Track87.farPairs a d i) →
            (∀ (i : Fin 14), m.testBit ↑i = u.testBit ↑(RhoFloor.Track87.entry 13 a i)) →
              RhoFloor.Track87.sym H (RhoFloor.Track87.cluster u) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster m)
@RhoFloor.Track87.leaf_program : ∀ {n : ℕ} (S : Finset (RhoFloor.Track67.Cube n)),
  2 ≤ S.card →
    ∃ (P : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)),
      RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) (S.card - 2) P ∧
        ∃ (g : RhoFloor.Track67.Cube n → RhoFloor.Track67.Cube n),
          (∀ (x : RhoFloor.Track67.Cube n), g x ∈ S) ∧
            (∀ x ∈ S, g x = x) ∧
              (∃ (i : Fin n), ∀ (x : RhoFloor.Track67.Cube n), g x i = x i) ∧
                ∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)), f ∘ g ∈ P
@RhoFloor.Track87.product_cost : ∀ {X I : Type} {S : RhoFloor.Track67.Space X},
  1 ≤ S →
    ∀ (t : Finset I) (a : I → RhoFloor.Track67.Word X),
      (∀ i ∈ t, a i ∈ S) →
        ∃ (P : RhoFloor.Track67.Space X), RhoFloor.Track67.Program S (t.card - 1) P ∧ ∏ i ∈ t, a i ∈ P
@RhoFloor.Track87.indicator : ∀ {n : ℕ} (S : Finset (RhoFloor.Track67.Cube n)),
  2 ≤ n →
    2 ≤ S.card →
      RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) (n + S.card - 4) fun (x : RhoFloor.Track67.Cube n) =>
        if x ∈ S then 1 else 0
@RhoFloor.Track87.expansion : ∀ {n : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  f = ∑ t : Finset (Fin n), (∑ x : RhoFloor.Track67.Cube n, f x * ∏ i ∈ tᶜ, (1 + x i)) • RhoFloor.Track67.Mono t
@RhoFloor.Track87.inverse_degree : ∀ {n s : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track67.MC ⇑F ≤ s →
    RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(Equiv.symm F)) ≤ RhoFloor.Track67.inputs n ^ (s + 1)
@RhoFloor.Track87.inverse_joint_rank : ∀ {n s : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track67.MC ⇑F ≤ s →
    RhoFloor.Track67.dim (RhoFloor.Track67.inputs n ⊔ RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(Equiv.symm F))) ≤
      n + 1 + s
@RhoFloor.Track87.inverse_kernel : ∀ {n s : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track67.MC ⇑F ≤ s →
    ∃ (K : Submodule RhoFloor.Track67.B (RhoFloor.Track67.Cube n)),
      n ≤ Module.finrank RhoFloor.Track67.B ↥K + 2 * s ∧
        ∀ f ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(Equiv.symm F)), RhoFloor.Track87.Flat K f
RhoFloor.Track87.primal_check : RhoFloor.Track87.lpRows.length = 6074 ∧
  RhoFloor.Track87.lpRows.all RhoFloor.Track87.rowCheck = true
@RhoFloor.Track87.label8350 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 8350) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 435)
@RhoFloor.Track87.label8606 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 8606) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1438)
@RhoFloor.Track87.label9630 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 9630) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 3870)
@RhoFloor.Track87.label10142 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 10142) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 3871)
@RhoFloor.Track87.label286 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 286) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 158)
@RhoFloor.Track87.label3998 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 3998) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 3871)
@RhoFloor.Track87.label12190 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 12190) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 3935)
@RhoFloor.Track87.label10398 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 10398) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1438)
@RhoFloor.Track87.label10654 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 10654) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1950)
@RhoFloor.Track87.label128 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 128) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label136 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 136) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 130)
@RhoFloor.Track87.label8212 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 8212) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 138)
@RhoFloor.Track87.label85 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 85) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 30)
@RhoFloor.Track87.label1281 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1281) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 138)
@RhoFloor.Track87.label2066 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 2066) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 138)
@RhoFloor.Track87.label4672 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 4672) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 138)
@RhoFloor.Track87.label8228 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 8228) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 138)
@RhoFloor.Track87.label2 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 2) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label4 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 4) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label8 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 8) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label16 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 16) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label32 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 32) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label64 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 64) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label256 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 256) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label512 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 512) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label1024 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1024) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label2048 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 2048) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label4096 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 4096) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.label8192 : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 8192) = RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1)
@RhoFloor.Track87.binomial_mode : ∀ {N w : ℕ} {p q : ℝ},
  0 < p → 0 < q → p + q = 1 → w < N → ↑N * p = ↑w → 1 ≤ (↑N + 1) * (↑(N.choose w) * p ^ w * q ^ (N - w))
@RhoFloor.Track87.decay : ∀ {N w : ℕ} {p q : ℝ},
  0 < p →
    0 < q →
      p + q = 1 →
        ∀ {m : ℕ}, N = 8 * m → ↑N * p = ↑w → ∀ {b : ℕ}, 8 * b ≤ w → 8 * b + w ≤ N → (q ^ 2 + p ^ 2) ^ m ≤ Real.exp (-↑b)
@RhoFloor.Track87.ones_injective : ∀ {X : Type} [inst : Fintype X], Function.Injective RhoFloor.Track87.ones
@RhoFloor.Track87.orbit_bound : ∀ {n : ℕ} (g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n))
  (bad : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n) → Prop),
  have Z := {F : Equiv.Perm (RhoFloor.Track67.Cube n) | bad (g ∘ ⇑F)};
  have D :=
    {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n) |
      bad f ∧ (RhoFloor.Track87.ones f).card = (RhoFloor.Track87.ones g).card};
  Z.card * (2 ^ n).choose (RhoFloor.Track87.ones g).card ≤ D.card * Fintype.card (Equiv.Perm (RhoFloor.Track67.Cube n))
@RhoFloor.Track87.avoid : ∀ {n k : ℕ} (bad : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n) → Prop),
  (∀ g ∈ RhoFloor.Track87.pool n k,
      2 ^ RhoFloor.Track72.bits n 1 k *
          {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n) |
              bad f ∧ (RhoFloor.Track87.ones f).card = (RhoFloor.Track87.ones g).card}.card <
        (2 ^ n).choose (RhoFloor.Track87.ones g).card) →
    ∃ (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
      ∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
        RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑F)) k f → bad f → f ∈ 1
@RhoFloor.Track87.phase_lower : ∀ {n k j : ℕ},
  k + 1 ≤ n →
    2 ^ (RhoFloor.Track72.bits n 1 k + RhoFloor.Track72.bits n 1 j) < (2 ^ n).choose (2 ^ (n - (k + 1))) →
      ∃ (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
        RhoFloor.Track67.Separated F j k ∧ n + j + k ≤ RhoFloor.Track67.Tclean F
@RhoFloor.Track87.balanced_lower : ∀ {n j : ℕ},
  1 ≤ n →
    n + 1 + RhoFloor.Track72.bits n 1 j + n + 1 ≤ 2 ^ n →
      ∃ (F : Equiv.Perm (RhoFloor.Track67.Cube n)), RhoFloor.Track67.Separated F j 0 ∧ n + j ≤ RhoFloor.Track67.Tclean F
RhoFloor.Track87.separated_endpoints : (∃ (F : Equiv.Perm (RhoFloor.Track67.Cube 9)),
    RhoFloor.Track67.Separated F 14 0 ∧ 23 ≤ RhoFloor.Track67.Tclean F ∧ 3 * 9 - 6 < 23) ∧
  ∃ (F : Equiv.Perm (RhoFloor.Track67.Cube 16)), RhoFloor.Track67.Separated F 239 0 ∧ 255 ≤ RhoFloor.Track67.Tclean F
RhoFloor.Track87.sign_add : ∀ (x y : RhoFloor.Track67.B),
  RhoFloor.Track87.signBit (x + y) = RhoFloor.Track87.signBit x * RhoFloor.Track87.signBit y
@RhoFloor.Track87.paired_slice : ∀ {X : Type} {p q : ℝ} {m : ℕ},
  0 < p →
    0 < q →
      p + q = 1 →
        ∀ (u : RhoFloor.Track67.Word X) (U : Finset X) (w i : ℕ),
          m ≤ {x ∈ U | u x = 1}.card →
            m ≤ {x ∈ U | u x = 0}.card → |RhoFloor.Track87.sliceSum p q u U w i| ≤ (q ^ 2 + p ^ 2) ^ m
@RhoFloor.Track87.slice_decay : ∀ {X : Type} {w m : ℕ} [inst : Fintype X] (u : RhoFloor.Track67.Word X),
  Fintype.card X = 8 * m →
    m ≤ (RhoFloor.Track87.ones u).card →
      m + (RhoFloor.Track87.ones u).card ≤ Fintype.card X →
        ∀ {b : ℕ},
          8 * b ≤ w →
            8 * b + w ≤ Fintype.card X →
              0 < b →
                |∑ t ∈ Finset.powersetCard w Finset.univ, RhoFloor.Track87.signBit (∑ x ∈ t, u x)| ≤
                  (↑(Fintype.card X) + 1) * ↑((Fintype.card X).choose w) * Real.exp (-↑b)
@RhoFloor.Track87.split_table : ∀ {m r : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (m + r))),
  RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs (m + r)) (2 * 2 ^ m + 2 ^ r - (m + r) - 2) f
@RhoFloor.Track87.phase_upper : ∀ {n j k : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  k + 2 ≤ n →
    RhoFloor.Track67.Separated F j k → j < min (n + 2 ^ (n - (k + 1)) - 4) (2 * 2 ^ (n / 2) + 2 ^ (n - n / 2) - n - 2)
@RhoFloor.Track87.crash : ∀ {n j : ℕ},
  3 ≤ n →
    ∀ (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
      RhoFloor.Track67.Separated F j (n - 3) → j < n - 2 ∧ n + j + (n - 3) ≤ 3 * n - 6
@RhoFloor.Track87.exponential_window : ∀ {m : ℕ},
  5 ≤ m →
    (∃ (F : Equiv.Perm (RhoFloor.Track67.Cube (2 * m))),
        RhoFloor.Track67.Separated F (2 ^ m - (2 * m + 1)) 0 ∧ 2 ^ m - 1 ≤ RhoFloor.Track67.Tclean F) ∧
      ∀ (G : Equiv.Perm (RhoFloor.Track67.Cube (2 * m))) (j : ℕ),
        RhoFloor.Track67.Separated G j 0 → j < 3 * 2 ^ m - 2 * m - 2
@RhoFloor.Track87.heawood_rate : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B), 0 ≤ B → B ≤ 9 / 32
RhoFloor.Track87.heawood_cut : ∀ s < 16384, RhoFloor.Track87.heawoodCut false s ≤ 3 * RhoFloor.Track87.heawoodCut true s
RhoFloor.Track87.tight_cut : IsLeast
  {x : ℝ |
    ∃ s < 16384,
      0 < RhoFloor.Track87.heawoodCut false s ∧
        x = ↑(RhoFloor.Track87.heawoodCut true s) / ↑(RhoFloor.Track87.heawoodCut false s)}
  (1 / 3)
RhoFloor.Track87.star_cut : RhoFloor.Track87.CutBound RhoFloor.Track87.star RhoFloor.Track87.routes 1 ∧
  RhoFloor.Track87.edgeCut RhoFloor.Track87.star {0} = 1 ∧ RhoFloor.Track87.edgeCut RhoFloor.Track87.routes {0} = 1
RhoFloor.Track87.star_example : (∀ (e : Fin 4),
    ∃ (j : Fin 3),
      RhoFloor.Track87.star.l e ∈ RhoFloor.Track87.leaves j ∨ RhoFloor.Track87.star.r e ∈ RhoFloor.Track87.leaves j) ∧
  RhoFloor.Track87.multiplicity RhoFloor.Track87.star RhoFloor.Track87.leaves = 5 / 4 ∧
    RhoFloor.Track87.excess RhoFloor.Track87.star RhoFloor.Track87.routes RhoFloor.Track87.leaves = 3 ∧
      RhoFloor.Track87.ratio RhoFloor.Track87.star RhoFloor.Track87.routes RhoFloor.Track87.leaves = 1 / 3 ∧
        RhoFloor.Track87.ratio RhoFloor.Track87.star RhoFloor.Track87.routes RhoFloor.Track87.leaves < 1 / 2
@RhoFloor.Track87.partition_capacity : ∀ {V E I M Y J : Type} {G : RhoFloor.Track87.Pairs V E}
  {D : RhoFloor.Track87.Pairs V I} {T : ℕ} [inst : Fintype I] {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ}
  (H : RhoFloor.Track87.Information P B) [inst_1 : Fintype J] [inst_2 : Fintype E] (p : V → J),
  ∑ j : J, RhoFloor.Track87.entropy H {v : V | p v = j} ≤
    RhoFloor.Track87.entropy H Set.univ + RhoFloor.Track87.crossing G p
@RhoFloor.Track87.deficit : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  {T : ℕ} [inst : Fintype I] {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ} (H : RhoFloor.Track87.Information P B)
  [inst_1 : Fintype E] [inst_2 : Fintype V],
  ∀ t ≤ T,
    ∃ (w : V → ℝ),
      ∑ v : V, w v = RhoFloor.Track87.paid H Set.univ t - ↑(Fintype.card I) * B ∧
        ∀ (S : Set V), (RhoFloor.Track87.view H S t + ∑ v : V, if v ∈ S then w v else 0) ≤ RhoFloor.Track87.paid H S t
@RhoFloor.Track87.affine_tree : ∀ {n s : ℕ} {P : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
  RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s P →
    ∀ (Q : ℕ → RhoFloor.Track67.Word (RhoFloor.Track67.Cube n) → Prop),
      (∀ (j : ℕ) (w a : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
          a ∈ RhoFloor.Track67.inputs n → Q (j + 1) (w * a) → Q (j + 1) (w * (1 + a)) → Q j w) →
        (∀ (w : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)), RhoFloor.Track87.onCell P w → Q s w) → Q 0 1
@RhoFloor.Track87.cell_push : ∀ {n s : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n))
  (w g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  g ∈ RhoFloor.Track67.inputs n →
    w ∈ RhoFloor.Track67.inputs n ^ s →
      RhoFloor.Track87.onCell (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑F)) w →
        (w * g) ∘ ⇑(Equiv.symm F) ∈ RhoFloor.Track67.inputs n ^ (s + 1)
@RhoFloor.Track87.tree_push : ∀ {n s : ℕ} {P : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
  (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s P →
    RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑F) ≤ P →
      ∀ g ∈ RhoFloor.Track67.inputs n, g ∘ ⇑(Equiv.symm F) ∈ RhoFloor.Track67.inputs n ^ (s + 1)
@RhoFloor.Track87.weights : ∀ {V E I M Y : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  {T : ℕ} [inst : Fintype I] [inst_1 : Fintype E] [inst_2 : Fintype V] {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ}
  (H : RhoFloor.Track87.Information P B),
  ∃ (w : V → ℝ),
    (∀ (v : V), 0 ≤ w v) ∧
      ∑ v : V, w v = RhoFloor.Track87.paid H Set.univ T - ↑(Fintype.card I) * B ∧
        ∀ (S : Set V), (RhoFloor.Track87.entropy H S + ∑ v : V, if v ∈ S then w v else 0) ≤ RhoFloor.Track87.paid H S T
@RhoFloor.Track87.vertex_capacity : ∀ {V E I M Y J : Type} {G : RhoFloor.Track87.Pairs V E}
  {D : RhoFloor.Track87.Pairs V I} {T : ℕ} [inst : Fintype I] [inst_1 : Fintype E] [Fintype V]
  {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ} (H : RhoFloor.Track87.Information P B) [inst_3 : Fintype J]
  (C : J → Set V),
  (∀ (v : V), ∃ (j : J), v ∈ C j) →
    ∑ j : J, RhoFloor.Track87.entropy H (C j) - RhoFloor.Track87.entropy H Set.univ ≤
      RhoFloor.Track87.load G C - ↑(Fintype.card E)
@RhoFloor.Track87.vertex_rate : ∀ {V E I M Y J : Type} {G : RhoFloor.Track87.Pairs V E} {D : RhoFloor.Track87.Pairs V I}
  {T : ℕ} [inst : Fintype I] [inst_1 : Fintype E] [Fintype V] {P : RhoFloor.Track87.Protocol G D M Y T} {B : ℝ}
  (H : RhoFloor.Track87.Information P B) [inst_3 : Fintype J] (C : J → Set V),
  (∀ (v : V), ∃ (j : J), v ∈ C j) → 0 < RhoFloor.Track87.excess G D C → B ≤ RhoFloor.Track87.ratio G D C
@RhoFloor.Track87.ones_comp : ∀ {X : Type} [inst : Fintype X] (f : RhoFloor.Track67.Word X) (e : Equiv.Perm X),
  RhoFloor.Track87.ones (f ∘ ⇑e) = Finset.map (Equiv.symm e).toEmbedding (RhoFloor.Track87.ones f)
@RhoFloor.Track87.weight_floor : ∀ {n d : ℕ} {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  f ∈ RhoFloor.Track58.RM (RhoFloor.Track67.Cube n) d → f ≠ 0 → 2 ^ n ≤ 2 ^ d * (RhoFloor.Track87.ones f).card
@RhoFloor.Track87.weight_interval : ∀ {n d : ℕ} {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  f ∈ RhoFloor.Track67.inputs n ^ d →
    d ≤ n → f ∉ 1 → 2 ^ (n - d) ≤ (RhoFloor.Track87.ones f).card ∧ 2 ^ (n - d) + (RhoFloor.Track87.ones f).card ≤ 2 ^ n
RhoFloor.Track87.cheap_count : ∀ (n k : ℕ),
  {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n) | RhoFloor.Track67.Cheap (RhoFloor.Track67.inputs n) k f}.card ≤
    2 ^ RhoFloor.Track72.bits n 1 k
RhoFloor.Track87.pool_count : ∀ (n k : ℕ), (RhoFloor.Track87.pool n k).card ≤ 2 ^ RhoFloor.Track72.bits n 1 k
@RhoFloor.Track87.pool_weight : ∀ {n k : ℕ} {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)},
  k + 1 ≤ n →
    f ∈ RhoFloor.Track87.pool n k →
      2 ^ (n - (k + 1)) ≤ (RhoFloor.Track87.ones f).card ∧ 2 ^ (n - (k + 1)) + (RhoFloor.Track87.ones f).card ≤ 2 ^ n
@RhoFloor.Track87.output_pull : ∀ {n k : ℕ} {f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)}
  (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
  RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑F)) k f →
    f ∉ 1 → ∃ g ∈ RhoFloor.Track87.pool n k, g ∘ ⇑F = f
@RhoFloor.Track87.indicator_mc : ∀ {n : ℕ} (S : Finset (RhoFloor.Track67.Cube n)),
  2 ≤ n →
    2 ≤ S.card →
      RhoFloor.Track72.mc (RhoFloor.Track72.scalar fun (x : RhoFloor.Track67.Cube n) => if x ∈ S then 1 else 0) ≤
        n + S.card - 4
@RhoFloor.Track87.table_mc : ∀ {n : ℕ} (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
  RhoFloor.Track72.mc (RhoFloor.Track72.scalar f) ≤ 2 * 2 ^ (n / 2) + 2 ^ (n - n / 2) - n - 2
@RhoFloor.Track87.universal_ceiling : ∀ {j k n : ℕ},
  2 ≤ n →
    ∀ (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
      RhoFloor.Track67.Separated F j k →
        j < min (n + 2 ^ (n - (min k (n - 2) + 1)) - 4) (2 * 2 ^ (n / 2) + 2 ^ (n - n / 2) - n - 2)
@RhoFloor.Track87.all_widths : ∀ {n : ℕ},
  10 ≤ n →
    (∃ (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
        RhoFloor.Track67.Separated F (2 ^ (n / 2) - (n + 1)) 0 ∧ 2 ^ (n / 2) - 1 ≤ RhoFloor.Track67.Tclean F) ∧
      (∀ (G : Equiv.Perm (RhoFloor.Track67.Cube n)) (j k : ℕ), RhoFloor.Track67.Separated G j k → j < 4 * 2 ^ (n / 2)) ∧
        2 ^ (n / 2) ≤ 2 * (2 ^ (n / 2) - (n + 1))
@RhoFloor.Track87.two_full : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  28 * B ≤ RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 213) ∧
    28 * B ≤ RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 3935)
@RhoFloor.Track87.shared : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  0 ≤ B →
    ∀ (a b c : ℕ),
      (∀ (v : Fin 14), c.testBit ↑v = (a.testBit ↑v || b.testBit ↑v)) →
        {i : Fin 28 | (RhoFloor.Track87.hit a i && RhoFloor.Track87.hit b i) = true}.card = 4 →
          4 * B + RhoFloor.Track87.sym H (RhoFloor.Track87.cluster c) ≤
            RhoFloor.Track87.sym H (RhoFloor.Track87.cluster a) + RhoFloor.Track87.sym H (RhoFloor.Track87.cluster b)
@RhoFloor.Track87.diamond : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B) (a b c d : ℕ),
  (∀ (v : Fin 14), a.testBit ↑v = (b.testBit ↑v && c.testBit ↑v) ∧ d.testBit ↑v = (b.testBit ↑v || c.testBit ↑v)) →
    RhoFloor.Track87.sym H (RhoFloor.Track87.cluster a) + RhoFloor.Track87.sym H (RhoFloor.Track87.cluster d) ≤
      RhoFloor.Track87.sym H (RhoFloor.Track87.cluster b) + RhoFloor.Track87.sym H (RhoFloor.Track87.cluster c)
@RhoFloor.Track87.five_blocks : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 130) + 4 * RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 138) ≤
    RhoFloor.Track87.sym H Set.univ + 12
@RhoFloor.Track87.singleton_blocks : ∀ {M Y : Type} {T : ℕ} {B : ℝ}
  {P : RhoFloor.Track87.Protocol RhoFloor.Track87.cage RhoFloor.Track87.farPairs M Y T}
  (H : RhoFloor.Track87.Information P B),
  14 * RhoFloor.Track87.sym H (RhoFloor.Track87.cluster 1) ≤ RhoFloor.Track87.sym H Set.univ + 21
```
