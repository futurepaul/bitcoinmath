# Track 117 verification brief

The master is a balanced conjunction of the following checked statements. Its leaves are direct references in module order. The [proof draft](TRACK117_PROOF_DRAFT.md) distinguishes unconditional results, hypotheses and finite evidence.

## Ordered signatures

```text
RhoFloor.Track117.read_support : ∀ {m : ℕ} (v : RhoFloor.Track117.Vec m), RhoFloor.Track117.readBits (RhoFloor.Track117.supp v) = v
RhoFloor.Track117.odd_distance_one : ∀ {m : ℕ} (A : RhoFloor.Track117.Generator m),   have u := ∅;   RhoFloor.Track117.oddAccept A u ∧ RhoFloor.Track117.oddAccept A {Sum.inr ()} ∧ (symmDiff u {Sum.inr ()}).card = 1
RhoFloor.Track117.description_short : ∀ (m : ℕ), 5 ≤ m → 2 * RhoFloor.Track117.descriptionBits m (RhoFloor.Track117.budget m) < m ^ 2
RhoFloor.Track117.entropy_integer : 16 ^ 16 < 2 ^ 6 * 15 ^ 15 ∧ 16 ^ 16 < 2 ^ 8 * 15 ^ 15
RhoFloor.Track117.entropy_bound : ∀ (m : ℕ), 5 ≤ m → 2 * (RhoFloor.Track117.smallWords m).card < 2 ^ m
RhoFloor.Track117.uniform_image : ∀ {m : ℕ} (x : Finset (Fin m)), x.Nonempty → ∀ (y : RhoFloor.Track117.Vec m), (RhoFloor.Track117.fiber x y).card * 2 ^ m ≤ 2 ^ m ^ 2
RhoFloor.Track117.bad_generators : ∀ (m : ℕ), 5 ≤ m → 2 * (RhoFloor.Track117.failures m).card < 2 ^ m ^ 2
RhoFloor.Track117.distance_even : ∀ {m : ℕ}, ∀ A ∉ RhoFloor.Track117.failures m, RhoFloor.Track117.good A
RhoFloor.Track117.identify : ∀ {m : ℕ} {P : RhoFloor.Track117.Supports m} {A B : RhoFloor.Track117.Generator m}, RhoFloor.Track117.fits P A → RhoFloor.Track117.fits P B → A = B
RhoFloor.Track117.systematic_diagonal : ∀ (m : ℕ), 5 ≤ m → ∀ (decode : (Fin (RhoFloor.Track117.descriptionBits m (RhoFloor.Track117.budget m)) → Bool) → RhoFloor.Track117.Supports m), ∃ A, RhoFloor.Track117.good A ∧ ∀ (d : Fin (RhoFloor.Track117.descriptionBits m (RhoFloor.Track117.budget m)) → Bool), ¬RhoFloor.Track117.fits (decode d) A
RhoFloor.Track117.erase_magnitude : ∀ {m s : ℕ} (w : RhoFloor.Track117.Wiring m s) (T : RhoFloor.Track117.Gates s ℝ), (∀ (v : Fin s) (a : Fin 3 → Bool), 0 ≤ T v a) → ∀ (i : Fin m) (y : RhoFloor.Track117.Vec m), 0 < RhoFloor.Track117.contraction w T i y ↔ RhoFloor.Track117.relation w (fun v a => decide (0 < T v a)) i y
RhoFloor.Track117.support_encoding : ∀ (m s : ℕ), Nonempty (RhoFloor.Track117.Wiring m s × RhoFloor.Track117.Gates s Bool ↪ Fin (RhoFloor.Track117.descriptionBits m s) → Bool)
RhoFloor.Track117.unrestricted_support_lower : ∀ (m : ℕ), 5 ≤ m → ∃ A, RhoFloor.Track117.good A ∧ ∀ (w : RhoFloor.Track117.Wiring m (RhoFloor.Track117.budget m)) (T : RhoFloor.Track117.Gates (RhoFloor.Track117.budget m) ℝ), (∀ (v : Fin (RhoFloor.Track117.budget m)) (a : Fin 3 → Bool), 0 ≤ T v a) → ¬RhoFloor.Track117.fits (fun i y => 0 < RhoFloor.Track117.contraction w T i y) A
RhoFloor.Track117.basis_certificate : ∀ {m : ℕ} {Z : Type} (A : RhoFloor.Track117.Generator m) (allow : Fin m → RhoFloor.Track117.Vec m → Z → Prop), RhoFloor.Track117.fits (fun i y => ∃ z, allow i y z) A ↔ ∃ list, (∀ (i : Fin m), allow i (A i) (list i)) ∧ ∀ (i : Fin m) (y : RhoFloor.Track117.Vec m) (z : Z), allow i y z → y = A i
RhoFloor.Track117.prefix_quantifiers : ∀ {m : ℕ} {D Z : Type} [Nonempty Z] [Nonempty D] [NeZero m] (pre : RhoFloor.Track117.Generator m → Prop) (allow : D → Fin m → RhoFloor.Track117.Vec m → Z → Prop), (∃ A, pre A ∧ RhoFloor.Track117.good A ∧ ∀ (d : D), ¬RhoFloor.Track117.fits (fun i y => ∃ z, allow d i y z) A) ↔ ∃ A, ∀ (x : Finset (Fin m)) (d : D) (list : Fin m → Z), ∃ i y z, pre A ∧ (x.Nonempty → 2 * m / 16 < x.card + (RhoFloor.Track117.supp (RhoFloor.Track117.generate A x)).card) ∧ (¬allow d i (A i) (list i) ∨ allow d i y z ∧ y ≠ A i)
RhoFloor.Track117.block_cost : ∀ (m : ℕ),   2 ≤ m →     have k := Nat.log 2 m;     have blocks := m / k + 1;     k * (blocks * (2 ^ k + m) + m) ≤ 5 * m ^ 2
RhoFloor.Track117.subset_extension : ∀ {m : ℕ} (A : RhoFloor.Track117.Generator m) (x : Finset (Fin m)), ∀ i ∈ x, RhoFloor.Track117.generate A x = A i + RhoFloor.Track117.generate A (x.erase i)
RhoFloor.Track117.block_assembly : ∀ {m : ℕ} {I : Type} (A : RhoFloor.Track117.Generator m) (parts : Finset I) (block : I → Finset (Fin m)), (↑parts).PairwiseDisjoint block → RhoFloor.Track117.generate A (parts.biUnion block) = ∑ i ∈ parts, RhoFloor.Track117.generate A (block i)
RhoFloor.Track117.signed_table : RhoFloor.Track113.volume 3 2 5 = 10 ∧ ∀ (w : Fin 32), RhoFloor.Track117.signed ↑w = if RhoFloor.Track117.hole ↑w = true then -1 else ↑(RhoFloor.Track117.ones ↑w).toNat
RhoFloor.Track117.unit_table : RhoFloor.Track113.volume 9 11 5 = 25 ∧ ∀ (w : Fin 32), RhoFloor.Track117.unitFive ↑w = (RhoFloor.Track117.ones ↑w).toNat
RhoFloor.Track117.exact_promise : ∀ (w : Fin 32), RhoFloor.Track117.hole ↑w = false → RhoFloor.Track117.signed ↑w = ↑(RhoFloor.Track117.unitFive ↑w) ∧ RhoFloor.Track117.unitFive ↑w ≤ 1
RhoFloor.Track117.all_cuts : (∀ m ∈ RhoFloor.Track117.singleCuts, RhoFloor.Track117.conflict m 1 (RhoFloor.Track117.witnesses m).2.1 = true) ∧   ∀ m ∈ RhoFloor.Track117.pairCuts,     match RhoFloor.Track117.witnesses m with     | (a, b, c) => (RhoFloor.Track117.conflict m a b && RhoFloor.Track117.conflict m a c && RhoFloor.Track117.conflict m b c) = true
RhoFloor.Track117.cut_coverage : ∀ (i j : Fin 5), 2 ^ ↑i ∈ RhoFloor.Track117.singleCuts ∧ (i ≠ j → 2 ^ ↑i + 2 ^ ↑j ∈ RhoFloor.Track117.pairCuts)
RhoFloor.Track117.incompatible : ∀ {m i j : ℕ}, RhoFloor.Track117.conflict m i j = true → ∀ {R : ℕ → Prop}, RhoFloor.Track117.Rectangle m R → ¬(R i ∧ R j)
RhoFloor.Track117.connected_required : ∀ {m : ℕ}, m ∈ RhoFloor.Track117.singleCuts ∨ m ∈ RhoFloor.Track117.pairCuts → ∀ (R : ℕ → Prop), (∀ (i : ℕ), RhoFloor.Track117.ones i = true → R i) → ¬RhoFloor.Track117.Rectangle m R
RhoFloor.Track117.binary_bridge_excluded : ∀ {m : ℕ}, m ∈ RhoFloor.Track117.pairCuts → ∀ (R : Bool → ℕ → Prop), (∀ (b : Bool), RhoFloor.Track117.Rectangle m (R b)) → (∀ (i : ℕ), RhoFloor.Track117.ones i = true → ∃ b, R b i) → False
RhoFloor.Track117.connected_cost : ∀ (q v e : ℕ), v ≤ e + 1 → 2 * e + q ≤ 3 * v → 3 * q - 5 ≤ RhoFloor.Track113.volume v e q
RhoFloor.Track117.cubic_cases : ∀ (c e : ℕ), 2 * e + 5 = 3 * (5 + c) → RhoFloor.Track113.volume (5 + c) e 5 < 25 → c = 0 ∧ e = 5 ∨ c = 2 ∧ e = 8
RhoFloor.Track117.returning_arm : ∀ (a b d : ℕ), a + b + d = 5 → 2 ≤ a ∧ 2 ≤ b → a = 2 ∨ b = 2
RhoFloor.Track117.parallel_arms : ∀ (a b c : ℕ), a + b + c = 5 → a ≤ b ∧ b ≤ c → 4 ≤ c ∨ (a, b, c) = (0, 2, 3) ∨ (a, b, c) = (1, 1, 3) ∨ (a, b, c) = (1, 2, 2)
RhoFloor.Track117.overlapping_triples : ∀ {α : Type} [inst : DecidableEq α] (a b c d : α), a ≠ b ∧ a ≠ c ∧ a ≠ d → {a, b, c} ≠ {b, c, d}
RhoFloor.Track117.ratio : 25 / 10 = 5 / 2 ∧ 17 / 7 < 5 / 2
RhoFloor.Track117.pair_design : ∀ {W : Type} [inst : Fintype W] (k r : ℕ), 4 ^ Fintype.card W * (Fintype.card W ^ 2 - r ^ 2) ^ k < (Fintype.card W ^ 2) ^ k → ∃ test, ∀ (a b : Finset W), r ≤ a.card → r ≤ b.card → ∃ i, (test i).1 ∈ a ∧ (test i).2 ∈ b
RhoFloor.Track117.linear_pair_budget : ∀ (L r c : ℕ), 0 < L → 4 * (L ^ 2 - r ^ 2) ^ c < (L ^ 2) ^ c → 4 ^ L * (L ^ 2 - r ^ 2) ^ (c * L) < (L ^ 2) ^ (c * L)
RhoFloor.Track117.xor_intersect : ∀ {W : Type} {k r : ℕ} (test : Fin k → W × W), (∀ (a b : Finset W), r ≤ a.card → r ≤ b.card → ∃ i, (test i).1 ∈ a ∧ (test i).2 ∈ b) → ∀ (a b : Finset W), r ≤ a.card → r ≤ b.card → (∃ w ∈ a, w ∈ b) ∨ ∃ i, (test i).1 ∈ a ∧ (test i).2 ∉ a ∧ (test i).1 ∉ b ∧ (test i).2 ∈ b
RhoFloor.Track117.one_component : ∀ {W I : Type} (valid : (W → Bool) → Prop), RhoFloor.Track117.Intersects valid → ∀ (group : W → I) (d : W → Bool), (∀ (i : I), valid fun w => decide (group w = i) && d w) → ∀ (x y : W), d x = true → d y = true → group x = group y
RhoFloor.Track117.common_component : ∀ {W X I : Type} [Nonempty I] (trace : X → W → Bool) (base : X) (group : W → I) (valid : (W → Bool) → Prop), RhoFloor.Track117.Intersects valid → (∀ (x : X) (i : I), valid fun w => decide (group w = i) && trace x w != trace base w) → ∃ i, ∀ (x : X) (w : W), group w ≠ i → trace x w = trace base w
RhoFloor.Track117.simultaneous_ci : ∀ {X I : Type} [inst : Fintype X] [inst_1 : Fintype I] (mass : X → ℝ), ∑ x, mass x = 1 → ∀ (event : I → X → ℝ) (base : X) (i : I), (∀ (j : I), j ≠ i → ∀ (x : X), event j x = event j base) → ∑ x, mass x * ∏ j, event j x = ∏ j, ∑ x, mass x * event j x
RhoFloor.Track117.local_deletion : ∀ {m : ℕ}, 3 < m → ∀ (project : RhoFloor.Track117.Vec m → RhoFloor.Track117.Vec 3), (∀ (x y : RhoFloor.Track117.Vec m), project (x - y) = project x - project y) → ∀ (x : RhoFloor.Track117.Vec m), ∃ y, y ≠ 0 ∧ project y = project x
RhoFloor.Track117.arm_support : ∀ (p : RhoFloor.Track117.Layout) (D : RhoFloor.Track113.Four), RhoFloor.Track117.Arm p D → ∃ r < 2 ^ 24, (RhoFloor.Track117.candidates5 p).testBit r = true ∧ ∀ (m : ℕ), (RhoFloor.Track117.maskProof p m).testBit r = true → D = RhoFloor.Track117.outsideMask m
RhoFloor.Track117.mask_member : ∀ (p : RhoFloor.Track117.Layout) (r : ℕ), (RhoFloor.Track117.classified p).testBit r = true → ∃ m ∈ RhoFloor.Track117.masks, (RhoFloor.Track117.maskProof p m).testBit r = true
RhoFloor.Track117.arm0 : RhoFloor.Track117.candidates5 (0, 1, 2, 3, 4) = 0
RhoFloor.Track117.arm1 : RhoFloor.Track117.candidates5 (0, 1, 3, 2, 4) = 0
RhoFloor.Track117.arm2 : RhoFloor.Track117.candidates5 (0, 1, 4, 2, 3) = 0
RhoFloor.Track117.arm3 : RhoFloor.Track117.candidates5 (0, 2, 1, 3, 4) = 0
RhoFloor.Track117.arm4 : RhoFloor.Track117.candidates5 (0, 2, 3, 1, 4) = 0
RhoFloor.Track117.arm5 : RhoFloor.Track117.candidates5 (0, 2, 4, 1, 3) = 0
RhoFloor.Track117.arm6 : RhoFloor.Track117.candidates5 (0, 3, 1, 2, 4) = 0
RhoFloor.Track117.arm7 : RhoFloor.Track117.candidates5 (0, 3, 2, 1, 4) = 0
RhoFloor.Track117.arm8 : RhoFloor.Track117.candidates5 (0, 3, 4, 1, 2) = 0
RhoFloor.Track117.arm9 : RhoFloor.Track117.candidates5 (0, 4, 1, 2, 3) = 0
RhoFloor.Track117.arm10 : RhoFloor.Track117.candidates5 (0, 4, 2, 1, 3) = 0
RhoFloor.Track117.arm11 : RhoFloor.Track117.candidates5 (0, 4, 3, 1, 2) = 0
RhoFloor.Track117.arm12 : RhoFloor.Track117.candidates5 (1, 0, 2, 3, 4) = 0
RhoFloor.Track117.arm13 : RhoFloor.Track117.candidates5 (1, 0, 3, 2, 4) = 0
RhoFloor.Track117.arm14 : RhoFloor.Track117.candidates5 (1, 0, 4, 2, 3) = 0
RhoFloor.Track117.arm15 : RhoFloor.Track117.candidates5 (1, 2, 3, 0, 4) = 0
RhoFloor.Track117.arm16 : RhoFloor.Track117.candidates5 (1, 2, 4, 0, 3) = 0
RhoFloor.Track117.arm17 : RhoFloor.Track117.candidates5 (1, 3, 2, 0, 4) = 0
RhoFloor.Track117.arm18 : RhoFloor.Track117.candidates5 (1, 3, 4, 0, 2) = 0
RhoFloor.Track117.arm19 : RhoFloor.Track117.candidates5 (1, 4, 2, 0, 3) = 0
RhoFloor.Track117.arm20 : RhoFloor.Track117.candidates5 (1, 4, 3, 0, 2) = 0
RhoFloor.Track117.arm21 : RhoFloor.Track117.candidates5 (2, 0, 3, 1, 4) = 0
RhoFloor.Track117.arm22 : RhoFloor.Track117.candidates5 (2, 0, 4, 1, 3) = 0
RhoFloor.Track117.arm23 : RhoFloor.Track117.candidates5 (2, 1, 3, 0, 4) = 0
RhoFloor.Track117.arm24 : RhoFloor.Track117.candidates5 (2, 1, 4, 0, 3) = 0
RhoFloor.Track117.arm25 : RhoFloor.Track117.candidates5 (2, 3, 4, 0, 1) &&& (RhoFloor.Track113.full 24 ^^^ RhoFloor.Track117.classified (2, 3, 4, 0, 1)) = 0
RhoFloor.Track117.arm26 : RhoFloor.Track117.candidates5 (2, 4, 3, 0, 1) &&& (RhoFloor.Track113.full 24 ^^^ RhoFloor.Track117.classified (2, 4, 3, 0, 1)) = 0
RhoFloor.Track117.arm27 : RhoFloor.Track117.candidates5 (3, 0, 4, 1, 2) = 0
RhoFloor.Track117.arm28 : RhoFloor.Track117.candidates5 (3, 1, 4, 0, 2) = 0
RhoFloor.Track117.arm29 : RhoFloor.Track117.candidates5 (3, 2, 4, 0, 1) &&& (RhoFloor.Track113.full 24 ^^^ RhoFloor.Track117.classified (3, 2, 4, 0, 1)) = 0
RhoFloor.Track117.outside0 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 14742) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 14742 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 14742 a b c d
RhoFloor.Track117.outside1 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 51606) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 51606 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 51606 a b c d
RhoFloor.Track117.outside2 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 13929) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 13929 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 13929 a b c d
RhoFloor.Track117.outside3 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 50793) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 50793 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 50793 a b c d
RhoFloor.Track117.outside4 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 22934) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 22934 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 22934 a b c d
RhoFloor.Track117.outside5 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 43414) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 43414 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 43414 a b c d
RhoFloor.Track117.outside6 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 22121) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 22121 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 22121 a b c d
RhoFloor.Track117.outside7 : ¬RhoFloor.Track113.HasCycle (RhoFloor.Track117.outsideMask 42601) ∧ (¬RhoFloor.Track113.HasCycle fun a b d c => RhoFloor.Track117.outsideMask 42601 a b c d) ∧ ¬RhoFloor.Track113.HasCycle fun a c b d => RhoFloor.Track117.outsideMask 42601 a b c d
RhoFloor.Track117.three_search : ∀ p ∈ RhoFloor.Track117.layouts5, if p.1 + p.2.1 + p.2.2.1 = 9 then RhoFloor.Track117.candidates5 p &&& (RhoFloor.Track113.full 24 ^^^ RhoFloor.Track117.classified p) = 0 else RhoFloor.Track117.candidates5 p = 0
RhoFloor.Track117.arm_classified : ∀ {p : RhoFloor.Track117.Layout}, p ∈ RhoFloor.Track117.layouts5 → ∀ {D : RhoFloor.Track113.Four}, RhoFloor.Track117.Arm p D → p.1 + p.2.1 + p.2.2.1 = 9 ∧ ∃ m ∈ RhoFloor.Track117.masks, D = RhoFloor.Track117.outsideMask m
RhoFloor.Track117.four_consecutive : ∀ {p q : RhoFloor.Track117.Layout}, p ∈ RhoFloor.Track117.layouts5 → q ∈ RhoFloor.Track117.layouts5 → p.1 + p.2.1 + p.2.2.1 ≠ q.1 + q.2.1 + q.2.2.1 → ∀ (D E : RhoFloor.Track113.Four), RhoFloor.Track117.Arm p D → RhoFloor.Track117.Arm q E → False
RhoFloor.Track117.no_outside_cycle : ∀ {p : RhoFloor.Track117.Layout}, p ∈ RhoFloor.Track117.layouts5 → ∀ {D : RhoFloor.Track113.Four}, RhoFloor.Track117.Arm p D → ∀ F ∈ RhoFloor.Track113.allViews D, ¬RhoFloor.Track113.HasCycle F
RhoFloor.Track117.six_rectangles : ∀ m ∈ [9, 24576, 2457, 28679, 8194, 16448], RhoFloor.Track117.rectangular m
RhoFloor.Track117.two_hard_witnesses : RhoFloor.Track113.volume 6 7 4 = 17 ∧ (∀ (a b c d : Bool), RhoFloor.Track113.six a b c d = (Nat.testBit 6057 (RhoFloor.Track113.word4 a b c d)).toNat) ∧ ∀ (a b c d : Bool), RhoFloor.Track117.sixB c b d a = (Nat.testBit 27581 (RhoFloor.Track113.word4 a b c d)).toNat
RhoFloor.Track117.first_hard_cycle : ∀ f ∈ RhoFloor.Track113.orders, ¬RhoFloor.Track113.PositiveCycle f
RhoFloor.Track117.small_census : RhoFloor.Track117.count16 RhoFloor.Track117.splitMask = 2602 ∧ RhoFloor.Track117.count16 (RhoFloor.Track117.treeMask &&& RhoFloor.Track117.neg16 RhoFloor.Track117.splitMask) = 11910 ∧ RhoFloor.Track117.count16 (RhoFloor.Track117.neg16 (RhoFloor.Track117.splitMask ||| RhoFloor.Track117.treeMask)) = 51024
RhoFloor.Track117.table_count : Fintype.card (Fin 4 → Fin 4 → Bool) = 65536 ∧ Fintype.card ((Fin 4 → Bool) → Bool) = 65536
RhoFloor.Track117.four_volumes : ∀ (v e c : ℕ), v = 4 + c → 2 * e + 4 = 3 * v → RhoFloor.Track113.volume v e 4 = 12 ∨ 17 ≤ RhoFloor.Track113.volume v e 4
RhoFloor.Track117.forced_reciprocal : ∀ (a b c d : ℝ), a * b = 1 → c * b = 1 → c * d = 1 → a * d = 1
RhoFloor.Track117.log_obstruction : ∀ (x y : ℝ), x < 1 → y < 1 → 0 < x → 0 < y → Real.log x ≠ 0 ∧ Real.log x + Real.log y ≠ 0
RhoFloor.Track117.shifted_equation : ∀ {I : Type} [inst : Fintype I] (u : ℝ) (v : I → ℝ), ∑ i, Real.exp (v i) = 1 → ∑ i, Real.exp (u + v i) - Real.exp u = 0
RhoFloor.Track117.elimination_row : ∀ {I : Type} [inst : Fintype I] (x y value : I → ℝ) (a b : ℝ), ∑ i, x i * value i = 0 → ∑ i, y i * value i = 0 → ∑ i, (a * x i - b * y i) * value i = 0
RhoFloor.Track117.one_sign : ∀ {I : Type} [inst : Fintype I] (x value : I → ℝ), (∀ (i : I), 0 < value i) → (∀ (i : I), 0 ≤ x i) → (∃ i, 0 < x i) → ∑ i, x i * value i ≠ 0
RhoFloor.Track117.positive_shear : ∀ {I : Type} [inst : Fintype I] (b : I → ℝ) (q : I → ℚ) (r : ℚ) (x : ℚ × (I → ℚ)),   have d := fun i => b i - ↑(q i);   RhoFloor.Track117.basisValue (1 - ↑r * ∑ i, d i) d (RhoFloor.Track117.shear r q x) = RhoFloor.Track117.value b x
RhoFloor.Track117.shear_injective : ∀ {I : Type} [inst : Fintype I] (q : I → ℚ) (r : ℚ), Function.Injective (RhoFloor.Track117.shear r q)
RhoFloor.Track117.below_rational : ∀ (x : ℝ), ∃ q, (∀ (n : ℕ), ↑(q n) < x) ∧ Filter.Tendsto (fun n => ↑(q n)) Filter.atTop (nhds x)
RhoFloor.Track117.positive_basis : ∀ {I J : Type} [inst : Fintype I] [Fintype J] (b : I → ℝ) (x : J → ℚ × (I → ℚ)),   (∀ (j : J), 0 < RhoFloor.Track117.value b (x j)) →     ∃ r q,       have d := fun i => b i - ↑(q i);       0 < 1 - ↑r * ∑ i, d i ∧ (∀ (i : I), 0 < d i) ∧ ∀ (j : J), 0 < (RhoFloor.Track117.shear r q (x j)).1 ∧ (∀ (i : I), 0 < (RhoFloor.Track117.shear r q (x j)).2 i) ∧ RhoFloor.Track117.basisValue (1 - ↑r * ∑ i, d i) d (RhoFloor.Track117.shear r q (x j)) = RhoFloor.Track117.value b (x j)
RhoFloor.Track117.final_cone : ∀ {I : Type} [inst : Fintype I] (u x : ℚ × (I → ℚ)), (0 < u.1 ∧ ∀ (i : I), 0 < u.2 i) → (0 < x.1 ∧ ∀ (i : I), 0 < x.2 i) → RhoFloor.Track117.terminal u u = 1 ∧ 0 < RhoFloor.Track117.terminal u x
RhoFloor.Track117.quadratic_basis : Function.Injective RhoFloor.Track117.quadratic
RhoFloor.Track117.cone_counterexample : 0 < √2 - 1 ∧ 0 < 2 - √2 ∧ RhoFloor.Track117.quadratic (1, 1) = 1 ∧ RhoFloor.Track117.average (1, 1) = 1 ∧ (∀ (x : ℚ × ℚ), 0 ≤ x.1 → 0 ≤ x.2 → 0 ≤ RhoFloor.Track117.average x) ∧ RhoFloor.Track117.quadratic (-4 / 7, 3 / 7) = 10 / 7 - √2 ∧ 0 < 10 / 7 - √2 ∧ RhoFloor.Track117.average (-4 / 7, 3 / 7) = -1 / 14
RhoFloor.Track117.positive_transition : ∀ {I J : Type} [inst : Fintype I] [Fintype J] (b : I → ℝ) (x : J → ℝ), (∀ (j : J), 0 < x j) → (∀ (j : J), RhoFloor.Track117.inSpan b (x j)) → ∃ d t, (∀ (i : Option I), 0 < d i) ∧ (∀ (i : Option I), RhoFloor.Track117.inSpan b (d i)) ∧ (∀ (j : J) (i : Option I), 0 < t j i) ∧ ∀ (j : J), ∑ i, ↑(t j i) * d i = x j
RhoFloor.Track117.simultaneous_projection : ∀ {I J : Type} [inst : Fintype I] [Fintype J] (b : I → ℝ) (t : J → ℚ × (I → ℚ)), (∀ (j : J), 0 < RhoFloor.Track117.value b (t j)) → ∃ q, ∀ (j : J), 0 < RhoFloor.Track117.projectRat q (t j)
RhoFloor.Track117.terminal_exact : ∀ {I J : Type} [inst : Fintype I] [inst_1 : Fintype J] (b : I → ℝ), Function.Injective (RhoFloor.Track117.value b) → ∀ (d : J → ℝ), (∀ (j : J), 0 < d j) → (∀ (j : J), RhoFloor.Track117.inSpan b (d j)) → ∃ t, (∀ (j : J), 0 < t j) ∧ ∀ (w : J → ℚ) (z : ℚ), ∑ j, ↑(w j) * d j = ↑z → ∑ j, w j * t j = z
RhoFloor.Track117.rational_chain : ∀ {I Y : Type} [inst : Fintype I] [inst_1 : Fintype Y] (b : I → ℝ), Function.Injective (RhoFloor.Track117.value b) → ∀ (l : List (ℝ × (Y → Bool))), (∀ p ∈ l, 0 < p.1) → (∀ p ∈ l, ∀ (x : ℝ), RhoFloor.Track117.inSpan b x → RhoFloor.Track117.inSpan b (x * p.1)) → ∀ (d : Option I → ℝ), (∀ (i : Option I), 0 < d i) → (∀ (i : Option I), RhoFloor.Track117.inSpan b (d i)) → ∃ cost, RhoFloor.Track117.Chain (Option I) Y (List.map Prod.snd l) cost ∧ ∀ (w : Y → Option I → ℚ) (z : ℚ), ∑ y, ∑ i, ↑(w y i) * d i * RhoFloor.Track117.suffixCost l y = ↑z → ∑ y, ∑ i, w y i * cost y i = z
RhoFloor.Track117.rational_simulation : ∀ {I Y X : Type} [inst : Fintype I] [inst_1 : Fintype Y] (b : I → ℝ), Function.Injective (RhoFloor.Track117.value b) → ∀ (l : List (ℝ × (Y → Bool))), (∀ p ∈ l, 0 < p.1) → (∀ p ∈ l, ∀ (x : ℝ), RhoFloor.Track117.inSpan b x → RhoFloor.Track117.inSpan b (x * p.1)) → ∀ (enable : X → Y → Bool) (target : X → Bool), (∀ (x : X), (∑ y, if enable x y = true then RhoFloor.Track117.suffixCost l y else 0) = ↑(target x).toNat) → ∃ cost, RhoFloor.Track117.Chain (Option I) Y (List.map Prod.snd l) cost ∧ ∀ (x : X), (∑ y, if enable x y = true then cost y none else 0) = ↑(target x).toNat
RhoFloor.Track117.tower_coordinates : ∀ (u a b c d : ℝ), (a + b * u) * (c + d * u) = a * c + b * d * u ^ 2 + (a * d + b * c) * u ∧ (1 - u) * (a + b * u) = a - b * u ^ 2 + (b - a) * u
RhoFloor.Track117.forget_step : ∀ {Y : Type} [inst : Fintype Y] {K L : Type} [inst_1 : Field K] [inst_2 : Field L] [inst_3 : Algebra K L] (P : L →ₗ[K] K), P 1 = 1 → ∀ (front : Y → L) (suffix : Y → K) (bit : Bool), ∑ y, suffix y • front y = ↑bit.toNat → ∑ y, suffix y * P (front y) = ↑bit.toNat
RhoFloor.Track117.orbit_inventory : RhoFloor.Track117.representatives.length = 87 ∧ RhoFloor.Track117.count16 RhoFloor.Track117.baseSet = 87 ∧ RhoFloor.Track117.count16 RhoFloor.Track117.exceptional = 10920 ∧ RhoFloor.Track117.exceptional &&& (RhoFloor.Track117.splitMask ||| RhoFloor.Track117.treeMask) = 0
RhoFloor.Track117.census : RhoFloor.Track117.count16 RhoFloor.Track117.splitMask = 2602 ∧ RhoFloor.Track117.count16 (RhoFloor.Track117.treeMask &&& RhoFloor.Track117.neg16 RhoFloor.Track117.splitMask) = 11910 ∧ RhoFloor.Track117.count16 (RhoFloor.Track117.neg16 (RhoFloor.Track117.splitMask ||| RhoFloor.Track117.treeMask ||| RhoFloor.Track117.exceptional)) = 40104 ∧ RhoFloor.Track117.count16 RhoFloor.Track117.exceptional = 10920 ∧ RhoFloor.Track117.predicted 6057 = 17 ∧ RhoFloor.Track117.predicted 27581 = 17
RhoFloor.Track117.orbit_count : 65536 + 0 = 2602 + 11910 + 40104 + 10920 ∧ 315 + RhoFloor.Track117.representatives.length = 402
RhoFloor.Track117.coincidence : ∀ {T : Type} (unit rat real : T → ℕ), (∀ (t : T), real t ≤ rat t ∧ rat t ≤ unit t) → ∀ (encode : T → ℕ), (∀ (t : T), unit t ≤ RhoFloor.Track117.predicted (encode t)) → (∀ (t : T), 6 ≤ real t) → (∀ (t : T), real t < 7 → RhoFloor.Track117.splitMask.testBit (encode t) = true) → (∀ (t : T), real t < 12 → RhoFloor.Track117.splitMask.testBit (encode t) = true ∨ RhoFloor.Track117.treeMask.testBit (encode t) = true) → (∀ (t : T), real t < 17 → RhoFloor.Track117.exceptional.testBit (encode t) = false) → ∀ (t : T), unit t = RhoFloor.Track117.predicted (encode t) ∧ rat t = unit t ∧ real t = unit t
RhoFloor.Track117.envelope_moment : ∀ {T S : Type} [inst : Fintype T] [inst_1 : Fintype S] {p : T → ℝ} {q : S → ℝ} {pick : S → T → Bool}, (∀ (i : T), 0 ≤ p i ∧ p i ≤ 1) → ∀ {m : ℕ}, 0 < m → RhoFloor.Track113.Matches (2 * m) p q pick → ∀ (U : ℝ), ↑m ≤ U → ∑ i, p i ≤ U → ∑ s, q s * RhoFloor.Track113.dev p (pick s) ^ (2 * m) ≤ (2 * Real.exp 1 * U * (2 * ↑m)) ^ m
RhoFloor.Track117.thin_sides : ∀ {T S X : Type} [inst : Fintype T] [inst_1 : Fintype S] [inst_2 : Fintype X] {n : ℕ}, Fintype.card X ≤ 2 ^ n → ∀ (p : X → T → ℝ) (q : S → ℝ) (pick : X → S → T → Bool), (∀ (x : X) (i : T), 0 ≤ p x i ∧ p x i ≤ 1) → (∀ (s : S), 0 ≤ q s) → ∑ s, q s = 1 → (∀ (x : X), RhoFloor.Track113.Matches (2 * (n + 1)) (p x) q (pick x)) → ∀ {η D : ℝ}, 0 < η → 0 < D → ↑n + 1 ≤ 2 * D → (∀ (x : X), ∑ i, p x i ≤ 2 * D) → 1024 * (2 * (↑n + 1)) ≤ η ^ 2 * D → ∃ s, ∀ (x : X), |↑(RhoFloor.Track113.tickets (pick x s)) - ∑ i, p x i| < η * D
RhoFloor.Track117.weak_side : ∀ (a b u v γ D : ℝ), 0 < γ → 0 < D → a + b ≤ 1 → |u - a * D| ≤ 2 * (γ / 16) * D → |v - b * D| ≤ 2 * (γ / 16) * D → (1 / 2 + γ ≤ a → (1 / 2 + γ / 2) * D < u) ∧ ¬((1 / 2 + γ / 2) * D < u ∧ (1 / 2 + γ / 2) * D < v)
RhoFloor.Track117.low_degree : ∀ {X : Type} (win : X → X → Prop) (s : Finset X), s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, win i j → ¬win j i) → ∃ i ∈ s, 2 * (RhoFloor.Track117.out win s i).card < s.card
RhoFloor.Track117.short_list : ∀ {X : Type} (win : X → X → Prop) (n : ℕ) (s : Finset X), s.card < 2 ^ n → (∀ i ∈ s, ∀ j ∈ s, win i j → ¬win j i) → ∃ a ⊆ s, a.card ≤ n ∧ ∀ y ∈ s, y ∉ a → ∃ x ∈ a, ¬win x y
RhoFloor.Track117.complement_certificate : ∀ {X : Type} (win : X → X → Prop) (n : ℕ) (yes : Finset X), yes.card ≤ 2 ^ n → (∀ x ∈ yes, ∀ y ∉ yes, win x y) → (∀ x ∈ yes, ∀ y ∈ yes, x ≠ y → win x y → ¬win y x) → ∃ list ⊆ yes, list.card ≤ n + 1 ∧ ∀ (y : X), y ∉ yes ↔ y ∉ list ∧ ∀ x ∈ list, win x y
RhoFloor.Track117.perfect_branch : ∀ (x y : Bool), (x || !x && y) = (x || y) ∧ (x && (!x && y)) = false ∧ (x ≠ y → (!x && y) = y)
RhoFloor.Track117.toggle_cancel : ∀ {K I : Type} [inst : CommRing K] [inst_1 : Fintype I] (g : Finset I → K) (i : I), (∀ (s : Finset I), g (insert i s) = g s) → ∑ s ∈ Finset.univ.powerset, (-1) ^ s.card * g s = 0
RhoFloor.Track117.missing_block : ∀ {K I T Ω : Type} [inst : CommRing K] [inst_1 : Fintype I] [inst_2 : Fintype T], ∀ s < Fintype.card I, ∀ (term : T → Ω → K) (edit : Finset I → Ω) (read : T → Finset I), (∀ (t : T), (read t).card ≤ s) → (∀ (t : T), ∀ i ∉ read t, ∀ (a : Finset I), term t (edit (insert i a)) = term t (edit a)) → (∀ (a : Finset I), a.Nonempty → ∑ t, term t (edit a) = 0) → ∑ t, term t (edit ∅) = 0
RhoFloor.Track117.extend_books : ∀ {h n s : ℕ} {E : Type} {B : Fin h → ℕ} (correct : Fin h → Finset (Fin n) → RhoFloor.Track117.Books B E → E), (∀ (j : Fin h) (x : Finset (Fin n)) (a b : RhoFloor.Track117.Books B E), (∀ l < j, a l = b l) → correct j x a = correct j x b) → (∀ (j : Fin h), s < B j) → ∀ (x : Finset (Fin n)) (a : RhoFloor.Track117.Books B E), ∀ k ≤ h, ∃ b, RhoFloor.Track117.Valid correct k x b
RhoFloor.Track117.advice_barrier : ∀ {K T : Type} [inst : CommRing K] [inst_1 : Fintype T] {h n s : ℕ} {E : Type} {B : Fin h → ℕ} (correct : Fin h → Finset (Fin n) → RhoFloor.Track117.Books B E → E), (∀ (j : Fin h) (x : Finset (Fin n)) (a b : RhoFloor.Track117.Books B E), (∀ l < j, a l = b l) → correct j x a = correct j x b) → (∀ (j : Fin h), s < B j) → s < n → ∀ (term : T → Finset (Fin n) → RhoFloor.Track117.Books B E → K), (∀ (j : Fin h) (t : T), ∃ read, read.card ≤ s ∧ ∀ (x : Finset (Fin n)) (a b : RhoFloor.Track117.Books B E), (∀ (l : Fin h), l ≠ j → a l = b l) → (∀ i ∈ read, a j i = b j i) → term t x a = term t x b) → (∀ (t : T), ∃ read, read.card ≤ s ∧ ∀ (x y : Finset (Fin n)) (a : RhoFloor.Track117.Books B E), (∀ i ∈ read, i ∈ x ↔ i ∈ y) → term t x a = term t y a) → ∀ (init : RhoFloor.Track117.Books B E), ∃ x a, RhoFloor.Track117.Valid correct h x a ∧ ¬(∑ t, term t x a = 0 ↔ x.Nonempty)
RhoFloor.Track117.gap_and_parity : -1 ≠ 0 ∧ -1 ≠ 0
RhoFloor.Track117.coding_order : ∀ (n l q : ℕ), q ≤ l → q < RhoFloor.Track113.codeLength l ∧ (l < RhoFloor.Track117.blockLength n → q < RhoFloor.Track117.blockLength n)
RhoFloor.Track117.unambiguous_oracle : ∀ (a : RhoFloor.Track113.Row → ℕ) (sat : RhoFloor.Track113.Rule) (r : RhoFloor.Track113.Row), a r < 2 ^ (4 * r.1) → ((∃! i, RhoFloor.Track113.oracle a sat r ↑i = true) ↔ sat r (RhoFloor.Track113.trim r.1 (RhoFloor.Track113.oracle a sat))) ∧ ∀ (i j : ℕ), RhoFloor.Track113.oracle a sat r i = true → RhoFloor.Track113.oracle a sat r j = true → i = j
RhoFloor.Track117.inactive_product : ∀ (a : RhoFloor.Track113.Row → ℕ) (s : RhoFloor.Track113.Rule) (unused : Set RhoFloor.Track113.Row), (∀ r ∈ unused, ¬s r (RhoFloor.Track113.trim r.1 (RhoFloor.Track113.oracle a s))) → ∀ (raw : RhoFloor.Track113.Row → ℕ), RhoFloor.Track113.oracle a s = RhoFloor.Track113.oracle (fun r => if r ∈ unused then raw r else a r) s
RhoFloor.Track117.question_budget : ∀ (s M : ℕ), 0 < s → ∀ (h : ℕ) (cost : Fin M → Fin s → ℕ → ℕ), (∀ (x : Fin M) (i : Fin s), cost x i 0 ≤ s) → (∀ (x : Fin M) (i : Fin s) (j : ℕ), 5 * cost x i (j + 1) ≤ cost x i j) → ∑ x, ∑ i, ∑ j ∈ Finset.range h, cost x i j ≤ 2 * M * s ^ 2
RhoFloor.Track117.path_answer : ∀ (search : Set RhoFloor.Track113.Trace), (∀ t ∈ search, RhoFloor.Track113.soundList t) → ((∃ t ∈ search, RhoFloor.Track113.truth t = true) → ∃ t ∈ search, RhoFloor.Track113.truth t = true ∧ RhoFloor.Track113.coversMatches t) → ((∃ t ∈ search, RhoFloor.Track113.simulate t = some true) ↔ ∃ t ∈ search, RhoFloor.Track113.truth t = true)
RhoFloor.Track117.history_eq : ∀ {A : Type} (real sim : List A → A) (s : ℕ), (∀ t < s, sim (RhoFloor.Track117.history real t) = real (RhoFloor.Track117.history real t)) → RhoFloor.Track117.history sim s = RhoFloor.Track117.history real s
RhoFloor.Track117.adaptive_enumeration : ∀ (s n : ℕ), n ≤ s → 1 ≤ s → Fintype.card (RhoFloor.Track117.Candidates s n) ≤ 2 ^ (7 * s ^ 3)
RhoFloor.Track117.transcript_dnf : ∀ {C T : Type} (read : T → Finset C) (want : T → C → Bool) (accept : (C → Bool) → Prop) (s : ℕ), (∀ (t : T), (read t).card ≤ 2 * s) → (∀ (x : C → Bool), accept x → ∃ t, ∀ i ∈ read t, x i = want t i) → (∀ (x : C → Bool) (t : T), (∀ i ∈ read t, x i = want t i) → accept x) → (∀ (x : C → Bool), accept x ↔ RhoFloor.Track117.DNF read want x) ∧ ∀ (t : T), (read t).card ≤ 2 * s
RhoFloor.Track117.raw_probability : ∀ {r : ℕ} (n : ℕ) (length : Fin r → ℕ), (∀ (i : Fin r), RhoFloor.Track117.blockLength n ≤ length i) → ∀ (target : RhoFloor.Track113.Addresses length), RhoFloor.Track113.matchMass length target ≤ ((1 / 2) ^ (4 * RhoFloor.Track117.blockLength n)) ^ r
RhoFloor.Track117.raw_union : ∀ {D A : Type} [inst : Fintype D] [inst_1 : Fintype A] (n s : ℕ), Fintype.card D ≤ 2 ^ (s + 1) → Fintype.card A ≤ (2 * 2 ^ n * s ^ 2) ^ s ^ 2 → ∀ (length : D → A → Fin (s ^ 2) → ℕ), (∀ (d : D) (a : A) (i : Fin (s ^ 2)), RhoFloor.Track117.blockLength n ≤ length d a i) → ∀ (target : (d : D) → (a : A) → RhoFloor.Track113.Addresses (length d a)), ∑ d, ∑ a, RhoFloor.Track113.matchMass (length d a) (target d a) ≤ RhoFloor.Track117.collision n s
RhoFloor.Track117.collision_decay : ∀ (n s : ℕ), 1 ≤ n → n ≤ s → s ≤ 2 ^ n → RhoFloor.Track117.collision n s ≤ (1 / 2) ^ n
RhoFloor.Track117.transcript_product : ∀ {I Z A : Type} (which : List A → I) (read : List A → Z → A) (answers : ℕ → A) (d : ℕ) (world : I → Z),   have path := RhoFloor.Track117.history fun h => read h (world (which h));   have fixed := RhoFloor.Track117.history fun h => answers h.length;   path d = fixed d ↔ ∀ (i : I), ∀ t < d, which (fixed t) = i → read (fixed t) (world i) = answers t
RhoFloor.Track117.empty_row_coin : ∀ {M : ℕ} (j : Fin M) (addr : Fin M → Fin M) (coin : Bool), (∃ i, ∀ (z : Fin M), (decide (addr i = z) && !(decide (i = j) && coin)) = false) ↔ coin = true
RhoFloor.Track117.hide_singleton : ∀ {T : Type} (w : ℕ) (allowed deny : Finset T), allowed.card = w + 1 → deny.card ≤ w → ∃ i ∈ allowed, i ∉ deny
RhoFloor.Track117.recover_first : ∀ (admissible modified : ℕ → Prop) (k : ℕ), (∀ j < k, ¬admissible j) → (∀ (j : ℕ), modified j → admissible j) → modified k → IsLeast {i | modified i} k
RhoFloor.Track117.record_count : ∀ (w q : ℕ), Fintype.card (RhoFloor.Track117.Record w q) = (4 * w * (w + 1)) ^ q
RhoFloor.Track117.batch_range : ∀ (k t q w : ℕ), k < t → t ≤ k + q → q ≤ w → k + q ∈ Finset.Ico t (t + w)
RhoFloor.Track117.mass_ratio : ∀ p < 1, ∀ (a b q : ℕ), p ^ (a + q) * (1 - p) ^ b = (p / (1 - p)) ^ q * (p ^ a * (1 - p) ^ (b + q))
RhoFloor.Track117.compressed_mass : ∀ {R : Type} [inst : Fintype R] (w q : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (weight : R → ℝ), (∀ (r : R), 0 ≤ weight r) → ∑ r, weight r = 1 → ∀ (bad : Finset R) (code : R → R × RhoFloor.Track117.Record w q) (decode : R × RhoFloor.Track117.Record w q → R), (∀ r ∈ bad, decode (code r) = r) → (∀ r ∈ bad, weight r = (p / (1 - p)) ^ q * weight (code r).1) → ∑ r ∈ bad, weight r ≤ RhoFloor.Track117.switchBase w p ^ q
RhoFloor.Track117.switching_bound : ∀ {R : Type} [inst : Fintype R] (w t : ℕ) (p : ℝ), 0 < p → p < 1 → ∀ (weight : R → ℝ), (∀ (r : R), 0 ≤ weight r) → ∑ r, weight r = 1 → ∀ (long : Finset R) (length : R → ℕ), (∀ r ∈ long, length r ∈ Finset.Ico t (t + w)) → ∀ (code : (q : ℕ) → R → R × RhoFloor.Track117.Record w q) (decode : (q : ℕ) → R × RhoFloor.Track117.Record w q → R), (∀ r ∈ long, decode (length r) (code (length r) r) = r) → (∀ r ∈ long, weight r = (p / (1 - p)) ^ length r * weight (code (length r) r).1) → ∑ r ∈ long, weight r ≤ ∑ q ∈ Finset.Ico t (t + w), RhoFloor.Track117.switchBase w p ^ q
RhoFloor.Track117.switch_tail : ∀ (w t : ℕ) (p : ℝ), 0 ≤ RhoFloor.Track117.switchBase w p → RhoFloor.Track117.switchBase w p ≤ 1 / 2 → ∑ q ∈ Finset.Ico t (t + w), RhoFloor.Track117.switchBase w p ^ q ≤ ↑w * (1 / 2) ^ t
RhoFloor.Track117.live_moment : ∀ (p : ℝ) (M : ℕ), ∑ flags, RhoFloor.Track113.mass (fun x => p) flags * (1 / 2) ^ RhoFloor.Track113.tickets flags = (1 - p / 2) ^ M
RhoFloor.Track117.probe_budget : ∀ (M d L heavy hits fast : ℕ), L * heavy ≤ 2 * (M * d) → 8 * d ≤ L → 0 < L → M ≤ 2 * hits → hits ≤ heavy + fast → M ≤ 4 * fast
RhoFloor.Track117.hit_union : ∀ {R : Type} [inst : Fintype R] (Q k : ℕ) (p : ℝ) (weight : R → ℝ), (∀ (r : R), 0 ≤ weight r) → ∀ (times : R → Finset (Fin Q)), (∀ (a : Finset (Fin Q)), a.card = k → (∑ r, if a ⊆ times r then weight r else 0) ≤ p ^ k) → (∑ r, if k ≤ (times r).card then weight r else 0) ≤ ↑(Q.choose k) * p ^ k
RhoFloor.Track117.free_coins : ∀ (m : ℕ) (guess : Fin m → Bool), (∑ bits, if bits = guess then (1 / 2) ^ m else 0) = (1 / 2) ^ m
RhoFloor.Track117.adaptive_depth : ∀ (s t M : ℕ) (cost : Fin M → Fin s → ℕ), (∀ (x : Fin M) (i : Fin s), cost x i ≤ t) → ∑ x, ∑ i, cost x i ≤ M * (s * t)
RhoFloor.Track117.union_tail : ∀ (n b k : ℕ), b + n ≤ k → 2 ^ b * (1 / 2) ^ k ≤ (1 / 2) ^ n
RhoFloor.Track117.simultaneous_switch : ∀ (n s : ℕ) (p : ℝ), 0 ≤ RhoFloor.Track117.switchBase (2 * s) p → RhoFloor.Track117.switchBase (2 * s) p ≤ 1 / 2 → 7 * s ^ 3 + (s + 1) + n + 2 ≤ s ^ 4 → 2 ^ (7 * s ^ 3) * ∑ q ∈ Finset.Ico (s ^ 4) (s ^ 4 + 2 * s), RhoFloor.Track117.switchBase (2 * s) p ^ q ≤ (1 / 2) ^ (n + 2)
RhoFloor.Track117.direct_product_tail : ∀ (n b k : ℕ), b + 1 + n + 2 ≤ k → ∀ (hit coin : ℝ), hit ≤ (1 / 2) ^ k → coin ≤ (1 / 2) ^ (2 * k) → 2 ^ b * (hit + coin) ≤ (1 / 2) ^ (n + 2)
RhoFloor.Track117.conditioning_restart : ∀ (n s : ℕ), 1 ≤ n → n ≤ s → s ≤ 2 ^ n → ∀ (risk : ℝ), RhoFloor.Track117.stageBound n s risk → risk ≤ 2 * (1 / 2) ^ n
RhoFloor.Track117.polynomial_fits : ∀ (d : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, n ^ d ≤ RhoFloor.Track117.sizeLimit n
RhoFloor.Track117.adaptive_separation : ∀ {Ω : Type} [inst : MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (addr : Ω → RhoFloor.Track113.Row → ℕ) (sat : Ω → RhoFloor.Track113.Rule) (NP UP SigmaTwo advised : Ω → Set RhoFloor.Track113.Language) (empty : Ω → RhoFloor.Track113.Language), (∀ (o : Ω), ∀ L ∈ NP o, ∃ c, (∀ (x : RhoFloor.Track113.Input), addr o (c x) < 2 ^ (4 * (c x).1)) ∧ (∀ (x : RhoFloor.Track113.Input), L x = true ↔ sat o (c x) (RhoFloor.Track113.trim (c x).1 (RhoFloor.Track113.oracle (addr o) (sat o)))) ∧ ∀ (U : RhoFloor.Track113.Language), (∀ (x : RhoFloor.Track113.Input), U x = true ↔ ∃! a, RhoFloor.Track113.oracle (addr o) (sat o) (c x) ↑a = true) → U ∈ UP o) → (∀ (o : Ω), UP o ⊆ NP o) → (∀ (o : Ω), empty o ∈ SigmaTwo o) → ∀ (success : ℕ → ℕ → Set Ω), (∀ (o : Ω), empty o ∈ advised o → ∃ d, ∀ᶠ (n : ℕ) in Filter.atTop, o ∈ success d n) → (∀ (d : ℕ), ∀ᶠ (n : ℕ) in Filter.atTop, ∃ risk, μ (success d n) ≤ ENNReal.ofReal risk ∧ RhoFloor.Track117.stageBound n (RhoFloor.Track117.sizeLimit n) risk) → ∃ o, NP o = UP o ∧ ¬SigmaTwo o ⊆ advised o
RhoFloor.Track117.theta0 : RhoFloor.Track117.excluded (1, 2, 3, 4, 0)
RhoFloor.Track117.theta1 : RhoFloor.Track117.excluded (1, 2, 4, 3, 0)
RhoFloor.Track117.theta2 : RhoFloor.Track117.excluded (1, 3, 2, 4, 0)
RhoFloor.Track117.theta3 : RhoFloor.Track117.excluded (1, 3, 4, 2, 0)
RhoFloor.Track117.theta4 : RhoFloor.Track117.excluded (1, 4, 2, 3, 0)
RhoFloor.Track117.theta5 : RhoFloor.Track117.excluded (1, 4, 3, 2, 0)
RhoFloor.Track117.theta6 : RhoFloor.Track117.excluded (0, 2, 3, 4, 1)
RhoFloor.Track117.theta7 : RhoFloor.Track117.excluded (0, 2, 4, 3, 1)
RhoFloor.Track117.theta8 : RhoFloor.Track117.excluded (0, 3, 2, 4, 1)
RhoFloor.Track117.theta9 : RhoFloor.Track117.excluded (0, 3, 4, 2, 1)
RhoFloor.Track117.theta10 : RhoFloor.Track117.excluded (0, 4, 2, 3, 1)
RhoFloor.Track117.theta11 : RhoFloor.Track117.excluded (0, 4, 3, 2, 1)
RhoFloor.Track117.theta12 : RhoFloor.Track117.excluded (0, 1, 3, 4, 2)
RhoFloor.Track117.theta13 : RhoFloor.Track117.excluded (0, 1, 4, 3, 2)
RhoFloor.Track117.theta14 : RhoFloor.Track117.excluded (0, 3, 1, 4, 2)
RhoFloor.Track117.theta15 : RhoFloor.Track117.excluded (0, 3, 4, 1, 2)
RhoFloor.Track117.theta16 : RhoFloor.Track117.excluded (0, 4, 1, 3, 2)
RhoFloor.Track117.theta17 : RhoFloor.Track117.excluded (0, 4, 3, 1, 2)
RhoFloor.Track117.theta18 : RhoFloor.Track117.excluded (0, 1, 2, 4, 3)
RhoFloor.Track117.theta19 : RhoFloor.Track117.excluded (0, 1, 4, 2, 3)
RhoFloor.Track117.theta20 : RhoFloor.Track117.excluded (0, 2, 1, 4, 3)
RhoFloor.Track117.theta21 : RhoFloor.Track117.excluded (0, 2, 4, 1, 3)
RhoFloor.Track117.theta22 : RhoFloor.Track117.excluded (0, 4, 1, 2, 3)
RhoFloor.Track117.theta23 : RhoFloor.Track117.excluded (0, 4, 2, 1, 3)
RhoFloor.Track117.theta24 : RhoFloor.Track117.excluded (0, 1, 2, 3, 4)
RhoFloor.Track117.theta25 : RhoFloor.Track117.excluded (0, 1, 3, 2, 4)
RhoFloor.Track117.theta26 : RhoFloor.Track117.excluded (0, 2, 1, 3, 4)
RhoFloor.Track117.theta27 : RhoFloor.Track117.excluded (0, 2, 3, 1, 4)
RhoFloor.Track117.theta28 : RhoFloor.Track117.excluded (0, 3, 1, 2, 4)
RhoFloor.Track117.theta29 : RhoFloor.Track117.excluded (0, 3, 2, 1, 4)
RhoFloor.Track117.all_theta : ∀ p ∈ RhoFloor.Track117.thetaOrders, RhoFloor.Track117.excluded p
RhoFloor.Track117.two_tables : ∀ (A B : RhoFloor.Track113.Site), ∃ r < 2 ^ 16, ∀ (x i j : Bool), (RhoFloor.Track117.port 0 x i j).testBit r = A x i j ∧ (RhoFloor.Track117.port 8 x i j).testBit r = B x i j
RhoFloor.Track117.normalize_half : ∀ {p : RhoFloor.Track117.Layout}, RhoFloor.Track117.sideCheck p = 0 → ∀ {H : RhoFloor.Track113.Four}, RhoFloor.Track117.HalfPaths H → RhoFloor.Track117.usable p H → ∃ h ∈ RhoFloor.Track117.sideList p, ∃ s t, ∀ (a b i j : Bool), H a b i j = RhoFloor.Track117.encoded h a b (RhoFloor.Track117.swapBit s i) (RhoFloor.Track117.swapBit t j)
RhoFloor.Track117.two_usable : ∀ {p : RhoFloor.Track117.Layout} {H K : RhoFloor.Track113.Four}, RhoFloor.Track117.Theta p H K → RhoFloor.Track117.usable p H ∧ RhoFloor.Track117.usable (RhoFloor.Track117.flipSide p) K
RhoFloor.Track117.change_endpoints : ∀ {p : RhoFloor.Track117.Layout} {H K : RhoFloor.Track113.Four}, RhoFloor.Track117.Theta p H K → ∀ (a b c d : Bool) (F G : RhoFloor.Track113.Four), (∀ (x y i j : Bool), H x y i j = F x y (RhoFloor.Track117.swapBit a i) (RhoFloor.Track117.swapBit b j)) → (∀ (x y i j : Bool), K x y i j = G x y (RhoFloor.Track117.swapBit c i) (RhoFloor.Track117.swapBit d j)) → RhoFloor.Track117.Theta p F G
RhoFloor.Track117.bridge_exclusion : ∀ {p : RhoFloor.Track117.Layout} {h k : ℕ}, RhoFloor.Track117.centerTest p h k = 0 → ¬RhoFloor.Track117.Theta p (RhoFloor.Track117.encoded h) (RhoFloor.Track117.encoded k)
RhoFloor.Track117.no_two_two_one : ∀ {p : RhoFloor.Track117.Layout}, p ∈ RhoFloor.Track117.thetaOrders → ∀ {H K : RhoFloor.Track113.Four}, RhoFloor.Track117.HalfPaths H → RhoFloor.Track117.HalfPaths K → ¬RhoFloor.Track117.Theta p H K
RhoFloor.Track117.no_product : ¬RhoFloor.Track117.ProductSplit
RhoFloor.Track117.no_split : ¬RhoFloor.Track117.BinarySplit
RhoFloor.Track117.no_long_chain : ¬RhoFloor.Track117.LongChain
RhoFloor.Track117.no_three_arms : ¬RhoFloor.Track117.ThreeArms
RhoFloor.Track117.reduced_floor : ∀ {price : ℕ}, RhoFloor.Track117.ReducedPositive price → 25 ≤ price
RhoFloor.Track117.signed_floor : ∀ {price : ℕ}, RhoFloor.Track117.ConnectedCharge price → 10 ≤ price
RhoFloor.Track117.reduced_minima : IsLeast {v | RhoFloor.Track117.ConnectedCharge v} 10 ∧ IsLeast {v | RhoFloor.Track117.ReducedPositive v} 25
RhoFloor.Track117.exact_binary_prices : ∀ (signedPrices positivePrices : Set ℕ), RhoFloor.Track113.volume 3 2 5 ∈ signedPrices → RhoFloor.Track113.volume 9 11 5 ∈ positivePrices → (∀ n ∈ signedPrices, RhoFloor.Track117.ConnectedCharge n) → (∀ n ∈ positivePrices, RhoFloor.Track117.ReducedPositive n) → IsLeast signedPrices 10 ∧ IsLeast positivePrices 25 ∧ 25 / 10 = 5 / 2 ∧ 17 / 7 < 5 / 2
RhoFloor.Track117.larger_bonds : ∀ (T : Fin 4 → Fin 4 → Bool → ℕ) (a b : Fin 4) (e : Bool), (∑ i, ∑ j, (if a = i then 1 else 0) * T i j e * if b = j then 1 else 0) = T a b e ∧ RhoFloor.Track113.volume 3 2 5 = 10
```
