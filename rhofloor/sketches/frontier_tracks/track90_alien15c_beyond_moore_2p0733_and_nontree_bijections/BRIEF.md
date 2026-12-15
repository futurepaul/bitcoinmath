# Track 90 · Astra 15C

This library is an additive extension of the Track 67 signal, exterior-power and clean-circuit library. Import `RhoFloor.Frontier.Track90`. The entry point `RhoFloor.Track90.track90_master_capstone` is the conjunction of 125 component statements, proved by their constants in the displayed order. Root imports are unchanged.

## Scope

* **Packing.** Finite results cover minimum eligible bases, clipped capacities, aggregate rounding, threshold charges, pilot decoding budgets, prefix solvency, field parsing, cycle cancellation, salt elimination, and disjoint volume. The parser assumes the key and both symbols can be read on encoded words. The shared-book lemma takes eligible counts and grouped face bounds. The analytic results certify strict capacity inequalities at the four witnesses. The address ceilings assume the displayed limiting entropy budgets.
* **Conditional uniform price.** For any permutation family with the stated prescription and filtered-top presentations at every width from `N₀` on, `prescribed_rate` gives the exact floor bound and the rational lower bound from `max N₀ 3` on. The price applies in particular to such families generated uniformly in polynomial time. There is no complexity hypothesis needed for the implication. Construction of a uniform encoder, proofs of its eventual resource bounds, and conversion of every circuit to a filtered-top presentation remain separate obligations. The numerical slack alone does not discharge them. `full_rates` explicitly takes the appropriate detection premises.
* **Detector.** The shear theorem works over any field with early projection injective on the given subspace. The graph result is a complementary-mask moment statement. The exponent is a limit for the nonempty weighted catalog. The finite 1113/512 price is a row budget at width 512. It makes no permutation existence claim. In degree five at width eight the retained map has binary rank eight and nullity 48. The quadratic test uses an independent symplectic presentation.
* **Bijections.** Ring normal elimination covers all sizes at least two and arbitrary data-dependent control translations. The selector and degree obstruction use the graph and dual moment conventions in the signatures. The top-rank inequality takes the output fiber-sum law. The rank window additionally needs a passing derivative test, the numerical violation, and an actual inverse excess. The two-gate and four-bit results are unconditional for permutations in the indicated ranges.
* **Cubing.** The proof bridges packed truth tables to the unrestricted affine-AND `Track67.MC`. The field uses the low-bit-first polynomial representation modulo X⁵ + X² + 1. Cubing has cost seven, every nonzero inverse parity costs four, and the vector inverse costs at least eight. Its exact cost is left open.

## Provenance

The three Stage 1 files match commit `05966cdc8cdddff860831477f94c445ef7652a7e` byte for byte. The supplied probe digest contains `b72b` where the Git object and worktree contain `b97b`. The independent checker pins the Git bytes and reports this discrepancy. See the status for both digests.

## Signature queries

These commands and their complete stdout are reproduced verbatim. The printer settings expose proofs in dependent arguments and the entire conjunction.

```lean
import RhoFloor.Frontier.Track90
set_option format.width 220
set_option format.indent 0
set_option pp.deepTerms true
set_option pp.proofs true
set_option pp.maxSteps 10000000
#check @RhoFloor.Track90.five_codec
#check @RhoFloor.Track90.unpack_program
#check @RhoFloor.Track90.repack_program
#check @RhoFloor.Track90.exact_tables
#check @RhoFloor.Track90.cubing_MC
#check @RhoFloor.Track90.header_capacity
#check @RhoFloor.Track90.cave_capacity
#check @RhoFloor.Track90.fixed_capacity
#check @RhoFloor.Track90.shared_full_capacity
#check @RhoFloor.Track90.shared_filtered_capacity
#check @RhoFloor.Track90.row_exponent
#check @RhoFloor.Track90.row_ceiling
#check @RhoFloor.Track90.address_ceiling
#check @RhoFloor.Track90.catalog_size
#check @RhoFloor.Track90.suffix_charge
#check @RhoFloor.Track90.row_charge
#check @RhoFloor.Track90.joint_charge
#check @RhoFloor.Track90.binary_mem
#check @RhoFloor.Track90.binary_closed
#check @RhoFloor.Track90.xor_cancel
#check @RhoFloor.Track90.binary_card
#check @RhoFloor.Track90.affine_spec
#check @RhoFloor.Track90.code_spec
#check @RhoFloor.Track90.xor_sub
#check @RhoFloor.Track90.test_gate
#check @RhoFloor.Track90.sieve_bound
#check @RhoFloor.Track90.six_closed
#check @RhoFloor.Track90.weight32_eq
#check @RhoFloor.Track90.code_distance
#check @RhoFloor.Track90.coset_sieve
#check @RhoFloor.Track90.field_tables
#check @RhoFloor.Track90.pad_gates
#check @RhoFloor.Track90.inverse_scalar_exact
#check @RhoFloor.Track90.inverse_vector_lower
#check @RhoFloor.Track90.collision_test
#check @RhoFloor.Track90.acyclic_inverse
#check @RhoFloor.Track90.filtered_span
#check @RhoFloor.Track90.graph_filtration
#check @RhoFloor.Track90.first_gate
#check @RhoFloor.Track90.coset_cover
#check @RhoFloor.Track90.cube_lower
#check @RhoFloor.Track90.parallel_gates
#check @RhoFloor.Track90.cube_exact
#check @RhoFloor.Track90.inverse_four
#check @RhoFloor.Track90.inverse_residual
#check @RhoFloor.Track90.four_bit_inverse
#check @RhoFloor.Track90.extend_masks
#check @RhoFloor.Track90.degree_cap
#check @RhoFloor.Track90.graph_restriction
#check @RhoFloor.Track90.track51_barrier
#check @RhoFloor.Track90.inverse_top_rank_one
#check @RhoFloor.Track90.inverse_tests
#check @RhoFloor.Track90.no_third_gate
#check @RhoFloor.Track90.inverse_low_exclusion
#check @RhoFloor.Track90.physical_realization
#check @RhoFloor.Track90.prescribed_rate
#check @RhoFloor.Track90.weighted_row_limit
#check @RhoFloor.Track90.log_interval
#check @RhoFloor.Track90.entropy_tangent
#check @RhoFloor.Track90.every_column_active
#check @RhoFloor.Track90.detector_kernel_8
#check @RhoFloor.Track90.quadratic_syndromes
#check @RhoFloor.Track90.quadratic_rank
#check @RhoFloor.Track90.book_base
#check @RhoFloor.Track90.aggregate_slack
#check @RhoFloor.Track90.clipping
#check @RhoFloor.Track90.threshold_charge
#check @RhoFloor.Track90.queue_safe
#check @RhoFloor.Track90.unambiguous_parse
#check @RhoFloor.Track90.cycle_cancellation
#check @RhoFloor.Track90.salt_elimination
#check @RhoFloor.Track90.address_volume
#check @RhoFloor.Track90.shared_book
#check @RhoFloor.Track90.pilot_charge
#check @RhoFloor.Track90.decoder_average
#check @RhoFloor.Track90.parity_sieve
#check @RhoFloor.Track90.seen_one
#check @RhoFloor.Track90.seen_mul
#check @RhoFloor.Track90.observed
#check @RhoFloor.Track90.complement_in
#check @RhoFloor.Track90.observes_surj
#check @RhoFloor.Track90.common_quotient
#check @RhoFloor.Track90.extract_network
#check @RhoFloor.Track90.independent_pairs
#check @RhoFloor.Track90.independent_inverse
#check @RhoFloor.Track90.direct_rank_window
#check @RhoFloor.Track90.filtered_detection
#check @RhoFloor.Track90.clean_price
#check @RhoFloor.Track90.filtered_rate
#check @RhoFloor.Track90.full_rates
#check @RhoFloor.Track90.graph_directions
#check @RhoFloor.Track90.ring_bijective
#check @RhoFloor.Track90.ring_no_normal
#check @RhoFloor.Track90.twisted_ring
#check @RhoFloor.Track90.finite_rows
#check @RhoFloor.Track90.row_upper
#check @RhoFloor.Track90.row_lower
#check @RhoFloor.Track90.selector_stage
#check @RhoFloor.Track90.paired_selector
#check @RhoFloor.Track90.selector_thresholds
#check @RhoFloor.Track90.weighted_shear
#check @RhoFloor.Track90.minor_nonzero
#check @RhoFloor.Track90.interpolate_three
#check @RhoFloor.Track90.prepare_three
#check @RhoFloor.Track90.pad_observations
#check @RhoFloor.Track90.small_support
#check @RhoFloor.Track90.inverse_cost
#check @RhoFloor.Track90.best_trace
#check @RhoFloor.Track90.inverse_alternative
#check @RhoFloor.Track90.two_gate_inverse
#check @RhoFloor.Track90.joined_mem
#check @RhoFloor.Track90.joined_sub
#check @RhoFloor.Track90.joined_new
#check @RhoFloor.Track90.joined_closed
#check @RhoFloor.Track90.joined_le
#check @RhoFloor.Track90.joined_card
#check @RhoFloor.Track90.joined_double
#check @RhoFloor.Track90.sums_spec
#check @RhoFloor.Track90.tables_closed
#check @RhoFloor.Track90.gates_spec
#check @RhoFloor.Track90.prefix_gates
#check @RhoFloor.Track90.sums_le
#check @RhoFloor.Track90.tables_le
#check @RhoFloor.Track90.essential_bound
#check @RhoFloor.Track90.escape_window
#check @RhoFloor.Track90.track90_master_capstone
```

## Lean output

```text
RhoFloor.Track90.five_codec : (∀ (x : RhoFloor.Track67.Cube 5),
RhoFloor.Track90.placeFive x < 32 ∧ RhoFloor.Track90.asFive (RhoFloor.Track90.placeFive x) = x) ∧
∀ (i : Fin 32), RhoFloor.Track90.placeFive (RhoFloor.Track90.asFive ↑i) = ↑i
@RhoFloor.Track90.unpack_program : ∀ {V : Finset ℕ} {k : ℕ}
(h : RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V),
RhoFloor.Track67.Program (RhoFloor.Track67.inputs 5) k
(RhoFloor.Track90.unpacked V (RhoFloor.Track90.gates_spec RhoFloor.Track90.affine_spec.left h).right.left) ∧
∀ x ∈ V, x < 2 ^ 32
@RhoFloor.Track90.repack_program : ∀ {k : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube 5)},
RhoFloor.Track67.Program (RhoFloor.Track67.inputs 5) k W →
∃ V,
∃ (p : RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V),
W = RhoFloor.Track90.unpacked V (RhoFloor.Track90.gates_spec RhoFloor.Track90.affine_spec.left p).right.left
@RhoFloor.Track90.exact_tables : ∀ {k : ℕ} (F : RhoFloor.Track67.Cube 5 → RhoFloor.Track67.Cube 5) (l : List ℕ),
(∀ (i : Fin 5), ∃ a ∈ l, ∀ (x : RhoFloor.Track67.Cube 5), RhoFloor.Track90.unpack a x = F x i) →
(∀ a ∈ l, a < 2 ^ 32 ∧ ∃ i, ∀ (x : RhoFloor.Track67.Cube 5), RhoFloor.Track90.unpack a x = F x i) →
(RhoFloor.Track67.Cost (RhoFloor.Track67.inputs 5) (RhoFloor.Track67.aff (RhoFloor.Track67.coords F)) k ↔
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k l)
RhoFloor.Track90.cubing_MC : RhoFloor.Track67.MC ⇑RhoFloor.Track90.cubePerm = 7 ∧
8 ≤ RhoFloor.Track67.MC ⇑(Equiv.symm RhoFloor.Track90.cubePerm)
RhoFloor.Track90.header_capacity : RhoFloor.Track90.entropy 0.46 < 0.997 ∧
1 + 512 * (RhoFloor.Track90.entropy 0.46 - 1) < 0 ∧
0.98 * 0.46 * 4.5 = 2.0286 ∧
RhoFloor.Track90.entropy 0.165 + 0.33 < 0.999 ∧
(1 - 0.165) * RhoFloor.Track90.entropy ((0.416 - 0.165) / (1 - 0.165)) > 1 - 2 * 0.165 ∧
(1 - 0.33) * RhoFloor.Track90.entropy ((0.416 - 0.33) / (1 - 0.33)) > 1 - 2 * 0.33
RhoFloor.Track90.cave_capacity : have x := 56e-3;
have y := 16e-3;
have m := 1 - (4.5 + 3) * x - 2 * y;
x - y = 4e-2 ∧
m = 0.548 ∧
2 * x < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.entropy x + 4 * x < m ∧
RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < m ∧ RhoFloor.Track90.entropy x + 2 * x < m
RhoFloor.Track90.fixed_capacity : have x := 61e-3;
have y := 167e-4;
have m := 1 - (4.01 + 3) * x - 2 * y;
x - y = 443e-4 ∧
2 * x < RhoFloor.Track90.entropy y ∧
m * RhoFloor.Track90.lg (1 + 4 * 26e-3) + (1 - m) * RhoFloor.Track90.lg (1 + 26e-3) +
x * RhoFloor.Track90.lg (1 / 26e-3) +
2 * x <
m ∧
RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < m ∧ RhoFloor.Track90.entropy x + 2 * x < m
RhoFloor.Track90.shared_full_capacity : have x := 88e-3;
have y := 265e-4;
have a := 2 * (x + y);
x - y = 615e-4 ∧
2 * x < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.lg (1 + 4 * 28e-3) + a * (1 - RhoFloor.Track90.lg (1 + 2 * 28e-3)) +
x * RhoFloor.Track90.lg (4 / 28e-3) <
1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < 1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + 2 * x < 1 - 1 / 10000 ∧ x < 0.995 * 0.165 * (1 - a - x)
RhoFloor.Track90.shared_filtered_capacity : have x := 0.1025;
have y := 292e-4;
have a := 2 * (x + y);
x = 41 / 400 ∧
y = 73 / 2500 ∧
x - y = 733e-4 ∧
x * RhoFloor.Track90.lg ((1 + 0.6573) * (1 + 0.6573 ^ 2) / 0.6573) < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.lg (1 + 4 * 283e-4) + a * (1 - RhoFloor.Track90.lg (1 + 2 * 283e-4)) +
x * RhoFloor.Track90.lg ((1 + 693e-4 / 283e-4) * (1 + 693e-4 ^ 2 / 283e-4) / 693e-4) <
1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < 1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + 2 * x < 1 - 1 / 10000 ∧ x < 0.995 * 0.165 * (1 - a - x)
RhoFloor.Track90.row_exponent : ∃ b,
0 < b ∧
b ≤ 1 ∧ 2 * b ^ 3 + b ^ 2 = 1 ∧ 1.85228597 ≤ RhoFloor.Track90.rowRate b ∧ RhoFloor.Track90.rowRate b ≤ 1.85228602
@RhoFloor.Track90.row_ceiling : ∀ {c : ℝ},
1.85228597 ≤ c →
c ≤ 1.85228602 →
(∀ (x y : ℝ), 0 < y → y < 1 → 2 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.1609641) ∧
(∀ (x y : ℝ), 0 < y → y < 1 → c * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.1904165) ∧
2 * (0.160964 + 0.2) ≤ RhoFloor.Track90.entropy 0.2 ∧ c * (0.1904163 + 0.21688593) ≤ RhoFloor.Track90.entropy 0.21688593
@RhoFloor.Track90.address_ceiling : ∀ {x y : ℝ},
x ≤ 1 / 2 →
0 < y →
y < 1 →
RhoFloor.Track90.entropy x + 2 * (x + y) ≤ 1 →
(2 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.095210) ∧
(1.85228597 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.101378)
RhoFloor.Track90.catalog_size : ∀ (k : ℕ), Fintype.card (RhoFloor.Track90.Catalog k) = RhoFloor.Track90.rowSum k
@RhoFloor.Track90.suffix_charge : ∀ {A v w N : ℕ},
A + v ≤ N →
∀ {z : ℝ},
0 < z →
↑((A + v - 1).choose v) * ↑((N - A - v).choose w) * 2 ^ (A + v + 2 * w) * z ^ (v + w) ≤
(1 + 4 * z) ^ N * (2 / (1 + 2 * z)) ^ A
@RhoFloor.Track90.row_charge : ∀ {k i j : ℕ},
i + 2 * j ≤ k + 1 →
∀ {z t : ℝ},
0 < z →
0 < t →
t ≤ 1 →
↑((k + 1).choose i) * ↑((k - 1).choose j) * t ^ (k + 1) ≤
(1 + t / z) ^ (k + 1) * (1 + t ^ 2 / z) ^ (k - 1) * z ^ (i + j)
@RhoFloor.Track90.joint_charge : ∀ {A v w N k i j : ℕ},
A + v ≤ N →
i + j = v + w →
i + 2 * j ≤ k + 1 →
∀ {z t : ℝ},
0 < z →
0 < t →
t ≤ 1 →
↑((A + v - 1).choose v) * ↑((N - A - v).choose w) * 2 ^ (A + v + 2 * w) * (↑((k + 1).choose i) * ↑((k - 1).choose j)) ≤
(1 + 4 * z) ^ N * (2 / (1 + 2 * z)) ^ A * ((1 + t / z) ^ (k + 1) * (1 + t ^ 2 / z) ^ (k - 1)) / t ^ (k + 1)
@RhoFloor.Track90.binary_mem : ∀ {S T : Finset ℕ} {x : ℕ},
x ∈ RhoFloor.Track90.binarySum S T ↔ ∃ a ∈ S, ∃ b ∈ T, a ^^^ b = x
@RhoFloor.Track90.binary_closed : ∀ {S T : Finset ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.closedXor T → RhoFloor.Track90.closedXor (RhoFloor.Track90.binarySum S T)
RhoFloor.Track90.xor_cancel : ∀ (x y : ℕ), x ^^^ (x ^^^ y) = y
@RhoFloor.Track90.binary_card : ∀ {S T : Finset ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.closedXor T → (∀ x ∈ S, x ∈ T → x = 0) → (RhoFloor.Track90.binarySum S T).card = S.card * T.card
RhoFloor.Track90.affine_spec : RhoFloor.Track90.closedXor RhoFloor.Track90.affinePool ∧
RhoFloor.Track90.affinePool.card = 64 ∧ 4294967295 ∈ RhoFloor.Track90.affinePool
RhoFloor.Track90.code_spec : RhoFloor.Track90.closedXor RhoFloor.Track90.reachableCode ∧
RhoFloor.Track90.reachableCode.card = 2048
@RhoFloor.Track90.xor_sub : ∀ {S : Finset ℕ} {a b : ℕ}, RhoFloor.Track90.closedXor S → a ∈ S → a ^^^ b ∈ S → b ∈ S
@RhoFloor.Track90.test_gate : ∀ {S V : Finset ℕ} {x y : ℕ},
RhoFloor.Track90.closedXor V →
RhoFloor.Track90.closedXor S →
S ⊆ V →
4294967295 ∈ S → (∀ t ∈ V, t ∉ S → 9 ≤ RhoFloor.Track90.weightBits 32 t) → x ∈ S → y ∈ S → x &&& y ∈ V → x &&& y ∈ S
@RhoFloor.Track90.sieve_bound : ∀ {V : Finset ℕ} {c : ℕ × List ℕ},
c ∈ RhoFloor.Track90.forwardCases →
V ⊆ RhoFloor.Track90.joined RhoFloor.Track90.reachableCode c.1 →
∀ x ∈ V, x ∉ RhoFloor.Track90.sums RhoFloor.Track90.affinePool c.2 → 9 ≤ RhoFloor.Track90.weightBits 32 x
@RhoFloor.Track90.six_closed : ∀ {V : Finset ℕ} {k : ℕ} {c : ℕ × List ℕ},
c ∈ RhoFloor.Track90.forwardCases →
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V →
V ⊆ RhoFloor.Track90.joined RhoFloor.Track90.reachableCode c.1 →
V ⊆ RhoFloor.Track90.sums RhoFloor.Track90.affinePool c.2
RhoFloor.Track90.weight32_eq : ∀ (x : ℕ), RhoFloor.Track90.wt32 x = RhoFloor.Track90.weightBits 32 x
RhoFloor.Track90.code_distance : (RhoFloor.Track90.forwardCode.all fun u =>
RhoFloor.Track90.affine5.all fun a => decide (u ^^^ a = 0 ∨ 9 ≤ RhoFloor.Track90.wt32 (u ^^^ a))) =
true
RhoFloor.Track90.coset_sieve : RhoFloor.Track90.forwardCases.all RhoFloor.Track90.inspectCoset = true
RhoFloor.Track90.field_tables : RhoFloor.Track90.inputMasks =
[4294967295, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760] ∧
(∀ (x : Fin 32),
RhoFloor.Track90.decode5 RhoFloor.Track90.inputMasks.tail ↑x = ↑x ∧
RhoFloor.Track90.decode5 RhoFloor.Track90.cubeMasks ↑x = RhoFloor.Track90.fieldCube5 ↑x ∧
RhoFloor.Track90.fieldCube5 ↑x < 32 ∧
RhoFloor.Track90.decode5 RhoFloor.Track90.inverseMasks (RhoFloor.Track90.fieldCube5 ↑x) = ↑x ∧
RhoFloor.Track90.fieldCube5 (RhoFloor.Track90.decode5 RhoFloor.Track90.inverseMasks ↑x) = ↑x) ∧
∀ (x : Fin 32), x ≠ 0 → ∃ y, RhoFloor.Track90.fieldMul5 ↑x ↑y = 1
@RhoFloor.Track90.pad_gates : ∀ {k : ℕ} {V S : Finset ℕ},
RhoFloor.Track90.closedXor S → RhoFloor.Track90.XorGates S k V → ∀ (j : ℕ), k ≤ j → RhoFloor.Track90.XorGates S j V
@RhoFloor.Track90.inverse_scalar_exact : ∀ {u : ℕ},
u ∈ RhoFloor.Track90.inverseCode →
u ≠ 0 →
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 4 [u] ∧
∀ (j : ℕ), RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool j [u] → 4 ≤ j
@RhoFloor.Track90.inverse_vector_lower : ∀ {k : ℕ},
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.inverseMasks → 8 ≤ k
@RhoFloor.Track90.collision_test : ∀ {n s : ℕ} {u : RhoFloor.Track90.Network n s}
{W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) →
∀ (c : RhoFloor.Track90.Signal n →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
RhoFloor.Track90.outputs F ≤ c.ker → (∀ (i : Fin s), c (RhoFloor.Track90.node u i) ≠ 0 → ∃ b, c (u i b) ≠ 0) → W ≤ c.ker
@RhoFloor.Track90.acyclic_inverse : ∀ {n s : ℕ} {u : RhoFloor.Track90.Network n s}
{W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) →
RhoFloor.Track67.dim W = RhoFloor.Track67.dim (RhoFloor.Track90.outputs F) + s →
W = RhoFloor.Track90.outputs F ⊔ RhoFloor.Track67.lin (RhoFloor.Track90.node u) ∧
(∃ c,
(∀ (j : Fin s), RhoFloor.Track90.outputs F ≤ (c j).ker) ∧
(∀ (j i : Fin s), (c j) (RhoFloor.Track90.node u i) = if i = j then 1 else 0) ∧
RhoFloor.Track90.sourceOrder fun i j => ∃ b, (c j) (u i b) ≠ 0) ∧
RhoFloor.Track67.Cost (RhoFloor.Track90.outputs F) W s
@RhoFloor.Track90.filtered_span : ∀ {X : Type} {k : ℕ} [Fintype X] {R Y H : RhoFloor.Track67.Space X},
R ≤ H →
Y ≤ H →
RhoFloor.Track67.dim R ≤ 2 * k + 1 →
RhoFloor.Track67.dim H ≤ RhoFloor.Track67.dim Y + k →
∃ E ≤ R ⊓ Y,
RhoFloor.Track67.dim E ≤ k + 1 ∧
∀ (M : RhoFloor.Track67.Space X), RhoFloor.Track67.dim (R ⊔ M) ≤ k + RhoFloor.Track67.dim (E ⊔ M)
@RhoFloor.Track90.graph_filtration : ∀ {n k : ℕ}
(A : RhoFloor.Track90.PairSpace k →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k)))
(r : Fin k → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k)))
(L : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k))),
∀ Y ≤ RhoFloor.Track90.linearInputs (n + k),
RhoFloor.Track67.dim Y = n →
A.range ≤ RhoFloor.Track90.linearInputs (n + k) →
(∀ (i : Fin k), r i ∈ RhoFloor.Track67.inputs (n + k)) →
L ∈ RhoFloor.Track90.linearInputs (n + k) →
∃ E ≤ Y,
RhoFloor.Track67.dim E ≤ k + 1 ∧
∀ d ≤ n,
∀ M ≤ Y,
k + 1 + RhoFloor.Track67.dim (E ⊔ M) < d + n →
∀ b ∈ (1 ⊔ M) ^ (n - d), ∑ x, (RhoFloor.Track90.graphProduct A r * (L * b)) x = 0
@RhoFloor.Track90.first_gate : ∀ {x y : ℕ},
x ∈ RhoFloor.Track90.affinePool →
y ∈ RhoFloor.Track90.affinePool →
∃ g ∈ RhoFloor.Track90.firstMasks, x &&& y ∈ RhoFloor.Track90.joined RhoFloor.Track90.affinePool g
RhoFloor.Track90.coset_cover : ∀ g ∈ RhoFloor.Track90.firstMasks,
∃ c ∈ RhoFloor.Track90.forwardCases, g ^^^ c.1 ∈ RhoFloor.Track90.reachableCode ∧ g ∉ RhoFloor.Track90.reachableCode
@RhoFloor.Track90.cube_lower : ∀ {k : ℕ},
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.cubeMasks → 7 ≤ k
RhoFloor.Track90.parallel_gates : ∀ (l : List (ℕ × ℕ)),
RhoFloor.Track90.admissibleInputs l = true →
∃ V,
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool l.length V ∧
∀ (x : ℕ), RhoFloor.Track90.availableAfter l x = true → x ∈ V
RhoFloor.Track90.cube_exact : RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 7 RhoFloor.Track90.cubeMasks ∧
∀ (k : ℕ), RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.cubeMasks → 7 ≤ k
RhoFloor.Track90.inverse_four : RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 4 [4196241618]
@RhoFloor.Track90.inverse_residual : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∃ Z ≤ RhoFloor.Track67.inputs n,
RhoFloor.Track67.dim Z ≤ n ∧
RhoFloor.Track67.dim Z ≤ RhoFloor.Track67.MC ⇑F ∧ RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ Z
RhoFloor.Track90.four_bit_inverse : ∀ (F : Equiv.Perm (RhoFloor.Track67.Cube 4)),
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ 2 * RhoFloor.Track67.MC ⇑F
@RhoFloor.Track90.extend_masks : ∀ {X : Type} [Fintype X] {q : ℕ} (P Y : RhoFloor.Track67.Space X),
P ≤ Y → RhoFloor.Track67.dim P ≤ q → q ≤ RhoFloor.Track67.dim Y → ∃ M, P ≤ M ∧ M ≤ Y ∧ RhoFloor.Track67.dim M = q
@RhoFloor.Track90.degree_cap : ∀ {X : Type} [Fintype X] {s : ℕ} (T H : RhoFloor.Track67.Space X),
T ≤ H → RhoFloor.Track67.dim T ≤ s → ∀ (j : ℕ), (1 ⊔ T) ^ j ≤ (1 ⊔ H) ^ s
@RhoFloor.Track90.graph_restriction : ∀ {X : Type} [Fintype X] {s q : ℕ}
(A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word X) (r : Fin s → RhoFloor.Track67.Word X)
(Y H : RhoFloor.Track67.Space X),
Y ≤ H →
A.range ≤ H →
(∀ (i : Fin s), r i ∈ 1 ⊔ H) →
RhoFloor.Track67.dim H ≤ RhoFloor.Track67.dim Y + s →
RhoFloor.Track90.threshold q ≤ s →
q ≤ RhoFloor.Track67.dim Y →
∃ M ≤ Y, RhoFloor.Track67.dim M = q ∧ ∀ b ∈ (1 ⊔ M) ^ q, RhoFloor.Track90.graphProduct A r * b ∈ (1 ⊔ H) ^ (2 * s)
@RhoFloor.Track90.track51_barrier : ∀ {s q n D : ℕ}
(A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(r : Fin s → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(Y : RhoFloor.Track67.Space (RhoFloor.Track67.Cube (n + s)))
(L : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
Y ≤ RhoFloor.Track90.linearInputs (n + s) →
RhoFloor.Track67.dim Y = n →
A.range ≤ RhoFloor.Track90.linearInputs (n + s) →
(∀ (i : Fin s), r i ∈ RhoFloor.Track67.inputs (n + s)) →
L ∈ RhoFloor.Track67.inputs (n + s) →
RhoFloor.Track90.threshold q ≤ s →
s + 1 < D + q → ¬RhoFloor.Track90.bladePass Y (RhoFloor.Track90.graphProduct A r) L n D q
@RhoFloor.Track90.inverse_top_rank_one : ∀ {s n : ℕ},
0 < s →
s + 1 ≤ n →
∀ (A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(r : Fin s → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
∀ Y ≤ RhoFloor.Track90.linearInputs (n + s),
A.range ≤ RhoFloor.Track90.linearInputs (n + s) →
(∀ (i : Fin s), r i ∈ RhoFloor.Track67.inputs (n + s)) →
(∀ t ∈ (1 ⊔ Y) ^ (n - 1), (RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r)) t = 0) →
∀ (a b : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
a ∈ RhoFloor.Track90.linearInputs (n + s) →
b ∈ RhoFloor.Track90.linearInputs (n + s) →
∀ (f g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
f ∈ (1 ⊔ Y) ^ (n - s - 1) →
g ∈ (1 ⊔ Y) ^ (n - s - 1) →
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * f)) a *
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * g)) b =
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * f)) b *
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * g)) a
@RhoFloor.Track90.inverse_tests : ∀ {g : ℕ},
g ∈ RhoFloor.Track90.firstMasks →
∃ m,
RhoFloor.Track90.parity32 m 4196241618 = 1 ∧
(∀ u ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 m u = 0) ∧
(∀ u ∈ RhoFloor.Track90.firstSpace g, ∀ v ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 m (u &&& v) = 0) ∧
∀ v ∈ RhoFloor.Track90.firstSpace g,
m &&& v = m ∨
∃ p,
p &&& v = 0 ∧
RhoFloor.Track90.parity32 p 4196241618 = 1 ∧ ∀ u ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 p u = 0
@RhoFloor.Track90.no_third_gate : ∀ {g r s x y : ℕ},
g ∈ RhoFloor.Track90.firstMasks →
r ∈ RhoFloor.Track90.firstSpace g →
s ∈ RhoFloor.Track90.firstSpace g →
x ∈ RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s) →
y ∈ RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s) →
4196241618 ∉ RhoFloor.Track90.joined (RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s)) (x &&& y)
@RhoFloor.Track90.inverse_low_exclusion : ∀ {V : Finset ℕ},
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool 3 V → 4196241618 ∉ V
@RhoFloor.Track90.physical_realization : ∀ {n k r : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.Prescribed F r k →
(∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑F)) k f →
f ∉ 1 → RhoFloor.Track90.FilteredTop F k f) →
RhoFloor.Track90.Realized F r k
RhoFloor.Track90.prescribed_rate : ∀ (F : (n : ℕ) → Equiv.Perm (RhoFloor.Track67.Cube n)) (N₀ : ℕ),
(∀ n ≥ N₀, RhoFloor.Track90.Prescribed (F n) (73 * n / 2500) (41 * n / 400)) →
(∀ n ≥ N₀,
∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(F n))) (41 * n / 400) f →
f ∉ 1 → RhoFloor.Track90.FilteredTop (F n) (41 * n / 400) f) →
∀ n ≥ max N₀ 3,
2 * n + 41 * n / 400 - 73 * n / 2500 - 2 ≤ RhoFloor.Track67.Tclean (F n) ∧
20733 * n ≤ 10000 * (RhoFloor.Track67.Tclean (F n) + 3)
@RhoFloor.Track90.weighted_row_limit : ∀ {b : ℝ},
0 < b →
b ≤ 1 →
2 * b ^ 3 + b ^ 2 = 1 →
Filter.Tendsto (fun k => RhoFloor.Track90.lg ↑(RhoFloor.Track90.rows k) / ↑k) Filter.atTop
(nhds (RhoFloor.Track90.rowRate b))
RhoFloor.Track90.log_interval : ∀ (x a b : ℚ) (n : ℕ),
RhoFloor.Track90.intervalTest x a b n = true → ↑a ≤ RhoFloor.Track90.lg ↑x ∧ RhoFloor.Track90.lg ↑x ≤ ↑b
@RhoFloor.Track90.entropy_tangent : ∀ {p y : ℝ},
0 < p →
p < 1 →
0 < y →
y < 1 → RhoFloor.Track90.entropy y ≤ y * RhoFloor.Track90.lg (1 / p) + (1 - y) * RhoFloor.Track90.lg (1 / (1 - p))
@RhoFloor.Track90.every_column_active : ∀ {K : Type} [inst : Field K] [inst_1 : CharP K 2]
[inst_2 : Algebra RhoFloor.Track67.B K] {d : ℕ} (v : Fin d → K),
LinearIndependent RhoFloor.Track67.B v → (RhoFloor.Track90.consecutive K d) v ≠ 0
RhoFloor.Track90.detector_kernel_8 : let K := GaloisField 2 8;
have D := exteriorPower.alternatingMapLinearEquiv (RhoFloor.Track90.consecutive K 5);
Module.finrank RhoFloor.Track67.B ↥(⋀[RhoFloor.Track67.B]^5 K) = 56 ∧
Module.finrank RhoFloor.Track67.B ↥D.range = 8 ∧ Module.finrank RhoFloor.Track67.B ↥D.ker = 48 ∧ ¬Function.Injective ⇑D
@RhoFloor.Track90.quadratic_syndromes : ∀ {K : Type} [inst : Field K] [CharP K 2]
[inst_2 : Algebra RhoFloor.Track67.B K] {s : ℕ},
0 < s →
∀ (u : Fin s ⊕ Fin s → K),
LinearIndependent RhoFloor.Track67.B u → ∃ j, 1 ≤ j ∧ j ≤ s ∧ RhoFloor.Track90.polarRead u j ≠ 0
@RhoFloor.Track90.quadratic_rank : ∀ {s : ℕ} {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V]
(L : Fin s ⊕ Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
LinearIndependent RhoFloor.Track67.B L →
(∀ (x y : V),
((RhoFloor.Track90.polar L) x) y =
RhoFloor.Track90.quadratic L (x + y) + RhoFloor.Track90.quadratic L x + RhoFloor.Track90.quadratic L y) ∧
Module.finrank RhoFloor.Track67.B ↥(RhoFloor.Track90.polar L).range = 2 * s
@RhoFloor.Track90.book_base : ∀ {I X : Type} [inst : DecidableEq X] (L w : ℕ) (earlier : Finset I)
(faces : I → Finset X) (project : X → ℕ),
(∀ i ∈ earlier, (faces i).card ≤ 2 ^ w) →
earlier.card < 2 ^ (L - 2 * w) →
∃! b,
b < 2 ^ (L - w) ∧
b ∉ Finset.image project (earlier.biUnion faces) ∧
∀ c < 2 ^ (L - w), c ∉ Finset.image project (earlier.biUnion faces) → b ≤ c
@RhoFloor.Track90.aggregate_slack : ∀ {I : Type} (S : Finset I) (L w : I → ℕ) (rank : I → ℝ),
(∀ i ∈ S, 0 ≤ rank i) →
∑ i ∈ S, rank i + ↑S.card < ∑ i ∈ S, (↑(L i) - 2 * ↑(w i)) →
∑ i ∈ S, ↑⌈rank i⌉₊ < ∑ i ∈ S, ↑(L i - 2 * w i) ∧ ∃ i ∈ S, ⌈rank i⌉₊ ≤ L i - 2 * w i
RhoFloor.Track90.clipping : ∀ (L w c : ℕ), ↑(L - 2 * w) - ↑c = ↑L - 2 * ↑w - ↑c + ↑(2 * w - L)
@RhoFloor.Track90.threshold_charge : ∀ {e a δ : ℝ},
0 < δ →
0 ≤ a →
a ≤ e →
∀ (correct : Bool),
(correct = false → δ ≤ a + e) →
0 ≤ RhoFloor.Track90.confidence a δ ∧
RhoFloor.Track90.confidence a δ ≤ 1 ∧
(if correct = true then 1 - RhoFloor.Track90.confidence a δ else 1 + RhoFloor.Track90.confidence a δ) ≤ 2 * e / δ
@RhoFloor.Track90.queue_safe : ∀ {I : Type} (L start : ℤ) (cost supply : I → ℤ) (first last : Finset I),
(∀ i ∈ first, cost i ≤ supply i) →
(∀ i ∈ last, supply i ≤ cost i) →
L ≤ start →
L ≤ start + ∑ i ∈ first, (supply i - cost i) + ∑ i ∈ last, (supply i - cost i) →
(∀ A ⊆ first, L ≤ start + ∑ i ∈ A, (supply i - cost i)) ∧
∀ A ⊆ last, L ≤ start + ∑ i ∈ first, (supply i - cost i) + ∑ i ∈ A, (supply i - cost i)
@RhoFloor.Track90.unambiguous_parse : ∀ {I X K P : Type} [inst : Field K] (pack : P → K),
Function.Injective pack →
∀ (write : I × P × Kˣ → X) (read : X → I × K × K),
(∀ (i : I) (p : P) (z : Kˣ), read (write (i, p, z)) = (i, ↑z, ↑z * pack p)) →
Function.Injective write ∧ ∀ x ∈ Set.range write, ∃! a, write a = x
@RhoFloor.Track90.cycle_cancellation : ∀ {n : ℕ} (I J A C : Finset (Fin n)) (x y z : RhoFloor.Track67.Cube n),
0 < I.card →
0 < J.card →
A.card = I.card →
(A = I → C.card ≤ J.card) →
∑ p,
∑ q,
(RhoFloor.Track67.Mono A (x + RhoFloor.Track67.mask I p) *
(RhoFloor.Track67.Mono C (y + RhoFloor.Track67.mask J q) + RhoFloor.Track67.Mono C (x + RhoFloor.Track67.mask I p)) +
RhoFloor.Track67.Mono A (y + RhoFloor.Track67.mask J q) *
(RhoFloor.Track67.Mono C z + RhoFloor.Track67.Mono C (y + RhoFloor.Track67.mask J q)) +
RhoFloor.Track67.Mono A z * (RhoFloor.Track67.Mono C (x + RhoFloor.Track67.mask I p) + RhoFloor.Track67.Mono C z)) =
if I = A ∧ J = C then 1 else 0
@RhoFloor.Track90.salt_elimination : ∀ {u d : ℕ},
∀ f ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ d, d < u → ∑ z, f ↑z = f 0
@RhoFloor.Track90.address_volume : ∀ {n r u d : ℕ}
(put :
RhoFloor.Track67.Layer (Fin n) d × RhoFloor.Track67.Cube (r + d) × { z // z ≠ 0 } × Fin 3 → RhoFloor.Track67.Cube n),
Function.Injective put → n.choose d * (2 ^ (r + d) * ((2 ^ u - 1) * 3)) ≤ 2 ^ n
@RhoFloor.Track90.shared_book : ∀ {I X : Type} [inst : DecidableEq X] (L w : ℕ) (groups : Finset I)
(eligible : Finset ℕ) (faces : I → Finset X) (project : X → ℕ),
groups.card ≤ L + 1 →
2 ^ (L - w) ≤ 2 * eligible.card →
(∀ i ∈ groups, 8 * (L + 1) * (faces i).card ≤ 2 ^ (L - w)) →
∃! b,
b ∈ eligible ∧
b ∉ Finset.image project (groups.biUnion faces) ∧
∀ c ∈ eligible, c ∉ Finset.image project (groups.biUnion faces) → b ≤ c
@RhoFloor.Track90.pilot_charge : ∀ {I : Type} (S : Finset I) (w cost : I → ℕ) (L D : ℕ),
(∀ i ∈ S, cost i = 0 ∨ cost i = 1 ∧ 165 * L ≤ 1000 * w i ∨ cost i = 2 ∧ 330 * L ≤ 1000 * w i) →
∑ i ∈ S, w i ≤ D → 1000 * D * 1000 < 995 * 165 * L * S.card → 1000 * ∑ i ∈ S, cost i < 995 * S.card
@RhoFloor.Track90.decoder_average : ∀ {I : Type} (S : Finset I) (e a : I → ℝ) (correct : I → Bool) (δ : ℝ),
0 < δ →
(∀ i ∈ S, 0 ≤ a i) →
(∀ i ∈ S, a i ≤ e i) →
(∀ i ∈ S, correct i = false → δ ≤ a i + e i) →
(∑ i ∈ S,
if correct i = true then 1 - RhoFloor.Track90.confidence (a i) δ else 1 + RhoFloor.Track90.confidence (a i) δ) ≤
(2 * ∑ i ∈ S, e i) / δ
RhoFloor.Track90.parity_sieve : RhoFloor.Track90.probes.all RhoFloor.Track90.passMasks = true
@RhoFloor.Track90.seen_one : ∀ {X I : Type} (p : X → I), 1 ≤ RhoFloor.Track90.seenBy p
@RhoFloor.Track90.seen_mul : ∀ {X I : Type} {p : X → I} {a b : RhoFloor.Track67.Word X},
a ∈ RhoFloor.Track90.seenBy p → b ∈ RhoFloor.Track90.seenBy p → a * b ∈ RhoFloor.Track90.seenBy p
@RhoFloor.Track90.observed : ∀ {X : Type} [inst : Fintype X] (U : RhoFloor.Track67.Space X),
U ≤ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U)
@RhoFloor.Track90.complement_in : ∀ {X : Type} [Fintype X] (U L : RhoFloor.Track67.Space X),
U ≤ L → ∃ V, U ⊔ V = L ∧ RhoFloor.Track67.dim U + RhoFloor.Track67.dim V = RhoFloor.Track67.dim L
@RhoFloor.Track90.observes_surj : ∀ {n : ℕ} {U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
(F : Equiv.Perm (RhoFloor.Track67.Cube n)),
U ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) → Function.Surjective (RhoFloor.Track90.observes U)
@RhoFloor.Track90.common_quotient : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∀ U ≤ RhoFloor.Track90.linearInputs n,
RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) ≤
RhoFloor.Track90.linearInputs n ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U) →
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.dim V = RhoFloor.Track67.dim U ∧
RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) = RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U) ∧
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)
@RhoFloor.Track90.extract_network : ∀ {n s : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
∃ u U, RhoFloor.Track90.traceOK u W ∧ RhoFloor.Track90.directSpan u W U
@RhoFloor.Track90.independent_pairs : ∀ {n s : ℕ} {W U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
{u : RhoFloor.Track90.Network n s},
RhoFloor.Track90.directSpan u W U → RhoFloor.Track67.dim U = 2 * s → Function.Surjective (RhoFloor.Track90.adjusted u)
@RhoFloor.Track90.independent_inverse : ∀ {n s : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{u : RhoFloor.Track90.Network n s} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) → RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ s
@RhoFloor.Track90.direct_rank_window : ∀ {n s q D : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{f : RhoFloor.Track90.Signal n} {u : RhoFloor.Track90.Network n s}
{W U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
RhoFloor.Track90.outputs F ≤ W →
RhoFloor.Track90.directSpan u W U →
f ∈ RhoFloor.Track67.inputs n →
2 ≤ D →
1 ≤ q →
q ≤ n →
RhoFloor.Track90.derivativePass F f D q →
s + 1 < D + q →
2 * s < RhoFloor.Track67.MC ⇑(Equiv.symm F) →
s + 4 ≤ RhoFloor.Track67.dim U ∧ RhoFloor.Track67.dim U ≤ 2 * s - 1 ∧ 5 ≤ s
@RhoFloor.Track90.filtered_detection : ∀ {n r k : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.Realized F r k → RhoFloor.Track67.Layout.Detects F r k
@RhoFloor.Track90.clean_price : ∀ {n r k : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
r + k + 1 < n → RhoFloor.Track90.Realized F r k → 2 * n + k - r - 2 ≤ RhoFloor.Track67.Tclean F
RhoFloor.Track90.filtered_rate : ∀ (F : (n : ℕ) → Equiv.Perm (RhoFloor.Track67.Cube n)) (N₀ : ℕ),
(∀ n ≥ N₀, RhoFloor.Track90.Realized (F n) (73 * n / 2500) (41 * n / 400)) →
∀ n ≥ max N₀ 3,
2 * n + 41 * n / 400 - 73 * n / 2500 - 2 ≤ RhoFloor.Track67.Tclean (F n) ∧
20733 * n ≤ 10000 * (2 * n + 41 * n / 400 - 73 * n / 2500 - 2 + 3)
@RhoFloor.Track90.full_rates : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
3 ≤ n →
(RhoFloor.Track67.Layout.Detects F (16 * n / 1000) (56 * n / 1000) → 204 * n ≤ 100 * (RhoFloor.Track67.Tclean F + 3)) ∧
(RhoFloor.Track67.Layout.Detects F (167 * n / 10000) (61 * n / 1000) →
20443 * n ≤ 10000 * (RhoFloor.Track67.Tclean F + 3)) ∧
(RhoFloor.Track67.Layout.Detects F (265 * n / 10000) (88 * n / 1000) →
20615 * n ≤ 10000 * (RhoFloor.Track67.Tclean F + 3))
@RhoFloor.Track90.graph_directions : ∀ {m s : ℕ}
(f : Fin s → RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (π : Equiv.Perm (Fin s)),
(∀ (i : Fin s), f i ≠ 0) →
∀ (b : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (d : RhoFloor.Track67.Cube s),
RhoFloor.Track90.closedHyps f π b d → b = 0 ∧ d = 0
@RhoFloor.Track90.ring_bijective : ∀ {m : ℕ} (shift : RhoFloor.Track67.Cube (m + 1) → RhoFloor.Track67.Cube m),
Function.Bijective (RhoFloor.Track90.ringCell shift)
@RhoFloor.Track90.ring_no_normal : ∀ {m : ℕ},
1 ≤ m →
∀ (shift : RhoFloor.Track67.Cube (m + 1) → RhoFloor.Track67.Cube m)
(b : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (d : RhoFloor.Track67.Cube (m + 1)),
(∀ (x : RhoFloor.Track67.Cube (m + 1)) (a a' : RhoFloor.Track67.Cube m),
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell shift (a, x)) =
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell shift (a', x))) →
b = 0 ∧ d = 0
@RhoFloor.Track90.twisted_ring : ∀ {m : ℕ} (b : RhoFloor.Track67.Cube (m + 2) →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B)
(d : RhoFloor.Track67.Cube (m + 3)),
(∀ (x : RhoFloor.Track67.Cube (m + 2 + 1)) (a a' : RhoFloor.Track67.Cube (m + 2)),
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell RhoFloor.Track90.twist (a, x)) =
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell RhoFloor.Track90.twist (a', x))) →
b = 0 ∧ d = 0
RhoFloor.Track90.finite_rows : RhoFloor.Track90.rows 204 =
76519096524054417373482885119673105033627004048136827408380579689115201972898803730956557425365433480160854873263 ∧
512 * RhoFloor.Track90.rows 204 ≤ Nat.choose 512 113 ∧ 2 * 512 + 204 - 113 - 2 = 1113 ∧ 2160964 * 512 < 1113 * 1000000
RhoFloor.Track90.row_upper : ∀ (k : ℕ) {b : ℝ},
0 < b → b ≤ 1 → ↑(RhoFloor.Track90.rowSum k) * b ^ (k + 1) ≤ (1 + b) ^ (k + 1) * (1 + b ^ 2) ^ (k - 1)
@RhoFloor.Track90.row_lower : ∀ {k : ℕ},
1 ≤ k →
∀ {b : ℝ},
0 < b →
b ≤ 1 →
2 * b ^ 3 + b ^ 2 = 1 →
(1 + b) ^ (k + 1) * (1 + b ^ 2) ^ (k - 1) * b ^ 4 ≤ (↑k + 2) * ↑k * ↑(RhoFloor.Track90.rowSum k) * b ^ (k + 1)
@RhoFloor.Track90.selector_stage : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V]
[FiniteDimensional RhoFloor.Track67.B V] {s q : ℕ} (f : Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube 2),
s ≤ Module.finrank RhoFloor.Track67.B V →
RhoFloor.Track90.threshold q ≤ s →
∀ i ≤ q,
∃ W,
Module.finrank RhoFloor.Track67.B ↥W = i ∧
(∀ (j : Fin s), RhoFloor.Track67.dim (Submodule.map (f j) W) ≤ 1) ∧
∃ A, (q - 1) * 2 ^ (q - i) + 1 ≤ A.card + i ∧ ∀ j ∈ A, Submodule.map (f j) W = ⊥
@RhoFloor.Track90.paired_selector : ∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V]
[FiniteDimensional RhoFloor.Track67.B V] {s q : ℕ} (f : Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube 2),
s ≤ Module.finrank RhoFloor.Track67.B V →
RhoFloor.Track90.threshold q ≤ s →
∃ W, Module.finrank RhoFloor.Track67.B ↥W = q ∧ ∀ (j : Fin s), RhoFloor.Track67.dim (Submodule.map (f j) W) ≤ 1
RhoFloor.Track90.selector_thresholds : RhoFloor.Track90.threshold 1 = 1 ∧
RhoFloor.Track90.threshold 2 = 5 ∧ RhoFloor.Track90.threshold 3 = 17 ∧ RhoFloor.Track90.threshold 4 = 49
@RhoFloor.Track90.weighted_shear : ∀ {K V T : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V]
[inst_3 : Fintype T] {d : ℕ} {E L : Type} [Fintype E] [Fintype L] (c : T → K) (w : T → Fin d → V)
(f : E ⊕ L → V →ₗ[K] K) (U : Submodule K V) (budget : ℕ),
(Function.Injective fun x i => (f (Sum.inl i)) ↑x) →
(∀ (t : T), ∃ P, d + P.card ≤ budget ∧ ∀ j ∉ P, w t j ∈ U) →
(∀ (r : Fin d → E ⊕ L),
Function.Injective r → d + (RhoFloor.Track90.lateSet r).card ≤ budget → RhoFloor.Track90.minorSignal c w (f ∘ r) = 0) →
∀ (r : Fin d → E ⊕ L), RhoFloor.Track90.minorSignal c w (f ∘ r) = 0
@RhoFloor.Track90.minor_nonzero : ∀ {K I T : Type} [inst : Field K] [inst_1 : Fintype T] {d : ℕ} [Fintype I]
[DecidableEq I] {m : ℕ} (v : Fin m → I → K),
LinearIndependent K v →
∀ (p : T → Fin d ↪ Fin m) (a : T),
(∀ (t : T), t ≠ a → ∃ j, ∀ (i : Fin d), (p t) j ≠ (p a) i) →
∃ r, (RhoFloor.Track90.minorSignal (fun x => 1) (fun t => v ∘ ⇑(p t)) fun i => LinearMap.proj (r i)) ≠ 0
@RhoFloor.Track90.interpolate_three : ∀ {X : Type} (p : X → RhoFloor.Track67.Cube 3) {P : RhoFloor.Track67.Space X},
RhoFloor.Track90.readyThree p P →
∀ (f : RhoFloor.Track90.Signal 3), ∑ x, f x = 0 ∨ RhoFloor.Track90.triple p ∈ P → f ∘ p ∈ P
@RhoFloor.Track90.prepare_three : ∀ {X : Type} (p : X → RhoFloor.Track67.Cube 3) (S : RhoFloor.Track67.Space X),
1 ≤ S →
(∀ (i : Fin 3), RhoFloor.Track67.coords p i ∈ S) → ∃ P, RhoFloor.Track67.Program S 3 P ∧ RhoFloor.Track90.readyThree p P
@RhoFloor.Track90.pad_observations : ∀ {X : Type} {n : ℕ} [inst : Fintype X] (V : RhoFloor.Track67.Space X),
RhoFloor.Track67.dim V ≤ n →
∃ p,
(∀ (i : Fin n), RhoFloor.Track67.coords p i ∈ V) ∧
RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ≤ RhoFloor.Track90.seenBy p
@RhoFloor.Track90.small_support : ∀ {X : Type} [inst : Fintype X] {V S : RhoFloor.Track67.Space X},
1 ≤ S →
V ≤ S →
(RhoFloor.Track67.dim V ≤ 1 → RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ≤ S) ∧
(RhoFloor.Track67.dim V ≤ 3 → RhoFloor.Track67.Cost S (S ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)) 4)
@RhoFloor.Track90.inverse_cost : ∀ {n s : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track67.Cost (RhoFloor.Track90.outputs F) (RhoFloor.Track67.inputs n) s →
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ s
@RhoFloor.Track90.best_trace : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∃ u W U,
RhoFloor.Track90.traceOK u W ∧
RhoFloor.Track90.directSpan u W U ∧
RhoFloor.Track67.dim W = RhoFloor.Track67.dim (RhoFloor.Track90.outputs F) + RhoFloor.Track67.MC ⇑F ∧
RhoFloor.Track90.outputs F ≤ W ∧ RhoFloor.Track67.inputs n ≤ W
@RhoFloor.Track90.inverse_alternative : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ RhoFloor.Track67.MC ⇑F ∨
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.dim V < 2 * RhoFloor.Track67.MC ⇑F ∧
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)
@RhoFloor.Track90.two_gate_inverse : ∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.MC ⇑F ≤ 2 → RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ 2 * RhoFloor.Track67.MC ⇑F
@RhoFloor.Track90.joined_mem : ∀ {S : Finset ℕ} {x g : ℕ},
x ∈ RhoFloor.Track90.joined S g ↔ x ∈ S ∨ ∃ a ∈ S, a ^^^ g = x
RhoFloor.Track90.joined_sub : ∀ (S : Finset ℕ) (g : ℕ), S ⊆ RhoFloor.Track90.joined S g
@RhoFloor.Track90.joined_new : ∀ {S : Finset ℕ},
RhoFloor.Track90.closedXor S → ∀ (g : ℕ), g ∈ RhoFloor.Track90.joined S g
@RhoFloor.Track90.joined_closed : ∀ {S : Finset ℕ},
RhoFloor.Track90.closedXor S → ∀ (g : ℕ), RhoFloor.Track90.closedXor (RhoFloor.Track90.joined S g)
@RhoFloor.Track90.joined_le : ∀ {S T : Finset ℕ} {g : ℕ},
RhoFloor.Track90.closedXor T → S ⊆ T → g ∈ T → RhoFloor.Track90.joined S g ⊆ T
RhoFloor.Track90.joined_card : ∀ (S : Finset ℕ) (g : ℕ), (RhoFloor.Track90.joined S g).card ≤ 2 * S.card
@RhoFloor.Track90.joined_double : ∀ {S : Finset ℕ} {g : ℕ},
RhoFloor.Track90.closedXor S → g ∉ S → (RhoFloor.Track90.joined S g).card = 2 * S.card
@RhoFloor.Track90.sums_spec : ∀ {S : Finset ℕ},
RhoFloor.Track90.closedXor S →
∀ (l : List ℕ),
S ⊆ RhoFloor.Track90.sums S l ∧
RhoFloor.Track90.closedXor (RhoFloor.Track90.sums S l) ∧
(∀ x ∈ l, x ∈ RhoFloor.Track90.sums S l) ∧ (RhoFloor.Track90.sums S l).card ≤ 2 ^ l.length * S.card
RhoFloor.Track90.tables_closed : ∀ (l : List ℕ), RhoFloor.Track90.closedXor (RhoFloor.Track90.tables l).toFinset
@RhoFloor.Track90.gates_spec : ∀ {S V : Finset ℕ} {k : ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.XorGates S k V → S ⊆ V ∧ RhoFloor.Track90.closedXor V ∧ V.card ≤ 2 ^ k * S.card
@RhoFloor.Track90.prefix_gates : ∀ {S V : Finset ℕ} {k : ℕ},
RhoFloor.Track90.XorGates S k V → ∀ j ≤ k, ∃ P ⊆ V, RhoFloor.Track90.XorGates S j P ∧ V.card ≤ 2 ^ (k - j) * P.card
@RhoFloor.Track90.sums_le : ∀ {S V : Finset ℕ},
RhoFloor.Track90.closedXor V → S ⊆ V → ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ V) → RhoFloor.Track90.sums S l ⊆ V
@RhoFloor.Track90.tables_le : ∀ {V : Finset ℕ},
RhoFloor.Track90.closedXor V → ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ V) → ∀ a ∈ RhoFloor.Track90.tables l, a ∈ V
@RhoFloor.Track90.essential_bound : ∀ {n D q : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{V : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} {f : RhoFloor.Track90.Signal n},
V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) →
f ∈ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) →
2 ≤ D → 1 ≤ q → q ≤ n → RhoFloor.Track90.derivativePass F f D q → D + q + 2 ≤ RhoFloor.Track67.dim V
@RhoFloor.Track90.escape_window : ∀ {n D q : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)}
{f : RhoFloor.Track90.Signal n},
f ∈ RhoFloor.Track67.inputs n →
2 ≤ D →
1 ≤ q →
q ≤ n →
RhoFloor.Track90.derivativePass F f D q →
RhoFloor.Track67.MC ⇑F + 1 < D + q →
2 * RhoFloor.Track67.MC ⇑F < RhoFloor.Track67.MC ⇑(Equiv.symm F) →
5 ≤ RhoFloor.Track67.MC ⇑F ∧
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ∧
RhoFloor.Track67.MC ⇑F + 4 ≤ RhoFloor.Track67.dim V ∧ RhoFloor.Track67.dim V ≤ 2 * RhoFloor.Track67.MC ⇑F - 1
RhoFloor.Track90.track90_master_capstone : ((∀ (x : RhoFloor.Track67.Cube 5),
RhoFloor.Track90.placeFive x < 32 ∧ RhoFloor.Track90.asFive (RhoFloor.Track90.placeFive x) = x) ∧
∀ (i : Fin 32), RhoFloor.Track90.placeFive (RhoFloor.Track90.asFive ↑i) = ↑i) ∧
(∀ {V : Finset ℕ} {k : ℕ} (h : RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V),
RhoFloor.Track67.Program (RhoFloor.Track67.inputs 5) k
(RhoFloor.Track90.unpacked V (RhoFloor.Track90.gates_spec RhoFloor.Track90.affine_spec.left h).right.left) ∧
∀ x ∈ V, x < 2 ^ 32) ∧
(∀ {k : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube 5)},
RhoFloor.Track67.Program (RhoFloor.Track67.inputs 5) k W →
∃ V,
∃ (p : RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V),
W = RhoFloor.Track90.unpacked V (RhoFloor.Track90.gates_spec RhoFloor.Track90.affine_spec.left p).right.left) ∧
(∀ {k : ℕ} (F : RhoFloor.Track67.Cube 5 → RhoFloor.Track67.Cube 5) (l : List ℕ),
(∀ (i : Fin 5), ∃ a ∈ l, ∀ (x : RhoFloor.Track67.Cube 5), RhoFloor.Track90.unpack a x = F x i) →
(∀ a ∈ l, a < 2 ^ 32 ∧ ∃ i, ∀ (x : RhoFloor.Track67.Cube 5), RhoFloor.Track90.unpack a x = F x i) →
(RhoFloor.Track67.Cost (RhoFloor.Track67.inputs 5) (RhoFloor.Track67.aff (RhoFloor.Track67.coords F)) k ↔
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k l)) ∧
(RhoFloor.Track67.MC ⇑RhoFloor.Track90.cubePerm = 7 ∧ 8 ≤ RhoFloor.Track67.MC ⇑(Equiv.symm RhoFloor.Track90.cubePerm)) ∧
(RhoFloor.Track90.entropy 0.46 < 0.997 ∧
1 + 512 * (RhoFloor.Track90.entropy 0.46 - 1) < 0 ∧
0.98 * 0.46 * 4.5 = 2.0286 ∧
RhoFloor.Track90.entropy 0.165 + 0.33 < 0.999 ∧
(1 - 0.165) * RhoFloor.Track90.entropy ((0.416 - 0.165) / (1 - 0.165)) > 1 - 2 * 0.165 ∧
(1 - 0.33) * RhoFloor.Track90.entropy ((0.416 - 0.33) / (1 - 0.33)) > 1 - 2 * 0.33) ∧
(have x := 56e-3;
have y := 16e-3;
have m := 1 - (4.5 + 3) * x - 2 * y;
x - y = 4e-2 ∧
m = 0.548 ∧
2 * x < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.entropy x + 4 * x < m ∧
RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < m ∧ RhoFloor.Track90.entropy x + 2 * x < m) ∧
(have x := 61e-3;
have y := 167e-4;
have m := 1 - (4.01 + 3) * x - 2 * y;
x - y = 443e-4 ∧
2 * x < RhoFloor.Track90.entropy y ∧
m * RhoFloor.Track90.lg (1 + 4 * 26e-3) + (1 - m) * RhoFloor.Track90.lg (1 + 26e-3) +
x * RhoFloor.Track90.lg (1 / 26e-3) +
2 * x <
m ∧
RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < m ∧ RhoFloor.Track90.entropy x + 2 * x < m) ∧
(have x := 88e-3;
have y := 265e-4;
have a := 2 * (x + y);
x - y = 615e-4 ∧
2 * x < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.lg (1 + 4 * 28e-3) + a * (1 - RhoFloor.Track90.lg (1 + 2 * 28e-3)) +
x * RhoFloor.Track90.lg (4 / 28e-3) <
1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < 1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + 2 * x < 1 - 1 / 10000 ∧ x < 0.995 * 0.165 * (1 - a - x)) ∧
(have x := 0.1025;
have y := 292e-4;
have a := 2 * (x + y);
x = 41 / 400 ∧
y = 73 / 2500 ∧
x - y = 733e-4 ∧
x * RhoFloor.Track90.lg ((1 + 0.6573) * (1 + 0.6573 ^ 2) / 0.6573) < RhoFloor.Track90.entropy y ∧
RhoFloor.Track90.lg (1 + 4 * 283e-4) + a * (1 - RhoFloor.Track90.lg (1 + 2 * 283e-4)) +
x * RhoFloor.Track90.lg ((1 + 693e-4 / 283e-4) * (1 + 693e-4 ^ 2 / 283e-4) / 693e-4) <
1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + RhoFloor.Track90.entropy y + 2 * y < 1 - 1 / 10000 ∧
a + RhoFloor.Track90.entropy x + 2 * x < 1 - 1 / 10000 ∧ x < 0.995 * 0.165 * (1 - a - x)) ∧
(∃ b,
0 < b ∧
b ≤ 1 ∧ 2 * b ^ 3 + b ^ 2 = 1 ∧ 1.85228597 ≤ RhoFloor.Track90.rowRate b ∧ RhoFloor.Track90.rowRate b ≤ 1.85228602) ∧
(∀ {c : ℝ},
1.85228597 ≤ c →
c ≤ 1.85228602 →
(∀ (x y : ℝ), 0 < y → y < 1 → 2 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.1609641) ∧
(∀ (x y : ℝ), 0 < y → y < 1 → c * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.1904165) ∧
2 * (0.160964 + 0.2) ≤ RhoFloor.Track90.entropy 0.2 ∧
c * (0.1904163 + 0.21688593) ≤ RhoFloor.Track90.entropy 0.21688593) ∧
(∀ {x y : ℝ},
x ≤ 1 / 2 →
0 < y →
y < 1 →
RhoFloor.Track90.entropy x + 2 * (x + y) ≤ 1 →
(2 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.095210) ∧
(1.85228597 * x ≤ RhoFloor.Track90.entropy y → 2 + x - y < 2.101378)) ∧
(∀ (k : ℕ), Fintype.card (RhoFloor.Track90.Catalog k) = RhoFloor.Track90.rowSum k) ∧
(∀ {A v w N : ℕ},
A + v ≤ N →
∀ {z : ℝ},
0 < z →
↑((A + v - 1).choose v) * ↑((N - A - v).choose w) * 2 ^ (A + v + 2 * w) * z ^ (v + w) ≤
(1 + 4 * z) ^ N * (2 / (1 + 2 * z)) ^ A) ∧
(∀ {k i j : ℕ},
i + 2 * j ≤ k + 1 →
∀ {z t : ℝ},
0 < z →
0 < t →
t ≤ 1 →
↑((k + 1).choose i) * ↑((k - 1).choose j) * t ^ (k + 1) ≤
(1 + t / z) ^ (k + 1) * (1 + t ^ 2 / z) ^ (k - 1) * z ^ (i + j)) ∧
(∀ {A v w N k i j : ℕ},
A + v ≤ N →
i + j = v + w →
i + 2 * j ≤ k + 1 →
∀ {z t : ℝ},
0 < z →
0 < t →
t ≤ 1 →
↑((A + v - 1).choose v) * ↑((N - A - v).choose w) * 2 ^ (A + v + 2 * w) * (↑((k + 1).choose i) * ↑((k - 1).choose j)) ≤
(1 + 4 * z) ^ N * (2 / (1 + 2 * z)) ^ A * ((1 + t / z) ^ (k + 1) * (1 + t ^ 2 / z) ^ (k - 1)) / t ^ (k + 1)) ∧
(∀ {S T : Finset ℕ} {x : ℕ}, x ∈ RhoFloor.Track90.binarySum S T ↔ ∃ a ∈ S, ∃ b ∈ T, a ^^^ b = x) ∧
(∀ {S T : Finset ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.closedXor T → RhoFloor.Track90.closedXor (RhoFloor.Track90.binarySum S T)) ∧
(∀ (x y : ℕ), x ^^^ (x ^^^ y) = y) ∧
(∀ {S T : Finset ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.closedXor T → (∀ x ∈ S, x ∈ T → x = 0) → (RhoFloor.Track90.binarySum S T).card = S.card * T.card) ∧
(RhoFloor.Track90.closedXor RhoFloor.Track90.affinePool ∧
RhoFloor.Track90.affinePool.card = 64 ∧ 4294967295 ∈ RhoFloor.Track90.affinePool) ∧
(RhoFloor.Track90.closedXor RhoFloor.Track90.reachableCode ∧ RhoFloor.Track90.reachableCode.card = 2048) ∧
(∀ {S : Finset ℕ} {a b : ℕ}, RhoFloor.Track90.closedXor S → a ∈ S → a ^^^ b ∈ S → b ∈ S) ∧
(∀ {S V : Finset ℕ} {x y : ℕ},
RhoFloor.Track90.closedXor V →
RhoFloor.Track90.closedXor S →
S ⊆ V →
4294967295 ∈ S → (∀ t ∈ V, t ∉ S → 9 ≤ RhoFloor.Track90.weightBits 32 t) → x ∈ S → y ∈ S → x &&& y ∈ V → x &&& y ∈ S) ∧
(∀ {V : Finset ℕ} {c : ℕ × List ℕ},
c ∈ RhoFloor.Track90.forwardCases →
V ⊆ RhoFloor.Track90.joined RhoFloor.Track90.reachableCode c.1 →
∀ x ∈ V, x ∉ RhoFloor.Track90.sums RhoFloor.Track90.affinePool c.2 → 9 ≤ RhoFloor.Track90.weightBits 32 x) ∧
(∀ {V : Finset ℕ} {k : ℕ} {c : ℕ × List ℕ},
c ∈ RhoFloor.Track90.forwardCases →
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool k V →
V ⊆ RhoFloor.Track90.joined RhoFloor.Track90.reachableCode c.1 →
V ⊆ RhoFloor.Track90.sums RhoFloor.Track90.affinePool c.2) ∧
(∀ (x : ℕ), RhoFloor.Track90.wt32 x = RhoFloor.Track90.weightBits 32 x) ∧
(RhoFloor.Track90.forwardCode.all fun u =>
RhoFloor.Track90.affine5.all fun a => decide (u ^^^ a = 0 ∨ 9 ≤ RhoFloor.Track90.wt32 (u ^^^ a))) =
true ∧
RhoFloor.Track90.forwardCases.all RhoFloor.Track90.inspectCoset = true ∧
(RhoFloor.Track90.inputMasks = [4294967295, 2863311530, 3435973836, 4042322160, 4278255360, 4294901760] ∧
(∀ (x : Fin 32),
RhoFloor.Track90.decode5 RhoFloor.Track90.inputMasks.tail ↑x = ↑x ∧
RhoFloor.Track90.decode5 RhoFloor.Track90.cubeMasks ↑x = RhoFloor.Track90.fieldCube5 ↑x ∧
RhoFloor.Track90.fieldCube5 ↑x < 32 ∧
RhoFloor.Track90.decode5 RhoFloor.Track90.inverseMasks (RhoFloor.Track90.fieldCube5 ↑x) = ↑x ∧
RhoFloor.Track90.fieldCube5 (RhoFloor.Track90.decode5 RhoFloor.Track90.inverseMasks ↑x) = ↑x) ∧
∀ (x : Fin 32), x ≠ 0 → ∃ y, RhoFloor.Track90.fieldMul5 ↑x ↑y = 1) ∧
(∀ {k : ℕ} {V S : Finset ℕ},
RhoFloor.Track90.closedXor S → RhoFloor.Track90.XorGates S k V → ∀ (j : ℕ), k ≤ j → RhoFloor.Track90.XorGates S j V) ∧
(∀ {u : ℕ},
u ∈ RhoFloor.Track90.inverseCode →
u ≠ 0 →
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 4 [u] ∧
∀ (j : ℕ), RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool j [u] → 4 ≤ j) ∧
(∀ {k : ℕ}, RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.inverseMasks → 8 ≤ k) ∧
(∀ {n s : ℕ} {u : RhoFloor.Track90.Network n s} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
{F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) →
∀ (c : RhoFloor.Track90.Signal n →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
RhoFloor.Track90.outputs F ≤ c.ker →
(∀ (i : Fin s), c (RhoFloor.Track90.node u i) ≠ 0 → ∃ b, c (u i b) ≠ 0) → W ≤ c.ker) ∧
(∀ {n s : ℕ} {u : RhoFloor.Track90.Network n s} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
{F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) →
RhoFloor.Track67.dim W = RhoFloor.Track67.dim (RhoFloor.Track90.outputs F) + s →
W = RhoFloor.Track90.outputs F ⊔ RhoFloor.Track67.lin (RhoFloor.Track90.node u) ∧
(∃ c,
(∀ (j : Fin s), RhoFloor.Track90.outputs F ≤ (c j).ker) ∧
(∀ (j i : Fin s), (c j) (RhoFloor.Track90.node u i) = if i = j then 1 else 0) ∧
RhoFloor.Track90.sourceOrder fun i j => ∃ b, (c j) (u i b) ≠ 0) ∧
RhoFloor.Track67.Cost (RhoFloor.Track90.outputs F) W s) ∧
(∀ {X : Type} {k : ℕ} [Fintype X] {R Y H : RhoFloor.Track67.Space X},
R ≤ H →
Y ≤ H →
RhoFloor.Track67.dim R ≤ 2 * k + 1 →
RhoFloor.Track67.dim H ≤ RhoFloor.Track67.dim Y + k →
∃ E ≤ R ⊓ Y,
RhoFloor.Track67.dim E ≤ k + 1 ∧
∀ (M : RhoFloor.Track67.Space X), RhoFloor.Track67.dim (R ⊔ M) ≤ k + RhoFloor.Track67.dim (E ⊔ M)) ∧
(∀ {n k : ℕ}
(A : RhoFloor.Track90.PairSpace k →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k)))
(r : Fin k → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k)))
(L : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + k))),
∀ Y ≤ RhoFloor.Track90.linearInputs (n + k),
RhoFloor.Track67.dim Y = n →
A.range ≤ RhoFloor.Track90.linearInputs (n + k) →
(∀ (i : Fin k), r i ∈ RhoFloor.Track67.inputs (n + k)) →
L ∈ RhoFloor.Track90.linearInputs (n + k) →
∃ E ≤ Y,
RhoFloor.Track67.dim E ≤ k + 1 ∧
∀ d ≤ n,
∀ M ≤ Y,
k + 1 + RhoFloor.Track67.dim (E ⊔ M) < d + n →
∀ b ∈ (1 ⊔ M) ^ (n - d), ∑ x, (RhoFloor.Track90.graphProduct A r * (L * b)) x = 0) ∧
(∀ {x y : ℕ},
x ∈ RhoFloor.Track90.affinePool →
y ∈ RhoFloor.Track90.affinePool →
∃ g ∈ RhoFloor.Track90.firstMasks, x &&& y ∈ RhoFloor.Track90.joined RhoFloor.Track90.affinePool g) ∧
(∀ g ∈ RhoFloor.Track90.firstMasks,
∃ c ∈ RhoFloor.Track90.forwardCases, g ^^^ c.1 ∈ RhoFloor.Track90.reachableCode ∧ g ∉ RhoFloor.Track90.reachableCode) ∧
(∀ {k : ℕ}, RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.cubeMasks → 7 ≤ k) ∧
(∀ (l : List (ℕ × ℕ)),
RhoFloor.Track90.admissibleInputs l = true →
∃ V,
RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool l.length V ∧
∀ (x : ℕ), RhoFloor.Track90.availableAfter l x = true → x ∈ V) ∧
(RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 7 RhoFloor.Track90.cubeMasks ∧
∀ (k : ℕ), RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool k RhoFloor.Track90.cubeMasks → 7 ≤ k) ∧
RhoFloor.Track90.tableCost RhoFloor.Track90.affinePool 4 [4196241618] ∧
(∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∃ Z ≤ RhoFloor.Track67.inputs n,
RhoFloor.Track67.dim Z ≤ n ∧
RhoFloor.Track67.dim Z ≤ RhoFloor.Track67.MC ⇑F ∧ RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ Z) ∧
(∀ (F : Equiv.Perm (RhoFloor.Track67.Cube 4)), RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ 2 * RhoFloor.Track67.MC ⇑F) ∧
(∀ {X : Type} [Fintype X] {q : ℕ} (P Y : RhoFloor.Track67.Space X),
P ≤ Y → RhoFloor.Track67.dim P ≤ q → q ≤ RhoFloor.Track67.dim Y → ∃ M, P ≤ M ∧ M ≤ Y ∧ RhoFloor.Track67.dim M = q) ∧
(∀ {X : Type} [Fintype X] {s : ℕ} (T H : RhoFloor.Track67.Space X),
T ≤ H → RhoFloor.Track67.dim T ≤ s → ∀ (j : ℕ), (1 ⊔ T) ^ j ≤ (1 ⊔ H) ^ s) ∧
(∀ {X : Type} [Fintype X] {s q : ℕ} (A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word X)
(r : Fin s → RhoFloor.Track67.Word X) (Y H : RhoFloor.Track67.Space X),
Y ≤ H →
A.range ≤ H →
(∀ (i : Fin s), r i ∈ 1 ⊔ H) →
RhoFloor.Track67.dim H ≤ RhoFloor.Track67.dim Y + s →
RhoFloor.Track90.threshold q ≤ s →
q ≤ RhoFloor.Track67.dim Y →
∃ M ≤ Y, RhoFloor.Track67.dim M = q ∧ ∀ b ∈ (1 ⊔ M) ^ q, RhoFloor.Track90.graphProduct A r * b ∈ (1 ⊔ H) ^ (2 * s)) ∧
(∀ {s q n D : ℕ}
(A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(r : Fin s → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(Y : RhoFloor.Track67.Space (RhoFloor.Track67.Cube (n + s)))
(L : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
Y ≤ RhoFloor.Track90.linearInputs (n + s) →
RhoFloor.Track67.dim Y = n →
A.range ≤ RhoFloor.Track90.linearInputs (n + s) →
(∀ (i : Fin s), r i ∈ RhoFloor.Track67.inputs (n + s)) →
L ∈ RhoFloor.Track67.inputs (n + s) →
RhoFloor.Track90.threshold q ≤ s →
s + 1 < D + q → ¬RhoFloor.Track90.bladePass Y (RhoFloor.Track90.graphProduct A r) L n D q) ∧
(∀ {s n : ℕ},
0 < s →
s + 1 ≤ n →
∀ (A : RhoFloor.Track90.PairSpace s →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s)))
(r : Fin s → RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
∀ Y ≤ RhoFloor.Track90.linearInputs (n + s),
A.range ≤ RhoFloor.Track90.linearInputs (n + s) →
(∀ (i : Fin s), r i ∈ RhoFloor.Track67.inputs (n + s)) →
(∀ t ∈ (1 ⊔ Y) ^ (n - 1), (RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r)) t = 0) →
∀ (a b : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
a ∈ RhoFloor.Track90.linearInputs (n + s) →
b ∈ RhoFloor.Track90.linearInputs (n + s) →
∀ (f g : RhoFloor.Track67.Word (RhoFloor.Track67.Cube (n + s))),
f ∈ (1 ⊔ Y) ^ (n - s - 1) →
g ∈ (1 ⊔ Y) ^ (n - s - 1) →
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * f)) a *
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * g)) b =
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * f)) b *
(RhoFloor.Track67.moment (RhoFloor.Track90.graphProduct A r * g)) a) ∧
(∀ {g : ℕ},
g ∈ RhoFloor.Track90.firstMasks →
∃ m,
RhoFloor.Track90.parity32 m 4196241618 = 1 ∧
(∀ u ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 m u = 0) ∧
(∀ u ∈ RhoFloor.Track90.firstSpace g, ∀ v ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 m (u &&& v) = 0) ∧
∀ v ∈ RhoFloor.Track90.firstSpace g,
m &&& v = m ∨
∃ p,
p &&& v = 0 ∧
RhoFloor.Track90.parity32 p 4196241618 = 1 ∧ ∀ u ∈ RhoFloor.Track90.firstSpace g, RhoFloor.Track90.parity32 p u = 0) ∧
(∀ {g r s x y : ℕ},
g ∈ RhoFloor.Track90.firstMasks →
r ∈ RhoFloor.Track90.firstSpace g →
s ∈ RhoFloor.Track90.firstSpace g →
x ∈ RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s) →
y ∈ RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s) →
4196241618 ∉ RhoFloor.Track90.joined (RhoFloor.Track90.joined (RhoFloor.Track90.firstSpace g) (r &&& s)) (x &&& y)) ∧
(∀ {V : Finset ℕ}, RhoFloor.Track90.XorGates RhoFloor.Track90.affinePool 3 V → 4196241618 ∉ V) ∧
(∀ {n k r : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.Prescribed F r k →
(∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑F)) k f →
f ∉ 1 → RhoFloor.Track90.FilteredTop F k f) →
RhoFloor.Track90.Realized F r k) ∧
(∀ (F : (n : ℕ) → Equiv.Perm (RhoFloor.Track67.Cube n)) (N₀ : ℕ),
(∀ n ≥ N₀, RhoFloor.Track90.Prescribed (F n) (73 * n / 2500) (41 * n / 400)) →
(∀ n ≥ N₀,
∀ (f : RhoFloor.Track67.Word (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.Cheap (RhoFloor.Track67.aff (RhoFloor.Track67.coords ⇑(F n))) (41 * n / 400) f →
f ∉ 1 → RhoFloor.Track90.FilteredTop (F n) (41 * n / 400) f) →
∀ n ≥ max N₀ 3,
2 * n + 41 * n / 400 - 73 * n / 2500 - 2 ≤ RhoFloor.Track67.Tclean (F n) ∧
20733 * n ≤ 10000 * (RhoFloor.Track67.Tclean (F n) + 3)) ∧
(∀ {b : ℝ},
0 < b →
b ≤ 1 →
2 * b ^ 3 + b ^ 2 = 1 →
Filter.Tendsto (fun k => RhoFloor.Track90.lg ↑(RhoFloor.Track90.rows k) / ↑k) Filter.atTop
(nhds (RhoFloor.Track90.rowRate b))) ∧
(∀ (x a b : ℚ) (n : ℕ),
RhoFloor.Track90.intervalTest x a b n = true → ↑a ≤ RhoFloor.Track90.lg ↑x ∧ RhoFloor.Track90.lg ↑x ≤ ↑b) ∧
(∀ {p y : ℝ},
0 < p →
p < 1 →
0 < y →
y < 1 → RhoFloor.Track90.entropy y ≤ y * RhoFloor.Track90.lg (1 / p) + (1 - y) * RhoFloor.Track90.lg (1 / (1 - p))) ∧
(∀ {K : Type} [inst : Field K] [inst_1 : CharP K 2] [inst_2 : Algebra RhoFloor.Track67.B K] {d : ℕ} (v : Fin d → K),
LinearIndependent RhoFloor.Track67.B v → (RhoFloor.Track90.consecutive K d) v ≠ 0) ∧
(let K := GaloisField 2 8;
have D := exteriorPower.alternatingMapLinearEquiv (RhoFloor.Track90.consecutive K 5);
Module.finrank RhoFloor.Track67.B ↥(⋀[RhoFloor.Track67.B]^5 K) = 56 ∧
Module.finrank RhoFloor.Track67.B ↥D.range = 8 ∧
Module.finrank RhoFloor.Track67.B ↥D.ker = 48 ∧ ¬Function.Injective ⇑D) ∧
(∀ {K : Type} [inst : Field K] [CharP K 2] [inst_2 : Algebra RhoFloor.Track67.B K] {s : ℕ},
0 < s →
∀ (u : Fin s ⊕ Fin s → K),
LinearIndependent RhoFloor.Track67.B u → ∃ j, 1 ≤ j ∧ j ≤ s ∧ RhoFloor.Track90.polarRead u j ≠ 0) ∧
(∀ {s : ℕ} {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V]
(L : Fin s ⊕ Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B),
LinearIndependent RhoFloor.Track67.B L →
(∀ (x y : V),
((RhoFloor.Track90.polar L) x) y =
RhoFloor.Track90.quadratic L (x + y) + RhoFloor.Track90.quadratic L x + RhoFloor.Track90.quadratic L y) ∧
Module.finrank RhoFloor.Track67.B ↥(RhoFloor.Track90.polar L).range = 2 * s) ∧
(∀ {I X : Type} [inst : DecidableEq X] (L w : ℕ) (earlier : Finset I) (faces : I → Finset X) (project : X → ℕ),
(∀ i ∈ earlier, (faces i).card ≤ 2 ^ w) →
earlier.card < 2 ^ (L - 2 * w) →
∃! b,
b < 2 ^ (L - w) ∧
b ∉ Finset.image project (earlier.biUnion faces) ∧
∀ c < 2 ^ (L - w), c ∉ Finset.image project (earlier.biUnion faces) → b ≤ c) ∧
(∀ {I : Type} (S : Finset I) (L w : I → ℕ) (rank : I → ℝ),
(∀ i ∈ S, 0 ≤ rank i) →
∑ i ∈ S, rank i + ↑S.card < ∑ i ∈ S, (↑(L i) - 2 * ↑(w i)) →
∑ i ∈ S, ↑⌈rank i⌉₊ < ∑ i ∈ S, ↑(L i - 2 * w i) ∧ ∃ i ∈ S, ⌈rank i⌉₊ ≤ L i - 2 * w i) ∧
(∀ (L w c : ℕ), ↑(L - 2 * w) - ↑c = ↑L - 2 * ↑w - ↑c + ↑(2 * w - L)) ∧
(∀ {e a δ : ℝ},
0 < δ →
0 ≤ a →
a ≤ e →
∀ (correct : Bool),
(correct = false → δ ≤ a + e) →
0 ≤ RhoFloor.Track90.confidence a δ ∧
RhoFloor.Track90.confidence a δ ≤ 1 ∧
(if correct = true then 1 - RhoFloor.Track90.confidence a δ else 1 + RhoFloor.Track90.confidence a δ) ≤ 2 * e / δ) ∧
(∀ {I : Type} (L start : ℤ) (cost supply : I → ℤ) (first last : Finset I),
(∀ i ∈ first, cost i ≤ supply i) →
(∀ i ∈ last, supply i ≤ cost i) →
L ≤ start →
L ≤ start + ∑ i ∈ first, (supply i - cost i) + ∑ i ∈ last, (supply i - cost i) →
(∀ A ⊆ first, L ≤ start + ∑ i ∈ A, (supply i - cost i)) ∧
∀ A ⊆ last, L ≤ start + ∑ i ∈ first, (supply i - cost i) + ∑ i ∈ A, (supply i - cost i)) ∧
(∀ {I X K P : Type} [inst : Field K] (pack : P → K),
Function.Injective pack →
∀ (write : I × P × Kˣ → X) (read : X → I × K × K),
(∀ (i : I) (p : P) (z : Kˣ), read (write (i, p, z)) = (i, ↑z, ↑z * pack p)) →
Function.Injective write ∧ ∀ x ∈ Set.range write, ∃! a, write a = x) ∧
(∀ {n : ℕ} (I J A C : Finset (Fin n)) (x y z : RhoFloor.Track67.Cube n),
0 < I.card →
0 < J.card →
A.card = I.card →
(A = I → C.card ≤ J.card) →
∑ p,
∑ q,
(RhoFloor.Track67.Mono A (x + RhoFloor.Track67.mask I p) *
(RhoFloor.Track67.Mono C (y + RhoFloor.Track67.mask J q) + RhoFloor.Track67.Mono C (x + RhoFloor.Track67.mask I p)) +
RhoFloor.Track67.Mono A (y + RhoFloor.Track67.mask J q) *
(RhoFloor.Track67.Mono C z + RhoFloor.Track67.Mono C (y + RhoFloor.Track67.mask J q)) +
RhoFloor.Track67.Mono A z * (RhoFloor.Track67.Mono C (x + RhoFloor.Track67.mask I p) + RhoFloor.Track67.Mono C z)) =
if I = A ∧ J = C then 1 else 0) ∧
(∀ {u d : ℕ}, ∀ f ∈ RhoFloor.Track67.aff (RhoFloor.Track67.coords id) ^ d, d < u → ∑ z, f ↑z = f 0) ∧
(∀ {n r u d : ℕ}
(put :
RhoFloor.Track67.Layer (Fin n) d × RhoFloor.Track67.Cube (r + d) × { z // z ≠ 0 } × Fin 3 → RhoFloor.Track67.Cube n),
Function.Injective put → n.choose d * (2 ^ (r + d) * ((2 ^ u - 1) * 3)) ≤ 2 ^ n) ∧
(∀ {I X : Type} [inst : DecidableEq X] (L w : ℕ) (groups : Finset I) (eligible : Finset ℕ) (faces : I → Finset X)
(project : X → ℕ),
groups.card ≤ L + 1 →
2 ^ (L - w) ≤ 2 * eligible.card →
(∀ i ∈ groups, 8 * (L + 1) * (faces i).card ≤ 2 ^ (L - w)) →
∃! b,
b ∈ eligible ∧
b ∉ Finset.image project (groups.biUnion faces) ∧
∀ c ∈ eligible, c ∉ Finset.image project (groups.biUnion faces) → b ≤ c) ∧
(∀ {I : Type} (S : Finset I) (w cost : I → ℕ) (L D : ℕ),
(∀ i ∈ S, cost i = 0 ∨ cost i = 1 ∧ 165 * L ≤ 1000 * w i ∨ cost i = 2 ∧ 330 * L ≤ 1000 * w i) →
∑ i ∈ S, w i ≤ D → 1000 * D * 1000 < 995 * 165 * L * S.card → 1000 * ∑ i ∈ S, cost i < 995 * S.card) ∧
(∀ {I : Type} (S : Finset I) (e a : I → ℝ) (correct : I → Bool) (δ : ℝ),
0 < δ →
(∀ i ∈ S, 0 ≤ a i) →
(∀ i ∈ S, a i ≤ e i) →
(∀ i ∈ S, correct i = false → δ ≤ a i + e i) →
(∑ i ∈ S,
if correct i = true then 1 - RhoFloor.Track90.confidence (a i) δ else 1 + RhoFloor.Track90.confidence (a i) δ) ≤
(2 * ∑ i ∈ S, e i) / δ) ∧
RhoFloor.Track90.probes.all RhoFloor.Track90.passMasks = true ∧
(∀ {X I : Type} (p : X → I), 1 ≤ RhoFloor.Track90.seenBy p) ∧
(∀ {X I : Type} {p : X → I} {a b : RhoFloor.Track67.Word X},
a ∈ RhoFloor.Track90.seenBy p → b ∈ RhoFloor.Track90.seenBy p → a * b ∈ RhoFloor.Track90.seenBy p) ∧
(∀ {X : Type} [inst : Fintype X] (U : RhoFloor.Track67.Space X),
U ≤ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U)) ∧
(∀ {X : Type} [Fintype X] (U L : RhoFloor.Track67.Space X),
U ≤ L → ∃ V, U ⊔ V = L ∧ RhoFloor.Track67.dim U + RhoFloor.Track67.dim V = RhoFloor.Track67.dim L) ∧
(∀ {n : ℕ} {U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
U ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) → Function.Surjective (RhoFloor.Track90.observes U)) ∧
(∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∀ U ≤ RhoFloor.Track90.linearInputs n,
RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) ≤
RhoFloor.Track90.linearInputs n ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U) →
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.dim V = RhoFloor.Track67.dim U ∧
RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) = RhoFloor.Track90.seenBy (RhoFloor.Track90.observes U) ∧
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)) ∧
(∀ {n s : ℕ} {W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
∃ u U, RhoFloor.Track90.traceOK u W ∧ RhoFloor.Track90.directSpan u W U) ∧
(∀ {n s : ℕ} {W U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)} {u : RhoFloor.Track90.Network n s},
RhoFloor.Track90.directSpan u W U →
RhoFloor.Track67.dim U = 2 * s → Function.Surjective (RhoFloor.Track90.adjusted u)) ∧
(∀ {n s : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)} {u : RhoFloor.Track90.Network n s}
{W : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
RhoFloor.Track90.outputs F ≤ W →
Function.Surjective (RhoFloor.Track90.adjusted u) → RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ s) ∧
(∀ {n s q D : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)} {f : RhoFloor.Track90.Signal n}
{u : RhoFloor.Track90.Network n s} {W U : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.traceOK u W →
RhoFloor.Track67.Program (RhoFloor.Track67.inputs n) s W →
RhoFloor.Track90.outputs F ≤ W →
RhoFloor.Track90.directSpan u W U →
f ∈ RhoFloor.Track67.inputs n →
2 ≤ D →
1 ≤ q →
q ≤ n →
RhoFloor.Track90.derivativePass F f D q →
s + 1 < D + q →
2 * s < RhoFloor.Track67.MC ⇑(Equiv.symm F) →
s + 4 ≤ RhoFloor.Track67.dim U ∧ RhoFloor.Track67.dim U ≤ 2 * s - 1 ∧ 5 ≤ s) ∧
(∀ {n r k : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track90.Realized F r k → RhoFloor.Track67.Layout.Detects F r k) ∧
(∀ {n r k : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
r + k + 1 < n → RhoFloor.Track90.Realized F r k → 2 * n + k - r - 2 ≤ RhoFloor.Track67.Tclean F) ∧
(∀ (F : (n : ℕ) → Equiv.Perm (RhoFloor.Track67.Cube n)) (N₀ : ℕ),
(∀ n ≥ N₀, RhoFloor.Track90.Realized (F n) (73 * n / 2500) (41 * n / 400)) →
∀ n ≥ max N₀ 3,
2 * n + 41 * n / 400 - 73 * n / 2500 - 2 ≤ RhoFloor.Track67.Tclean (F n) ∧
20733 * n ≤ 10000 * (2 * n + 41 * n / 400 - 73 * n / 2500 - 2 + 3)) ∧
(∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
3 ≤ n →
(RhoFloor.Track67.Layout.Detects F (16 * n / 1000) (56 * n / 1000) → 204 * n ≤ 100 * (RhoFloor.Track67.Tclean F + 3)) ∧
(RhoFloor.Track67.Layout.Detects F (167 * n / 10000) (61 * n / 1000) →
20443 * n ≤ 10000 * (RhoFloor.Track67.Tclean F + 3)) ∧
(RhoFloor.Track67.Layout.Detects F (265 * n / 10000) (88 * n / 1000) →
20615 * n ≤ 10000 * (RhoFloor.Track67.Tclean F + 3))) ∧
(∀ {m s : ℕ} (f : Fin s → RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (π : Equiv.Perm (Fin s)),
(∀ (i : Fin s), f i ≠ 0) →
∀ (b : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (d : RhoFloor.Track67.Cube s),
RhoFloor.Track90.closedHyps f π b d → b = 0 ∧ d = 0) ∧
(∀ {m : ℕ} (shift : RhoFloor.Track67.Cube (m + 1) → RhoFloor.Track67.Cube m),
Function.Bijective (RhoFloor.Track90.ringCell shift)) ∧
(∀ {m : ℕ},
1 ≤ m →
∀ (shift : RhoFloor.Track67.Cube (m + 1) → RhoFloor.Track67.Cube m)
(b : RhoFloor.Track67.Cube m →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B) (d : RhoFloor.Track67.Cube (m + 1)),
(∀ (x : RhoFloor.Track67.Cube (m + 1)) (a a' : RhoFloor.Track67.Cube m),
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell shift (a, x)) =
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell shift (a', x))) →
b = 0 ∧ d = 0) ∧
(∀ {m : ℕ} (b : RhoFloor.Track67.Cube (m + 2) →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.B)
(d : RhoFloor.Track67.Cube (m + 3)),
(∀ (x : RhoFloor.Track67.Cube (m + 2 + 1)) (a a' : RhoFloor.Track67.Cube (m + 2)),
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell RhoFloor.Track90.twist (a, x)) =
RhoFloor.Track90.normalValue b d (RhoFloor.Track90.ringCell RhoFloor.Track90.twist (a', x))) →
b = 0 ∧ d = 0) ∧
(RhoFloor.Track90.rows 204 =
76519096524054417373482885119673105033627004048136827408380579689115201972898803730956557425365433480160854873263 ∧
512 * RhoFloor.Track90.rows 204 ≤ Nat.choose 512 113 ∧
2 * 512 + 204 - 113 - 2 = 1113 ∧ 2160964 * 512 < 1113 * 1000000) ∧
(∀ (k : ℕ) {b : ℝ},
0 < b → b ≤ 1 → ↑(RhoFloor.Track90.rowSum k) * b ^ (k + 1) ≤ (1 + b) ^ (k + 1) * (1 + b ^ 2) ^ (k - 1)) ∧
(∀ {k : ℕ},
1 ≤ k →
∀ {b : ℝ},
0 < b →
b ≤ 1 →
2 * b ^ 3 + b ^ 2 = 1 →
(1 + b) ^ (k + 1) * (1 + b ^ 2) ^ (k - 1) * b ^ 4 ≤ (↑k + 2) * ↑k * ↑(RhoFloor.Track90.rowSum k) * b ^ (k + 1)) ∧
(∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V] [FiniteDimensional RhoFloor.Track67.B V]
{s q : ℕ} (f : Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube 2),
s ≤ Module.finrank RhoFloor.Track67.B V →
RhoFloor.Track90.threshold q ≤ s →
∀ i ≤ q,
∃ W,
Module.finrank RhoFloor.Track67.B ↥W = i ∧
(∀ (j : Fin s), RhoFloor.Track67.dim (Submodule.map (f j) W) ≤ 1) ∧
∃ A, (q - 1) * 2 ^ (q - i) + 1 ≤ A.card + i ∧ ∀ j ∈ A, Submodule.map (f j) W = ⊥) ∧
(∀ {V : Type} [inst : AddCommGroup V] [inst_1 : Module RhoFloor.Track67.B V] [FiniteDimensional RhoFloor.Track67.B V]
{s q : ℕ} (f : Fin s → V →ₗ[RhoFloor.Track67.B] RhoFloor.Track67.Cube 2),
s ≤ Module.finrank RhoFloor.Track67.B V →
RhoFloor.Track90.threshold q ≤ s →
∃ W, Module.finrank RhoFloor.Track67.B ↥W = q ∧ ∀ (j : Fin s), RhoFloor.Track67.dim (Submodule.map (f j) W) ≤ 1) ∧
(RhoFloor.Track90.threshold 1 = 1 ∧
RhoFloor.Track90.threshold 2 = 5 ∧ RhoFloor.Track90.threshold 3 = 17 ∧ RhoFloor.Track90.threshold 4 = 49) ∧
(∀ {K V T : Type} [inst : Field K] [inst_1 : AddCommGroup V] [inst_2 : Module K V] [inst_3 : Fintype T] {d : ℕ}
{E L : Type} [Fintype E] [Fintype L] (c : T → K) (w : T → Fin d → V) (f : E ⊕ L → V →ₗ[K] K) (U : Submodule K V)
(budget : ℕ),
(Function.Injective fun x i => (f (Sum.inl i)) ↑x) →
(∀ (t : T), ∃ P, d + P.card ≤ budget ∧ ∀ j ∉ P, w t j ∈ U) →
(∀ (r : Fin d → E ⊕ L),
Function.Injective r → d + (RhoFloor.Track90.lateSet r).card ≤ budget → RhoFloor.Track90.minorSignal c w (f ∘ r) = 0) →
∀ (r : Fin d → E ⊕ L), RhoFloor.Track90.minorSignal c w (f ∘ r) = 0) ∧
(∀ {K I T : Type} [inst : Field K] [inst_1 : Fintype T] {d : ℕ} [Fintype I] [DecidableEq I] {m : ℕ} (v : Fin m → I → K),
LinearIndependent K v →
∀ (p : T → Fin d ↪ Fin m) (a : T),
(∀ (t : T), t ≠ a → ∃ j, ∀ (i : Fin d), (p t) j ≠ (p a) i) →
∃ r, (RhoFloor.Track90.minorSignal (fun x => 1) (fun t => v ∘ ⇑(p t)) fun i => LinearMap.proj (r i)) ≠ 0) ∧
(∀ {X : Type} (p : X → RhoFloor.Track67.Cube 3) {P : RhoFloor.Track67.Space X},
RhoFloor.Track90.readyThree p P →
∀ (f : RhoFloor.Track90.Signal 3), ∑ x, f x = 0 ∨ RhoFloor.Track90.triple p ∈ P → f ∘ p ∈ P) ∧
(∀ {X : Type} (p : X → RhoFloor.Track67.Cube 3) (S : RhoFloor.Track67.Space X),
1 ≤ S →
(∀ (i : Fin 3), RhoFloor.Track67.coords p i ∈ S) →
∃ P, RhoFloor.Track67.Program S 3 P ∧ RhoFloor.Track90.readyThree p P) ∧
(∀ {X : Type} {n : ℕ} [inst : Fintype X] (V : RhoFloor.Track67.Space X),
RhoFloor.Track67.dim V ≤ n →
∃ p,
(∀ (i : Fin n), RhoFloor.Track67.coords p i ∈ V) ∧
RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ≤ RhoFloor.Track90.seenBy p) ∧
(∀ {X : Type} [inst : Fintype X] {V S : RhoFloor.Track67.Space X},
1 ≤ S →
V ≤ S →
(RhoFloor.Track67.dim V ≤ 1 → RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ≤ S) ∧
(RhoFloor.Track67.dim V ≤ 3 → RhoFloor.Track67.Cost S (S ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)) 4)) ∧
(∀ {n s : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)},
RhoFloor.Track67.Cost (RhoFloor.Track90.outputs F) (RhoFloor.Track67.inputs n) s →
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ s) ∧
(∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
∃ u W U,
RhoFloor.Track90.traceOK u W ∧
RhoFloor.Track90.directSpan u W U ∧
RhoFloor.Track67.dim W = RhoFloor.Track67.dim (RhoFloor.Track90.outputs F) + RhoFloor.Track67.MC ⇑F ∧
RhoFloor.Track90.outputs F ≤ W ∧ RhoFloor.Track67.inputs n ≤ W) ∧
(∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ RhoFloor.Track67.MC ⇑F ∨
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.dim V < 2 * RhoFloor.Track67.MC ⇑F ∧
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V)) ∧
(∀ {n : ℕ} (F : Equiv.Perm (RhoFloor.Track67.Cube n)),
RhoFloor.Track67.MC ⇑F ≤ 2 → RhoFloor.Track67.MC ⇑(Equiv.symm F) ≤ 2 * RhoFloor.Track67.MC ⇑F) ∧
(∀ {S : Finset ℕ} {x g : ℕ}, x ∈ RhoFloor.Track90.joined S g ↔ x ∈ S ∨ ∃ a ∈ S, a ^^^ g = x) ∧
(∀ (S : Finset ℕ) (g : ℕ), S ⊆ RhoFloor.Track90.joined S g) ∧
(∀ {S : Finset ℕ}, RhoFloor.Track90.closedXor S → ∀ (g : ℕ), g ∈ RhoFloor.Track90.joined S g) ∧
(∀ {S : Finset ℕ}, RhoFloor.Track90.closedXor S → ∀ (g : ℕ), RhoFloor.Track90.closedXor (RhoFloor.Track90.joined S g)) ∧
(∀ {S T : Finset ℕ} {g : ℕ}, RhoFloor.Track90.closedXor T → S ⊆ T → g ∈ T → RhoFloor.Track90.joined S g ⊆ T) ∧
(∀ (S : Finset ℕ) (g : ℕ), (RhoFloor.Track90.joined S g).card ≤ 2 * S.card) ∧
(∀ {S : Finset ℕ} {g : ℕ}, RhoFloor.Track90.closedXor S → g ∉ S → (RhoFloor.Track90.joined S g).card = 2 * S.card) ∧
(∀ {S : Finset ℕ},
RhoFloor.Track90.closedXor S →
∀ (l : List ℕ),
S ⊆ RhoFloor.Track90.sums S l ∧
RhoFloor.Track90.closedXor (RhoFloor.Track90.sums S l) ∧
(∀ x ∈ l, x ∈ RhoFloor.Track90.sums S l) ∧ (RhoFloor.Track90.sums S l).card ≤ 2 ^ l.length * S.card) ∧
(∀ (l : List ℕ), RhoFloor.Track90.closedXor (RhoFloor.Track90.tables l).toFinset) ∧
(∀ {S V : Finset ℕ} {k : ℕ},
RhoFloor.Track90.closedXor S →
RhoFloor.Track90.XorGates S k V → S ⊆ V ∧ RhoFloor.Track90.closedXor V ∧ V.card ≤ 2 ^ k * S.card) ∧
(∀ {S V : Finset ℕ} {k : ℕ},
RhoFloor.Track90.XorGates S k V → ∀ j ≤ k, ∃ P ⊆ V, RhoFloor.Track90.XorGates S j P ∧ V.card ≤ 2 ^ (k - j) * P.card) ∧
(∀ {S V : Finset ℕ},
RhoFloor.Track90.closedXor V → S ⊆ V → ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ V) → RhoFloor.Track90.sums S l ⊆ V) ∧
(∀ {V : Finset ℕ},
RhoFloor.Track90.closedXor V → ∀ {l : List ℕ}, (∀ a ∈ l, a ∈ V) → ∀ a ∈ RhoFloor.Track90.tables l, a ∈ V) ∧
(∀ {n D q : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)} {V : RhoFloor.Track67.Space (RhoFloor.Track67.Cube n)}
{f : RhoFloor.Track90.Signal n},
V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F) →
f ∈ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) →
2 ≤ D → 1 ≤ q → q ≤ n → RhoFloor.Track90.derivativePass F f D q → D + q + 2 ≤ RhoFloor.Track67.dim V) ∧
∀ {n D q : ℕ} {F : Equiv.Perm (RhoFloor.Track67.Cube n)} {f : RhoFloor.Track90.Signal n},
f ∈ RhoFloor.Track67.inputs n →
2 ≤ D →
1 ≤ q →
q ≤ n →
RhoFloor.Track90.derivativePass F f D q →
RhoFloor.Track67.MC ⇑F + 1 < D + q →
2 * RhoFloor.Track67.MC ⇑F < RhoFloor.Track67.MC ⇑(Equiv.symm F) →
5 ≤ RhoFloor.Track67.MC ⇑F ∧
∃ V ≤ RhoFloor.Track67.lin (RhoFloor.Track67.coords ⇑F),
RhoFloor.Track67.inputs n ≤ RhoFloor.Track90.outputs F ⊔ RhoFloor.Track90.seenBy (RhoFloor.Track90.observes V) ∧
RhoFloor.Track67.MC ⇑F + 4 ≤ RhoFloor.Track67.dim V ∧ RhoFloor.Track67.dim V ≤ 2 * RhoFloor.Track67.MC ⇑F - 1
```
