# Round 62L-C · Stored stabbing planes in Lane N

[Lane60NStoredSP.lean](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean) is a standalone module in `RhoFloor.Round62L.Lane60N`. It contains 85 theorems, including 63 public results and 22 private lemmas. The family and crossing declarations live in the `Family` and `Crossing` subnamespaces.

## Results

| Result | Lean entry point | Scope |
| --- | --- | --- |
| Exact closed-boundary gap | `covers_iff` at 86 | Any domain, including empty domains and constant forms |
| Eq. (7) | `integral_split` at 146 | Integral pivot and the pointwise no-carry or same-sign test |
| Arrangement and nonempty leaves | `arrangement_bound`, `affine_arrangement`, `query_tree_bound` at 400, 406, 424 | Every dimension and test count, with either tie convention per test |
| Simultaneous coverage and rank | `reexpression_rule` at 455 | One ambient subspace across all recomputations |
| Shared residue | `common_residue_unbounded` at 490 | A finite rational example for every rank |
| Stored tree | `stored_family` at 601 | Legal retention, $12n-1$ vertices and width $\min(n+1,4)$ for $n\ge1$ |
| Inherited cancellation | `inherited_exact` at 1124 | Exactly $2^n$ leaves for every completed run of the family calculus |
| Proactive cancellation | `proactive_two`, `proactive_reached` at 1174, 1345 | The exhibited tree certifies and reaches both cells |
| Internal re-expression | `internal_four`, `internal_reached` at 1319, 1357 | At most four leaves for $n\ge1$, exactly four reached for $n\ge2$ in this replay |
| Joint family result | `policy_ranks`, `policy_separation` at 1387, 1414 | Ranks $n,1,2$ on the original cube. Width four from $n=3$ |
| Pointer–color arithmetic | `pointer_color_lift` at 1633 | $2NS\ge(m/r)^k$ under the fixed-map estimate and explicit sweep data |

## Proof details and boundaries

### Cancellation

A weight belongs to a retained occurrence. The two children are extended by zero on absent old coordinates and divided by positive answer weights. The parent is their coordinatewise sum. The main merge uses the four coordinates $r^+,s^+,L,R$, with missing endpoint guards represented by zero. The `main_provenance` lemma checks the actual child values and the proposed parent against this typed operation. A known true answer can be deleted by monotonicity, and an absent answer can be bypassed without division.

The gap uses a weak lower bound on the sum. At $t=0$, $F_0=-1/2$, $F_1=1/2$ both children equal $-1/2$ while the parent equals zero. This is the checked counterexample at line 167 to sufficiency of pivot integrality alone. With an integral pivot each obstructing child lies strictly between $-1$ and $0$, so the old fractional parts sum to at least one. The true side also forces its old part negative while the other is positive. Either test in Eq. (7) therefore excludes a gap.

### Arrangement

The map $f\mapsto((x,y)\mapsto f(x)-f(y))$ kills exactly constants. The rank is the finrank of the span of all these differences on the entire finite domain. This accounts for extra linear relations on a restricted domain. The ordered-field argument specializes to both rational and real forms.

Delete one test. Patterns of the other tests seen on both sides are counted twice. For each such pattern, interpolate between two witnesses to the zero hyperplane. The segment weights are nonnegative and at least one is positive. The old answers persist, even when one endpoint has weight zero. The interpolation induces a linear map on differences. A genuine cut puts the new nonzero difference in its kernel, so the restricted rank drops by at least one. If there is no pair on opposite sides, the extra count vanishes. Pascal's identity completes the induction, including rank zero and the empty family. Deterministic paths factor through the full answer set, with a path represented by its branch bits.

Dependence on earlier normals does **not** imply that a new test splits no cells. For example, two thresholds of a single coordinate can create three intervals. The rank drop applies on the cutting hyperplane. The proof handles ties directly and needs no perturbation.

### Family model

The stored SP syntax includes both sign tests, three final splits, six leaves per gadget and the address chain. Linear identities cover the six input slacks, both padded repairs, the heavier dual, the pairwise clause replacements, the copy equality and the private-bit clause split. The LP witnesses use rational points on the original box. The address staircase realizes each tested deletion, and every other row extends with the diagonal assignment. The strict dual projection forces both the answer and the carrier coefficient positive and forces every present guard coefficient positive. In a current cell the other fixed $t$ bits are honored by the Boolean witnesses, independently of the LP extension.

On the two active projections $(s,t_i)=(-1,1),(1,0)$ the normalized old coefficients are each in $(0,1)$. Comparing those coefficients selects a witness with nonnegative parent. At a fixed main split the unused sign has coefficient zero. The matching sign, repairs and addresses have nonpositive old parts. The fixed certificate yields $-3g$, and address normalization propagates a positive guard weight to the root.

`InheritedRun` is a family-specific inductive replay. It chooses any remaining free main pivot with a witnessed gap, recurses on both masks and requires an unobstructed terminal check. It allows fresh projected dual coefficients at every query. The lower bound uses every such choice, and existence uses the concrete dual. The proof checks this reduced calculus directly. It does not implement a parser or a general compiler from arbitrary SP proof objects, or prove equivalence to arbitrary semantic replay. The short trees are witnesses of achievable costs. No optimality of two or four among stronger algorithms is claimed.

### Conditional crossing

The column partition includes all $M m^k$ row-test pairs simultaneously. Their rank is at most the column rank $e$. The inequalities $m^k\le2^A$ and $M\le S$ give at most $2^B$ signatures in the small-cost case. Here $B=\lceil 8(e+1)A\rceil$, $r=2^{30}qH(A+B)<m$, and $p=8192(A+B)$. All size parameters are natural and the final ratio is rational.

The two combinatorial inputs are separated.

* `SpreadEstimate` at 1517 is the uniform fixed-map probability estimate (6) with denominators cleared. Pool spread, labels of size at most $q$, the issued fraction and the rainbow event occur in its definition. The unpinned full pool's spread is proved independently by injection.
* `Sweep` at 1555 records the deterministic obligations for each realized signature when $S<m^k$. It supplies the issued rows and pins, the remainder bound $(1+1/(8H))NSr^k$, and at most $m^k2^{40A}$ fixed valid maps covering rainbow exceptions. Constructing this data from a general successful scalar compilation is a separate combinatorial step.

If $2NSr^k<m^k$, the remainder leaves enough issued rows for the full-pool map. Each signature is covered by its bad event together with the listed exceptions. Summing counts over the signatures gives a strict contradiction because $2^B(1+m^k2^{40A})<2^p$. This proof sums over all signatures directly. No independence of the events is assumed. The theorem is a conditional lift and gives no unrestricted pointer–color lower bound.

## What Lean Tightened / Exposed for Round 63

**The invariant that costs $2^n$ is inheritance of the actual occurrence coefficients.** At a fixed main leaf the unused old sign has zero weight. That zero determines which sign can be bypassed. A scalar equality alone loses this information. On the first fixed $t$, replacing $(1,0)$ by $(3,2)$ or $(0,1)$ by $(5,6)$ preserves the entire affine form on $(s,-s)$ while making the unused coefficient positive. The changed divisor and the heavier first repair force a second obstruction at $s=1,g_1=1$ in both branches. This witness is outside the store. The resulting $-s$ split is shared across gadgets. At $n=1$ there is no such guard witness and the one fixed main split suffices.

**The deletion time matters.** Marking $s$ in advance deletes the true occurrence before the main cancellation. On the nonnegative side the old parts become $-g$ and $-s/2-g$. On the other side only the first repair remains. The internal replay instead drops $-s$ after the main cancellation, with four copies of the zero answer at later gadgets. Both short replays have full-domain rank certificates. The inherited family can use one common nonzero residue and still query $n$ independent directions.

**A sufficient search rule for Round 63** is to choose a small set of shared tests and form its difference span $W$ on the original domain. At each restart allow nonnegative store weights that change a child scalar to $e'_i=\alpha_i e_i+h_i$, with $\alpha_i>0$ and $h_i\le0$ throughout the active cell. Kernel moves give $h_i=0$. This ensures that each new nonnegative child slice maps into the old one. Recompute the parent from the new normalized parts. Require Eq. (7) pointwise whenever the pivot difference lies outside $W$. Then every unsplit merge covers its new parent and every failed pivot lies in $W$, across **all** restarts. This allows arbitrarily many independent proof pivots. The certificate has to control just the exceptions to local cancellation. It preserves the new parent's covering judgment, and a separate equality or domination check is needed if an application must preserve a specified old parent slice as well.

The open search problem is to find such substitutions and shared tests uniformly for short pointer–color proofs. A practical first target is to search the kernel of the local evaluation map for support changes that route all residual gaps to a few common tests. A residue count alone cannot certify this. The ten-sign existence and the open minimum in $[7,10]$ are separate replay questions outside these theorems.

## Verification

Lean 4.36.0 typechecked the standalone file on CPU 5 with zero diagnostics. Bash `time` reported **9.706 s real, 8.976 s user, 0.673 s system**. The scratch audit took **9.844 s real, 9.124 s user, 0.662 s system**. It appended a print command for every theorem to a copy of the identical source. The source SHA-256 was `f8532a0028016fd5b6dcef1c1b4131d19b41dacd6e6b33e7bc41302ed261c81d`.

Run from the Lean project root with the following command.

```bash
time taskset -c 5 lake --dir "$PWD" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$PWD/RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean"
```

The audit returned `[propext, Classical.choice, Quot.sound]` for 83 theorems and `[propext, Quot.sound]` for `zero_bypass` and `section_pivot`. The private names below include Lean's scratch-module prefix.

## Exact theorem inventory

Lines refer to the source linked above. Names are relative to `RhoFloor.Round62L.Lane60N`.

| Line | Theorem | Visibility |
| ---: | --- | --- |
| [60](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L60) | `inherited_identity` | Public |
| [86](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L86) | `covers_iff` | Public |
| [100](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L100) | `drop_true` | Public |
| [104](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L104) | `zero_bypass` | Public |
| [106](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L106) | `normalize_positive` | Public |
| [111](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L111) | `integral_dichotomy` | Public |
| [118](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L118) | `sign_safe` | Public |
| [128](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L128) | `fract_gap` | Private |
| [135](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L135) | `gap_carry` | Public |
| [146](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L146) | `integral_split` | Public |
| [156](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L156) | `integral_old_safe` | Public |
| [167](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L167) | `integral_pivot_counterexample` | Public |
| [194](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L194) | `cut_weights` | Private |
| [205](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L205) | `section_sign` | Private |
| [241](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L241) | `section_sub` | Private |
| [248](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L248) | `restrict_diff` | Private |
| [259](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L259) | `section_pivot` | Private |
| [264](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L264) | `rank_drop` | Private |
| [274](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L274) | `section_rank_lt` | Public |
| [300](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L300) | `regions_min` | Public |
| [308](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L308) | `regions_pascal` | Private |
| [315](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L315) | `regions_mono` | Private |
| [329](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L329) | `pattern_step` | Private |
| [368](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L368) | `pattern_bound` | Private |
| [400](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L400) | `arrangement_bound` | Public |
| [406](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L406) | `affine_arrangement` | Public |
| [424](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L424) | `query_tree_bound` | Public |
| [455](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L455) | `reexpression_rule` | Public |
| [482](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L482) | `bit_cases` | Public |
| [490](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L490) | `common_residue_unbounded` | Public |
| [565](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L565) | `Family.gadget_profile` | Private |
| [575](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L575) | `Family.chain_profile` | Private |
| [601](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L601) | `Family.stored_family` | Public |
| [619](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L619) | `Family.main_duals` | Public |
| [629](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L629) | `Family.repair_duals` | Public |
| [634](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L634) | `Family.clause_lift` | Public |
| [641](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L641) | `Family.split_clause` | Public |
| [662](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L662) | `Family.projected_extension` | Public |
| [688](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L688) | `Family.guard_extension` | Public |
| [730](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L730) | `Family.deleting_witness` | Private |
| [754](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L754) | `Family.dual_positive` | Public |
| [798](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L798) | `Family.sign_range` | Public |
| [802](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L802) | `Family.address_bit` | Public |
| [809](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L809) | `Family.guard_nonneg` | Public |
| [820](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L820) | `Family.witness_cell` | Public |
| [839](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L839) | `Family.cell_split` | Public |
| [896](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L896) | `Family.ratios` | Private |
| [909](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L909) | `Family.forced_gap` | Public |
| [931](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L931) | `Family.Step.cover` | Public |
| [936](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L936) | `Family.step_old` | Private |
| [947](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L947) | `Family.repair_step` | Public |
| [968](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L968) | `Family.merge_sign` | Private |
| [976](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L976) | `Family.fixed_step` | Public |
| [994](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L994) | `Family.address_step` | Public |
| [1018](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1018) | `Family.address_chain` | Public |
| [1041](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1041) | `Family.main_provenance` | Public |
| [1052](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1052) | `Family.drop_is_gap` | Public |
| [1062](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1062) | `Family.forced_main` | Public |
| [1070](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1070) | `Family.other_pivot_safe` | Public |
| [1092](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1092) | `Family.inherited_count` | Public |
| [1107](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1107) | `Family.inherited_exists` | Public |
| [1124](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1124) | `Family.inherited_exact` | Public |
| [1148](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1148) | `Family.proactive_steps` | Public |
| [1174](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1174) | `Family.proactive_two` | Public |
| [1199](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1199) | `Family.pair_eval` | Public |
| [1209](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1209) | `Family.inherited_coordinates` | Public |
| [1222](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1222) | `Family.shift_changes_support` | Public |
| [1238](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1238) | `Family.second_obstruction` | Public |
| [1273](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1273) | `Family.internal_steps` | Public |
| [1301](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1301) | `Family.internal_paths` | Private |
| [1319](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1319) | `Family.internal_four` | Public |
| [1345](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1345) | `Family.proactive_reached` | Public |
| [1357](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1357) | `Family.internal_reached` | Public |
| [1370](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1370) | `Family.rank_deltas` | Private |
| [1387](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1387) | `Family.policy_ranks` | Public |
| [1414](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1414) | `Family.policy_separation` | Public |
| [1431](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1431) | `regions_power` | Public |
| [1469](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1469) | `Crossing.full_spread` | Public |
| [1524](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1524) | `Crossing.column_rank` | Public |
| [1532](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1532) | `Crossing.column_partition` | Public |
| [1566](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1566) | `Crossing.union_count` | Private |
| [1575](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1575) | `Crossing.dense_issued` | Private |
| [1582](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1582) | `Crossing.sweep_count` | Public |
| [1613](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1613) | `Crossing.exponent_slack` | Private |
| [1633](../../RhoFloor/Frontier/Round62L/Lane60NStoredSP.lean#L1633) | `Crossing.pointer_color_lift` | Public |

## Exact `#print axioms` output

```text
'RhoFloor.Round62L.Lane60N.inherited_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.covers_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.drop_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.zero_bypass' depends on axioms: [propext, Quot.sound]
'RhoFloor.Round62L.Lane60N.normalize_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.integral_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.sign_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.fract_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.gap_carry' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.integral_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.integral_old_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.integral_pivot_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.cut_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.section_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.section_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.restrict_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.section_pivot' depends on axioms: [propext, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.rank_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.section_rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.regions_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.regions_pascal' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.regions_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.pattern_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.pattern_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.arrangement_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.affine_arrangement' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.query_tree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.reexpression_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.bit_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.common_residue_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.gadget_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.chain_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.stored_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.main_duals' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.repair_duals' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.clause_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.split_clause' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.projected_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.guard_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.deleting_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.dual_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.sign_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.address_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.guard_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.witness_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.cell_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.ratios' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.forced_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.Step.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.step_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.repair_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.merge_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.fixed_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.address_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.address_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.main_provenance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.drop_is_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.forced_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.other_pivot_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.inherited_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.inherited_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.inherited_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.proactive_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.proactive_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.pair_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.inherited_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.shift_changes_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.second_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.internal_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.internal_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.internal_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.proactive_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.internal_reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Family.rank_deltas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.policy_ranks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Family.policy_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.regions_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Crossing.full_spread' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Crossing.column_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.Lane60N.Crossing.column_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Crossing.union_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Crossing.dense_issued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.Lane60N.Crossing.sweep_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.RhoFloor.Round62L.Lane60N.Crossing.exponent_slack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.Lane60N.Crossing.pointer_color_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```
