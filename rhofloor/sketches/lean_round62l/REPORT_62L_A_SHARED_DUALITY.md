# Round 62L-A · Shared rational and real weak duality

[SharedWeakDuality.lean](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean) proves 65 theorems in `RhoFloor.Round62L.SharedWeakDuality`. It implements [the shared lemma in §1](../meta/round61_d_lean_certificate_bridge/LEAN_CEMENT_PLAN.md#L18).

**In 60F, lowering the split price alone forces every feasible nonnegative mixture strictly below the old optimum. Lowering any one of the other prices leaves the optimum attainable.** Split is also the only coordinate whose sign can be dropped while preserving strict negativity. Both claims are proved over the reals.

## What Lean Tightened / Exposed for Round 63

### Where strictness enters

Write `y = expandSparse ys`. The shared proof in both scalar domains starts with the identity

\[
 B-c^\top x=(B-y^\top b)+\sum_i y_i(b_i-(Ax)_i)
                   +\sum_j ((A^\top y)_j-c_j)x_j .
\]

Feasibility and dual dominance only need weak comparisons. The checker requires positive stored weights so that the list gives the exact support. Zero weights must be omitted. With strict comparison, a positive first term alone gives a strict conclusion. At zero budget and zero objective this proves infeasibility. With weak comparison the remaining terms could all vanish. In `nonstrict_counterexample`, the rows \(-x\le-1\) and \(x\le1\) have weights \((1,1)\), cost zero and a feasible point \(x=1\). The weak check succeeds and the strict check fails.

### Signs and perturbations

A nonnegative coordinate needs \(c_j\le (A^\top y)_j\). A free coordinate requires equality for this certificate. Splitting \(x=u-v\) uses \(u_j=\max(x_j,0)\), \(v_j=\max(-x_j,0)\) with \(v_j=0\) on constrained coordinates. The additional negated column imposes the reverse inequality. The theorems `split_iff`, `split_dot` and `split_column_iff` cover signs, all linear forms and dual comparison.

For an attaining point \(x\) and a **feasible** move to \(x+d\), `perturbation_iff` gives the exact test. Require \((Ad)_i=0\) on every row with \(y_i\ne0\), and \(d_j=0\) on every column with nonzero surplus. A zero-surplus column still has to respect those rows. For the same dual vector, changing \(b_i\) by \(\delta\) changes the cost by \(y_i\delta\). Increasing a constrained objective coefficient by \(\delta\) preserves its column test exactly up to the old surplus. A free column allows only zero change. These tests concern a fixed certificate. Changes to the feasible set can affect whether the certified bound remains attainable.

### 60N · Exact cancellation in the stored rows

The [five rows from `main_leaf`](../meta/round61_d_lean_certificate_bridge/cert.py#L420) give the following weighted sum of slacks, valid for every rational or real vector.

\[
 \tfrac12(a+b-1)+(t-1)+(\ell-1)-r+
 \tfrac12(4-a-b-2t-2\ell+2r)=-\tfrac12 .
\]

All five columns have zero surplus, so no coordinate needs a sign assumption. The checker uses the original row labels. For example, column 0 (\(a\)) is supported by rows 0 and 4. Replacing only the first multiplier by \(2/3\) keeps the list valid and lowers the scalar cost to \(-2/3\), yet that column falls to \(-1/6\). The mutated certificate fails even with all variables constrained nonnegative. Retaining the right-hand constant alone would miss this error.

### 60F · The binding price and its sign

The [four exact prices from `branch_prices` and `branch_lp`](../meta/round61_d_lean_certificate_bridge/cert.py#L426) use a single stored row, label 0, with \(-\sum_j x_j\le-1\). Set \(q=93/250000000000\). Weight \(q\) gives cost \(-q\) and dual column value \(-q\) in every column.

| Column | Price | Surplus |
| --- | ---: | ---: |
| 0 · u | −6561731/2000000000 | 410108141/125000000000 |
| 1 · r | −381007/10000000000 | 4762541/125000000000 |
| 2 · worst mixed | −752161731/2000000000 | 47010108141/125000000000 |
| 3 · worst split | −93/250000000000 | 0 |

At the sharp budget \(-q\), the gap is \(q(\sum_j x_j-1)\) plus the three positive surpluses times their masses. At budget zero the additional slack is exactly \(q\). The three surplus terms distinguish this calculation from the exact cancellation in 60N.

* **Attainment.** The unique maximizing nonnegative mixture is \((0,0,0,1)\). Equality forces mass one and zero in the first three coordinates.
* **Price changes.** For any \(\delta>0\), lowering one price by \(\delta\) makes every feasible nonnegative mixture strictly worse than \(-q\) if and only if the changed column is 3. The old unit split mixture witnesses the converse.
* **Free coordinates.** Strict negativity holds for every allowed mixture of mass at least one if and only if columns 0, 1 and 2 are constrained nonnegative. Column 3 can be free. For each other column \(k\), taking \(x_k=-1\), \(x_3=2\) and zeros elsewhere gives positive price at mass one.

Lean checks the supplied four rational prices and all subsequent mixture claims. The marginal construction and maximizations producing those input prices remain in Python.

### 55S · A sharp finite budget combination

Use [equation (8) and the third account](../blueprints/seam_55s_center_free_frege_lines_and_single_component_res_mod6/SEAM_REPORT.md#L184) with \(G_0=1,Z=0,u=\gamma_0=0\). Substituting \(k=s-1,z=0\) gives the five left sides \((3s-a,s+6a,-s+5a,-s+2a,-a)\) and right sides \((4,2,-1,-1,0)\). The nonzero weights are \(5/14\) on row 0 and \(1/14\) on row 2. Both columns are exact, and the combination gives \(s\le19/14\). The input row \(-a\le0\) is retained. No extra sign assumption is used.

The point \((19/14,1/14)\) attains the bound with slacks \((0,3/14,0,3/14,1/14)\). This verifies one finite specialization of the reduced LP. It leaves the asymptotic proof and the other accounts outside the claim.

## Reusing the checker

`SparseDual`, `Valid`, `expandSparse`, `sparseDot` and `sparseColDot` start on lines 27, 30, 41, 44 and 47. The [Python checker](../meta/round61_d_lean_certificate_bridge/cert.py#L50) validates ordered positive pairs. The [earlier emitter](../meta/round61_d_lean_certificate_bridge/lean_emit.py#L17) expanded them before calling Lean. Here `checkSparseCert` (line 375) tests the sparse list directly, and `checkSparseCert_iff` proves equivalence to the validated dense conditions. `supportingRows` and `bindingColumns` (lines 107 and 110) return zero-based labels.

For closed data, prove `checkSparseCert A b c B ys strict free = true` with `by decide +kernel`. The optional mask defaults to all false. Apply `checkSparseCert_sound_real` or `checkSparseCert_sound_rat` to that equality, a vector, the required sign proofs and the original row inequalities. The real theorem casts the data exactly, leaving the primal vector arbitrary.

## Verification

Lean 4.36.0 checked the 638-line source in **2.216261810 seconds** on CPU 3. This is wall time for one complete command including Lake startup, measured with a monotonic nanosecond timer. The command exited 0 and produced zero output bytes. Reproduce from the `rhofloor` directory with

```sh
taskset -c 3 lake --dir "$PWD" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  "$PWD/RhoFloor/Frontier/Round62L/SharedWeakDuality.lean"
```

The checked source has SHA-256 `ad7a91ff365acca79e23517cd4021bf35f9237eb6c1dd7d4a860de5df5aaceed`. The forbidden-token and personal-path scans were clean. The verification used direct single-file checks. A separate scratch run rejected reversed labels, repeated labels, a stored zero, a negative weight and an all-free 60F mask. It accepted the split-only free mask and checked both comparison flags on an empty zero-budget instance.

## Theorem inventory

Line numbers refer to declaration starts in the linked Lean file. Names omit the common namespace `RhoFloor.Round62L.SharedWeakDuality`.

| Line | Theorem | Result |
| ---: | --- | --- |
| [37](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L37) | `Valid.nodup` | Strictly ordered labels are distinct |
| [50](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L50) | `expandSparse_cons` | Decode one stored entry and the tail |
| [53](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L53) | `expandSparse_absent` | Missing rows have weight zero |
| [61](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L61) | `expandSparse_stored` | Every stored weight decodes exactly |
| [75](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L75) | `expandSparse_nonneg` | Every decoded weight is nonnegative |
| [83](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L83) | `expandSparse_ne_zero_iff` | Nonzero weights have exactly the stored labels |
| [93](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L93) | `sparseDot_eq_sum` | Direct sparse fold equals dense dot product |
| [102](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L102) | `sparseColDot_eq_sum` | Direct column fold equals dense column sum |
| [114](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L114) | `mem_supportingRows` | Characterize contributing stored row labels |
| [118](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L118) | `mem_bindingColumns` | Characterize zero-surplus columns |
| [126](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L126) | `sum_exchange` | Interchange the two finite sums |
| [132](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L132) | `gap_identity` | Three-term gap identity over a commutative ring |
| [142](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L142) | `dot_bump` | Exact cost change for one modified entry |
| [146](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L146) | `split_dot` | Linear forms on a difference of vectors |
| [164](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L164) | `free_column_iff` | A free column requires both comparisons |
| [171](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L171) | `split_column_iff` | Dominance on the original and negated columns |
| [178](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L178) | `split_iff` | Equivalence of mixed signs and a nonnegative split |
| [191](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L191) | `column_gap_nonneg` | Each mixed-sign column contributes nonnegative gap |
| [198](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L198) | `price_change_iff` | Allowed price increment equals the available surplus |
| [202](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L202) | `free_price_change_iff` | An exact free column permits no price change |
| [207](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L207) | `rhs_change_iff` | Criterion for an unchanged dual cost |
| [216](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L216) | `weakDuality` | Mixed-sign bound by the dual cost |
| [228](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L228) | `complementarySlackness` | Exact conditions for equality at the budget |
| [248](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L248) | `perturbation_iff` | Feasible displacements preserving attainment |
| [273](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L273) | `cast_dot` | Cast a rational dot product to the reals |
| [279](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L279) | `cast_column` | Cast exact and weak column comparisons |
| [285](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L285) | `gap_rat` | Sparse rational gap identity |
| [294](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L294) | `gap_real` | Sparse real gap identity |
| [304](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L304) | `weakDuality_rat_free` | Mixed rational bound by the exact dual cost |
| [311](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L311) | `weakDuality_real_free` | Mixed real bound by the cast dual cost |
| [323](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L323) | `weakDuality_rat` | Weak rational bound |
| [330](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L330) | `weakDuality_rat_strict` | Strict rational bound |
| [338](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L338) | `weakDuality_real` | Weak real bound |
| [347](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L347) | `weakDuality_real_strict` | Strict real bound |
| [356](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L356) | `farkas_rat` | Strict negative cost rules out rational feasibility |
| [361](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L361) | `farkas_real` | Strict negative cost rules out real feasibility |
| [383](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L383) | `checkSparseCert_iff` | Checker equivalence with dense validated conditions |
| [389](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L389) | `checkSparseCert_sound_rat` | Both comparison flags over the rationals |
| [399](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L399) | `checkSparseCert_sound_real` | Both comparison flags over the reals |
| [410](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L410) | `checkSparseCert_attains_iff` | Real equality via stored row and binding column lists |
| [430](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L430) | `nonstrict_counterexample` | Zero-cost cancellation with a feasible primal point |
| [456](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L456) | `LaneN.cancellation` | Cost, all five columns and the support of column 0 |
| [460](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L460) | `LaneN.weighted_slack_rat` | Constant weighted slack for arbitrary rational input |
| [465](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L465) | `LaneN.weighted_slack_real` | Constant weighted slack for arbitrary real input |
| [470](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L470) | `LaneN.checked` | Strict certificate with default signs |
| [472](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L472) | `LaneN.checked_free` | Strict certificate with all coordinates free |
| [476](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L476) | `LaneN.corrupted_diagnostics` | Valid mutation, lower cost and failing column |
| [480](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L480) | `LaneN.corrupted` | Checker rejects the mutated first multiplier |
| [483](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L483) | `LaneN.infeasible_rat` | No rational point satisfies the five rows |
| [486](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L486) | `LaneN.infeasible_real` | No real point satisfies the five rows |
| [504](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L504) | `LaneF.diagnostics` | Margin, surplus vector, binding column and row label |
| [511](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L511) | `LaneF.checked` | Weak certificate at the sharp negative budget |
| [513](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L513) | `LaneF.checked_strict` | Strict certificate at zero |
| [515](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L515) | `LaneF.mass_row` | Total mass implies the original negative row |
| [519](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L519) | `LaneF.price_bound` | Sharp real bound for any nonnegative mixture |
| [523](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L523) | `LaneF.strict_negativity` | All such mixtures have negative price |
| [528](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L528) | `LaneF.optimal_iff` | Exact conditions for equality |
| [535](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L535) | `LaneF.attained` | Unit split mixture achieves the bound |
| [543](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L543) | `LaneF.tightening_iff` | Classify all single-price decreases |
| [563](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L563) | `LaneF.signed_counterexample` | A counterexample for each freed nonbinding coordinate |
| [575](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L575) | `LaneF.free_iff` | Necessary and sufficient sign constraints |
| [609](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L609) | `LaneS.diagnostics` | Exact cost and both column supports |
| [613](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L613) | `LaneS.checked` | Certificate with both coordinates free |
| [616](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L616) | `LaneS.budget_bound` | Original specialized budget inequalities imply the bound |
| [629](../../RhoFloor/Frontier/Round62L/SharedWeakDuality.lean#L629) | `LaneS.attained` | Feasible optimizer and exact five slacks |

## Exact kernel dependency transcript

A scratch copy contained the checked source followed by one `#print axioms` command for each of the 65 declarations above. Lean ran with the same core affinity and options. The 62 declarations using all three permitted dependencies include every lane theorem. `Valid.nodup` and `mem_supportingRows` use only `propext` and `Quot.sound`. `free_column_iff` uses only `propext`.

```text
'RhoFloor.Round62L.SharedWeakDuality.Valid.nodup' depends on axioms: [propext, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.expandSparse_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.expandSparse_absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.expandSparse_stored' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.expandSparse_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.expandSparse_ne_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.sparseDot_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.sparseColDot_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.mem_supportingRows' depends on axioms: [propext, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.mem_bindingColumns' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.sum_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.gap_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.dot_bump' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.split_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.free_column_iff' depends on axioms: [propext]
'RhoFloor.Round62L.SharedWeakDuality.split_column_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.split_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.column_gap_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.price_change_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.free_price_change_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.rhs_change_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.weakDuality' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.complementarySlackness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.perturbation_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.cast_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.cast_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.gap_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.gap_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.weakDuality_rat_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.weakDuality_real_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.weakDuality_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.weakDuality_rat_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.weakDuality_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.weakDuality_real_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.farkas_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.farkas_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.checkSparseCert_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.checkSparseCert_sound_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.checkSparseCert_sound_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.checkSparseCert_attains_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.nonstrict_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.weighted_slack_rat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.weighted_slack_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.checked_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.corrupted_diagnostics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.corrupted' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.infeasible_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneN.infeasible_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.diagnostics' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.checked_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.mass_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.price_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.strict_negativity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.optimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.tightening_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.signed_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneF.free_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneS.diagnostics' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneS.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneS.budget_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round62L.SharedWeakDuality.LaneS.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
```
