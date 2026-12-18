# Round 57 · Probe mutation audit and exact helpers

**217 silent edits across 24 of 25 probes.** The most common change was a wrong coefficient, cost or exponent. A useful first repair is to compare each term against an independent calculation before checking a minimum, inequality or digest.

## Recount of Rounds 52–56

[audit.py](audit.py) reads all 25 merged probes at `e6d5d67` and their reports. They total **20,259 lines**, including blanks and comments, with zero AST assertion statements. Fifteen reports mention `peak` (60%) and four mention `echelon` (16%). These are report mentions. Private discovery work is unobserved.

| Local computation | Probes | Examples from the AST inventory |
|---|---:|---|
| LP, dual or Farkas check | 18 | 52W `verify_lp`, 55N `margins`, 56S `certificate` |
| Exponent, budget or parameter sweep | 18 | 52F `barriers`, 53S `budgets`, 56F `branch_suite` |
| Matrix elimination, including packed binary rows | 12 | 53W `eliminate`, 54X `rank`, 56W `binary_rank` |
| Polynomial arithmetic or interpolation | 6 | 52X `__mul__`, 53X `convolution`, 55W `poly_mul` |
| SAT or implication closure | 5 | 52N `peel`, 53N `closure`, 54–56N `trial` |
| Walsh transform or character table | 4 | 54W `fwht`, 56S `predictions`, 56X `walsh` |
| Chebyshev recurrence | 2 | 55W `kernel`, 56W `cheb` |

These overlapping counts use one manually inspected function per probe and family. The census resolves each name to a source line, rejects changed probe bytes and excludes unrelated uses of “rank” for trees. A standalone replay may intentionally duplicate a discovery helper.

### Referee evidence

| Round | F | N | S | W | X | Silent edits |
|---|---:|---:|---:|---:|---:|---:|
| 52 | 9 | 4 | 8 | 6 | 5 | 32 |
| 53 | 3 | 8 | 4 | 0 | 1 | 16 |
| 54 | 10 | 9 | 13 | 1 | 24 | 57 |
| 55 | 13 | 11 | 14 | 15 | 6 | 59 |
| 56 | 7 | 17 | 13 | 9 | 7 | 53 |

Count one recorded source change per unchanged full output, including captured `main()` runs. Count repeats across modes once. Exclude changed stdout, digest drift, timeouts, function-only successes, four 54S alternative inputs or potentials and two 55S controls. Include the supplementary 52S undercharge and 54W truncated corner by direct output comparison. The 53W log has 36 rejections, two at unexpected sites. Across rounds the referees chose different edits, fixtures and budgets. These counts measure observed survivors. Equivalent edits, redundant checks and genuine blind spots can all survive. The audit makes no mathematical severity judgment.

| Rank | Primary change | Count | Example and useful check |
|---:|---|---:|---|
| 1 | A · Scalar, cost or exponent | 72 | 56F L959 removes a degree factor. Try a larger composed function. |
| 2 | D · Domain, coverage or multiplicity | 40 | 56N M46 skips the last price. Check the visited index set. |
| 3 | I · Index, operand or wiring | 36 | 56W L307 uses the wrong endpoint. Compare each difference on asymmetric data. |
| 4 | G · Predicate, threshold or guard | 32 | 56W L242 drops ties. Include an exactly attained threshold. |
| 5 | L · Sign, logic or set operation | 29 | 56S m41 takes a union. Check the cardinality before projecting. |

The remaining eight edits affect the harness or fault manifest (H). Classification is manual and mutually exclusive by the main effect of the edit. For example shortening a loop is D even when it only changes a number. `LOGS` stores one code per matched record in file order. `--refs` checks counts and a SHA-256 over the matched evidence, and `--details` shows each record, original log line and code. Without the scratch directories the recorded counts remain available.

## Before committing a probe

From the repository root, with a trusted standalone script and Python 3.10 or later, run

```bash
b=rhofloor/sketches/blueprints
tools/mutate "$b"/seam_56w*/probe_seam56w.py --core 5 --seed 57 --limit 4
tools/mutate "$b"/seam_56s*/probe_seam56s.py --core 5 --lines 1208-1208 --limit 1 --check-opt --json
```

Each invocation checks both normal and optimized baselines for zero exit, empty stderr and identical stdout bytes. It reports SHA-256 and warns about assertions outside obvious dead code. Each child receives a new temporary working directory and source copy, fixed hash seed and empty stdin. The tool provides no OS sandbox. Use trusted probes only.

The sampler shuffles locations within each class and cycles through shuffled classes. It skips display calls, strings, literal dead arms and recognizable negative controls by syntax. Review the location for unusual control conventions. `--lines A-B` filters expression start lines inclusively. Columns are one-based UTF-8 byte offsets. Expressions use Python's normalized AST spelling. The default is four edits, seed zero and a 30-second timeout **per process**.

* `KILLED_EXC` means nonzero exit. Inspect the error for an intended rejection versus an incidental crash.
* `KILLED_STDOUT` means zero exit with changed output. Preserve a golden output or add a local check.
* `SURVIVED` means zero exit with identical stdout. Inspect any flagged stderr. Confirm the change matters, add a distinguishing input and replay the same seed.
* `TIMEOUT` is inconclusive. Increase `--timeout` for slow probes.

A completed audit exits 0 even with survivors. Invalid input or baseline failure exits 2. JSON includes normal counts and per-edit runs. `--check-opt` adds optimized counts, outcomes and parity per edit. Baselines always run both ways.

## Live Round 56 measurements

CPython 3.14.10 on Core 5. Single wall-clock samples include both baselines, process startup and temporary copies. The first run used the same `--seed 57 --limit 4` on every whole file. The focused replay used referee lines and seeds selected to exercise the same edits, with `--check-opt`. These are separate experiments.

| Probe | Referee silent / tried | Eligible edits | Whole file survivors / 4 | Whole file seconds | Focus line, seed, limit | Same referee edit survived both modes | Focus seconds |
|---|---:|---:|---:|---:|---|---|---:|
| 56W | 9/54 | 2,299 | 2 | 9.71 | 242, 0, 1 | `score >= 8*mu` → `score > 8*mu` | 7.17 |
| 56N | 17/63 | 2,384 | 1 | 8.07 | 856, 1, 1 | `range(23)` → `range(22)` | 6.87 |
| 56S | 13/58 | 3,365 | 0 | 8.48 | 1208, 0, 1 | Conditional fibers joined by `or` | 8.73 |
| 56X | 7/46 | 1,684 | 0 | 5.10 | 165, 19, 2 | Good measure multiplier 7 → 6 | 6.05 |
| 56F | 7/10 | 4,549 | 1 | 29.80 | 959, 1, 1 | `2*deg*deg` → `2*deg` | 35.87 |

Use `--lines L-L --seed S --limit N --check-opt` with the three focus values. All baselines passed. The untargeted sample gave four survivors and 16 nonzero exits. The other focused 56X edit also exited nonzero. There were no timeouts or output-only changes. Four whole-file samples finished in 5–10 seconds. A single 56F baseline took about nine seconds, so even the two mandatory baselines exceed 15 seconds on this core.

**What escaped without hints.** 56W L65 and 56N L304 weakened conjunctions to disjunctions. The next check in 56W already compares exact pair multiplicities. 56W L753 made a nested upper endpoint strict. 56F L1064 changed `5*a` to `5//a`. At `p=31, a=2, u=0` the cost changes from 682 to 930, yet the checked minimum stays 341. Comparing per-case values would expose it.

**Distinguishing fixtures.** [test_tools.py](test_tools.py) reproduces three referee counterchecks independently. The composed nine-bit not-all-equal function has Walsh degree four and nine sensitive singletons at zero, defeating the false linear bound of eight. In a four-bit cube two independent zero constraints select four words, while their union selects twelve with the same uniform two-bit projection. All sixteen four-bit orientations give score eleven on every input, so a threshold of eleven distinguishes strict from weak voting. For 56X test each measure separately, since the recombination expands to an identity for any chosen measures.

## New exact APIs

* [echelon.py](echelon.py) adds `basis(A,p)`, `intersection(A,B,p)`, `walsh(values, inverse=False)`, `poly_mul(a,b,p)` and `chebyshev(n)`. Omit `p` for rationals. Polynomial coefficients start at degree zero. Walsh order is the binary mask, with normalization only on inversion. The intersection projects relations on two independent row families onto the first family.
* [peak.py](peak.py) adds `slacks(rows,point)` for signed row gaps and `sweep(axes,model)` for exact LP grids. Consume the generator fully. Each result is a parameter tuple and a replayed proof. Pass `strict=()` or strict row indices for feasibility. Projection limits and unbounded objectives propagate.
* `verify_table(axes,table,strict=())` exhausts a nonempty finite grid of exponent pairs `(cost, cap)`. It records the minimum gap and first attaining tuple per column. The result tests false on negative margins or strict ties. It certifies the supplied grid only.

```python
from fractions import Fraction as Q
from peak import verify_table

axes = [(Q(1, 4), Q(1, 2)), (1, 2)]
result = verify_table(axes, lambda a, c: [(a*c, 1)], strict=[0])
if not result:
    print(result.violations, result.margins, result.witnesses)  # tie at (1/2, 2)
```

## Verification

Run at repository root. Omit `--refs "$HOME/tmp"` to use the recorded classifications. Add `--details` to inspect the source hashes and individual log entries. The original sibling-worktree census remains available via `audit.py --legacy`.

```bash
d=rhofloor/sketches/meta/round51_c_probe_superpower_tooling
for mode in '' -O; do
  taskset -c 5 python3 -B -W error $mode "$d/audit.py" --refs "$HOME/tmp" || exit 1
  taskset -c 5 python3 -B -W error $mode "$d/test_tools.py" || exit 1
  taskset -c 5 python3 -B -W error $mode "$d/replay.py" || exit 1
done
```

**PASS in both modes.** All three commands produced byte-identical stdout with empty stderr. Tests cover 13,378 systems, 990 polygons, 196 intervals, 2,237 finite span intersections, direct Walsh sums and inversion, polynomial convolution, 140 Chebyshev evaluations and 50 grid LPs from 52F and 56S. Mutation tests cover weak and strong probes, all four outcomes, assertion removal, deterministic JSON, rejected baselines, fresh directories and unchanged source bytes and timestamps. Archived replay passed all 31,564 rank comparisons and the tomography checks. A separate compilation check passed 50 edits sampled with seed 57 per probe, 1,250 total out of 50,203 candidates.

| Command | SHA-256 of stdout in either mode |
|---|---|
| Census with scratch logs | `1ed81597ce8c7b270fb53d4dabb64afc7cce6b7457ac460b2ee1be931bc4440c` |
| Tests | `4f00e1ffecc89f9f53ee913598e32c77a096ffdbbc267af47b649737eaa7683b` |
| Archived replay | `72cd715ba2a2e3abc77f6773e0abe094858cd774078c9a6e2b0dc6615c61e027` |
