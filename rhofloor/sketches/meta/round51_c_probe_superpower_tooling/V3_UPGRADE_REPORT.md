# Meta 61B · Exact optimization, circuit search and witness mutations

## 60F replay

[The fixture](test_peak_v3.py) reconstructs both integer marginals from [60F (14)](../../blueprints/seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md). It maximizes the common slack over mixtures of the published x law and a point mass at zero, with y fixed. Starting from box constraints, two split cuts recover **weight 1 on the published law**. The minimum slack is **93/250000000000**, immediately to the right of **53/500**.

The independent checker adds the two squared factors. The separator uses the jump expressions in (13). All four minima match the archived probe after scaling by twice the exponent and mass units.

| Four-times exponent | Minimum slack |
|---|---:|
| Singleton | 6561731/2000000000 |
| Regular | 381007/10000000000 |
| Mixed | 752161731/2000000000 |
| Split | 93/250000000000 |

The 234 atoms give 700 sites including 233 left limits in addition to the original 467 ties and right limits. The prices are affine between atoms. At `v=2/3` with the terminal y atom moved to `2v−1`, the published weight fails the regular case at the tie `d=0` by `10529452979/30000000000`. A split cut at `0+` proves infeasibility **only for this mixture family**. Restoring constant capacity also fails the original split check at `d=1/100000`.

[peak.py](peak.py) provides `Interval`, `sqrt_interval` via integer square roots and `log2_interval` via the rational atanh series with a geometric tail bound. `scan_breakpoints` takes signed limits −1, 0, +1 for left, tie and right. `cegis_rational_lp` replays multipliers and checks each violated affine cut at the candidate, zero and all unit vectors. Callers supply all breakpoints and justify interpolation. The existing 64-row limit applies to active constraints. Budget exhaustion gives no verdict.

## Circuit and mutation checks

[tools/synth](../../../../tools/synth) keeps immutable syntax, ordered sample columns and role-preserving permutations separate. Sample collisions retain every structure. Witness replay applies the inverse permutation, counts occurrences backward through the DAG and evaluates the full cube independently. The binary bases cover all 16 ordered B₂ tables, De Morgan AND/OR with signed literals, modular sums and weak integer thresholds. The Python API also accepts larger modular and threshold gates.

* Two inputs and at most two gates give 2,746 formula structures or 3,642 DAG structures, each covering all 16 functions.
* `check --demo` finds XOR at one B₂ gate and three De Morgan gates, verifies sensitivity two everywhere and checks a three-gate selector. Width-two peeling of `{0,3,13,14}` removes `3`, then `12`, leaving `{0}`.
* [mutate.py](mutate.py) retains AST mode by default. With `--data-checks`, a standalone probe defines `data_checks()` returning the three arguments to `mutate_witness(good, predicates, mutations)`. Map check names to Boolean predicates and mutation labels to `(expected_name, damaged)`. The original must pass. Only an explicit first rejection at the named check in both modes earns `TARGETED`. [The fixture](test_mutate_data.py) catches lost mass and a negative atom. Wrong checks, output-only changes, exceptions and optimization drift fail the audit.

## Verification

CPython 3.14.10 on Core 4. Median of five in-process wall times including law reconstruction was 32 ms for one full scan, 98 ms for the three-solve optimization and 33 ms for the infeasible control. Both modes passed 28 tests, including all eight original standalone groups. Both CLI help screens and the JSON pipeline were checked directly.

```bash
d=rhofloor/sketches/meta/round51_c_probe_superpower_tooling
taskset -c 4 python3 -m unittest discover -s "$d"
taskset -c 4 python3 -O -m unittest discover -s "$d"
taskset -c 4 tools/synth enum --metric dag --gates 2
taskset -c 4 tools/synth cegis --target 6 | taskset -c 4 tools/synth check --target 6
taskset -c 4 tools/synth check --demo
taskset -c 4 tools/mutate <(cd "$d" && taskset -c 4 python3 -B -c 'from test_mutate_data import PROBE; print(PROBE)') --data-checks
```
