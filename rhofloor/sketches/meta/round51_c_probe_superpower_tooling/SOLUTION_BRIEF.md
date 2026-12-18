# Two tools for six-loop hunts

**#1 [echelon.py](echelon.py)** replaces a routine found in 26 probes and made 50W’s largest solve 57.8× faster. **#2 [peak.py](peak.py)** derived the 49S and 50S exponents from cost inequalities and produced short proofs of optimality within those models. Both are built, optional and standard-library only.

## Five lines for the next agent

Run here or add this directory to `PYTHONPATH`. Use integers or `Fraction`, with `p=None` for rationals or a prime for modular work. Give agents only this card.

```python
from echelon import rank, solve                    # rank(A, p)
s = solve(A, b, p)                                # s.x or s.conflict, s.kernel, s.rank
from peak import peak, seek, verify                # each row (*a,b) means a·x <= b
opt = peak(rows)                                  # maximize x[0], verify(rows,opt)
hit = seek(rows, strict=(0,))                     # row 0 uses <, verify(rows,hit,strict=(0,))
```

Both LP calls return `(point, weights)`. A missing point means a contradiction. Save the witness or weighted sum and replay it independently.

## What the audit found

[audit.py](audit.py) compared **all 55** matching probes in the 40–50 sibling worktrees to the [ledger](../../../../HISTORY.md#rounds39to45) at `465ed31`, byte for byte. One matching filename per seam, 28,704 lines. No inherited probes counted twice. No probe imports during the census.

| Observation | Count | Interpretation |
|---|---:|---|
| Cartesian products / bit counts / fractions | 55 / 51 / 48 | Exhaustive search and exact arithmetic already have strong primitives. |
| Locally defined check, require or equal / Python assert statements | 55 / 0 | Another assertion wrapper adds little. |
| Hand-classified dense rational or prime elimination | 26 probes, 389 source lines, 8 of the latest 15 | Includes nested and specialized reducers. Excludes packed XOR, extension fields and PSD tests. The 26 files defining `rank` are a different set. |
| Selected reducers with a bare zip | 9 of 26 | Risk when reusing code with different shapes. |
| A string literal mentions exponent, slack, budget, asymptotic, ceiling or parameter | 41 | A broad signal. Only affine fragments fit #2. |
| Third-party imports / exception handlers | 0 / 4 probes | All four files are from Round 50. Many others test wrong formulas directly. |

**What gets missed.** In [HISTORY.md](../../../../HISTORY.md#verdicts), 31C misses message dependence, 34C and 37F have vacuous checks, and 38F depends on debug assertions. Recent probes solved the last problem. 50N:20 and 50S:20 match the failure reason. 50F:21 accepts any `Mismatch` and 50W:25 compares two supplied values. Neither alone guarantees the intended path was exercised. The four deliberately seeded changes below all survived the corresponding original routines. This targeted experiment gives no population-wide bug rate.

The [Track 5 referee](../../frontier_tracks/track5_ghosts_resxor_tensor/ASTRA_REFEREE_REPORT.md#3-experimental-audit) replaced sampled extrema with exhaustive cuts. Its scratch `cuts.py` uses FLINT for integer-matrix and binary ranks. Track 51’s `coverage.py` counts executed AST sites, 75’s `mutate.py` edits unique strings in memory, and 80’s `controls.py` traces exception origins. Seam 36C’s `prune.py` hand-solves a separating weight interval.

**Where discovery is missing.** 49N:182 already knows the Farkas combination. 49S:587 fixes the auxiliary exponents before sweeping. 50S:278 checks 18 powers after choosing thresholds. 50W:403 knows a rank deficiency but supplies no pair of different nonnegative histograms there. The probes import no solver. 50N searches implication paths and 49F tests PSD directly. The census cannot measure private experiments or why a solver was skipped. Both selected tools cover repeated tasks and leave short witnesses a referee can check without adopting a SAT encoding or trusting numerical tolerances.

## #1 · Rank, solve and exhibit the obstruction

`rank(A,p)` packs binary rows and uses dense prime elimination. `solve(A,b,p)` performs sparse forward elimination, clears rational denominators, uses integer cancellation and takes fractions at back substitution. It constructs a left witness only on failure. Inputs are rectangular rows, with an empty matrix interpreted as 0×0. Prime fields accept integers only and validate primality below 2³¹. Floats, booleans, ragged rows and mismatched lengths fail.

* Check `Ax=b` or `yA=0, yb=1` for `y=s.conflict`. Check `Av=0` for every kernel vector and the identity block on the free coordinates. The minor indexed by `s.rows` and `s.cols` gives the lower bound if its determinant is nonzero. In the integer tomography cases the dense path checks the minor modulo 101. A zero residue would be inconclusive.
* On 50W's 8×8 box, rank 62 gives two independent eight-cell trades. For one, add one at `(0,2),(2,7),(5,0),(7,5)` and subtract one at `(0,5),(2,0),(5,7),(7,2)`. Starting at all ones leaves every joint bin modulo 2, 3, 5 and 7 unchanged. The original bin builder checks both trades. The 14×14 reconstruction is unique and exact. Corrupting one bin gives a normalized left witness.
* Deleting either guard leaves 50W `tomography()` output unchanged. Remove nonnegativity, then set the first cell of a 14×14 all-ones histogram to −1. Every measured bin is still positive. Remove integrality instead, and put half a unit at each of 0, 16, 21 and 25. All bins modulo 2, 3 and 5 are integers. The mutant truncates the unique solution to four zeros. The latter tests the helper on an irregular support.
* Three **reuse hazards** reproduced outside the original callers' assumptions. 46S reports rank one for `[[3]]` modulo 3. 47S scales by the pivot, which is self-inverse modulo 2 and 3. It reports rank one for `[[2,1],[1,2]]` modulo 5, where the rank is two. 49I accepts `[[1],[0,1]]`. These do not invalidate the original claims.

## #2 · Maximize a gain or find a counterexample

`peak` projects closed rational inequalities onto the first coordinate. All variables are free. Each positive combination carries its original row weights. It merges parallel bounds and eliminates a variable with the fewest positive–negative pairs first. `seek` maximizes a common slack capped at one for strict rows. A finite family is strictly feasible exactly when positive slack is possible. `verify` uses dot products only. For optimization, check feasibility and nonnegative weights that sum the rows to `x₀ ≤ attained value`. For infeasibility, the sum gives a negative RHS with zero coefficients, or a strict zero bound. Pass `strict=()` when verifying a closed feasibility query.

| Source and model in [replay.py](replay.py) | Discovery |
|---|---|
| 48S (`8ec0163f`), mixed branch | At depth 2 and powers 1/2 and 1/8, the two constraints give 1/24. |
| 49N (`cb143432`), directions | The solver finds weights (1,1,1,1) proving infeasibility. Deleting each of the four rows gives a feasible point. |
| 49S (`39ee6380`), powers | Maximize f under 3f−k ≤ 0, 3f+k−j ≤ 0, 3f+k+j ≤ 1. It finds (1/12,1/4,1/2). Add the three rows with weights (2,1,1) to see 12f ≤ 1. |
| 50S (`1f019e29`), report §2 | Let f be the gain, y the high-cover threshold exponent, c,z the two cut sizes, u,v the thresholds, t the terminal count, all in powers of log b after stripping b where applicable. The eight rows yield (f,y,c,z,u,v,t) = (4,2,6,1,9,5,6)/21. Combining them with (5,1,2,2,4,0,2,2) gives 21f ≤ 4. |

These are optimal values **for the transcribed cost inequalities**. The LP cannot justify the graph argument, hidden constants, strict asymptotics or omitted constraints. For both 49S and 50S, adding a strictly higher gain also produced a replayed contradiction.

Two more seeded changes show why to search for violations. Strengthening 48S's `z>0` to `z≥1/576` passes 588 main grid cases. With h=8 and δ=0, search gives μ=47/48, hence z=1/1152. Strengthening 50W's `s>0` to `s≥19/80` passes 198 profiles. With α=1/2 and ρ=5/2, search gives ε=3/40, hence s=37/160. Both counterexamples respect the original positive bounds.

## Live measurements and reproduction

Core 5, 1 GiB virtual memory, niceness 10, CPython 3.14.10, optimized mode. Timings alternate order and exclude loading and fixture generation. Each block below represents about one doubling in speed, rounded to the nearest half block.

| Timed operation | Original ms | Tool ms | Median speedup |
|---|---:|---:|---|
| 48I `c2a3c936`, 12,308 projection rank calls | 24.598 | 17.132 | ▌ 1.44× |
| 49S, 19,256 common-remainder rank calls | 28.018 | 18.759 | ▌ 1.49× |
| 50W `5170e278`, 87×64 solve | 61.220 | 2.346 | ████▌ 26.10× |
| 50W, 377×196 solve | 2630.456 | 45.528 | ██████ 57.78× |
| 49S, 25-point cost sweep versus optimize and verify | 0.127 | 0.060 | █ 2.14× |

Three repetitions for solves, five for rank batches, five batches of 100 for the cost comparison. The last row compares different tasks. The old sweep checks chosen parameters, the LP finds and certifies them. The speedups apply only to the listed operations. The first sparse prototype took about 37 and 42 ms on the rank batches, so the final version keeps a dedicated dense rank path. For the 50S model, projecting in listed order used 27 pairs, in reverse 22, and with the final heuristic 9. The regression test checks that a budget of eight stops.

**Machine inventory.** Default Python has NumPy 2.5.5. No importable SciPy, SymPy, Sage, Z3, PySAT, cvc5, FLINT, gmpy2, NetworkX, OR-Tools, PuLP, CVXPY, HiGHS, pytest or Hypothesis there. No standalone Z3, cvc5, MiniSat, Kissat, CaDiCaL, Sage, GAP, Singular, PARI/GP, GLPK, CBC or HiGHS on PATH. Lean 4.36.0 and Lake 5.0.0 run here, Elan also lists 4.34.1, and `$(lean --print-prefix)/bin/cadical` is 2.1.2 under the project toolchain. GCC/G++ 16.2.1, Clang 23.1.5, Rust/Cargo 1.99.0, GMP, MPFR, BLAS and LAPACK are present.

**Independent spot checks.** A Track 5 scratch environment has Python 3.13.18, python-flint 0.9.0, SymPy 1.14.0 and NetworkX 3.7. The uv cache includes SciPy, python-sat and z3-solver artifacts. FLINT agreed on rank and consistency for 200 seeded rectangular systems across Q and primes 2,3,5,17,101. A cached Z3 4.13.3 binary agreed on all 488 decided cases of a separate 500-system strict feasibility check (294 feasible, 194 infeasible). The remaining 12 exhausted the projection budget. These optional one-off checks used seed 51. No installation or dependency on either environment.

Run from this directory. [test_tools.py](test_tools.py) uses both modules and [mutate.py](mutate.py). The legacy census needs the sibling worktrees. See [the V2 report](V2_UPGRADE_REPORT.md) for the merged 52–56 census. Replay reads only the pinned local Git objects and executes selected probe routines in memory. It never fetches.

```bash
for mode in '' -O; do
  (ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B $mode audit.py --legacy) || exit 1
  for job in test_tools.py replay.py; do
    (ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B $mode "$job") || exit 1
  done
done
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B -O replay.py --bench)
```

Normal and optimized results matched byte for byte excluding timings. Tests check 13,378 small systems by minors and residuals, 990 bounded polygons by vertex enumeration, 196 open/closed intervals, invalid inputs, forged proofs and resource limits. Replay compares all 31,564 ranks, 50W tomography and all 60 corrected lines. No Lean claims.

**Adversarial limits.** Dense kernels can take quadratic space and rational coefficients can grow. Use rank alone when possible. Fourier–Motzkin can explode even in five variables. `peak` takes up to 64 rows in 16 variables, `seek` 63 in 15. The default is 4,096 generated pairs with a 4,096-bit check on retained row entries. `BudgetExceeded` means unknown. `Unbounded` reports no finite maximum and supplies no ray. Never use that status as a proof. A valid certificate can cover the wrong encoding. Referees should reconstruct the matrix or inequality rows independently, replay the short identities and preserve at least one hostile example. Keep discovery imports out of archived standalone probes when the helper is unavailable there.
