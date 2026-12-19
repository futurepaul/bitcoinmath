# Exact certificates for Rounds 52–60

[tools/cert](../../../../tools/cert) replays one proposed witness, damages it, checks that the damage fails at the intended obligation, and can emit a standalone Lean file. A successful replay says nothing about the coverage of a search. The [formalization plan](LEAN_CEMENT_PLAN.md) separates finite checks from the remaining paper theorems.

## Quick start

Run from the repository root with Python 3.10+ and the project's existing Lean 4.36.0 environment. Use a fresh directory because emission refuses to overwrite an existing file.

```sh
base="$HOME/tmp/meta61d_lean_tmp"
mkdir -p "$base"
out=$(mktemp -d "$base/run.XXXXXXXX")
for name in 60n-leaf 60f-prices 55x 60s 52n 60n
do
  taskset -c 6 tools/cert example "$name" > "$out/$name.json"
  taskset -c 6 tools/cert verify "$out/$name.json"
  taskset -c 6 tools/cert emit-lean "$out/$name.json" --out "$out/$name.lean"
  time taskset -c 6 lake --dir "$PWD/rhofloor" env lean "$out/$name.lean"
done
```

The first three commands per example need only the Python standard library. Verification writes a single JSON object including the reconstructed quantities and the negative control. Invalid data and I/O errors go to stderr with exit status 2. Emission verifies first. Only the last command checks the generated proof. Each module imports Mathlib directly and contains its own data, checker, general soundness theorem, concrete reduction and final theorem.

## Version 1

The complete top-level record for a one-row example can be created in Python with `cert.lp([[2]], [6], [1], [Fraction(1,2)], 3, False)`. The example command exposes the complete JSON structure of each research case. The keys are exactly the following.

| Key | Contract |
|---|---|
| `version`, `family` | Integer 1 and a registered family name. |
| `domain` | Dimensions, ordering and applicable rule parameters. |
| `problem` | Original finite problem and claimed bound, bans or identity. The family fixes its interpretation. |
| `witness` | Coefficients, proof lines or factor data. |
| `obligations` | Ordered names fixed by family and identity. The checker rejects any change to the schedule. |
| `binding` | Lowercase SHA-256 of the other six fields encoded with Python `json.dumps(sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)`. |

Use `cert.make(family, domain, problem, witness)` to bind tuples or lists and `cert.verify(doc)` for replay. Object keys are unique, numbers integral and non-Boolean, and each on-disk input is limited to 1 MiB. Rational pairs must be reduced with positive denominator. The digest detects accidental swaps. Someone able to replace the whole record can change the problem and recompute it. Pin the expected input or digest externally when the identity of a particular claim matters. Lean prints the digest as a comment and checks the displayed mathematical data. It does not parse JSON or prove the translation.

The negative controls **recompute the binding**. They store a negative multiplier, close a proof from a single satisfiable flag, reverse the first prefix sign or zero the left factor. A wrong failure name also fails verification. Tests separately attack the domain, problem, schedule, sparse indices, saturation width, oracle, line order, body references and strictness.

### `lp_rational`

For `rows=m` and `cols=n`, the problem contains `A[m][n]`, `b[m]`, `c[n]`, `bound` and Boolean `strict`. Both dimensions are 1–256. All scalars are `[num, den]` with magnitudes at most $10^{60}$. The witness `y` is a list of `[zero_based_row, [num, den]]` entries in strictly increasing order with positive values. Missing rows have weight zero. Python reconstructs every column surplus $A^\top y-c$ and the slack $B-b^\top y$. The required slack is positive for strict bounds and nonnegative otherwise.

Lean expands the sparse vector and proves by exchanging two finite sums that **every** $x\in\mathbb Q^n$ satisfying $x\ge0$ and $Ax\le b$ has $c^\top x\le B$ or $c^\top x<B$ as requested. Free variables require positive and negative parts. A strict bound with $c=0,B=0$ proves infeasibility.

* [60N, Loop 1](../../blueprints/seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md#L22) supplies `60n-leaf`. In variable order $(a,b,t,\ell,r)$ the store slacks are $a+b-1,t-1,\ell-1,-r$. The input is $4-a-b-2t-2\ell+2r$. Weights $(1/2,1,1,1,1/2)$ give the constant $-1/2$. This checks a normalized main leaf.
* [60F, equations (13)–(15)](../../blueprints/seam_60f_past_two_threshold_06212_and_dense_parity_b2/SEAM_REPORT.md#L350) supplies `60f-prices`. The example builder recomputes the integer law and the four worst prices at 467 ties and right limits. The emitted LP starts with those four prices as $c$, with $-\sum x_i\le-1$. The kernel proves strict negativity for every nonnegative mixture of total mass at least one, with slack $93/250000000000$. Reconstructing the atom law, justifying continuum coverage and deriving the four prices from empirical charges remain separate obligations. The full composition exponent is outside this theorem.

### `stall_proof`

Version 1 handles the private-split construction of [52N (8)](../../blueprints/seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md#L199) and [60N (14)–(17)](../../blueprints/seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md#L188). It checks full binary or ternary backbone import. Other rules such as substitution inside longer words, extra quaternary windows or learning from failed triples need separate checker versions.

* `bits` counts base bits including switches, at most 14. The first `live` bits (at most 12) are live names. The conclusion width is 2 or 3, input width 2–4, oracle size 2 or 3 and seed cap 0 through width minus one. Arity before erasure is always width plus two. The domain fixes these independently.
* Each `flags[i]=[A,B]` gives actual inputs $A\vee z_i$ and $B\vee\neg z_i$, where the halves are disjunctions of signed, one-based base bits and $z_i$ is a fresh private bit. The projected sign is $A\vee B$. The only permitted uses of the input names are the corresponding prefix triple. After live names, number each triple consecutively as left input, right input, flag. Each `joints` entry then names two or three zero-based flag indices with distinct leading literals and identical remaining disjunction $D$. Their conjunction is the single threshold $k\sum_{d\in D}[d]\ge\sum_i[\neg g_i]$ for leading literals $g_i$. Up to 64 flags and 64 joints are supported.
* `line_count` and `bans` bind the size and residual antichain. `lines` is the full ordered list of `[clause, premise_indices]` with signed one-based names and zero-based earlier premises, at most two. The prefix contains each input pair and its inferred flag. The remaining lines can use only projected names. Every inference is checked on the base cube. All names and lines must be used, with a unique final empty clause. Limits are 512 lines and 512 bans.
* Extraction takes the falsified conclusion with one true letter of each premise, discards contradictions and peels units. Exactly the paid names must be fixed positively. The minimal residual words must equal the requested bans. Python and Lean separately check coverage of the live cube.
* Saturation tests impossible or individually input-failing words **before** erasure. Only positive paid facts can survive. Strengthen a touched private pair to its flag at cost one. A single additional input in an untouched pair is always satisfiable by its private bit. A touched pair can satisfy both halves whenever its flag holds. Any paid mask containing another paid mask can likewise be strengthened to the smaller one. Conversely every retained mask is itself an available paid name. This gives the same minimal obstructions after projection. Every blocked projection must contain a target ban, and each target ban must itself be blocked. A strict superset may cost too many pins to be blocked directly.
* For each admissible seed, solve all visible residual bans together, import **every** newly forced literal on every name and repeat. Reject an empty model set or an unseeded import. In 52N the empty seed is the only trial. In 60N the binary theory is empty and all 201 seeds stabilize. Of the 180 pairs, 118, 61 and 1 stabilize on passes one, two and three respectively.

The Python budget is three million projected cases. 52N uses 1,237 cases, checked independently against all 30,713 compatible raw words. 60N uses 669,984 cases because the two switch flags stay separate. The paper's additional switch elimination reduces that count to 517,248. Lean partitions larger reductions into 81 groups on the first four signs and checks the join. Its theorem uses the finite projected bit-mask semantics defined in the module. A general refinement theorem connecting these definitions to an external proof calculus remains open.

### `finite_identity`

* `paired_puncture` has `bits=b` from 2 to 8 and signed `weights` indexed by the high $b-1$ bits. The low bit distinguishes $u0,u1$. Python checks the $2^{2b}$ cells of $|U_b|(\nu_b\otimes\mu_b)=|U_b|(G+E)$ plus row and column marginals. Lean checks the alternating weights and proves pointwise equality by integer distributivity. The `55x` example uses $b=5$ from [55X (3)](../../blueprints/seam_55x_witness_hidden_3cnf_deg4_phase_and_ac0p_isolation/SEAM_REPORT.md#L52).
* `rank_one` has `prime` 2 or 3, `rows` and `cols` from 1 to 128, a residue `matrix` and vectors `left` and `right`. Lean proves nonzeroness and existence of a single outer product modulo that prime. In [60S, partners](../../blueprints/seam_60s_third_dense_layer_frege_and_nonunit_res_mod6/probe_seam60s.py#L300) the projected rows $(b,b,0)$ over $\mathbb F_3$ use two coordinates yet have rank one. The Lean statement uses factorization directly and does not invoke Mathlib's matrix rank API.

## Reproduction record

These are single elapsed wall times including Lake startup with warm dependencies on CPU 6. Lean reported `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Each process exited 0. The table gives the exact `#print axioms certified` line. The `sound` and `checked` lines had the same lists for each module.

| Example | Seconds | Kernel output |
|---|---:|---|
| `60n-leaf` | 0.851 | `'certified' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `60f-prices` | 0.841 | `'certified' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `55x` | 0.623 | `'certified' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `60s` | 0.759 | `'certified' depends on axioms: [propext, Quot.sound]` |
| `52n` | 1.036 | `'certified' depends on axioms: [propext, Classical.choice, Quot.sound]` |
| `60n` | 50.659 | `'certified' depends on axioms: [propext, Classical.choice, Quot.sound]` |

The replay and emission tests are standalone by default. Set `CERT_LEAN_TMP` to an existing scratch directory to include four live Lean smoke checks and a proof that changing the first 60N leaf multiplier from $1/2$ to $2/3$ makes the checker return false. Run the quick start for the larger 60N module and the 60F mixture. Very large custom records can exceed Lean's resource limits even after successful Python replay.

```sh
dir=rhofloor/sketches/meta/round61_d_lean_certificate_bridge
export PYTHONDONTWRITEBYTECODE=1
export CERT_LEAN_TMP="$HOME/tmp/meta61d_lean_tmp"
taskset -c 6 python3 -m unittest discover -s "$dir" -p test_cert.py
taskset -c 6 python3 -O -m unittest discover -s "$dir" -p test_cert.py
```
